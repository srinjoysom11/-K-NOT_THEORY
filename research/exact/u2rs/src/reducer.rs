//! Leaf reduction: breadth-first search over neutral BFACF moves.
//! Mirrors `struct Reducer` of enum_u.cpp. The `std::unordered_set<uint64_t>` is replaced by a
//! hand-written open-addressing table with epoch stamps.

use crate::cfg::MAXN;

const R: i32 = 64;
const R3: usize = 64 * 64 * 64;

pub struct Reducer {
    g: Vec<u8>,
    q: Vec<i32>,
    keys: Vec<u64>,
    stamp: Vec<u32>,
    ep: u32,
    size: usize,
    mask: usize,
}

fn rx(p: i32) -> i32 {
    p % R
}
fn ry(p: i32) -> i32 {
    (p / R) % R
}
fn rz(p: i32) -> i32 {
    p / (R * R)
}
fn adjacent(a: i32, b: i32) -> bool {
    let d = if a > b { a - b } else { b - a };
    if d == 1 {
        return ry(a) == ry(b) && rz(a) == rz(b);
    }
    if d == R {
        return rz(a) == rz(b);
    }
    d == R * R
}
fn interior(p: i32) -> bool {
    let x = rx(p);
    let y = ry(p);
    let z = rz(p);
    x > 1 && y > 1 && z > 1 && x < R - 2 && y < R - 2 && z < R - 2
}
/// C++: Reducer::hash (all arithmetic wraps mod 2^64 as in C++).
fn hash(v: &[i32], n: usize) -> u64 {
    let mut h: u64 = 1469598103934665603;
    let mut i = 0;
    while i < n {
        let x = (v[i] as u64)
            .wrapping_add(0x9e3779b97f4a7c15)
            .wrapping_add(h << 6)
            .wrapping_add(h >> 2);
        h ^= x;
        h = h.wrapping_mul(1099511628211);
        i += 1;
    }
    h
}

/// True if some chord a-b with b three steps after a, among the windows containing corner i, is a
/// lattice edge (the polygon can then be shortened).
fn shortcut(cur: &[i32; MAXN], i: usize, ni: i32) -> bool {
    let mut red = false;
    let mut s = i as i32 - 3;
    while s <= i as i32 && !red {
        let a = cur[(((s % ni) + ni) % ni) as usize];
        let b = cur[((((s + 3) % ni) + ni) % ni) as usize];
        if adjacent(a, b) {
            red = true;
        }
        s += 1;
    }
    red
}

impl Reducer {
    pub fn new(limit: i32) -> Reducer {
        let mut cap = 1024usize;
        while cap < 2 * (limit as usize + 4) {
            cap *= 2;
        }
        Reducer {
            g: vec![0u8; R3],
            q: Vec::with_capacity((limit as usize + 4) * MAXN),
            keys: vec![0u64; cap],
            stamp: vec![0u32; cap],
            ep: 0,
            size: 0,
            mask: cap - 1,
        }
    }

    fn clear_set(&mut self) {
        self.ep += 1;
        self.size = 0;
    }

    /// returns true if h was new (std::unordered_set::insert(h).second).
    fn insert(&mut self, h: u64) -> bool {
        let mut i = ((h ^ (h >> 29)) as usize) & self.mask;
        loop {
            if self.stamp[i] != self.ep {
                self.stamp[i] = self.ep;
                self.keys[i] = h;
                self.size += 1;
                return true;
            }
            if self.keys[i] == h {
                return false;
            }
            i = (i + 1) & self.mask;
        }
    }

    /// Sets g to 0 on the first n points of cur.
    fn clear_g(&mut self, cur: &[i32; MAXN], n: usize) {
        let mut k = 0;
        while k < n {
            self.g[cur[k] as usize] = 0;
            k += 1;
        }
    }

    /// One neutral move at corner i of cur (the first n points; g marks them). Returns 0 = go on,
    /// 1 = a shorter polygon exists, -1 = limit hit. In the cases 1 and -1, g is cleared already.
    /// Split out of `reducible` because Aeneas rejects the return from the nested loops.
    fn step(&mut self, cur: &mut [i32; MAXN], n: usize, i: usize, limit: i32) -> i32 {
        let ni = n as i32;
        let p = cur[(i + n - 1) % n];
        let c = cur[i];
        let nx = cur[(i + 1) % n];
        if nx - c == c - p {
            return 0;
        }
        let w = p + nx - c;
        if self.g[w as usize] != 0 || !interior(w) {
            return 0;
        }
        cur[i] = w;
        let red = shortcut(cur, i, ni);
        if red {
            self.clear_g(cur, n);
            self.g[c as usize] = 0;
            return 1;
        }
        let h = hash(cur, n);
        if self.insert(h) {
            if self.size as i32 > limit {
                cur[i] = c;
                self.clear_g(cur, n);
                return -1;
            }
            let mut k = 0;
            while k < n {
                self.q.push(cur[k]);
                k += 1;
            }
        }
        cur[i] = c;
        0
    }

    /// 1 = a shorter polygon of the same type exists, 0 = none found, -1 = limit hit.
    /// C++: Reducer::reducible.
    pub fn reducible(&mut self, v0: &[i32], n: usize, limit: i32) -> i32 {
        self.clear_set();
        self.q.clear();
        let mut i = 0;
        while i < n {
            self.q.push(v0[i]);
            i += 1;
        }
        let h0 = hash(v0, n);
        self.insert(h0);
        let mut head: usize = 0;
        let mut cur = [0i32; MAXN];
        let mut res = 0;
        while res == 0 && head * n < self.q.len() {
            let mut k = 0;
            while k < n {
                cur[k] = self.q[head * n + k];
                k += 1;
            }
            head += 1;
            let mut i = 0;
            while i < n {
                self.g[cur[i] as usize] = 1;
                i += 1;
            }
            let mut i = 0;
            while i < n && res == 0 {
                res = self.step(&mut cur, n, i, limit);
                i += 1;
            }
            if res == 0 {
                self.clear_g(&cur, n);
            }
        }
        res
    }
}
