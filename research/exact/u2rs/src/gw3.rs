//! The GW3 walk bound (-walk LO HI) with the production sub-options -gwv 1 -walkc 2 -pre1 -w3ent 2 -w3nb 4 -w3inc 2.
//! Mirrors the GW3 block of enum_u.cpp (gwalk3, w3_dfsc, w_prepBv, w_hv, wit_pass, wit_genuine, ...).
//! The AVX2 int16 vectors of the C++ are replaced by loops over padded int16 arrays (same values).

use crate::cfg::*;
use crate::search::*;

const WINF: i16 = 16000;

/// GW3 scratch state (the C++ members w_*, wc_*, wi*, gh*, ... of struct Search).
pub struct Gw {
    pub gh_ep: u32,
    pub ghh: Vec<u64>,
    pub gct: Vec<XE>,
    pub w_m: usize,
    pub w_k: usize,
    pub w_r: i32,
    pub w_tx: i32,
    pub w_ty: i32,
    pub w_tz: i32,
    pub w_full: u32,
    pub w_x: V16,
    pub w_y: V16,
    pub w_z: V16,
    pub w_cell: [i32; 64],
    pub w_st: [i32; 64],
    pub w_cov: [u8; 64],
    pub w_ob: [u64; 6],
    pub w_states: u64,
    pub w_hins: i32,
    pub w_cins: i32,
    pub w_hdp: bool,
    pub w_nv: usize,
    pub w_d: Vec<V16>,
    pub w_bv: Vec<V16>,
    pub w_br: Vec<V16>,
    pub w_brok: [bool; 64],
    pub w_f: [V16; 6],
    pub w_ne: usize,
    pub w_ex: [i16; 16],
    pub w_ey: [i16; 16],
    pub w_ez: [i16; 16],
    pub w_ne2: usize,
    pub w_fx: [[i16; 16]; 2],
    pub w_fy: [[i16; 16]; 2],
    pub w_fz: [[i16; 16]; 2],
    pub w_f2: [i32; 30],
    pub wc_l: [[i32; 64]; 3],
    pub wc_h: [[i32; 64]; 3],
    pub wg_ep: Vec<u32>,
    pub wg_epc: u32,
    pub wi_c: Vec<[i32; XN]>,
    pub wi_l: [i32; XN],
    pub wi_dead: [u32; XN],
    pub wi_ok: [bool; XN],
    pub cand_row: usize,
    pub cand_off: usize,
    pub cand_len: i32,
    pub cand_t: i32,
    pub wpc: [i32; XN],
    pub w_fl: i32,
    pub w_dead1: u32,
    pub w_cl: [i32; 64],
    /// Distinct obligation sites collected by gw_collect (C++: the local `cell`).
    pub cell_c: [i32; 64],
    pub w_ncl: usize,
    pub w3_t0: i32,
    pub w3_t1: i32,
    pub msk: [u64; PW],
    pub keep: [u64; PW],
    pub ksz: [i32; PW],
}

impl Gw {
    pub fn new() -> Gw {
        Gw {
            gh_ep: 0,
            ghh: Vec::new(),
            gct: Vec::new(),
            w_m: 0,
            w_k: 0,
            w_r: 0,
            w_tx: 0,
            w_ty: 0,
            w_tz: 0,
            w_full: 0,
            w_x: [[0; 16]; 4],
            w_y: [[0; 16]; 4],
            w_z: [[0; 16]; 4],
            w_cell: [0; 64],
            w_st: [0; 64],
            w_cov: [0; 64],
            w_ob: [0; 6],
            w_states: 0,
            w_hins: 0,
            w_cins: 0,
            w_hdp: false,
            w_nv: 0,
            w_d: vec![[[0; 16]; 4]; 64],
            w_bv: vec![[[0; 16]; 4]; 64],
            w_br: vec![[[0; 16]; 4]; 64],
            w_brok: [false; 64],
            w_f: [[[0; 16]; 4]; 6],
            w_ne: 0,
            w_ex: [1000; 16],
            w_ey: [1000; 16],
            w_ez: [1000; 16],
            w_ne2: 0,
            w_fx: [[0; 16]; 2],
            w_fy: [[0; 16]; 2],
            w_fz: [[0; 16]; 2],
            w_f2: [0; 30],
            wc_l: [[0; 64]; 3],
            wc_h: [[0; 64]; 3],
            wg_ep: Vec::new(),
            wg_epc: 0,
            wi_c: vec![[0; XN]; XN],
            wi_l: [0; XN],
            wi_dead: [0; XN],
            wi_ok: [false; XN],
            cand_row: 0,
            cand_off: 0,
            cand_len: 0,
            cand_t: -1,
            wpc: [0; XN],
            w_fl: 0,
            w_dead1: 0,
            w_cl: [0; 64],
            cell_c: [0; 64],
            w_ncl: 0,
            w3_t0: -1,
            w3_t1: -1,
            msk: [0; PW],
            keep: [0; PW],
            ksz: [0; PW],
        }
    }
}

#[inline(always)]
fn cle(o: u32, a: u32) -> bool {
    (o & 31) <= (a & 31) && ((o >> 5) & 31) <= ((a >> 5) & 31) && ((o >> 10) & 31) <= ((a >> 10) & 31)
}

impl Search {
    /// C++: w_prepBv with -w3nb 4 (site-to-site table D, Held-Karp table B over obligation subsets).
    /// Lanes are int16 in 4 chunks of 16, as the AVX2 vectors of the C++ (no value ever exceeds 16200).
    #[cfg_attr(charon, charon::opaque)] // Aeneas: path explosion, see AENEAS.md
    fn w_prep_bv(&mut self) {
        let w_m = self.gw.w_m;
        let full = self.gw.w_full as usize;
        let nv0 = (w_m + 15) >> 4;
        let nv = if nv0 > 4 { 4 } else { nv0 };
        self.gw.w_nv = nv;
        let mp = nv << 4;
        let mut i = w_m;
        while i < mp {
            self.gw.w_x[i >> 4][i & 15] = 0;
            self.gw.w_y[i >> 4][i & 15] = 0;
            self.gw.w_z[i >> 4][i & 15] = 0;
            i += 1;
        }
        let xs = self.gw.w_x;
        let ys = self.gw.w_y;
        let zs = self.gw.w_z;
        // F[u][i] = 1 iff the neighbour of site i in direction u is free and allowed (and not Tl)
        let mut fl = [[[0i16; 16]; 4]; 6];
        let mut u = 0;
        while u < 6 {
            let mut i = 0;
            while i < w_m {
                let a = self.gw.w_cell[i] + DELTA[u];
                fl[u][i >> 4][i & 15] = if a != self.tl && (self.cinf[a as usize] & 0x80) == 0 { 1 } else { 0 };
                i += 1;
            }
            u += 1;
        }
        self.gw.w_f = fl;
        let mut j = 0;
        while j < w_m {
            let xj = xs[j >> 4][j & 15];
            let yj = ys[j >> 4][j & 15];
            let zj = zs[j >> 4][j & 15];
            let fj = [
                fl[0][j >> 4][j & 15],
                fl[1][j >> 4][j & 15],
                fl[2][j >> 4][j & 15],
                fl[3][j >> 4][j & 15],
                fl[4][j >> 4][j & 15],
                fl[5][j >> 4][j & 15],
            ];
            let mut row: V16 = [[0; 16]; 4];
            let mut c = 0;
            while c < nv {
                let mut l = 0;
                while l < 16 {
                    let dx = xs[c][l] - xj;
                    let dy = ys[c][l] - yj;
                    let dz = zs[c][l] - zj;
                    let ok_e = ((dx > 0) as i16 & fj[0])
                        | ((dx < 0) as i16 & fj[1])
                        | ((dy > 0) as i16 & fj[2])
                        | ((dy < 0) as i16 & fj[3])
                        | ((dz > 0) as i16 & fj[4])
                        | ((dz < 0) as i16 & fj[5]);
                    let ok_x = ((dx < 0) as i16 & fl[0][c][l])
                        | ((dx > 0) as i16 & fl[1][c][l])
                        | ((dy < 0) as i16 & fl[2][c][l])
                        | ((dy > 0) as i16 & fl[3][c][l])
                        | ((dz < 0) as i16 & fl[4][c][l])
                        | ((dz > 0) as i16 & fl[5][c][l]);
                    row[c][l] = dx.abs() + dy.abs() + dz.abs() + 2 * ((ok_e & ok_x) ^ 1);
                    l += 1;
                }
                c += 1;
            }
            row[j >> 4][j & 15] = 0;
            self.gw.w_d[j] = row;
            j += 1;
        }
        let mut b0: V16 = [[WINF; 16]; 4];
        let mut i = 0;
        while i < w_m {
            let s = self.gw.w_st[i];
            b0[i >> 4][i & 15] = (if s < 4000 { s } else { 4000 }) as i16;
            i += 1;
        }
        self.gw.w_bv[0] = b0;
        let mut s = 1;
        while s <= full {
            let mut acc: V16 = [[WINF; 16]; 4];
            let mut j = 0;
            while j < w_m {
                let cj = self.gw.w_cov[j] as usize;
                if cj & s != 0 {
                    let v = self.gw.w_bv[s & !cj][j >> 4][j & 15];
                    let d = &self.gw.w_d[j];
                    let mut c = 0;
                    while c < nv {
                        let mut l = 0;
                        while l < 16 {
                            acc[c][l] = acc[c][l].min(d[c][l] + v);
                            l += 1;
                        }
                        c += 1;
                    }
                }
                j += 1;
            }
            self.gw.w_bv[s] = acc;
            s += 1;
        }
        let mut rem = 1;
        while rem <= full {
            self.gw.w_brok[rem] = false;
            rem += 1;
        }
    }

    /// C++: w_Brow (row of w_Br built on first use).
    fn w_brow(&mut self, rem: usize) {
        let mut row: V16 = [[WINF; 16]; 4];
        let mut j = 0;
        while j < self.gw.w_m {
            let cj = self.gw.w_cov[j] as usize;
            if cj & rem != 0 {
                row[j >> 4][j & 15] = self.gw.w_bv[rem & !cj][j >> 4][j & 15];
            }
            j += 1;
        }
        self.gw.w_br[rem] = row;
        self.gw.w_brok[rem] = true;
    }

    /// C++: ent_dist with -w3ent 2 (distance to Tl through a usable entry cell).
    #[inline(always)]
    fn ent_dist(&self, x: i32, y: i32, z: i32) -> i32 {
        let g = &self.gw;
        let xq = x as i16;
        let yq = y as i16;
        let zq = z as i16;
        let mut hit = false;
        let mut l = 0;
        while l < 16 {
            hit |= (xq == g.w_ex[l]) & (yq == g.w_ey[l]) & (zq == g.w_ez[l]);
            l += 1;
        }
        if hit {
            return 1;
        }
        if g.w_ne2 == 0 {
            return WINF as i32;
        }
        let nc = if g.w_ne2 > 16 { 2 } else { 1 };
        let mut best = WINF;
        let mut c = 0;
        while c < nc {
            let mut l = 0;
            while l < 16 {
                best = best.min((xq - g.w_fx[c][l]).abs() + (yq - g.w_fy[c][l]).abs() + (zq - g.w_fz[c][l]).abs());
                l += 1;
            }
            c += 1;
        }
        best as i32 + 2
    }

    /// C++: w_hv (vector heuristic: Held-Karp-like bound over the unvisited obligations).
    fn w_hv(&mut self, q: i32, mask: u32) -> i32 {
        let x = cx(q);
        let y = cy(q);
        let z = cz(q);
        let h = self.ent_dist(x, y, z);
        if mask == self.gw.w_full {
            return h;
        }
        let rem = (self.gw.w_full & !mask) as usize;
        if !self.gw.w_brok[rem] {
            self.w_brow(rem);
        }
        let nv = self.gw.w_nv;
        let xq = x as i16;
        let yq = y as i16;
        let zq = z as i16;
        let penon: i16 = if q != self.hd { 2 } else { 0 };
        let g = &self.gw;
        let br = &g.w_br[rem];
        let mut best = WINF;
        let mut c = 0;
        while c < nv {
            let mut l = 0;
            while l < 16 {
                let dx = g.w_x[c][l] - xq;
                let dy = g.w_y[c][l] - yq;
                let dz = g.w_z[c][l] - zq;
                let ok = ((dx < 0) as i16 & g.w_f[0][c][l])
                    | ((dx > 0) as i16 & g.w_f[1][c][l])
                    | ((dy < 0) as i16 & g.w_f[2][c][l])
                    | ((dy > 0) as i16 & g.w_f[3][c][l])
                    | ((dz < 0) as i16 & g.w_f[4][c][l])
                    | ((dz > 0) as i16 & g.w_f[5][c][l]);
                best = best.min(dx.abs() + dy.abs() + dz.abs() + penon * (ok ^ 1) + br[c][l]);
                l += 1;
            }
            c += 1;
        }
        let b = best as i32;
        if b > h {
            b
        } else {
            h
        }
    }

    /// C++: w_h (scalar heuristic when fewer than two obligations, else w_hv).
    fn w_h(&mut self, q: i32, mask: u32) -> i32 {
        if self.gw.w_hdp {
            return self.w_hv(q, mask);
        }
        let x = cx(q);
        let y = cy(q);
        let z = cz(q);
        let mut h = (x - self.gw.w_tx).abs() + (y - self.gw.w_ty).abs() + (z - self.gw.w_tz).abs();
        if mask == self.gw.w_full {
            return h;
        }
        let mut v = [0i32; 64];
        let mut i = 0;
        while i < self.gw.w_m {
            v[i] = (x - self.gw.w_x[i >> 4][i & 15] as i32).abs()
                + (y - self.gw.w_y[i >> 4][i & 15] as i32).abs()
                + (z - self.gw.w_z[i >> 4][i & 15] as i32).abs()
                + self.gw.w_st[i];
            i += 1;
        }
        let mut o = 0;
        while o < self.gw.w_k {
            if (mask >> o) & 1 == 0 {
                let mut b = self.gw.w_ob[o];
                let mut mn = 1 << 20;
                while b != 0 {
                    let i = b.trailing_zeros() as usize;
                    b &= b - 1;
                    if v[i] < mn {
                        mn = v[i];
                    }
                }
                if mn > h {
                    h = mn;
                }
            }
            o += 1;
        }
        h
    }

    /// C++: w_hc (heuristic with a per-call cache).
    fn w_hc(&mut self, r: i32, m2: u32) -> i32 {
        let key = (r as u32) * 64 + m2;
        let mut hsh = (key.wrapping_mul(2654435761u32) >> 18) as usize;
        let ep = (self.gw.gh_ep & 0xffffff) as u64;
        loop {
            let e = self.gw.ghh[hsh];
            if (e >> 40) != ep {
                let h = self.w_h(r, m2);
                self.gw.w_hins += 1;
                if self.gw.w_hins > (GHC >> 2) as i32 {
                    return h;
                }
                let hv = if h > 255 { 255 } else { h } as u64;
                self.gw.ghh[hsh] = (ep << 40) | ((key as u64) << 8) | hv;
                return h;
            }
            if ((e >> 8) & 0xffffffff) as u32 == key {
                return (e & 0xff) as i32;
            }
            hsh = (hsh + 1) & ((GHC >> 1) - 1);
        }
    }

    /// C++: w3c_memo (memo of the least step-count vector per state).
    fn w3c_memo(&mut self, key: u32, a: u32) -> bool {
        let mut hsh = (key.wrapping_mul(2654435761u32) >> 17) as usize;
        loop {
            let e = self.gw.gct[hsh];
            if e.ep != self.gw.gh_ep {
                self.gw.gct[hsh] = XE { ep: self.gw.gh_ep, key, dm: a };
                self.gw.w_cins += 1;
                return true;
            }
            if e.key == key {
                if cle(e.dm, a) {
                    return false;
                }
                self.gw.gct[hsh].dm = a;
                return true;
            }
            hsh = (hsh + 1) & (GHC - 1);
        }
    }

    /// C++: wc_prep (per axis and set of unvisited obligations: least largest / greatest smallest site coordinate).
    #[cfg_attr(charon, charon::opaque)] // Aeneas: path explosion, see AENEAS.md
    fn wc_prep(&mut self) {
        let mut omin = [[0i32; 8]; 3];
        let mut omax = [[0i32; 8]; 3];
        let mut o = 0;
        while o < self.gw.w_k {
            let mut q = 0;
            while q < 3 {
                omin[q][o] = 1000;
                omax[q][o] = -1000;
                q += 1;
            }
            let mut b = self.gw.w_ob[o];
            while b != 0 {
                let i = b.trailing_zeros() as usize;
                b &= b - 1;
                let c = [self.gw.w_x[i >> 4][i & 15] as i32, self.gw.w_y[i >> 4][i & 15] as i32, self.gw.w_z[i >> 4][i & 15] as i32];
                let mut q = 0;
                while q < 3 {
                    if c[q] < omin[q][o] {
                        omin[q][o] = c[q];
                    }
                    if c[q] > omax[q][o] {
                        omax[q][o] = c[q];
                    }
                    q += 1;
                }
            }
            o += 1;
        }
        let mut q = 0;
        while q < 3 {
            self.gw.wc_l[q][0] = 100;
            self.gw.wc_h[q][0] = -100;
            q += 1;
        }
        let mut rem = 1usize;
        while rem <= self.gw.w_full as usize {
            let o = rem.trailing_zeros() as usize;
            let r0 = rem & (rem - 1);
            let mut q = 0;
            while q < 3 {
                self.gw.wc_l[q][rem] = imin(self.gw.wc_l[q][r0], omax[q][o]);
                self.gw.wc_h[q][rem] = imax(self.gw.wc_h[q][r0], omin[q][o]);
                q += 1;
            }
            rem += 1;
        }
    }

    /// C++: wc_pass with -walkc 2 (the per-axis step-count test of a walk step).
    fn wc_pass(&self, r: i32, m2: u32, a2: u32, d1: i32) -> bool {
        let ax = (a2 & 31) as i32;
        let ay = ((a2 >> 5) & 31) as i32;
        let az = ((a2 >> 10) & 31) as i32;
        let g = &self.gw;
        let rem = (g.w_full & !m2) as usize & 63;
        let mut fx = self.cnt[0] + ax + trav(cx(r), g.w_tx, imin(imin(cx(r), g.w_tx), g.wc_l[0][rem]), imax(imax(cx(r), g.w_tx), g.wc_h[0][rem]));
        let mut fy = self.cnt[1] + ay + trav(cy(r), g.w_ty, imin(imin(cy(r), g.w_ty), g.wc_l[1][rem]), imax(imax(cy(r), g.w_ty), g.wc_h[1][rem]));
        let mut fz = self.cnt[2] + az + trav(cz(r), g.w_tz, imin(imin(cz(r), g.w_tz), g.wc_l[2][rem]), imax(imax(cz(r), g.w_tz), g.wc_h[2][rem]));
        if fx < self.aot_l[0] {
            fx = self.aot_l[0];
        }
        if fy < self.aot_l[1] {
            fy = self.aot_l[1];
        }
        if fz < self.aot_l[2] {
            fz = self.aot_l[2];
        }
        let fut = fx + fy + fz - self.cnt[0] - self.cnt[1] - self.cnt[2] - d1;
        if d1 + fut > g.w_r {
            return false;
        }
        let y = imax(fy, fz);
        let x = imax(fx, y);
        x + y + fz <= self.c.n
    }

    /// C++: w3_dfsc (depth-first walk search; 1 = walk found, 0 = none, -1 = state limit).
    /// Control flow: no `continue`, `break` or `return` inside a loop (Aeneas cannot translate them);
    /// the loop over the six directions stops through the flag `found`.
    fn w3_dfsc(&mut self, q: i32, mask: u32, d: usize, l1: i32, l2: i32, a: u32) -> i32 {
        self.gw.w_states += 1;
        if self.gw.w_states > self.c.gwlim || self.gw.w_cins > ((GHC * 3) >> 2) as i32 - 8 {
            return -1;
        }
        self.gw.wpc[d] = q;
        if d == 0 {
            self.gw.w_dead1 = 0;
        }
        let mut nb = [0i32; 6];
        let mut hv = [0i32; 6];
        let mut kd = [0i32; 6];
        let mut nm = [0u32; 6];
        let mut na = [0u32; 6];
        let mut c = 0usize;
        let mut k = 0i32;
        let mut found = false;
        while k < 6 && !found {
            if k != (l1 ^ 1) && k != (l2 ^ 1) {
                let r = q + DELTA[k as usize];
                if r == self.tl {
                    if mask == self.gw.w_full {
                        let t0 = self.gw.w3_t0;
                        let t1 = self.gw.w3_t1;
                        let blocked = (t0 >= 0 && (k == (t0 ^ 1) || l1 == (t0 ^ 1))) || (t1 >= 0 && k == (t1 ^ 1));
                        if !blocked {
                            self.gw.w_fl = d as i32 + 1;
                            self.gw.wpc[d + 1] = self.tl;
                            found = true;
                        }
                    }
                } else {
                    let ci = self.cinf[r as usize];
                    if ci & 0x80 == 0 {
                        let m2 = mask | ci as u32;
                        let h = self.w_hc(r, m2);
                        if d as i32 + 1 + h <= self.gw.w_r {
                            let a2 = a + (1u32 << (5 * (k >> 1)));
                            if self.wc_pass(r, m2, a2, d as i32 + 1) {
                                let lk = (if l1 < 6 { l1 } else { 0 }) * 6 + k;
                                let key = (((r as u32) * 37 + lk as u32 + 1) << 6) | m2;
                                if self.w3c_memo(key, a2) {
                                    // insertion sort by h (stable)
                                    let mut b = c as i32 - 1;
                                    while b >= 0 && hv[b as usize] > h {
                                        let bu = b as usize;
                                        nb[bu + 1] = nb[bu];
                                        hv[bu + 1] = hv[bu];
                                        nm[bu + 1] = nm[bu];
                                        kd[bu + 1] = kd[bu];
                                        na[bu + 1] = na[bu];
                                        b -= 1;
                                    }
                                    let bu = (b + 1) as usize;
                                    nb[bu] = r;
                                    hv[bu] = h;
                                    nm[bu] = m2;
                                    kd[bu] = k;
                                    na[bu] = a2;
                                    c += 1;
                                }
                            }
                        }
                    }
                }
            }
            k += 1;
        }
        if found {
            return 1;
        }
        if d == 0 {
            let mut live = 0u32;
            let mut i = 0;
            while i < c {
                live |= 1u32 << kd[i];
                i += 1;
            }
            self.gw.w_dead1 = 63u32 & !live;
            self.w3_root_children(nb, nm, kd, na, c, 0, l1)
        } else {
            self.w3_children(nb, nm, kd, na, c, 0, d, l1)
        }
    }

    /// The children of the root of w3_dfsc, tried in order from i on; a child that finds nothing is marked
    /// dead in w_dead1. A recursion in place of a loop: Aeneas cannot prove termination of a recursive call
    /// inside a loop.
    fn w3_root_children(&mut self, nb: [i32; 6], nm: [u32; 6], kd: [i32; 6], na: [u32; 6], c: usize, i: usize, l1: i32) -> i32 {
        if i >= c {
            0
        } else {
            let v = self.w3_dfsc(nb[i], nm[i], 1, kd[i], l1, na[i]);
            if v != 0 {
                v
            } else {
                self.gw.w_dead1 |= 1u32 << kd[i];
                self.w3_root_children(nb, nm, kd, na, c, i + 1, l1)
            }
        }
    }

    /// The children of a node of w3_dfsc at depth d >= 1, tried in order from i on.
    fn w3_children(&mut self, nb: [i32; 6], nm: [u32; 6], kd: [i32; 6], na: [u32; 6], c: usize, i: usize, d: usize, l1: i32) -> i32 {
        if i >= c {
            0
        } else {
            let v = self.w3_dfsc(nb[i], nm[i], d + 1, kd[i], l1, na[i]);
            if v != 0 {
                v
            } else {
                self.w3_children(nb, nm, kd, na, c, i + 1, d, l1)
            }
        }
    }

    /// Index u of the first direction with DELTA[u] == df, or -1. (C++: the inline loop with break.)
    fn dir_of(df: i32) -> i32 {
        let mut k = -1;
        let mut u = 0;
        while u < 6 && k < 0 {
            if DELTA[u] == df {
                k = u as i32;
            }
            u += 1;
        }
        k
    }

    /// C++: wit_genuine (-w3inc 2: is the parent's walk, cut by the step, a genuine walk of the relaxation?).
    /// Control flow: the failure flag `ok` and the flag `done` replace the returns and the break.
    #[cfg_attr(charon, charon::opaque)] // Aeneas: path explosion, see AENEAS.md
    fn wit_genuine(&mut self, row: usize, off: usize, len: i32, r1: i32, li: usize, nn: usize) -> bool {
        if len > r1 || len < 1 || self.gw.wi_c[row][off] != self.hd || self.gw.wi_c[row][off + len as usize] != self.tl {
            return false;
        }
        if self.gw.wg_ep.is_empty() {
            self.gw.wg_ep = vec![0u32; NS];
        }
        self.gw.wg_epc += 1;
        if self.gw.wg_epc == 0 {
            self.gw.wg_ep.fill(0);
            self.gw.wg_epc = 1;
        }
        let nh = self.nh;
        let nt = self.nt;
        let mut l1 = if nh >= 1 { self.lt(nh - 1) } else { 7 };
        let mut l2 = if nh >= 2 { self.lt(nh - 2) } else { 7 };
        let t0 = if nt >= 1 { self.lt(-nt) } else { -1 };
        let t1 = if nt >= 2 { self.lt(-nt + 1) } else { -1 };
        let mut sc = [0i32; 3];
        let mut i = 1i32;
        let mut ok = true;
        let mut done = false;
        while i <= len && ok && !done {
            let df = self.gw.wi_c[row][off + i as usize] - self.gw.wi_c[row][off + i as usize - 1];
            let k = Self::dir_of(df);
            if k < 0 || k == (l1 ^ 1) || k == (l2 ^ 1) {
                ok = false;
            } else {
                sc[(k >> 1) as usize] += 1;
                if i == len {
                    if t0 >= 0 && (k == (t0 ^ 1) || l1 == (t0 ^ 1)) {
                        ok = false;
                    }
                    if t1 >= 0 && k == (t1 ^ 1) {
                        ok = false;
                    }
                    done = true;
                } else {
                    let ci = self.gw.wi_c[row][off + i as usize];
                    if ci == self.tl || (self.cinf[ci as usize] & 0x80) != 0 {
                        ok = false;
                    } else {
                        self.gw.wg_ep[ci as usize] = self.gw.wg_epc;
                        l2 = l1;
                        l1 = k;
                        i += 1;
                    }
                }
            }
        }
        if !ok {
            return false;
        }
        let mut a = 0;
        while a < nn && ok {
            let oi = self.pend[li][a] as usize;
            let mut hit = false;
            let mut u = 0;
            while u < self.obs[oi].cnt && !hit {
                hit = self.gw.wg_ep[self.obs[oi].site[u] as usize] == self.gw.wg_epc;
                u += 1;
            }
            if !hit {
                ok = false;
            }
            a += 1;
        }
        if !ok {
            return false;
        }
        let mut g = [0i32; 3];
        let mut q = 0;
        while q < 3 {
            g[q] = self.cnt[q] + sc[q];
            if g[q] < self.aot_l[q] {
                g[q] = self.aot_l[q];
            }
            q += 1;
        }
        if g[0] + g[1] + g[2] - self.cnt[0] - self.cnt[1] - self.cnt[2] > r1 {
            return false;
        }
        let y = imax(g[1], g[2]);
        let x = imax(g[0], y);
        x + y + g[2] <= self.c.n
    }

    /// C++: wit_pass (-w3inc: does the candidate walk pass every test of w3_dfsc?).
    /// Control flow: `res` is -1 while undecided, then 0 (false) or 1 (true); no return inside the loop.
    #[cfg_attr(charon, charon::opaque)] // Aeneas: path explosion, see AENEAS.md
    fn wit_pass(&mut self, len: i32, l1i: i32, l2i: i32) -> bool {
        let row = self.gw.cand_row;
        let off = self.gw.cand_off;
        if len > self.gw.w_r || self.gw.wi_c[row][off] != self.hd || self.gw.wi_c[row][off + len as usize] != self.tl {
            return false;
        }
        let mut l1 = l1i;
        let mut l2 = l2i;
        let mut mask = 0u32;
        let mut a = 0u32;
        let mut i = 1i32;
        let mut res = -1;
        while i <= len && res < 0 {
            let df = self.gw.wi_c[row][off + i as usize] - self.gw.wi_c[row][off + i as usize - 1];
            let k = Self::dir_of(df);
            if k < 0 || k == (l1 ^ 1) || k == (l2 ^ 1) {
                res = 0;
            } else {
                let r = self.gw.wi_c[row][off + i as usize];
                if i == len {
                    let t0 = self.gw.w3_t0;
                    let t1 = self.gw.w3_t1;
                    let blocked = (t0 >= 0 && (k == (t0 ^ 1) || l1 == (t0 ^ 1))) || (t1 >= 0 && k == (t1 ^ 1));
                    res = if mask != self.gw.w_full || blocked { 0 } else { 1 };
                } else if r == self.tl || (self.cinf[r as usize] & 0x80) != 0 {
                    res = 0;
                } else {
                    let m2 = mask | self.cinf[r as usize] as u32;
                    if i + self.w_hc(r, m2) > self.gw.w_r {
                        res = 0;
                    } else {
                        let a2 = a + (1u32 << (5 * (k >> 1)));
                        if !self.wc_pass(r, m2, a2, i) {
                            res = 0;
                        } else {
                            mask = m2;
                            a = a2;
                            l2 = l1;
                            l1 = k;
                            i += 1;
                        }
                    }
                }
            }
        }
        res == 1
    }

    /// C++: gwalk3 (true = the node is dead). Obligation list = pend[li][0..nn]. Wrapper: CinfClear.
    pub fn gwalk3(&mut self, r1: i32, li: usize, nn: usize) -> bool {
        let r = self.gwalk3_body(r1, li, nn);
        let mut i = 0;
        while i < self.gw.w_ncl {
            let c = self.gw.w_cl[i] as usize;
            self.cinf[c] &= 0x80;
            i += 1;
        }
        self.gw.w_ncl = 0;
        r
    }

    fn copy_walk_from_cand(&mut self, tt: usize) {
        let len = self.gw.cand_len as usize;
        let row = self.gw.cand_row;
        let off = self.gw.cand_off;
        self.gw.wi_l[tt] = len as i32;
        let mut i = 0;
        while i <= len {
            self.gw.wi_c[tt][i] = self.gw.wi_c[row][off + i];
            i += 1;
        }
        self.gw.wi_dead[tt] = 0;
        self.gw.wi_ok[tt] = true;
    }

    /// Index of s among the first m entries of cell, or -1.
    fn find_cell(cell: &[i32; 64], m: usize, s: i32) -> i32 {
        let mut f: i32 = -1;
        let mut i = 0;
        while i < m && f < 0 {
            if cell[i] == s {
                f = i as i32;
            }
            i += 1;
        }
        f
    }

    /// Only for the counters: with a ray obligation pending and the site table full, would the table
    /// still be full without the ray obligation? (C++: the block inside the `m >= 64` test.)
    fn ray_full_check(&mut self, li: usize, nn: usize, r1: i32) {
        let mut c2 = [0i32; 64];
        let mut m2 = 0usize;
        let mut full2 = false;
        let mut a2 = 0;
        while a2 < nn && !full2 {
            let o2 = self.pend[li][a2];
            a2 += 1;
            if o2 != self.rayidx {
                let mut u2 = 0;
                while u2 < self.obs[o2 as usize].cnt && !full2 {
                    let s2 = self.obs[o2 as usize].site[u2];
                    u2 += 1;
                    if mdist(self.hd, s2) + mdist(s2, self.tl) <= r1 && Self::find_cell(&c2, m2, s2) < 0 {
                        if m2 >= 64 {
                            full2 = true;
                        } else {
                            c2[m2] = s2;
                            m2 += 1;
                        }
                    }
                }
            }
        }
        if !full2 {
            self.st.w3fullray += 1;
        }
    }

    /// First phase of gwalk3_body: collects the distinct sites (into self.gw.cell_c) and, for each
    /// pending obligation, the bit mask of its sites within reach (into self.gw.msk).
    /// Returns (status, m, k, raypend): status 0 = go on, 1 = the site table overflowed (the caller
    /// returns false), 2 = an obligation has no site within reach (the caller returns true);
    /// m = number of sites, k = number of masks, raypend = a ray obligation is pending.
    /// Split out of gwalk3_body because Aeneas rejects `continue`, `break` and `return` in nested loops.
    fn gw_collect(&mut self, r1: i32, li: usize, nn: usize) -> (i32, usize, usize, bool) {
        let mut m = 0usize;
        let mut k = 0usize;
        let mut raypend = false;
        let mut status = 0;
        let mut a = 0;
        while a < nn && !raypend {
            if self.pend[li][a] == self.rayidx {
                raypend = true;
                self.st.w3ray += 1;
            }
            a += 1;
        }
        let mut a = 0;
        while a < nn && status == 0 {
            let oi = self.pend[li][a] as usize;
            let mut b = 0u64;
            let mut u = 0;
            while u < self.obs[oi].cnt && status == 0 {
                let s = self.obs[oi].site[u];
                u += 1;
                if mdist(self.hd, s) + mdist(s, self.tl) <= r1 {
                    let mut f = Self::find_cell(&self.gw.cell_c, m, s);
                    if f < 0 {
                        if m >= 64 {
                            self.st.w3full += 1;
                            if raypend {
                                self.ray_full_check(li, nn, r1);
                            }
                            status = 1;
                        } else {
                            self.gw.cell_c[m] = s;
                            f = m as i32;
                            m += 1;
                        }
                    }
                    if status == 0 {
                        b |= 1u64 << f;
                    }
                }
            }
            if status == 0 {
                if b == 0 {
                    self.st.w3dead += 1;
                    status = 2;
                } else {
                    self.gw.msk[k] = b;
                    k += 1;
                }
            }
            a += 1;
        }
        (status, m, k, raypend)
    }

    /// Sets lanes z..32 of the vectors w_fx, w_fy, w_fz to (x0, y0, z0). A tail recursion (Aeneas).
    fn pad_lanes(&mut self, z: usize, x0: i16, y0: i16, z0: i16) {
        if z < 32 {
            self.gw.w_fx[z >> 4][z & 15] = x0;
            self.gw.w_fy[z >> 4][z & 15] = y0;
            self.gw.w_fz[z >> 4][z & 15] = z0;
            self.pad_lanes(z + 1, x0, y0, z0);
        }
    }

    /// Insertion sort step: moves keep[a] (with its size ksz[a]) down to its place among keep[0..a], by size
    /// (stable). Split out of gwalk3_body because Aeneas rejects a loop nested in another loop here.
    fn gw_insert_keep(&mut self, a: usize) {
        let x = self.gw.keep[a];
        let y = self.gw.ksz[a];
        self.keep_shift(a as i32 - 1, x, y);
    }

    /// Shifts the entries b, b-1, ... of keep/ksz up by one while their size exceeds y, then stores (x, y).
    /// A tail recursion, because Aeneas rejects the equivalent loop.
    fn keep_shift(&mut self, b: i32, x: u64, y: i32) {
        if b >= 0 && self.gw.ksz[b as usize] > y {
            self.gw.keep[b as usize + 1] = self.gw.keep[b as usize];
            self.gw.ksz[b as usize + 1] = self.gw.ksz[b as usize];
            self.keep_shift(b - 1, x, y);
        } else {
            self.gw.keep[(b + 1) as usize] = x;
            self.gw.ksz[(b + 1) as usize] = y;
        }
    }

    /// Is mask j dominated by another mask i (a subset of j's sites; ties go to the lower index)?
    fn gw_dominated(&self, j: usize, k: usize) -> bool {
        let b = self.gw.msk[j];
        let mut dom = false;
        let mut i = 0;
        while i < k && !dom {
            if i != j {
                let a = self.gw.msk[i];
                if (a & !b) == 0 && (a != b || i < j) {
                    dom = true;
                }
            }
            i += 1;
        }
        dom
    }

    /// Drops the dominated obligations (a superset of another one's sites is weaker), keeps at most GWKU
    /// of them, the smallest first. Returns their number. Part of gwalk3_body, split out for Aeneas.
    fn gw_dominate(&mut self, k: usize) -> usize {
        let mut kk = 0usize;
        let mut j = 0;
        while j < k {
            let b = self.gw.msk[j];
            if !self.gw_dominated(j, k) {
                self.gw.keep[kk] = b;
                self.gw.ksz[kk] = b.count_ones() as i32;
                kk += 1;
            }
            j += 1;
        }
        if kk > GWKU {
            let mut a = 1;
            while a < kk {
                self.gw_insert_keep(a);
                a += 1;
            }
            kk = GWKU;
        }
        kk
    }

    /// -w3ent 2: usable entry cells of Tl and the cells two steps before Tl. Returns true if there is no
    /// entry cell at all (the relaxation is dead). Part of gwalk3_body, split out for Aeneas.
    fn gw_entries(&mut self) -> bool {
        let t1 = if self.nt >= 2 { self.lt(-self.nt + 1) } else { -1 };
        self.gw_entry1(t1);
        if self.gw.w_ne == 0 {
            self.st.w3dead += 1;
            return true;
        }
        let t0 = if self.nt >= 1 { self.lt(-self.nt) } else { -1 };
        self.gw.w_ne2 = 0;
        self.gw_entry2(t0, t1);
        // pad the lanes with copies of entry 0 (as the C++ vector copies)
        if self.gw.w_ne2 > 0 {
            let (x0, y0, z0) = (self.gw.w_fx[0][0], self.gw.w_fy[0][0], self.gw.w_fz[0][0]);
            self.pad_lanes(self.gw.w_ne2, x0, y0, z0);
        }
        false
    }

    /// The usable entry cells of Tl (w_ex, w_ey, w_ez; 1000 pads the unused lanes).
    fn gw_entry1(&mut self, t1: i32) {
        self.gw.w_ne = 0;
        let mut kq = 0i32;
        while kq < 6 {
            if !(t1 >= 0 && kq == (t1 ^ 1)) {
                let c = self.tl - DELTA[kq as usize];
                if c == self.hd || (self.cinf[c as usize] & 0x80) == 0 {
                    let n = self.gw.w_ne;
                    self.gw.w_ex[n] = cx(c) as i16;
                    self.gw.w_ey[n] = cy(c) as i16;
                    self.gw.w_ez[n] = cz(c) as i16;
                    self.gw.w_ne += 1;
                }
            }
            kq += 1;
        }
        let mut z = self.gw.w_ne;
        while z < 16 {
            self.gw.w_ex[z] = 1000;
            self.gw.w_ey[z] = 1000;
            self.gw.w_ez[z] = 1000;
            z += 1;
        }
    }

    /// The cells two steps before Tl (w_f2, w_fx, w_fy, w_fz), without duplicates.
    fn gw_entry2(&mut self, t0: i32, t1: i32) {
        let mut i = 0i32;
        while i < 6 {
            if !(t1 >= 0 && i == (t1 ^ 1)) {
                let c = self.tl - DELTA[i as usize];
                if (c == self.hd || (self.cinf[c as usize] & 0x80) == 0) && c != self.hd {
                    self.gw_entry2_from(i, c, t0);
                }
            }
            i += 1;
        }
    }

    /// The cells c2 next to the entry cell c (reached by direction i) that gw_entry2 adds.
    fn gw_entry2_from(&mut self, i: i32, c: i32, t0: i32) {
        let mut k2 = 0i32;
        while k2 < 6 {
            if k2 != (i ^ 1) && !(t0 >= 0 && k2 == (t0 ^ 1)) {
                let c2 = c - DELTA[k2 as usize];
                if !(c2 == self.tl || (c2 != self.hd && (self.cinf[c2 as usize] & 0x80) != 0)) && !self.gw_f2_has(c2) {
                    self.gw_f2_push(c2);
                }
            }
            k2 += 1;
        }
    }

    fn gw_f2_has(&self, c2: i32) -> bool {
        let mut dup = false;
        let mut z = 0;
        while z < self.gw.w_ne2 && !dup {
            if self.gw.w_f2[z] == c2 {
                dup = true;
            }
            z += 1;
        }
        dup
    }

    fn gw_f2_push(&mut self, c2: i32) {
        let n = self.gw.w_ne2;
        self.gw.w_f2[n] = c2;
        self.gw.w_fx[n >> 4][n & 15] = cx(c2) as i16;
        self.gw.w_fy[n >> 4][n & 15] = cy(c2) as i16;
        self.gw.w_fz[n >> 4][n & 15] = cz(c2) as i16;
        self.gw.w_ne2 += 1;
    }

    /// Builds the site table (w_x.. w_cov, w_cl) and the obligation masks w_ob over the sites that some
    /// kept obligation uses. m = number of collected sites, used = the union of the kept masks.
    /// Part of gwalk3_body, split out for Aeneas.
    fn gw_sites(&mut self, m: usize, kk: usize, used: u64) {
        let mut map = [0usize; 64];
        self.gw.w_m = 0;
        let mut i = 0;
        while i < m {
            if (used >> i) & 1 != 0 {
                let mut c = 0u32;
                let mut j = 0;
                while j < kk {
                    if (self.gw.keep[j] >> i) & 1 != 0 {
                        c |= 1u32 << j;
                    }
                    j += 1;
                }
                let s = self.gw.cell_c[i];
                let wm = self.gw.w_m;
                map[i] = wm;
                self.gw.w_x[wm >> 4][wm & 15] = cx(s) as i16;
                self.gw.w_y[wm >> 4][wm & 15] = cy(s) as i16;
                self.gw.w_z[wm >> 4][wm & 15] = cz(s) as i16;
                self.gw.w_cell[wm] = s;
                self.gw.w_st[wm] = self.ent_dist(cx(s), cy(s), cz(s));
                self.gw.w_cov[wm] = c as u8;
                self.gw.w_m += 1;
                self.cinf[s as usize] |= c as u8;
                let nc = self.gw.w_ncl;
                self.gw.w_cl[nc] = s;
                self.gw.w_ncl += 1;
            }
            i += 1;
        }
        let mut j = 0;
        while j < kk {
            let mut b = 0u64;
            let mut x = self.gw.keep[j];
            while x != 0 {
                let i = x.trailing_zeros() as usize;
                x &= x - 1;
                b |= 1u64 << map[i];
            }
            self.gw.w_ob[j] = b;
            j += 1;
        }
    }

    /// The last part of gwalk3_body: the distance bound, the search itself and the counters.
    /// Returns what gwalk3_body returns (true: the relaxation has no walk).
    fn gw_finish(&mut self, r1: i32, tt: usize, kk: usize, raypend: bool) -> bool {
        self.gw.w_states = 0;
        self.gw.w_hins = 0;
        self.gw.w_hdp = kk >= 2;
        if self.gw.w_hdp {
            self.w_prep_bv();
        }
        let h0 = self.w_h(self.hd, 0);
        if h0 > r1 {
            self.st.w3dead += 1;
            return true;
        }
        self.gw.w3_t0 = if self.nt >= 1 { self.lt(-self.nt) } else { -1 };
        self.gw.w3_t1 = if self.nt >= 2 { self.lt(-self.nt + 1) } else { -1 };
        let l1 = if self.nh >= 1 { self.lt(self.nh - 1) } else { 7 };
        let l2 = if self.nh >= 2 { self.lt(self.nh - 2) } else { 7 };
        self.gw.w_cins = 0;
        self.wc_prep();
        let v;
        if self.gw.cand_t == tt as i32 && self.wit_pass(self.gw.cand_len, l1, l2) {
            self.st.w3wit += 1;
            v = 1;
            self.copy_walk_from_cand(tt);
        } else {
            v = self.w3_dfsc(self.hd, 0, 0, l1, l2, 0);
            if v == 1 {
                let len = self.gw.w_fl as usize;
                self.gw.wi_l[tt] = len as i32;
                let mut i = 0;
                while i <= len {
                    self.gw.wi_c[tt][i] = self.gw.wpc[i];
                    i += 1;
                }
                self.gw.wi_dead[tt] = self.gw.w_dead1;
                self.gw.wi_ok[tt] = true;
            }
        }
        self.gw.cand_t = -1;
        let ru = r1 as usize;
        let ws = self.gw.w_states;
        self.st.w3states += ws;
        self.st.w3r[ru][0] += 1;
        if v == 0 {
            self.st.w3r[ru][1] += 1;
        }
        self.st.w3r[ru][2] += ws;
        if v < 0 {
            self.st.w3r[ru][3] += 1;
        }
        if v == 0 {
            self.st.w3r[ru][4] += ws;
        }
        if v < 0 {
            self.st.w3over += 1;
            if raypend {
                self.st.w3overray += 1;
            }
        }
        if v == 0 {
            self.st.w3dead += 1;
        }
        v == 0
    }

    fn gwalk3_body(&mut self, r1: i32, li: usize, nn: usize) -> bool {
        if self.gw.ghh.is_empty() {
            self.gw.ghh = vec![0u64; GHC >> 1];
            self.gw.gct = vec![XE { ep: 0, key: 0, dm: 0 }; GHC];
        }
        self.st.w3calls += 1;
        let tt = (self.nh + self.nt) as usize;
        if self.c.w3inc >= 2 && self.c.aot && self.gw.cand_t == tt as i32 {
            let (row, off, len) = (self.gw.cand_row, self.gw.cand_off, self.gw.cand_len);
            if self.wit_genuine(row, off, len, r1, li, nn) {
                self.st.w3wit2 += 1;
                self.copy_walk_from_cand(tt);
                self.gw.cand_t = -1;
                return false;
            }
        }
        let (status, m, k, raypend) = self.gw_collect(r1, li, nn);
        if status == 1 {
            return false;
        }
        if status == 2 {
            return true;
        }
        let kk = self.gw_dominate(k);
        self.gw.w_ncl = 0;
        self.gw.gh_ep += 1;
        if (self.gw.gh_ep & 0xffffff) == 0 {
            self.gw.ghh.fill(0);
            self.gw.gh_ep += 1;
        }
        self.gw.w_k = kk;
        self.gw.w_full = (1u32 << kk) - 1;
        self.gw.w_r = r1;
        self.gw.w_tx = cx(self.tl);
        self.gw.w_ty = cy(self.tl);
        self.gw.w_tz = cz(self.tl);
        let mut used = 0u64;
        let mut j = 0;
        while j < kk {
            used |= self.gw.keep[j];
            j += 1;
        }
        if self.gw_entries() {
            return true;
        }
        self.gw_sites(m, kk, used);
        self.gw_finish(r1, tt, kk, raypend)
    }

}
