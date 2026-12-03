//! Constants, geometry helpers and the option set.
//! Mirrors the global constants, `mdist`, `psi_site`, `trav` and the global flags of enum_u.cpp.

pub const NS: usize = 64 * 64 * 32;
pub const ORG: i32 = 32 + 64 * 32 + 4096 * 3;
pub const DELTA: [i32; 6] = [1, -1, 64, -64, 4096, -4096]; // e w n s u d
pub const DC: [u8; 6] = [b'e', b'w', b'n', b's', b'u', b'd'];
pub const MAXN: usize = 56;
pub const PW: usize = 4 * MAXN; // length of an obligation list
pub const NONE: i32 = 1 << 20;
pub const GHC: usize = 1 << 15;
pub const GWKU: usize = 6;
/// Up to 64 int16 lanes in 4 chunks of 16 (the C++ v16s vectors).
pub type V16 = [[i16; 16]; 4];

/// x coordinate of cell p (C++: CX[p]).
#[inline(always)]
pub fn cx(p: i32) -> i32 {
    (p & 63) - 32
}
#[inline(always)]
pub fn cy(p: i32) -> i32 {
    ((p >> 6) & 63) - 32
}
#[inline(always)]
pub fn cz(p: i32) -> i32 {
    (p >> 12) - 3
}
/// coordinate on axis a (C++: coord).
#[inline(always)]
pub fn coord(a: i32, p: i32) -> i32 {
    if a == 0 {
        cx(p)
    } else if a == 1 {
        cy(p)
    } else {
        cz(p)
    }
}
/// C++: mdist.
#[inline(always)]
pub fn mdist(a: i32, b: i32) -> i32 {
    (cx(a) - cx(b)).abs() + (cy(a) - cy(b)).abs() + (cz(a) - cz(b)).abs()
}
#[inline(always)]
pub fn imin(a: i32, b: i32) -> i32 {
    if a < b {
        a
    } else {
        b
    }
}
#[inline(always)]
pub fn imax(a: i32, b: i32) -> i32 {
    if a > b {
        a
    } else {
        b
    }
}

/// C++: Search::psi_site (DMON7 corner support site, or -1).
#[inline(always)]
pub fn psi_site(prev: i32, p: i32, d: i32, next: i32) -> i32 {
    if p == 4 && d < 4 {
        return prev + DELTA[d as usize];
    }
    if d == 5 && p < 4 {
        return next - DELTA[p as usize];
    }
    if p == 2 && d < 2 {
        return prev + DELTA[d as usize];
    }
    if d == 3 && p < 2 {
        return next - DELTA[p as usize];
    }
    -1
}

/// C++: Search::trav (one-axis travel bound).
#[inline(always)]
pub fn trav(c0: i32, ct: i32, l: i32, h: i32) -> i32 {
    let a1 = (c0 - l) + (h - l) + (h - ct);
    let a2 = (h - c0) + (h - l) + (ct - l);
    if a1 < a2 {
        a1
    } else {
        a2
    }
}

/// The command line options (C++: the static globals set in main()).
#[derive(Clone)]
pub struct Cfg {
    pub n: i32,
    pub alt: i32,
    pub split: i32,
    pub part_r: usize,
    pub part_m: usize,
    pub threads: usize,
    pub bfs_limit: i32,
    pub reduce: bool,
    pub aot: bool,
    pub aotm: bool,
    pub aotc: bool,
    pub aotp: bool,
    pub prime: bool,
    pub stair: bool,
    pub face: bool,
    pub plane4: bool,
    pub crank: bool,
    pub cycleaf: bool,
    pub adapt: i32,
    pub tau: i32,
    pub tauz: bool,
    pub tauax: bool,
    pub ax1d: bool,
    pub hkw: bool,
    pub hkk: i32,
    pub mstonly: bool,
    pub walk: bool,
    pub walk_lo: i32,
    pub walk_hi: i32,
    pub gwlim: u64,
    pub pre1: bool,
    pub w3inc: i32,
    pub out: Option<String>,
}

impl Cfg {
    pub fn new() -> Cfg {
        Cfg {
            n: 0,
            alt: 12,
            split: 9,
            part_r: 0,
            part_m: 1,
            threads: 1,
            bfs_limit: 2000,
            reduce: true,
            aot: false,
            aotm: false,
            aotc: false,
            aotp: false,
            prime: false,
            stair: false,
            face: false,
            plane4: false,
            crank: false,
            cycleaf: false,
            adapt: 0,
            tau: 0,
            tauz: true,
            tauax: true,
            ax1d: false,
            hkw: false,
            hkk: 0,
            mstonly: false,
            walk: false,
            walk_lo: 0,
            walk_hi: -1,
            gwlim: 100000,
            pre1: false,
            w3inc: 0,
            out: None,
        }
    }
}
