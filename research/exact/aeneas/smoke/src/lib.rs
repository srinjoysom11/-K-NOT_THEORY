pub fn popcount_sum(xs: &[u64]) -> u32 {
    let mut s: u32 = 0;
    let mut i = 0;
    while i < xs.len() {
        s = s.wrapping_add(xs[i].count_ones());
        i += 1;
    }
    s
}
pub fn bump(a: &mut [u8; 4], i: usize) {
    if i < 4 { a[i] = a[i].wrapping_add(1); }
}
