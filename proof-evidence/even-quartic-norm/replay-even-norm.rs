use std::time::Instant;

fn is_square(n: u64) -> bool {
    let r = n.isqrt();
    r * r == n
}

fn exact(a: u64, n: u64) -> [Option<[u64; 4]>; 2] {
    let mut by_parity = [None, None];
    for x in 0_u64.. {
        let summand = a * x.pow(8);
        if summand > n {
            break;
        }
        for z in 0_u64.. {
            let fourth = 7 * z.pow(4);
            if fourth > 64 * (n - summand) {
                break;
            }
            let parity = (z % 2) as usize;
            if by_parity[parity].is_some() {
                continue;
            }
            let remaining = 64 * (n - summand) - fourth;
            for y in 0..=(remaining / 64).isqrt() {
                let w = remaining - 64 * y * y;
                if is_square(w) {
                    by_parity[parity] = Some([x, y, z, w.isqrt()]);
                    break;
                }
            }
        }
    }
    by_parity
}

fn even_by_norm(a: u64, n: u64) -> bool {
    for x in 0_u64.. {
        let summand = a * x.pow(8);
        if summand > n {
            break;
        }
        for s in 0_u64.. {
            let fourth = 7 * s.pow(4);
            if fourth > 4 * (n - summand) {
                break;
            }
            let residual = 4 * (n - summand) - fourth;
            if (0..=residual.isqrt()).any(|u| is_square(residual - u * u)) {
                return true;
            }
        }
    }
    false
}

fn main() {
    let start = Instant::now();
    let limit = 1000;
    for (a, expected) in [(1, (43, [0, 6, 1, 21])), (3, (79, [0, 0, 3, 67]))] {
        let mut odd_required = Vec::new();
        for n in 0..=limit {
            let [even, odd] = exact(a, n);
            assert_eq!(even.is_some(), even_by_norm(a, n), "a={a}, n={n}");
            if let (None, Some(witness)) = (even, odd) {
                odd_required.push((n, witness));
            }
        }
        assert_eq!(odd_required.first().copied(), Some(expected));
        println!("a={a}: {} even exclusions with odd witnesses, first {:?}",
            odd_required.len(), odd_required[0]);
    }
    println!("Elapsed {:.3}s. Stopped after every input in 0..={limit} for the two coefficients.",
        start.elapsed().as_secs_f64());
}
