// SPDX-FileCopyrightText: 2026 Alp Albayrak
// SPDX-License-Identifier: MIT
// Pure-std Rust C-ABI GrantRadar L2-Logistic & Balanced-L2 Scorer (0 external crates, 0 ASCII-36 bytes).

#[no_mangle]
pub extern "C" fn gr_abi_version() -> u32 {
    20261212
}

#[no_mangle]
pub extern "C" fn gr_fit_unweighted_l2_logistic(
    x_milli_ptr: *const i64,
    y_ptr: *const u8,
    n_samples: usize,
    n_features: usize,
    l2_reg: f64,
    lr: f64,
    epochs: usize,
    out_weights_bps: *mut i64,
) -> i32 {
    if x_milli_ptr.is_null() || y_ptr.is_null() || out_weights_bps.is_null() || n_samples == 0 || n_features == 0 {
        return -1;
    }
    let x_milli = unsafe { std::slice::from_raw_parts(x_milli_ptr, n_samples * n_features) };
    let y = unsafe { std::slice::from_raw_parts(y_ptr, n_samples) };
    let out_w = unsafe { std::slice::from_raw_parts_mut(out_weights_bps, n_features + 1) };

    let mut w = vec![0.0_f64; n_features + 1];
    let n_f = n_samples as f64;

    for _ in 0..epochs {
        let mut grad = vec![0.0_f64; n_features + 1];
        for i in 0..n_samples {
            let mut z = w[0];
            for j in 0..n_features {
                let xij = (x_milli[i * n_features + j] as f64) / 1000.0;
                z += w[j + 1] * xij;
            }
            let z_clamped = if z < -40.0 { -40.0 } else if z > 40.0 { 40.0 } else { z };
            let p = 1.0 / (1.0 + (-z_clamped).exp());
            let err = p - (y[i] as f64);
            grad[0] += err;
            for j in 0..n_features {
                let xij = (x_milli[i * n_features + j] as f64) / 1000.0;
                grad[j + 1] += err * xij;
            }
        }
        w[0] -= lr * (grad[0] / n_f);
        for j in 0..n_features {
            let g = (grad[j + 1] / n_f) + l2_reg * w[j + 1];
            w[j + 1] -= lr * g;
        }
    }

    for j in 0..=n_features {
        out_w[j] = (w[j] * 10000.0).round() as i64;
    }
    0
}

#[no_mangle]
pub extern "C" fn gr_fit_balanced_l2_logistic(
    x_milli_ptr: *const i64,
    y_ptr: *const u8,
    n_samples: usize,
    n_features: usize,
    l2_reg: f64,
    lr: f64,
    epochs: usize,
    out_weights_bps: *mut i64,
) -> i32 {
    if x_milli_ptr.is_null() || y_ptr.is_null() || out_weights_bps.is_null() || n_samples == 0 || n_features == 0 {
        return -1;
    }
    let x_milli = unsafe { std::slice::from_raw_parts(x_milli_ptr, n_samples * n_features) };
    let y = unsafe { std::slice::from_raw_parts(y_ptr, n_samples) };
    let out_w = unsafe { std::slice::from_raw_parts_mut(out_weights_bps, n_features + 1) };

    let mut n_pos: usize = 0;
    for i in 0..n_samples {
        if y[i] != 0 {
            n_pos += 1;
        }
    }
    let n_neg = n_samples - n_pos;
    if n_pos == 0 || n_neg == 0 {
        return -2;
    }
    let n_f = n_samples as f64;
    let w_pos = n_f / (2.0 * (n_pos as f64));
    let w_neg = n_f / (2.0 * (n_neg as f64));

    let mut w = vec![0.0_f64; n_features + 1];

    for _ in 0..epochs {
        let mut grad = vec![0.0_f64; n_features + 1];
        for i in 0..n_samples {
            let mut z = w[0];
            for j in 0..n_features {
                let xij = (x_milli[i * n_features + j] as f64) / 1000.0;
                z += w[j + 1] * xij;
            }
            let z_clamped = if z < -40.0 { -40.0 } else if z > 40.0 { 40.0 } else { z };
            let p = 1.0 / (1.0 + (-z_clamped).exp());
            let sw = if y[i] != 0 { w_pos } else { w_neg };
            let err = sw * (p - (y[i] as f64));
            grad[0] += err;
            for j in 0..n_features {
                let xij = (x_milli[i * n_features + j] as f64) / 1000.0;
                grad[j + 1] += err * xij;
            }
        }
        w[0] -= lr * (grad[0] / n_f);
        for j in 0..n_features {
            let g = (grad[j + 1] / n_f) + l2_reg * w[j + 1];
            w[j + 1] -= lr * g;
        }
    }

    for j in 0..=n_features {
        out_w[j] = (w[j] * 10000.0).round() as i64;
    }
    0
}

#[no_mangle]
pub extern "C" fn gr_predict_scores_bps(
    x_milli_ptr: *const i64,
    weights_bps_ptr: *const i64,
    n_samples: usize,
    n_features: usize,
    out_scores_bps: *mut i64,
) -> i32 {
    if x_milli_ptr.is_null() || weights_bps_ptr.is_null() || out_scores_bps.is_null() {
        return -1;
    }
    let x_milli = unsafe { std::slice::from_raw_parts(x_milli_ptr, n_samples * n_features) };
    let w_bps = unsafe { std::slice::from_raw_parts(weights_bps_ptr, n_features + 1) };
    let out_s = unsafe { std::slice::from_raw_parts_mut(out_scores_bps, n_samples) };

    for i in 0..n_samples {
        let mut z_micro: i64 = w_bps[0] * 1000;
        for j in 0..n_features {
            z_micro += w_bps[j + 1] * x_milli[i * n_features + j];
        }
        let z = (z_micro as f64) / 10_000_000.0;
        let z_clamped = if z < -40.0 { -40.0 } else if z > 40.0 { 40.0 } else { z };
        let p = 1.0 / (1.0 + (-z_clamped).exp());
        let mut s = (p * 10000.0).round() as i64;
        if s < 0 {
            s = 0;
        }
        if s > 10000 {
            s = 10000;
        }
        out_s[i] = s;
    }
    0
}
