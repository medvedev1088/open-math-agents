import OMAReductions.R_oeis_a000166_R1_H3_R4

theorem OMA.solution : OMA.R_oeis_a000166_R1_H3_R4.H1 := by
  intro n a k heq s q t hs hq hkt hqs hsd
  letI : Fact q.Prime := ⟨hq⟩
  have h := A000166.signed_mod_period (n - s) s
  rw [show s + (n - s) = n by omega] at h
  have hz := (ZMod.intCast_eq_intCast_iff _ _ q).2
    (h.of_dvd (Int.natCast_dvd_natCast.mpr hqs))
  push_cast at hz
  rw [heq, Nat.cast_pow] at hz
  have hk : (a : ZMod q) ^ k = (-1) ^ (n - s) * (numDerangements s : ZMod q) := by
    calc
      _ = (-1 : ZMod q) ^ n * ((-1) ^ n * (a : ZMod q) ^ k) := by
        rw [← mul_assoc, ← pow_add, show n + n = 2 * n by omega,
          pow_mul, neg_one_sq, one_pow, one_mul]
      _ = _ := by
        rw [hz, ← mul_assoc, ← pow_add, show n + s = (n - s) + 2 * s by omega,
          pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have ha : (a : ZMod q) ≠ 0 := by
    intro ha
    have hk0 : k ≠ 0 := by
      intro h0
      have := hq.two_le
      rw [h0, zero_mul] at hkt
      omega
    rw [ha, zero_pow hk0] at hk
    have hzero := (mul_eq_zero.mp hk.symm).resolve_left
      (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    exact hsd ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  push_cast
  rw [← hk, ← pow_mul, hkt]
  exact ZMod.pow_card_sub_one_eq_one ha
