import Mathlib

/-! Large-prime blockers for Erdős Problem 396. -/

namespace OMA.Erdos396LargePrime

open Finset

lemma choose_valuation_zero_of_large_prime {n i p : ℕ}
    (hn : 18 ≤ n) (hi : i < 18) (hp : p.Prime) (hp34 : 34 < p)
    (hdiv : p ∣ n - i) (hp2 : 2 * n < p * p) :
    n.centralBinom.factorization p = 0 := by
  have hni_pos : 0 < n - i := by omega
  have hple : p ≤ n := (Nat.le_of_dvd hni_pos hdiv).trans (Nat.sub_le n i)
  have hlog : Nat.log p (n + n) < 2 := by
    apply Nat.log_lt_of_lt_pow (by omega)
    simpa [pow_two, two_mul] using hp2
  have hlogpos : 1 ≤ Nat.log p (n + n) := by
    apply Nat.le_log_of_pow_le hp.two_le
    rw [pow_one]
    omega
  have hlogeq : Nat.log p (n + n) = 1 := by omega
  have hmod : n % p = i := by
    have hin : i ≤ n := by omega
    calc
      n % p = ((n - i) + i) % p := by rw [Nat.sub_add_cancel hin]
      _ = i := by
        rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdiv, zero_add]
        rw [Nat.mod_mod]
        exact Nat.mod_eq_of_lt (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, Nat.factorization_choose' hp hlog]
  have hfilter :
      ((Finset.Ico 1 2).filter fun i =>
        p ^ i ≤ n % p ^ i + n % p ^ i) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hjmem, hcarry⟩ := Finset.mem_filter.mp hj
    have hjlt := Finset.mem_Ico.mp hjmem
    have hj1 : j = 1 := by omega
    subst j
    norm_num at hcarry
    rw [hmod] at hcarry
    omega
  rw [hfilter]
  simp

theorem not_large_prime_dvd_of_dvd {n i p : ℕ}
    (hwin : n.descFactorial 18 ∣ n.centralBinom)
    (hi : i < 18) (hp : p.Prime) (hp34 : 34 < p) (hp2 : 2 * n < p * p) :
    ¬ p ∣ n - i := by
  intro hdiv
  have hn : 18 ≤ n := by
    by_contra h
    have hzero : n.descFactorial 18 = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hzero] at hwin
    exact Nat.centralBinom_ne_zero n (Nat.zero_dvd.mp hwin)
  have hni_dvd : n - i ∣ n.descFactorial 18 := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.dvd_prod_of_mem (fun j => n - j) (Finset.mem_range.mpr hi)
  have hpcentral : p ∣ n.centralBinom := hdiv.trans (hni_dvd.trans hwin)
  have hzero := choose_valuation_zero_of_large_prime hn hi hp hp34 hdiv hp2
  have hpos := (hp.dvd_iff_one_le_factorization (Nat.centralBinom_ne_zero n)).mp hpcentral
  omega

end OMA.Erdos396LargePrime
