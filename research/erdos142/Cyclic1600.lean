import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1

/-! A kernel-checkable 1,600-point finite lower bound for the three-term
Erdos Problem 142 extremal count.  The construction is a shift of the direct
Cartesian square of a 40-point cyclic progression-free set modulo 275. -/

namespace OMA.Erdos142Cyclic1600

open Finset

def baseList : List ℕ :=
  [0, 7, 8, 10, 17, 22, 23, 28, 40, 42, 43, 45, 53, 54, 59, 60, 87, 88,
    93, 94, 102, 104, 105, 107, 119, 124, 125, 130, 137, 139, 140, 147, 177,
    183, 199, 209, 213, 223, 239, 245]

def lowList : List ℕ := baseList.map Nat.succ

def base : Finset ℕ := baseList.toFinset

def lowBase : Finset ℕ := lowList.toFinset

def M : ℕ := 75625

def encode (p : ℕ × ℕ) : ℕ := p.1 + 1 + 275 * p.2

def points : Finset ℕ := (base.product base).image encode

lemma base_list_nodup : baseList.Nodup := by decide

lemma low_list_nodup : lowList.Nodup := base_list_nodup.map Nat.succ_injective

lemma base_list_length : baseList.length = 40 := by
  simp [baseList]

lemma base_card : base.card = 40 := by
  rw [base, List.toFinset_card_of_nodup base_list_nodup]
  exact base_list_length

lemma low_card : lowBase.card = 40 := by
  rw [lowBase, List.toFinset_card_of_nodup low_list_nodup]
  simp [lowList, base_list_length]

lemma base_lt {a : ℕ} (ha : a ∈ base) : a < 275 := by
  have h := List.mem_toFinset.mp (by simpa [base] using ha)
  simp only [baseList, List.mem_cons, List.mem_nil_iff, or_false] at h
  omega

lemma base_le {a : ℕ} (ha : a ∈ base) : a ≤ 245 := by
  have h := List.mem_toFinset.mp (by simpa [base] using ha)
  simp only [baseList, List.mem_cons, List.mem_nil_iff, or_false] at h
  omega

lemma low_lt {a : ℕ} (ha : a ∈ lowBase) : a < 275 := by
  have h := List.mem_toFinset.mp (by simpa [lowBase] using ha)
  simp only [lowList, List.mem_map, baseList, List.mem_cons, List.mem_nil_iff,
    or_false] at h
  obtain ⟨b, hb, rfl⟩ := h
  omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem low_cyclic_check :
    lowList.all (fun a =>
      lowList.all (fun b => a == b || !lowList.contains ((b + b + 275 - a) % 275))) = true := by
  decide +kernel

lemma low_midpoint_free {a b c : ℕ} (ha : a ∈ lowBase) (hb : b ∈ lowBase)
    (hc : c ∈ lowBase) (h : (a + c) % 275 = (b + b) % 275) (hab : a ≠ b) : False := by
  have hail : a ∈ lowList := by simpa [lowBase] using ha
  have hbil : b ∈ lowList := by simpa [lowBase] using hb
  have hcil : c ∈ lowList := by simpa [lowBase] using hc
  have hcm : c < 275 := low_lt hc
  let w := (b + b + 275 - a) % 275
  have hcw : c = w := by
    dsimp [w]
    have ham := low_lt ha
    have hbm := low_lt hb
    omega
  have hwmem : w ∈ lowList := by rw [← hcw]; exact hcil
  have hstart := List.all_eq_true.mp low_cyclic_check a hail
  have hpair := List.all_eq_true.mp hstart b hbil
  by_cases hab' : a = b
  · exact (hab hab').elim
  · have habeq : (a == b) = false := by simpa using hab'
    have hfalse : lowList.contains w = false := by
      simpa [habeq] using hpair
    have hnd : ¬ w ∈ lowList := by simpa [List.contains_eq_mem] using hfalse
    exact hnd hwmem

lemma encode_inj : Set.InjOn encode ((base.product base : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨a,b⟩ hp ⟨c,d⟩ hq he
  have hpb := mem_product.mp hp
  have hqd := mem_product.mp hq
  have ha : a < 275 := base_lt hpb.1
  have hb : b < 275 := base_lt hpb.2
  have hc : c < 275 := base_lt hqd.1
  have hd : d < 275 := base_lt hqd.2
  simp only [encode] at he
  have hac : a = c := by omega
  subst c
  have hbd : b = d := by omega
  subst d
  rfl

lemma points_card : points.card = 1600 := by
  rw [points, card_image_of_injOn]
  · simp [card_product, base_card]
  · exact encode_inj

lemma points_mem_iff {x : ℕ} :
    x ∈ points ↔ ∃ a ∈ base, ∃ b ∈ base, x = encode (a,b) := by
  constructor
  · intro hx
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    exact ⟨p.1, ha, p.2, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨ha,hb⟩, rfl⟩

lemma points_lt {x : ℕ} (hx : x ∈ points) : x < M := by
  obtain ⟨a, ha, b, hb, rfl⟩ := points_mem_iff.mp hx
  have ha' := base_lt ha
  have hb' := base_lt hb
  have ha'' := base_le ha
  have hb'' := base_le hb
  simp [encode, M]
  omega

lemma cancel_275 {c u v : ℕ}
    (h : (c + 275 * u) % (275 * 275) = (c + 275 * v) % (275 * 275)) :
    u % 275 = v % 275 := by
  omega

lemma points_midpoint_free {x y z : ℕ} (hx : x ∈ points) (hy : y ∈ points)
    (hz : z ∈ points) (h : (x + z) % M = (y + y) % M) (hxy : x ≠ y) : False := by
  obtain ⟨a, ha, b, hb, rfl⟩ := points_mem_iff.mp hx
  obtain ⟨c, hc, d, hd, rfl⟩ := points_mem_iff.mp hy
  obtain ⟨e, he, f, hf, rfl⟩ := points_mem_iff.mp hz
  have ha' := base_lt ha
  have hc' := base_lt hc
  have he' := base_lt he
  have hla : a + 1 ∈ lowBase := by
    have : a + 1 ∈ lowList := List.mem_map.mpr ⟨a, by simpa [base] using ha, rfl⟩
    simpa [lowBase] using this
  have hlc : c + 1 ∈ lowBase := by
    have : c + 1 ∈ lowList := List.mem_map.mpr ⟨c, by simpa [base] using hc, rfl⟩
    simpa [lowBase] using this
  have hle : e + 1 ∈ lowBase := by
    have : e + 1 ∈ lowList := List.mem_map.mpr ⟨e, by simpa [base] using he, rfl⟩
    simpa [lowBase] using this
  have h_low : (a + 1 + (e + 1)) % 275 = ((c + 1) + (c + 1)) % 275 := by
    have := congrArg (fun n => n % 275) h
    simpa [encode, M, Nat.add_mod, Nat.mul_mod, Nat.add_assoc] using this
  have hac : a = c := by
    by_contra hne
    exact low_midpoint_free hla hlc hle h_low (by omega)
  have hea : e = a := by
    by_contra hne
    apply low_midpoint_free hle hla hlc
    · simpa [hac, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h_low
    · omega
  subst c
  subst e
  have h_high : (b + f) % 275 = (d + d) % 275 := by
    have hfull : (encode (a,b) + encode (a,f)) % M =
        (encode (a,d) + encode (a,d)) % M := h
    have hleft : encode (a,b) + encode (a,f) = 2 * (a + 1) + 275 * (b + f) := by
      simp [encode]
      ring
    have hright : encode (a,d) + encode (a,d) = 2 * (a + 1) + 275 * (d + d) := by
      simp [encode]
      ring
    rw [hleft, hright] at hfull
    exact cancel_275 hfull
  have hb_low : b + 1 ∈ lowBase := by
    have : b + 1 ∈ lowList := List.mem_map.mpr ⟨b, by simpa [base] using hb, rfl⟩
    simpa [lowBase] using this
  have hd_low : d + 1 ∈ lowBase := by
    have : d + 1 ∈ lowList := List.mem_map.mpr ⟨d, by simpa [base] using hd, rfl⟩
    simpa [lowBase] using this
  have hf_low : f + 1 ∈ lowBase := by
    have : f + 1 ∈ lowList := List.mem_map.mpr ⟨f, by simpa [base] using hf, rfl⟩
    simpa [lowBase] using this
  have h_high_low : (b + 1 + (f + 1)) % 275 = ((d + 1) + (d + 1)) % 275 := by
    have hm : (b + f) ≡ (d + d) [MOD 275] := h_high
    have hm2 := Nat.ModEq.add_left 2 hm
    simpa [Nat.ModEq, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hm2
  by_cases hbd : b = d
  · subst d
    have hbf : b = f := by
      by_contra hne
      exact low_midpoint_free hb_low hd_low hf_low h_high_low (by omega)
    subst f
    apply hxy
    simp [encode]
  · exact low_midpoint_free hb_low hd_low hf_low h_high_low (by omega)

lemma points_subset : points ⊆ Finset.Icc 1 M := by
  intro x hx
  have hxlt := points_lt hx
  obtain ⟨a, ha, b, hb, rfl⟩ := points_mem_iff.mp hx
  exact Finset.mem_Icc.mpr ⟨by simp [encode]; omega, by simpa [M] using hxlt.le⟩

lemma points_isAPFree : (points : Set ℕ).IsAPOfLengthFree 3 := by
  apply OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP (by decide)
  rintro ⟨a, d, hd, h⟩
  have h0 : a ∈ points := by simpa using h 0 (by decide)
  have h1 : (a + d) ∈ points := by simpa using h 1 (by decide)
  have h2 : (a + 2 * d) ∈ points := by simpa using h 2 (by decide)
  apply points_midpoint_free h0 h1 h2
  · congr 1
    omega
  · omega

theorem interval_bound_1600 : 1600 ≤ Erdos142.r 3 75625 := by
  have h := OMA.R_Erdos142_erdos_142_variants_lower_R2.card_le_maxCard
    (k := 3) (N := 75625) (S := points) points_subset points_isAPFree
  change points.card ≤ Erdos142.r 3 75625 at h
  rwa [points_card] at h

end OMA.Erdos142Cyclic1600
