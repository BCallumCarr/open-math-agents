import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 3 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
def Bit (m i : Nat) : Prop := m.testBit i = true
@[simp] lemma bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp [Bit]
@[simp] lemma bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp [Bit, Nat.add_comm]
lemma bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp [Bit, Nat.testBit_shiftLeft, decide_eq_true_eq]
lemma shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
lemma pow_dbl (n : Nat) : 2 ^ (560 * 2 ^ (n + 1)) = 2 ^ (560 * 2 ^ n) * 2 ^ (560 * 2 ^ n) := by
  rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add, Nat.pow_add]
lemma testBit_lor' (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := by
  change (a ||| b).testBit i = _; rw [Nat.testBit_lor]
lemma testBit_land' (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := by
  change (a &&& b).testBit i = _; rw [Nat.testBit_land]
lemma testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; simp [Nat.testBit_xor]
lemma testBit_shl' (a k i : Nat) : (Nat.shiftLeft a k).testBit i = (decide (k ≤ i) && a.testBit (i - k)) := by
  change (a <<< k).testBit i = _; rw [Nat.testBit_shiftLeft]
def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
@[simp] lemma bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  rw [Nat.shiftLeft_eq, one_mul]
  simp [Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
lemma join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp [hi, hnot]
lemma join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp [hi, hnot]
def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 560 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 560 n = 560 * 2 ^ n := by
  change 560 <<< n = 560 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 560) : tiles n m < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (560 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 560 * (2 ^ n * 2) = 560 * 2 ^ n + 560 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 560) (hj : j < 2 ^ n) (hx : x < 560) :
    Bit (tiles n m) (560 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 560 * j + x < 560 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 560 * 2 ^ n ≤ 560 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (560 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 560 * j + x - 560 * 2 ^ n = 560 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (560 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 560 → ¬ AtBit j m x
lemma low_lt_512 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 560 := by
  change (1 <<< N) - 1 < 2 ^ 560
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 279 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 279 < 2 ^ 560 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 279) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 279) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 279) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (560 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 281)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 560 * j + x - k = 560 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (560 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r) :
    Fact N c false j (force3 (tiles g (low N)) d r) := by
  intro x hx h
  unfold force3 at h
  dsimp only at h
  rcases bit_or.mp h with h12 | h3
  · rcases bit_or.mp h12 with h1 | h2
    · obtain ⟨ha, hb⟩ := bit_and.mp h1
      obtain ⟨hx1, hr1⟩ := shR1_at hN hj hx (by omega) hmr ha
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj hx hd' hmr hb
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x, d, hd, by change x + 2 * d < N; exact hx2, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using hcx
        · simpa [ht1] using fr _ hx1 hr1
        · simpa [ht2, Nat.mul_comm] using fr _ hx2 hr2
    · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx (by omega) (masked_and_left hmr) h2
      obtain ⟨hr0, hb2⟩ := bit_and.mp h'
      obtain ⟨hx2, hr2⟩ := shR1_at hN hj (by omega) hd' hmr hb2
      cases hcx : c x with
      | false => rfl
      | true =>
        exfalso; apply hn; left
        refine ⟨true, x - d, d, hd, by change x - d + 2 * d < N; omega, ?_⟩
        intro t ht; change t.val ≤ 2 at ht
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
        · simpa [ht0] using fr _ (by omega) hr0
        · simpa [ht1, show x - d + d = x by omega] using hcx
        · simpa [ht2] using fr _ hx2 hr2
  · obtain ⟨hdx, h'⟩ := shL1_at hN hj hx hd' (masked_and_left hmr) h3
    obtain ⟨hr0, hb1⟩ := bit_and.mp h'
    obtain ⟨hx1, hr1⟩ := shR1_at hN hj (by omega) (by omega) hmr hb1
    cases hcx : c x with
    | false => rfl
    | true =>
      exfalso; apply hn; left
      refine ⟨true, x - 2 * d, d, hd, by change x - 2 * d + 2 * d < N; omega, ?_⟩
      intro t ht; change t.val ≤ 2 at ht
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht0 | ht1 | ht2
      · simpa [ht0] using fr _ (by omega) hr0
      · simpa [ht1, show x - 2 * d + d = x - 2 * d + d by rfl] using fr _ hx1 hr1
      · simpa [ht2, show x - 2 * d + 2 * d = x by omega] using hcx
def Run (N : Nat) (c : Nat → Bool) (j d p r : Nat) : Prop :=
  ∀ x, x < N → AtBit j r x → x + (p - 1) * d < N ∧ ∀ t < p, c (x + t * d) = false
lemma run1_ok {N c j d b} (fb : Fact N c false j b) : Run N c j d 1 b := by
  intro x hx hb; refine ⟨by simpa using hx, fun t ht => ?_⟩
  have : t = 0 := by omega
  simpa [this] using fb x hx hb
lemma run_join {N c j g d p q a b} (hN : N ≤ 279) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmb : Masked N g b)
    (ha : Run N c j d p a) (hb : Run N c j d q b) :
    Run N c j d (p + q) (Nat.land a (shR1 (tiles g (low N)) (p * d) b)) := by
  intro x hx h
  obtain ⟨ha0, hb0⟩ := bit_and.mp h
  obtain ⟨hpa, hca⟩ := ha x hx ha0
  obtain ⟨hxp, hbb⟩ := shR1_at hN hj hx hpd hmb hb0
  obtain ⟨hqb, hcb⟩ := hb (x + p * d) hxp hbb
  refine ⟨?_, fun t ht => ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · exact hca t hlt
  · have := hcb (t - p) (by omega)
    rwa [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at this
def Need (N : Nat) (c : Nat → Bool) (j d p s : Nat) : Prop :=
  ∀ x, x < N → AtBit j s x → x + (p - 1) * d < N ∧ ∃ t < p, c (x + t * d) = true
lemma st15_need {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmr : Masked N g r)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d q r) :
    Need N c j d p (Nat.land st (shR1 (tiles g (low N)) (p * d) r)) := by
  intro x hx h
  obtain ⟨hst, hsr⟩ := bit_and.mp h
  obtain ⟨hx1, t, ht, hct⟩ := hs x hx hst
  obtain ⟨hxp, hrx⟩ := shR1_at hN hj hx hpd hmr hsr
  obtain ⟨_, hcr⟩ := hr (x + p * d) hxp hrx
  refine ⟨?_, ?_⟩
  · have hmul : (p - 1) * d ≤ (p + q - 1) * d := Nat.mul_le_mul_right d (by omega)
    omega
  by_cases hlt : t < p
  · exact ⟨t, hlt, hct⟩
  · have hf := hcr (t - p) (by omega)
    rw [show x + p * d + (t - p) * d = x + t * d by rw [Nat.add_assoc, ← Nat.add_mul, Nat.add_sub_of_le (by omega)]] at hf
    rw [hf] at hct
    exact False.elim (Bool.noConfusion hct)
lemma need_right {N : Nat} (hN : N ≤ 279) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 281) (hmst : Masked N g st)
    (hs : Need N c j d (p + q) st) (hr : Run N c j d p r) :
    Need N c j d q (shL1 (tiles g (low N)) (p * d) (Nat.land st r)) := by
  intro x hx h
  obtain ⟨hpx, hsr⟩ := shL1_at hN hj hx hpd (masked_and_left hmst) h
  obtain ⟨hst, hrr⟩ := bit_and.mp hsr
  obtain ⟨hx1, t, ht, hct⟩ := hs (x - p * d) (by omega) hst
  obtain ⟨_, hcr⟩ := hr (x - p * d) (by omega) hrr
  refine ⟨?_, ?_⟩
  · have : (p + q - 1) * d = p * d + (q - 1) * d := by rw [Nat.add_sub_assoc hq, Nat.add_mul]
    omega
  by_cases hlt : t < p
  · have hf := hcr t hlt; rw [hf] at hct; exact False.elim (Bool.noConfusion hct)
  · refine ⟨t - p, by omega, ?_⟩
    have ht_eq : x + (t - p) * d = x - p * d + t * d := by
      have hp1 : p + (t - p) = t := by omega
      calc x + (t - p) * d
        _ = (x - p * d + p * d) + (t - p) * d := by rw [Nat.sub_add_cancel hpx]
        _ = x - p * d + (p + (t - p)) * d := by rw [Nat.add_assoc, ← Nat.add_mul]
        _ = x - p * d + t * d := by rw [hp1]
    rwa [ht_eq]
lemma need_or {N c j d p a b} (ha : Need N c j d p a) (hb : Need N c j d p b) :
    Need N c j d p (Nat.lor a b) :=
  fun x hx h => (bit_or.mp h).elim (ha x hx) (hb x hx)
lemma force2_ok {N : Nat} (hN : N ≤ 279) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 281) (hmst : Masked N g st) (hmb : Masked N g b)
    (hs : Need N c j d 2 st) (fb : Fact N c false j b) :
    Fact N c true j
      (Nat.lor (Nat.land st (shR1 (tiles g (low N)) d b)) (shL1 (tiles g (low N)) d (Nat.land st b))) := by
  intro x hx h
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨bst, br⟩ := bit_and.mp h1
    obtain ⟨_, t, ht, hct⟩ := hs x hx bst
    obtain ⟨hx1, bb⟩ := shR1_at hN hj hx hd hmb br
    have hf1 := fb _ hx1 bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simpa using hct
    · simp only [Nat.one_mul] at hct; rw [hf1] at hct; exact Bool.noConfusion hct
  · obtain ⟨hdx, hsb⟩ := shL1_at hN hj hx hd (masked_and_left hmst) h2
    obtain ⟨bst, bb⟩ := bit_and.mp hsb
    obtain ⟨_, t, ht, hct⟩ := hs (x - d) (by omega) bst
    have hf0 := fb _ (by omega) bb
    rcases (show t = 0 ∨ t = 1 by omega) with rfl | rfl
    · simp only [Nat.zero_mul, Nat.add_zero] at hct; rw [hf0] at hct; exact Bool.noConfusion hct
    · rw [Nat.one_mul, show x - d + d = x by omega] at hct; exact hct
lemma need_one {N c j d s} (hs : Need N c j d 1 s) : Fact N c true j s := by
  intro x hx h
  obtain ⟨_, t, ht, hct⟩ := hs x hx h
  have ht0 : t = 0 := by omega
  simpa [ht0] using hct
def force15 (M d b : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M (8 * d) b8)) (shL1 M (8 * d) (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M (4 * d) b4)) (shL1 M (4 * d) (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M (2 * d) b2)) (shL1 M (2 * d) (Nat.land st4 b2))
  have hr1 : Run N c j d 1 b := run1_ok fb
  have hr2 : Run N c j d 2 b2 := by
    simpa [b2, Nat.one_mul] using run_join hN (p := 1) (q := 1) hj (by decide) (by decide) (by omega) hmb hr1 hr1
  have hmb2 : Masked N g b2 := masked_and_left hmb
  have hr4 : Run N c j d 4 b4 :=
    run_join hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 hr2 hr2
  have hmb4 : Masked N g b4 := masked_and_left hmb2
  have hr8 : Run N c j d 8 b8 :=
    run_join hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 hr4 hr4
  have hmb8 : Masked N g b8 := masked_and_left hmb4
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
  have h8 : Need N c j d 8 st8 := need_or
    (need_left hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 h16 hr8)
    (need_right hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hm16 h16 hr8)
  have hm8 : Masked N g st8 := masked_or (masked_and_left hm16) (masked_shL1 hN)
  have h4 : Need N c j d 4 st4 := need_or
    (need_left hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hmb4 h8 hr4)
    (need_right hN (p := 4) (q := 4) hj (by decide) (by decide) (by omega) hm8 h8 hr4)
  have hm4 : Masked N g st4 := masked_or (masked_and_left hm8) (masked_shL1 hN)
  have h2 : Need N c j d 2 st2 := need_or
    (need_left hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hmb2 h4 hr2)
    (need_right hN (p := 2) (q := 2) hj (by decide) (by decide) (by omega) hm4 h4 hr2)
  have hm2 : Masked N g st2 := masked_or (masked_and_left hm4) (masked_shL1 hN)
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
def gatherAcc (f : Nat → Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc => gatherAcc f n (Nat.lor acc (f (Nat.add n 1)))
lemma gatherAcc_fact {N c b j} {f : Nat → Nat} :
    ∀ n acc, (∀ d, 0 < d → d ≤ n → Fact N c b j (f d)) → Fact N c b j acc →
      Fact N c b j (gatherAcc f n acc)
  | 0, _, _, ha => ha
  | n + 1, acc, hf, ha =>
    gatherAcc_fact n (Nat.lor acc (f (n + 1)))
      (fun d hd1 hdn => hf d hd1 (Nat.le_succ_of_le hdn))
      (fact_or ha (hf (n + 1) (Nat.succ_pos n) (Nat.le_refl _)))
lemma two15At_sub {M u b d i} (h : Bit (two15At M u b d) i) : Bit u i :=
  (bit_and.mp h).1
lemma gatherAcc_two15_sub {M u b n acc i} (hacc : Bit acc i → Bit u i)
    (h : Bit (gatherAcc (fun d => two15At M u b d) n acc) i) : Bit u i := by
  induction n generalizing acc with
  | zero => exact hacc h
  | succ n ih =>
    apply ih (fun h' => (bit_or.mp h').elim hacc two15At_sub) h
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells below `e` and their mirrors. -/
def maskE (e : Nat) : Nat :=
  Nat.lor (Nat.land (low e) (low 238)) (Nat.land (Nat.shiftLeft (low e) (238 - e)) (low 238))
lemma maskE_lt : maskE e < 2 ^ 560 :=
  Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
    (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : x < e ∨ (238 - e ≤ x ∧ x < 238) := by
  rcases bit_or.mp h with h | h
  · exact Or.inl (bit_low.mp (bit_and.mp h).1)
  · obtain ⟨h1, h2⟩ := bit_and.mp h
    exact Or.inr ⟨(bit_up.mp h1).1, bit_low.mp h2⟩
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, he, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    rcases maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF) with h2 | ⟨h2, _⟩
    · rw [hs x h2]
      exact hc
    · have h3 := hs (237 - x) (by omega)
      rw [show 237 - (237 - x) = x by omega] at h3
      rw [← h3]
      exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
def diffuse : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuse n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
lemma diffuse_bit : ∀ n m i, Bit (diffuse n m) i ↔ ∃ y < 2 ^ n, Bit m (i + y)
  | 0, m, i => by
    constructor
    · intro h; exact ⟨0, by decide, by simpa [diffuse] using h⟩
    · rintro ⟨y, hy, h⟩; have hy0 : y = 0 := by omega
      subst hy0; exact h
  | n + 1, m, i => by
    rw [diffuse]
    rw [bit_or, bit_down, shl_eq, one_mul, diffuse_bit n m i, diffuse_bit n m (i + 2 ^ n)]
    constructor
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · exact ⟨y, lt_of_lt_of_le hy (Nat.le_mul_of_pos_right _ (by decide)), h⟩
      · refine ⟨2 ^ n + y, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_two]; omega
        · rwa [← Nat.add_assoc]
    · rintro ⟨y, hy, h⟩
      rw [Nat.pow_succ, Nat.mul_two] at hy
      by_cases hlt : y < 2 ^ n
      · exact Or.inl ⟨y, hlt, h⟩
      · refine Or.inr ⟨y - 2 ^ n, by omega, ?_⟩
        rwa [Nat.add_assoc, Nat.add_sub_of_le (by omega)]
lemma succ_testBit_uniq : ∀ (y n z : Nat), y < z →
    (n + 1).testBit y = true → (n + 1).testBit z = n.testBit z
  | 0, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hodd : n + 1 = 2 * (n / 2 + 1) := by omega
        rw [hodd] at hy
        simp [Nat.testBit_zero] at hy
  | y + 1, n, z, hz, hy => by
    rcases z with _ | z'
    · omega
    · by_cases heven : n % 2 = 0
      · have hne : n = 2 * (n / 2) := by omega
        have hdiv : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        rw [hne]
        simp [Nat.testBit_succ, hdiv]
      · have hno : n = 2 * (n / 2) + 1 := by omega
        have hsucc : n + 1 = 2 * (n / 2 + 1) := by omega
        have hdiv1 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
        have hdiv2 : (2 * (n / 2 + 1)) / 2 = n / 2 + 1 := by omega
        rw [hsucc, hno] at hy ⊢
        simp only [Nat.testBit_succ, hdiv1, hdiv2] at hy ⊢
        exact succ_testBit_uniq y (n / 2) z' (by omega) hy
lemma xor_sub_one_uniq {x xg y z : Nat} (hxg : 1 ≤ xg)
    (hxy : ∀ i, Bit x i → Bit xg i) (hyz : y < z)
    (hy : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) y)
    (hz : Bit (Nat.land x (Nat.xor xg (Nat.sub xg 1))) z) : False := by
  have hxgy : xg.testBit y = true := hxy y (bit_and.mp hy).1
  have hxorz : (xg ^^^ (xg - 1)).testBit z = true := (bit_and.mp hz).2
  rw [Nat.testBit_xor] at hxorz
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' hxg
  rw [hn, show n + 1 - 1 = n by omega] at hxorz
  rw [hn] at hxgy
  have heq := succ_testBit_uniq y n z hyz hxgy
  rw [heq] at hxorz
  simp at hxorz
lemma testBit_eq_zero_div (x i : Nat) : x.testBit i = (x / 2 ^ i).testBit 0 := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
lemma testBit_zero_add_two_mul (x y : Nat) : (x + 2 * y).testBit 0 = x.testBit 0 := by
  simp [Nat.testBit_zero]
lemma eq_testBit_add_pow {S a b : Nat} (ha : a < 2 ^ S) :
    a + b * 2 ^ S = Nat.lor a (Nat.shiftLeft b S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_lor', testBit_shl']
  by_cases hi : i < S
  · simp only [Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
    have hpowS : 2 ^ S = 2 ^ (S - i) * 2 ^ i := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hdiv : (a + b * 2 ^ S) / 2 ^ i = a / 2 ^ i + b * 2 ^ (S - i) := by
      rw [hpowS, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _)]
    have hpow : 2 ^ (S - i) = 2 * 2 ^ (S - i - 1) := by
      calc 2 ^ (S - i) = 2 ^ (1 + (S - i - 1)) := by congr 1; omega
        _ = 2 * 2 ^ (S - i - 1) := by rw [Nat.pow_add, Nat.pow_one]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div a, hdiv, hpow,
        Nat.mul_left_comm b 2 _, testBit_zero_add_two_mul]
  · have hle : S ≤ i := by omega
    have hzero : a.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hle))
    simp only [hle, decide_true, Bool.true_and, hzero, Bool.false_or]
    have hdivS : (a + b * 2 ^ S) / 2 ^ S = b := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [testBit_eq_zero_div (a + b * 2 ^ S), testBit_eq_zero_div b]
    conv_lhs => rw [show i = S + (i - S) by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, hdivS]
lemma lor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.lor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.lor a1 b1 + Nat.lor a2 b2 * 2 ^ S := by
  have hor_lt : Nat.lor a1 b1 < 2 ^ S := Nat.or_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_lor', testBit_shl']
  by_cases hi : S ≤ i <;> simp [hi, Bool.or_assoc, Bool.or_left_comm]
lemma land_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.land (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.land a1 b1 + Nat.land a2 b2 * 2 ^ S := by
  have hand_lt : Nat.land a1 b1 < 2 ^ S := lt_of_le_of_lt Nat.and_le_left ha1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hand_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_land', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma xor_split {S a1 a2 b1 b2 : Nat} (ha1 : a1 < 2 ^ S) (hb1 : b1 < 2 ^ S) :
    Nat.xor (a1 + a2 * 2 ^ S) (b1 + b2 * 2 ^ S) = Nat.xor a1 b1 + Nat.xor a2 b2 * 2 ^ S := by
  have hxor_lt : Nat.xor a1 b1 < 2 ^ S := Nat.xor_lt_two_pow ha1 hb1
  rw [eq_testBit_add_pow ha1, eq_testBit_add_pow hb1, eq_testBit_add_pow hxor_lt]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [testBit_xor', testBit_lor', testBit_shl']
  by_cases hi : S ≤ i
  · have h1 : a1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha1 (Nat.pow_le_pow_right (by decide) hi))
    have h2 : b1.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb1 (Nat.pow_le_pow_right (by decide) hi))
    simp [hi, h1, h2]
  · simp [hi]
lemma sub_split {K a1 a2 b1 b2 : Nat} (hle1 : b1 ≤ a1) (hle2 : b2 ≤ a2) :
    Nat.sub (a1 + a2 * K) (b1 + b2 * K) = Nat.sub a1 b1 + Nat.sub a2 b2 * K := by
  change (a1 + a2 * K) - (b1 + b2 * K) = (a1 - b1) + (a2 - b2) * K
  zify [hle1, hle2, show b1 + b2 * K ≤ a1 + a2 * K by exact Nat.add_le_add hle1 (Nat.mul_le_mul_right K hle2)]
  ring
lemma le_lor_right (x b : Nat) : b ≤ Nat.lor x b := by
  induction b using Nat.strongRecOn generalizing x with
  | ind b ih =>
    by_cases hb0 : b = 0
    · subst hb0; exact Nat.zero_le _
    · have hdiv : (Nat.lor x b) / 2 = Nat.lor (x / 2) (b / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        rw [← Nat.testBit_succ, testBit_lor', testBit_lor', Nat.testBit_succ, Nat.testBit_succ]
      have hmod_le : b % 2 ≤ (Nat.lor x b) % 2 := by
        rcases Nat.mod_two_eq_zero_or_one b with hbm | hbm
        · omega
        · have h0 : b.testBit 0 = true := by simp [Nat.testBit_zero, hbm]
          have h0' : (Nat.lor x b).testBit 0 = true := by rw [testBit_lor', h0, Bool.or_true]
          have hm1 : (Nat.lor x b) % 2 = 1 := by
            rw [Nat.testBit_zero] at h0'
            exact of_decide_eq_true h0'
          omega
      have hrec := ih (b / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hb0) (by decide)) (x / 2)
      omega
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (560 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 279) < 2 ^ (560 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (560 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (560 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 279)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 279)) (560 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 279) + tiles n (Nat.shiftLeft 1 279) * 2 ^ (560 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 279)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (560 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (560 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (560 * 2 ^ n)) * 2 ^ (560 * 2 ^ n) := by
  set S := 560 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 279) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 279) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 279)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 279))) (tiles n 1)) < 2 ^ S :=
    Nat.xor_lt_two_pow hxg1 hsub_lt
  unfold firstPerLane
  dsimp only
  rw [tiles, tiles, tiles_shift_eq]
  conv_lhs =>
    rw [← eq_testBit_add_pow hgd, ← eq_testBit_add_pow ht1, hxeq]
    rw [lor_split hx1 hgd, sub_split hle1 hle2, xor_split hxg1 hsub_lt, land_split hx1 hxor_lt]
lemma bit_lt_bound {a k i : Nat} (ha : a < 2 ^ k) (hb : Bit a i) : i < k := by
  by_contra h
  have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega : k ≤ i)))
  rw [Bit, this] at hb
  exact Bool.noConfusion hb
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 560) (hx : x < 2 ^ (560 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 279) := by
      have : 1 ≤ Nat.shiftLeft 1 279 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 279)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 560 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (560 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 560 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hle : S ≤ 560 * j + y := by omega
      have hle2 : S ≤ 560 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + y - S = 560 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 560 * j + z - S = 560 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 279 < 2 ^ (560 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 560 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 279, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 279 + (tiles n 1).shiftLeft 279 * 2 ^ S
      _ < 2 ^ S + (2 ^ S - 1) * 2 ^ S := hprod
      _ = 2 ^ S * 2 ^ S := by rw [Nat.sub_mul, Nat.one_mul]; have := Nat.le_mul_of_pos_left (2 ^ S) hpos; omega
lemma le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  induction b using Nat.binaryRec generalizing a with
  | zero =>
    have ha0 : a = 0 := by
      apply Nat.eq_of_testBit_eq; intro i
      have : ¬ Bit a i := fun ha => by have := h i ha; simp [Bit] at this
      simp [Bit] at this; simp [this]
    simp [ha0]
  | bit odd b' ih =>
    have hdiv : ∀ i, Bit (a / 2) i → Bit b' i := fun i ha => by
      have ha1 : Bit a (i + 1) := by simp [Bit, Nat.testBit_succ]; exact ha
      have hb1 := h (i + 1) ha1
      have hdiv_bit : Nat.bit odd b' / 2 = b' := by
        cases odd
        · simp [Nat.bit]
        · simp [Nat.bit]; omega
      simp only [Bit, Nat.testBit_succ, hdiv_bit] at hb1
      exact hb1
    have hle : a / 2 ≤ b' := ih hdiv
    have h0 : a % 2 ≤ if odd then 1 else 0 := by
      by_cases ha0 : a % 2 = 0
      · simp [ha0]
      · have hbit0 : Bit a 0 := by simp [Bit, Nat.testBit_zero]; omega
        have hb0 := h 0 hbit0
        cases odd <;> simp [Bit, Nat.bit, Nat.testBit_zero] at hb0 ⊢ <;> omega
    have hbeq : Nat.bit odd b' = 2 * b' + if odd then 1 else 0 := by
      cases odd <;> simp [Nat.bit]
    rw [hbeq]
    omega
lemma bit_shl_sub_self : ∀ (g h j x : Nat),
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 279 →
    (Bit (Nat.sub (Nat.shiftLeft h 279) h) (560 * j + x) ↔ Bit h (560 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 279) 1 = low 279 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 560 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (560 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (560 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
    let h1 := h % 2 ^ S
    let h2 := h / 2 ^ S
    have hheq : h = h1 + h2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
    have hh1_sub : ∀ i, Bit h1 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h % 2 ^ S).testBit i = true) at hi
      rw [Nat.testBit_mod_two_pow] at hi
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hi
      have htile := hh i hi.2
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact hL
      · exact False.elim (Nat.not_lt_of_le (bit_up.mp hR).1 hi.1)
    have hh2_sub : ∀ i, Bit h2 i → Bit (tiles n 1) i := by
      intro i hi
      change ((h / 2 ^ S).testBit i = true) at hi
      rw [← Nat.shiftRight_eq_div_pow] at hi
      have hbi : Bit h (i + S) := bit_down.mp hi
      have htile := hh (i + S) hbi
      rw [tiles, tiles_shift_eq] at htile
      rcases bit_or.mp htile with hL | hR
      · exact False.elim (Nat.not_lt_of_le (by omega : S ≤ i + S) (bit_lt_bound ht1lt hL))
      · obtain ⟨_, hb⟩ := bit_up.mp hR
        simpa [S, show i + 560 * 2 ^ n - 560 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 279 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 279 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 279 ≤ tiles n 1 * 2 ^ 279 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 279) h =
        Nat.sub (Nat.shiftLeft h1 279) h1 + Nat.sub (Nat.shiftLeft h2 279) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 279 = Nat.shiftLeft h1 279 + Nat.shiftLeft h2 279 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 279), ← Nat.mul_assoc,
            ← shl_eq h1 279, ← shl_eq h2 279]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 279) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 560 * j + x < S := by omega
      have h0ltS : 560 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (560 * j) ↔ Bit h1 (560 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 560 * j := Nat.mul_le_mul_left 560 (by omega)
      have hleS : S ≤ 560 * j + x := by omega
      have h0leS : S ≤ 560 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 279) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 279) h2) S)) (560 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 279) h2) (560 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 279) h1) (560 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 560 * j + x - S = 560 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (560 * j) ↔ Bit h2 (560 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (560 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 560 * j - S = 560 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 279) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (560 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  have hu_lt : u < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (560 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (560 * j)
  · have hf_y : Bit full2 (560 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (560 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (560 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + y) = true from hmy, show full2.testBit (560 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (560 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (560 * j + z) = true from hmz, show full2.testBit (560 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 512, ¬ Bit m2 (560 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 9 m2 (560 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 560 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 279) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (560 * 2 ^ g)) (h2lt : s.2 < 2 ^ (560 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 560 * 2 ^ g
  have hoff : Nat.shiftLeft 560 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g)) < 2 ^ (560 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 560 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 560 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 560 * k := Nat.mul_le_mul_left 560 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 560 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 560 * k + x - off = 560 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 560 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 560 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 560 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (560 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 560 * (j + 2 ^ g) + x - off = 560 * j + x by rw [Nat.mul_add]; omega]
    exact bit_or
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  by_cases hex : ∃ p < N, AtBit j mask p
  · obtain ⟨p, hp, hmp⟩ := hex
    cases hcp : c p with
    | true =>
      refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
        · exact fr x hx hs1x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
      · intro x hx hx2
        exact fb x hx ((h_lo_2 x hx).mp hx2)
    | false =>
      refine ⟨j + 2 ^ g, Or.inr rfl, by rw [Nat.pow_succ, Nat.mul_two]; omega, ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
      · intro x hx hx1
        exact fr x hx ((h_hi_1 x hx).mp hx1)
      · intro x hx hx2
        rcases (h_hi_2 x hx).mp hx2 with hs2x | hmx
        · exact fb x hx hs2x
        · rw [hmask_uniq j x p hj hx hp hmx hmp]; exact hcp
  · refine ⟨j, Or.inl rfl, lt_of_lt_of_le hj (by rw [Nat.pow_succ]; omega), ?_, ?_, hms1', hms2', hs1'_lt, hs2'_lt⟩
    · intro x hx hx1
      rcases (h_lo_1 x hx).mp hx1 with hs1x | hmx
      · exact fr x hx hs1x
      · exact False.elim (hex ⟨x, hx, hmx⟩)
    · intro x hx hx2
      exact fb x hx ((h_lo_2 x hx).mp hx2)
structure Block where
  size : Nat
  red : Nat
  blue : Nat
  tailCode : Nat
def leaf (s : Nat × Nat) (next : Nat) : Block := ⟨1, s.1, s.2, next⟩
def collect : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => leaf s code
  | h + 1, code, s =>
    match Nat.beq (Nat.land code 1) 0 with
    | true => leaf s (Nat.shiftRight code 1)
    | false =>
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 560 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} :
    ∀ h code (s : Nat × Nat), Fact N c true 0 s.1 → Fact N c false 0 s.2 →
      0 < (collect h code s).size ∧
      ∃ j < (collect h code s).size, Fact N c true j (collect h code s).red ∧ Fact N c false j (collect h code s).blue
  | 0, code, s, fr, fb => by
    simp only [collect, leaf]
    exact ⟨by decide, 0, by decide, fr, fb⟩
  | h + 1, code, s, fr, fb => by
    rw [collect]
    cases hb0 : Nat.beq (Nat.land code 1) 0
    · dsimp only
      let p := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 p
      have hbit_uniq : ∀ x, Bit bit x → x = p := by
        intro x hx
        obtain ⟨hle, hb1⟩ := bit_up.mp hx
        have : x - p = 0 := by
          cases hd : x - p with
          | zero => rfl
          | succ m =>
            have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
            simp [Nat.testBit_succ] at hb1'
        omega
      let l := collect h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 560 * j + x < 560 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 560 * l.size ≤ 560 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 560 * (l.size + j) + x - 560 * l.size = 560 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
  intro c hn fr fb
  have hbit_uniq : ∀ x, Bit (Nat.shiftLeft 1 p) x → x = p := by
    intro x hx
    obtain ⟨hle, hb1⟩ := bit_up.mp hx
    have : x - p = 0 := by
      cases hd : x - p with
      | zero => rfl
      | succ m =>
        have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
        simp [Nat.testBit_succ] at hb1'
    omega
  cases hcp : c p with
  | true =>
    exact h1 c hn (fun x hx h => (bit_or.mp h).elim (fr x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp)) fb
  | false =>
    exact h2 c hn fr (fun x hx h => (bit_or.mp h).elim (fb x hx) (fun hp => by rw [hbit_uniq x (by simpa using hp)]; exact hcp))


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 e 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2



set_option maxHeartbeats 0 in
theorem closedAll :
    ClosedState 0 238 (0x200000000000000000000000081001004400000000000000000000000001, 0xd4018000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000010003004000000000000000000000000001, 0xd4418c00000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000003004000000000000000000000000001, 0x4100d4418400000000000000000000000000) :=
  ⟨(br 123
(br 137
(k 8 24 0x528af0f62743f8ad2062d42bca91022f41fcd10c718e4791f2ecb989f2d657c4b4bf25613f1a50b0ab17e5e85e8832061fc5593616c40d7d01f59d7f09b1521f44c89107e18c4183895e40c8b08b12d26c5787b16e1a48f89f17c21c4783d97e264368630632acaf8a296e4ccab862a0616e3f820cab2166385b97a17c610224692622b45e9561ec2ecaf1da18e4c4b29451da2dc9b1a2106458630be2668191a2162fc274558bd29a2a52d49c2dca191f0f62bcc394b2e657c2bcab0fe0feab83da0618c4f8bd2d6a9898840a5a18c4f8672565fc579751d247c9c90317d2ac3687f2ae49c7708f96e11a4f8398ee2a42953304f8ee4883b8c20c26285489f31c2a4af87721c16e5f97a11a17ea793617e3f84d86713e8184890317a93819c772acd3)
(br 128
(k 8 23 0x5b916478b517a27cbb34263c4d8c70b70bd23e2ba3484fa9a5d8a19161369592748c2f89592329a3b83b93b33ca589597e51c9983b8692e653c3d8ab16e16b5249b29a50c1dc41a3e0d2539a62462fc8e84d9434aca50bb2564bc9492723a60ca19392aa5795703d96e30429cd111e18c458971564c4b089da9e11a578a1a9215eb68a797a1823b89193314a29c5b8c726c57c345232da398a18831369585d8b72762f4d336c64c528af29a4ec4d8a2a5e47445836c9b5f4678d324e1b634c57a4651d03)
(k 9 26 0x2eca78a49b64e4b092f2a62dc21ea792315a344b6945136a189da6629e678b385aa862dc5690f18a16cad8cf5cc1a429d4f14a33c4f8b734d872be49c8a9410ee684949953122c6aa96d0a513e2d5752e627699939136216559452fc56c918a728a42ca99331b69689d94321e5786393b15e2dca790f13e2b4a98c519e2fd5704199e1068593324e5ac33c9b0ab29c524ab99b2aa52c9d8bd2d6a78678be43c5f85d96b0ac54d2f09d97626c4ecbf292a186392f2bc554b989389da5ea192321e4ccdb0c50bb19c294cf0bb59c3e92f0cf2f42f57312f18c19d3b252554a184f97e13e16ca48dda7642cb198f5acd34ac8183d8ab1430965b87710e2bc68c48d430bf4ecbb07740c2ad2f0ab296b985dafe1762dcb994b25e50c8191e2069985ec7b17c48cbaab60a527c628bd0772ec19cab17e9585b87689f2343b95311e1a6bf8b515e694439230811222a43b85baa668454ca52fe2acbb0714cc31c9c8d317e59d030bb274830ab16eab81cc4e45f9293263d8b731619c4392b2a65dad60b74e48194b26655453c2d89d2721fc57a8611a4882dd7f2a44ec819336ac2ed9523a10e29c5e93315e958a7abe1822725549998e4ac16ca717c264244a734c4ac5d8831a63b9b68f82fca495650c5486797a12d40cc723e29c4ac96a462864b4b708310b29c9589b20633c204314912065f89693223e5585288922a568a38ee698a38ab2bce9)))
(br 109
(br 128
(k 9 33 0x4ac18e12d0b0ea2ac99a3e2168182587146440c458a526c40c99095122554ba87d2da4544e89b132578255954ec08a1649d04b2944a84a9a226cb709507532a4645b8965e82dc4b23e264d32860bb254558a712e3441c4af08932a4e8225c11a429c40c7f1a24884a87f26417c3fada3826244ca3214a29c59a161a226868895932244bd1190a52bc1d51f0b314e5b85baae21e9d88c92e1325e881a1615eb68ae93a2da42c910af4c442d2b6ac2ac538af07f2cc8a84d32a2f4d318429c4e85e9650b60e4439450a24e49d91f0da254c111612a2f4e914a14e4884b8e212e4c84eb1216ea085b4ae97d28222c76a922dcd70ed40c878a093125626c2497b21e2549c95e1661225e859932514449031ae2954d09da8a6891a11914e4a85f93a14ea183f8c711658c4b94f17e5b847c5b3444ecb694d2ca22c6389544c5245398623e4c8479331221cca691317e45444cb72f447c688971765288f8a513b2dc5e89a08d0ea5e93618e26c574ab12e50c5e91f1ae8185e9312562fc3f96d29242c8f96611f17e4a91327653c524971322f44d85e89a40cd35fc2bc448d24e9612ea4ac979451360d25591916e04ea624a8e20955558906955c50d150ab4744c43a91922a474a295711a30c0929a0d34ed410af31c5984887129412a5f8d71865c497a060841c852b4211e2bc23cbb2f440c5791529a5245e83893a244e915d13b2dc5989b01213a108490693b497957149594a691d15d40c40c590726845787108b254c491930414ab8955292206449a235a2242dc9d4a56908f0b7936515130af2aa274ae91528a43c7f106524438979ae182a5857a0617a618a712e16e35d1b10329625c5d88307f5ecbf16616e2bc8a93b296274418b31228f84e8919323448fada0a54e4b69690da25c5e90f25e8c88d919474234578a2a3246caba5626246c8992b23a47d0b0b317615e5f87f07e224254b713612a47ca734c77)
(br 143
(k 9 27 0x11e1d45598e08d16a264aa8ea5783a9a215e6984494a2f45f811a4498e18e23ced31a2668a8612962fc2bcd30bb1dc34c754ec1d41d4d326620ca70d71491fc9d0af1762a4ab8d713a29c3f9661491d50b176594bf8d30ce20c3b92f2943a9490d321620caf88729c29c5d91d2561c56d11e14e4e85d8d123444d6b0b53045e89f96611a18e538b335c524698b330a3449591d232578388a516a1cc2398517e4acaf91d216ab85982f8d718234469873224594bb13a474959572a41522643a8a70c2638b30ee28e5792d23a2fd4f64c2668c8bf25e44c42cb30bf0bd2bcd30af21c2ecc38e603b15e5dabe2be888608579764685d4a725e5485d9031525fc29d332221f842c8d55d670698b524652cd58ab052448528c223aa78d107f2fc2a48f09c912999110ee11e5787508928a4689d01dc9d1fc4a8af2326b8558d314a2d43d8870ee20ca709185b15e12d4326611aa79192de34c34c7714f44420d6b2ecb7)
(br 137
(k 7 26 0x13b06127627426d034cc4e4871331d450d570fe2344e4af0a693a4e42a52d4a435d27133444204bb15621c4894d4ec5482d8614b45b895982256ab8349655144b52909a262468548b749c2bcb51552864fd1114d40ced05da765143f94d1da35c9491228e0af2a4699452ec8c8b51a220c4d93311230d6f0b742c2fc99929216638858af1dc2ccc692b2522d4578991362fcbd)
(k 9 29 0xbf93929c2ca968752aa5ad4728225a4bcbb09fa5a42c8d93a2ceab8859662c609d4b45fa8ea786b877166a69430a72160830bcb71452d45344114f1dc558a2b922ca5f97310b26c5997a29e50d3b14317e4b4af06b93a29c2a54513628a60a522c629a5d93f23610f53d972aa5ac524bf286584b99391ae4b49193b57450c5d8b70bb2fc2ec6895e4b4558579ae14e0eeab85f9764b4bf8d75842fca18af1491524e8d326c20d3b0bb09d35cc88a713659a2a10229e17e524bb1a4968750bf2744b4d72722445584a89129c4ecae97f15653c6b8a73326856114926c2cc4d040a925a84e8d314a579da2926b93157c4c5571762464e8b317159c59d5d16d68459d4b11b5544554328a4e45154f12d474a0821caf4a45241d4af29659ca79390e2504aa92d44451c454af5f42bca38449a69d85993b29e24e968538b64445ad6f0ce46c48d572527687695f22a22aa1a5e24e87851469a5e14ea78b321e2925f85fa5a51ca1a1621e09125c8797e99a5603e9764e4878bf0ea304408992f43085394f15226c9c9a14b4598a4a560ee6b8a192f25a2fd1d12d60426696ae626229aa1a760a3a5ab29612da654204b5127254b489927225a2044b8c21f42d5310ea4744b54d3b42d650c9c840a9a5e8d73025cc2d4ed1661847f14535a1d46187d11e5f4b88c11525342ed3b23a1da859121ae50c998bf40c2da1943e9da2d43a92b23a4b417e7687d16a5395e8c82bd1517a17e26d2d1162869d8a1b4252c4557d216266a694f132634b89110c99711028a94d2aa4b4998b32761024ecbf1a630c51cbd52453d0f09b50451d390a74744c496a322724482fc9d18e2f4969474ace9))))
(br 117
(br 116
(k 8 28 0xd22d4408a912e20c4589121e5c48889f0ae4ac26d4914930c578d318e224a091923a4e423aa094925a294b390b15e2751f1651165e84c51526628e969892fa25a888b323a4e45291f12d48c10254ab622a2748d10726c1dd190b51862dc574bd42ca70a71062441c84b1121f44685591f29e4dc59a72464a081a55d294504710a7aaa958598a7232524b2ae214a2e848a4626211ea4a2a2aa166a08ab2a4166aaa1e6288589d88b2ca4749c8972dc594bd18651c4f8af1a631d4d)
(k 9 28 0x2be9691b23a20c4b52b2de4ec2ed4916a35c598ab91e1cc8783b56728e4f859d0764453519081a6e8589593750442ca3a7e2962cc819530ee2f4528d12222ed390d710728e35d67216b28c888913e35c5ea521191aeb38b360c2cc5490b1122743f89f0f610c2d8731072ac2f859841a96538d718e1665da3e15b4dc2ad4713a18c4dca7246444398832364cc8e862a320634dc5e90342c27c628b70c2274889660ad465911550af294555471a29585989ca9e5558313320618c839ae2ec2ac2ac4198e35c2acd316627c5d48d0c5184888bb47c0ee6290b28e555311190331068197317a0ae4d8a704608115c5296617a4f89894f2924dc5e91f2329182b8b322c3b5530d71cc13e5d8c50d22cd3310723610eb59a606720e5d84f8af0fe43c479da3188e8870c643d0b22211e2cc23d3b0d32bc5e831a9e41c8896eb392a1361365d88395643c578b710734c2ec6311f2a6198698579362dd3711f21634c8713b14f54d3115332e27c5792923e958858ee16e65c4cd1910e314d704790e618af9330c32f426cd314554cab91110759442d1f1370ab47d0313323e26e85a5a23e8c84da3a1a554c6291f1311cc2bd1935c5d054aca2be5ed2d22a29eae9971863148594d56d2f0af1661fc6390317a4e4a295d14714757c10eb69021c43a9290af48c52881af60665487708f0ee5b899947444bb0ab9124bc9c9110c22cc2244e85dabe51d932ce1d45795547c224d314546423e638b310e41c578b717a6289c90322c5c4989552ca1763ba16182254b285b91222c568912b6095224a508a3444c85d8b713e408629a613a314570c548c35d1f0ee14d2ec5e8d113259c2b48b13a304598910be34c8f95f10685826c9d4452d0990b3304348b51525fc0d51f2162344b4624bb40c4b46109695e6984e8af1162a4b71295a41c4aa8592da704c8a220694b44089916a5a5193b513))
(br 107
(k 9 22 0x25426c628898af12b4bcc70c546c3b89599e55862ace23644c999452861fc44d1f2dc31c26d1b28644cb39553a44bcc109504d98a33c5a8b746c2bd1322c524558c10ee16c8f8c70b71cc31d1321c31c5791b1022dcbf08998e2bc978e91132fc4c8ad22a1364e94714e2265b8cf2ce3052d10107b47c2dd1509d2bc8885b94e1332752d07f23e31c8713f1331fc6388b15e46ced0b714e17e76899a5a444610969d22a4578b523e679662921454bd6324612c255330a4a662bc888ab15c1d4978b390e2ad1b04f33c0c64389b1565f87b12b0a18cf29a8da9211caf8ab2a61565792d22c2548d87f24622c4096e4a8ee488a90fe2f65b896ace0e22488fa661225584a8af5a4be8608af25a4585ba8a2d41dc968a92243b4b3094a22638aa911205132ec464888690cf0ea3a4b518a274608969760b546c87077133204a3a96232204b71110693a45f89d13252d43048a228998628a17613a4a8408ba30d332721ec2f89b1335f44591b0e92929385da6e17e968b598a07f2ec9f92718e4cc838c5139286504ae8a2ac25549f96b13a176999272b647d1309f4042b4e951c204cf09b08b27c438e911a4cc67a2210625a5d9452fa5345a8cf18691a0612216e5791d266464a694529648d0f)
(br 105
(k 9 27 0x13e599da594a297f23e30c304750a90468f65788b08e15e418b3111304c50670ee448399362bcb39632722045b0772442451107747c4588f8925ec4e48330e1369984f2ec2bc4445d9361dc8f8fe2d22a4968ed0ac2542a55550c2ec2f4c523e11c44a5e09220427c558fe0951dcbb11125a998bd08d12a608a907b1b413c3f9165b86291128e2bc19d2d2665348089da3e10e404b725e6385289107b2bc4ccb304898a47c398ed0ae4f92f1474ac5ad4b09513e20cb288716615e2b4c389f64caf96325e5d84f8be26c0bc5d91613e5b85b88b1fcbf05297e11b2fc4394e52c294830a93a414a5fa762768984b92d2dc2fcbd0e917e3f85f8a533c1221cc6387f1132ac20c9729633c254a71d2ba8a2a564a51f1490951028f8b717a4eca591329a978958268992fc1fc7729a52c4ed130b717e5e83494a1cc53d1f1693a4998cf2cd0b09487f59c5154b0c52969685da9226e8a843a5617c9985d8af122574a68a516e17c538ad2924b52f1370bd4bc969554442dc9b9552224b430cc50814bc2f88098e16e44888a668982e85592a1763da3e2326784b4889022524583e92a33c628b294a2641251f15e2f42864b8a72365b97e091133554958ad4b4a490123e15a265153a50712f11b2fc4d91318a19347c9f10b4ec42c42d1f31c1568fa0e25a5785f8b9a262ec838b35ac3a87489f48c59489afa44415e20cc508358c568ab0b6304c788997631ca690b51c2bc6394b13644c4f92f17e438a189f23e2cc11d3714b23e2bd2324e4745fa0226e17e5d91f30e49c244af21615e2fc7f0b4a6e4bcc712f25c17689a9a17e2cc43a0225eb591b28e1674e45492729a405430c144426d1d04f97e1024a8c515e2a4a3a9227244c833b42a48c90733d03)
(k 9 28 0xe926c3d8bf133326a1861a562541daa19551d24ad3b09522c455750bb1d2558c50e948c18a9685d97a66c318832de30c5682b65da5aaa862a5655c5147f29a0d2315290c52aa888a6a022bd1313b08ca765da3e041dbf276ba89d96620c4085d5933b49514351c2cd0b2661fcc181997623209718d4337e2bc4f85f10631442cab12f5ac405271374443987f2fc1ec23d2f1d40ea76955166294279911332fc9191926c266315075f451480852a9a11e4d87524e133514c5147574ad8ada3e1453156b0a54b41768f9331665d4399022ba8884d8c6898a384192d47caa84c93674859c888c50ee26c52a26524294bf0c511c4e4978962664084d955149314ad8bf24e474a5919174104409660912fd0b0c5147574e903b2265cc8889b1662fc8714123a2aa4e4a529a2aa748bd1455244dd5d40457d2330d0321e26642c4acbd0c32ae52430d334bc888b1a3e0c342d3b0f65cc4ccb30b517a49c5b91625e2b66194f0b74c48f9731062ccab15e17e17e5d93f15e22c598b389e398958b524e216998af52c5748e94d0c630cb29732964445792b0b33151b0b315725e274a398629c2cc7715d2eca68af22287883aa62cc6189f29e55ca3a624044b95318e52c9992715e47c959412da186968a6a3228e8a82cc8117a314969115249c885a3a74896898a1e9189994913a49cc785da5a5741249989d29227c5583347ca086296b24e9782ecbf41cbe92322251c7694d40ccf)))))),
(br 103
(br 142
(br 159
(k 9 22 0xad9660b10b128427cd94dc578b517e17e8184c8fa1426d83ea9e0d94844dc992cc27c2bca11645bc5f90630a4dcb95e421646cbb8bcaa25ec9a92314f2dcb30bca9e6d8919374944e455d7915e2846588b1a6495031034cd3d06cb82356a69592825bc999514ac2cc9b89e91656c20d3313d30cc392705faf29284553d2ca3944892d29a4949b0b512a49c4d94f24a2845e9961722062cd591a4544a7a562e2332c28bd24227a8a8bea6a4b4a89653645958916530a9ca862826ccac86984fa1613272b0a16a2ca5fa6a216504a19751a424e4fa4a13e458459414ac56c5790b366598c28a117a2c4498b2a6a34cdb0b92f24e46caa212e36634a7a07d1c44f4a78b7564b49350878d60d6459322bc1a4970974cc1f42c8691549513514a104398910ba1443e85a8a142c308db0971645646913561c9986d9a616a92ae28f82ec6184195e589332d20b72646189315e48c6992b0ca2d4418b33342a20a4618b33341284d1c42c4970831644e4b29593526442c8bb2fc16495a4213510aad8a516a2cc4ad2103bae6c384ca9e0a64cc9b09b2665f89995740cb9169282534505590b14841c45c96a34a1a3954114122cc49432e2644284264b133243c669695e4269a51414b42f4d9072ab25c44aaca4841664ac994f4166a786c9362fc2a86b12e6d4a5169162308a091f1329a86c9415341963289b0ee53c2f4bf26e46c614d927a9989a8a098713e56c4888b42c13d3d1062b68693b2e649c4dd2b1374ccc30a519a214509651b62d2868910b21b4588589ca5c44ad3d494e9)
(br 135
(k 8 25 0xa18b49322f4c48ca9b25645ed8710b27c4d49e9b62424f53913d3a45c4c895930a2f67da3e5649ca865ecb89950ce1b6ab91b13d4ec6189f2d212ab094d2a25944c91f5e44d49b91b4cc286c28c2a6e4f55b14313561c2cc8b29a545191511b649cb19232862bcb095b29a9285389393332cb498327248ca5893ae64eca6892ab621c25cbf0ee57c4ed7713d55c5645f9612464d450965316c3a0631650c1ad4b19a16459852942286a889bad22ee4dd5b24626a9288ca3e15113250d194ec564265793a440cb12422ca3489b8e9534e5)
(br 143
(k 7 18 0x5aaa2264729691d21b9370b54cc3a535055d2b2661b9b21ca3650b065d510dd190db2e4122998bd13458c8b15709a4cc5a8fb11636c488954e413ecb9332762ae5e9352a257c4a94f49c13553d3923225ca885f9a62764d5331334ac4e44cd3555c4e445aca0455450b1511a692895ab23eca51851662fc6686d8d2172868a8a3258c2dd9122a3644cca09d21d27d899a4a21a4cc245715644cc2e5514f4bb)
(br 147
(k 8 20 0xa72445c8850589ca10a6d88c97a27c16c8196612e29cb513613e4ac8a89ca865948c88caa261c2cce31064947f15ecb89513709115e658cb9064cc27d250cb22c42c729152a2494b309714365c9b15918626c669211164d45e8458fe718ac8b9266494749b613e53c7197b61c95a2a282cb9651c65a4d688b2f2544998c31b230e9285e26650d0312111625c5a8589ca494b29352a226653d0329c2429ba721431f4534b12565b4b495127257cba8a329632ec58c2a6e16453cb31d28c8c61514ac53d1914f26c5c8a197a09a7486b24226e464c3119206c384d9af4cc6ad3509aa562cd2515f26627290845296594a892526a24a8194e12a3a43e8bd16640c40d2558ca5)
(k 9 25 0x9914e13616a4c8b92862c4970db13221c5a8e61365992d12116c4f885a968d94b13e264928a589924a59845a8627a8c8972664347d85987d3a49684caf2186365650b52dc1a41a5212c4232348bd1d24ab0210a1f4b7957296264488b51ca9c8539650348ea588959424d45951907d3642fc434b14942848507312225c459332e44d11b1b648434cb715f28c46ce90489a6ac8698fb1b22545a92552c8c8a5a161422cc8d9394b42cab796925ca18748c2a422c44a8971722c68694309b36c6ca662322e44f5612be4b4a1a6a318c792b1724844f8b721a1ac1dda303f61c4385f96a0fe5988b14d1cc9a88595f1a62be959352ca296bb896a9a7d8a58a59ca55c4b8a5a6a53830c8b50c52d252940956151b34a42c6985e899aee7296512227a5a8859721a66d8b2a6a12ea184ba4a46446474a5a2860a63998611b4d4d92ec26e12a3a59717e334ec895b224f46da3610ecf84e5972365443f831ad258d0311b05b2bd6f0875ec0aa8183f0f642c4c83d9f617e8d89514e4dc4d88355c46c18d0d2de36cb711b4ac5096a5a46333e46c6685b11b1fcbdb2e4dc5b85383957730e55d432462dc8d95e32e4d44d0bba864588193211b65ce913728cb98c395b2ca3344c8950c67da9616627c4d90b26e3a45e91b0e94ac589b20fe1cd3307710e1065389a9b24cc284550553ec5b87d97a2567484c9c626c3645b9460aa9b89c92d26ab98a8a3617e5cc2a91b2c63a50d08b10629c4d8871462cc3e8bc9d224646c99394a51352462cc968919d2494af8ab9514ec458cb17742c21c9286114657c4582f21a2842987761c4f51b1232dc4cc8d8db4dc4dc749433ec48cd92ed4f)))))
(br 147
(br 138
(k 9 27 0x185485210dc3952d12b63c51b665b4b2895aa216a369411212544ac4aa6a0d2a48e31362bc6910a274ac8c30911492a2aca865e45189f16e24a35aa492129e28c394b72a27484a96a16a9a89a9b20a65c8c61ca268484694a42744b94313628c5a8b914f27c8f1490632bcbd07489f53c3588f17a286909794fc0d27496d3165e4a194129e41c87af616a2bc2bd6b2f216c4c8b721626ca090f0e916a5044da4a0d290840959216a789d0672c44ad1b12b28cb31251c61c613a339251a62d5430b15b45ac4ed591d22649693527e5452b36c136958a78e92cc42c8524236c1f49f12e246518439212bc504d909b17c2744a8af264d78564b12864784396e29e5e84793512a36c4c8b715e2f4e30b741c274518b71b22684886191e1f46d88512a1225e97912b24a6c88596b284630749ca41c9a883a92948488c34cc27c4a88f12241c4e9511324a4b51fc26a50585256544a494f0971ec718b91661b6af88f0ba966b983a4485595ac5044d1412e4a495111e4184794634d1f07294b4944fce90e94d45e892a42196b08a19c65ec28e5785aa9646c9d84306338cbd8975244944f8bd26a48450ce31fc2d27497b26a3645a90f17a484c30b934c0ce43c9f15e5ed0704f8ca2bc14cb936d87)
(br 146
(k 9 23 0x618718832e65c89599a1a65788f08b2cc4fc95a6e292878a69411215249f8459d227e5c94f26618b1694fd6f27c6d8b4a3e27e4c84d86d1b650c2caca23e6c88f966348a49651321ec4dcc33121b24089d4d42cca494f1492445b88f16a0f45389d2fa5e44c92d1494d4b09ca28c34c5189f2e4a18b10e52648b09f52451c57a7636c4fd4f0af1727189a9471c6a585a99613e364a48cb5dc2d6668d92c652c718cb59411e458db1ec2bc598669b22645b82c8aa38c6996518a0db4fc909721e8478b116a2cc538e324427c2c4e911f484a50e528632c50d3f1b25d48f872ae613e8398327652c53ce316b36c36cb5aca1c6598d2c38748164e926e4f8959661d2285350530fa41c4d93226e908a8b1a29ec1890895966a186c921090a6e4faf21735bcaf94352410290a8e166484e30e92929985894d19a2bea483195e2dc658a496a1d290961394314a4aca0d216acb8e90fa264db1fc57cb593311e60cbc947185394a69654645442caa191657c598afa561652922e44892b30645a9e29e2d8358b33645a5330b536c3d8998db32c50d3b0cb48503)
(br 154
(k 8 23 0x1374aca52cc579291944199112b17c508959d21963e85a8b90ea17cb287d2524ac410a3a5617857d4127e14aab95147c1068f8d92e65943d83f25216c6d94b10b4dd4f1511970dc9492b52458d33074a9e5041053913a26e948d91292d42847b095594998991fc6c43e83281fac228d371424b4909860d93346194726625c65a0610625225a66942254284b709f3a4a084a8359d26284897a2065c8ba9961372563588330d0710b0953145a8bd0222dc578b92521ec6194e2d265c61818c954e49489d1727183351f0d9142264b30db0c65792112132c2cce30b90832be504a496a8385acb929c61cb70d92722d44c92a0753349c83a9722745398a1212849b8c530c1744c96d0992e45384d1b216e4a8c53a453)
(k 9 24 0x2c48b1362746585898a63c1b5491422f6b58cfa9e07e998a716b2bc5ed290c2a0e36c4197b23e23ca19612d461829d851374e4a505aaf653c538c52922bd190871862f658a0616225c38cc313a104578710b25e45249f1422325396105391e4c8d294a4882994f4fc2c494895a0e4e44b9430c51641429485789225c31459334b08599b20b24e84e9d20ea0ea9597213f30a9b851c8b29e2cd2b12b50c3156516b186728748a1a569089592117258c74a66999971b24e4a39292c65bcb2859ac250cb50b52565ec90822ac25243e96541cc596d1a41c6458b536c524959d12caa08bd0912d652c6c8a316a63c50d3f14327660c7494b2d60ca5a53f29e28d370e329ebd847a4216a1869085ea928385e89ba7e3e825ccb36d8709f89f09fad65996d16f524998bd4dc26d430bd62c4dce32360ea5194b074a86bd8cb9b608f38c295974842a232d3728653c2f4a8a664845b59715f51d2b0b712b22c5e9410b14845785ead22d44853912b36494845a92838fe282133644ac8974ac3154913311ea1983061a564cd2114f2cc6d93f40c5ac2c45456b256628db12e274236a496f25636ca89752d41d5650a8a5660cd894a256a58529d28ca9a0a70da959850e53a45ec2442da561228c9792c41669593e12b244cd14318a2cca893a18629c4faae2dc22d6f1c65e4b293930e1ecc2859244ab92913246c394b31865784a8a5a321ca7497a2a25bc858e928c3a44a54f08b4dc21c57a566d8958a79732ea30c5084551c9d96315141c5994340c25450c9592255c619c91322f281a8228e256bda7e32a2a2599a53652d))))
(br 157
(br 102
(k 9 27 0xd21ec928772364fc4e47d90f0fb6249994f23e41d351215dc5454116214a24a4e4a0a1a5d44e4750bf1692942b97910a564588591b24a49e9394842cc2b8a51792c4e508b08b4843696a0ea484b926a5b8578d99771c52b05a8b92865b8d990d39450d252e24d4db12d282434c49792b226a9c8b527a1ecb681ece550c50cd914a4a86192323649450d3540c151174a11b24f8b085f9074b44d51f2665045052114f53447cfb11f4fc43d4311b2424b49b8aba9e38c2ed0714f4cd0d032a529e8a889725a9589f8b4a5681a165242445d52b15d5cca19612422ea65d3f12551c22c4f88f2944ac5b85310e2de4b94726e50ce51374f43945288f93e4dc47c9b949434574711322e49e97e0c351c1763ba6e4cc7d8b71729a895a066985191671a361cc4f95b2a2166919691a63ecb196f2569b89326605fa663ba7e08b1dcaf0b343c17e2b8a32542fc495492b28189f92323c56c43d3727e4949aa3e1331861865894f11e3b90316a28c5fa8e2924ac928919a616c51857aae46c52d3d23e43c4a85089d0a23a45c89314a28c4aa6a0f61ac5f8a51722c54721c0ee998af1ca28c4a93d26a5b886845a5a25a819352d24949492b41cc5)
(br 97
(k 8 30 0x15d56cb89211d249423cc52a22cc9a8929160fb4ad370972b24dd6327a0973ec9e97b1cc21a6991561c2e67d93d52ca185886155c27ca305ecd316a9596311e4e425d0d26e39451957296a38858aba968c84b8f62ec4dc5994b0ce28c2795712e34c9fa36106122484ac8b121a7d8cb1ca22c314b326a25aa394b27a46cc3919146578a38e537652cada662664f447859ab65ed0313523219c5797b28e25c2cc871462c4ac9390d24cc8d89ea4226a50c71149574464e527e40d0f0672ae4e4b78bd13a1ccbd94b2662e42784395e2cc4f9c626a14613e4e97e20c7d8bca1e26aa4886a6e20692874aba26a8a92910b4ad07)
(br 87
(k 8 22 0x30e7d8a8a5613eab8aba9e4f4969ca40c8a8b52b661ca79575dc1b24ba4a1a65d84b8d35ac3950712a1072f68f957162a188389f15121c4b8991a65bc9e91b4d434c1a4712861eca493d16241c495774a441c9a96127a46cbb8b143c09f4d48720e2f43b85a93a1669e8950bd2ec7486d97212e4c83ea522969282a96234d190b110d1a48a97512127a4549a8952d42c438a4a24a69a8e0ee10e2443ece91b234c9f0c22545188b1322c4a515708712a2a94721e28e5a9250728aa40c92a9610e3a49289596a5d45d0694f41f64ac389495dc9e8e30be2f49a90d2062cc3714b24a53c9e84f97767c099910e643c7714728c244a487d14725438cbd1073ec3ec3f2522948696207d8eebb8b316a38c9e9571462b847d4746c154bd8e91464f48383f21a525413142465891f22a34cab88f8ae22a22c3ba1e1725e84951f4fc2469fa821c68d886a0e4d4b7)
(k 9 32 0x1b4908d313f2dc16e9094d13e52422cd31a41b44fc693144855b0b728e11650ccb8912ae589412ee25c4f907575b71164dc3e8990d620c5989313e13c3d86715b5dca890728e46cab89992e50c3883896a3150d0fb1662843989f11652c48c912f409f10f1445327e2f4488991a651db313d25d3509293e5dca083913742c8389a8aa17e36c4589743453c6d9622165997611646c5dcd321a25cad8b72ae50c34ca4a6e1a648cfb11f2fc17e8aa1e23e858a4a0e12243c438d9272524598a116a4944c8db2969a85a8774858712b09f4d425d1b2464845889e9a61662d4c540c16e9989118a5d4a898729642c8d9c613518a4f9512fa5b4368b711e56427c6da1a13a9e86286d2c453c5f8b72f44b85e93226a4cd254644b440c9f8552c45e9210b739420c126958bd21a23cfb34c0c25b8ca9a62e45e88198a99827e8696e5a85a8b11752dc25cfb6244ac728fb2424345a93317e1dc598e312a4f8868a693e3881745512a28c274c50e29a89f93523e4cc83881286172818b71354644d5292561b296850c6943525059a4a51cb69332c224aa188da9e1a6cd9571251a62e4a595113e585770b512a86869a560ac7185ba0e1a65184f8e208b26ac49771a67daba0d62745086128e46c3988b09f2ec428b114734c27c8396a28e6c83892e18a1c5431351a64346ca6e1dc7d09526441c4d4a31765bc478b324250c4b87da1e46c7193723e26a4a54f16d2b24fcc693529a46c90a1a27e2d52b13525a50c95a062b22b69693311f4848d88fa9e1ca94883a862de9594b12938c2fcd305540d5d42ca5))))
(br 102
(br 177
(k 9 28 0x11f07d84da6e5daae12a5249285b2b652c8daee07b26c348c313c46d8712609f2e50f1410554d4af0b323e294c50d3a7e0934fc57a3e6985d89315ea383d8be9664d45c8a528e22c2949309314c4d0fb1663185089b23c26e23d8513265cb08a30d65cc7d86521e1163ecaf0991b6484b512126a7189b8a52c428e7d8c624a15e298910ea394458db26c1f69094d27a4d50b13723e2c4348db2de18c8594946c42cb295d2a25246989b1324d43ec8f899434b925c4cc8790b10b47c9ea5248c9b8e34d41589f1ca2cca792d2e24a447872a460e4a486d8e52424d89ca7e246bd86908b29e4947d93f2f648c4949f31451c878c634c8584d49516623c9c94f25236d4310b14f27a1956513e23c5948597618a718a313d2e4314b30e52c51f21c3a436c1dce524a0eead91e282a184d8d643c2426d9b728e5ecfb1652e64f4aea3e1f643d0b03a4951ca584208771a485ae2272172228409d29a8458851722c47d8b531427ea09571f650c4950f2ccb716f15f22cc395714652c61d5113e42c628c39a613e435330272dead8909331dc5343b9472465ec5a9332dc2e43e8990692164a84c8b923e3149f09949450c4aa921362684587716e2bc438691326994d13c8782bc8b0fa524294a112226c2ec9f18a42c22cb124a16e23c9939409ebb9491721dcad8d318642c92a7a2b294a0e10e43c8d8a1a4203e47890a5a42d03)
(br 182
(k 9 29 0x13529224643cfb55ca086daee56c47d2111f27a53d0b25a0a53a4595391327290306284d8c55dca8a9e34c858cb9f622ca0a560fa1dc4b535282484458fb24686857d412b64f49711f25a08da3e4b47711f27d5712d40c2183983e0ee2796f14f28c55c7f11f0fe13cababe272698bb8a525c87a662666184e89715e53c968e52ee23e458d326640cafa861ca25421c4595e23c5f8b912b28c8681dd3521a5d869a661ca87895a860d31063ba0621e4f49989525c1dc8693d26a56c7d9892ca1ec4793917643c818b11fc94a8e2a21413a447d591324e50d0bb5245c88d9665d45254d27a08460452a6a53c2ec9aa5a242b592305292e654a79412d628ca48b94ac5952912d2f22a2868391b226a4886549a97e2cca792334a4e89ab0a25627d4d0b32429e84e8d91942969a97221a58869a922ae27c9990f296b294d3a4149230924e4484a50ca1549694f072544858610fa1644c84c936162a4935394370999762e41a4552ea28c388851352cc4b9b60772c4529351862664f92925628c5c851966186878a49f630e14a488591721b4519293265bc8b3141dc4d85114228c4c8b314a314950869622e29583986b2565f84da4213c9485fa6a13e5c830c8b23c23c950b136c3b8588b91b22044a9770e227c279290fe598bb896a161b24d94d0ba4d4619762b80dc22d352cc5349f23e10a4d52d0d34842461b99526a728599211fc2e4bb1571664a88f94923c9484c89f1f65288d96f0e54b43f9571f62e4948d9246b285985c9766d8a489498650d0f21d370a50bb26c136969392546286c95e5944d53d05798651838a9e1864c84849f2e4255490c52ca588528b2869564315391325241a4b913907a58a1a13a2944d4c32965255d08b0f621cae89b151204184b11327284289f2421a43893d272524488950952ec8784e89b14a728b92fc256628a50d6704ae89e9866bc86949286624bc862a5a1766c93540d07)
(br 167
(k 9 30 0xdd9024345655124a2a2495752ca5cc1cd1b12b52c4ad3513521a46d0b10b27e9e89a9b62369ba1a918b3544c497d2964cc2bd711375244dc869ca4a48f89ba1609ba3667cb498a36c96a9a2ae534b290b4f4315252ba2663ec4dd0b4d43188faf602a95eab840946364ae851a161029a8631165045451b4ac5708b12b5442049b2ca256ae97313f3642ed9711f2bc314b8a3623ec48a687f23e4f50b33e2f642d8726a2662e4bd8a515e5cca592b1333ec589892822643d9372160c52bc6d89925a8d8419331893ec2652d26d571dc2460ee9590b55c9692511e8185a5370fe36ea48a8a8236ea59892ba4e4858d909b8fe9589ba5a2360f8b2a4626ec983faf647c4b58715e67c9aabe2660e28d8630fe5bc5a92b14638c5f88312a2bc5cd0351c47c2cc9ea3626e4a88d9f62165452b14b1fc2bca58bb3129285bd2b4b42bcdb04aa3e2ae95a6a2362ec3f88faa24b4928af61c2caa89892ba46d2312b40c544818c551c870af1763ec8587b0e62568189aa962ae4ac85ae221624ac3abaa18968bb12d4cc5185ed5b1ca2d84fa4a5243f95f099133435230e922c22c57a9615f48c5652d40c4cd2912942d0713909297617628c9b0bb22c48caf13f1a45ecfb4345994b0fb5c44d50b2521328d82c48f1321164d8b310627e9b847d69494948b526a15e7d834ae26d82c4bb1362cc5191f13f20ca588b2161168d8458992bc46cbf0e90752c465394b7)
(k 9 30 0x10709f96f286a489fa6614a9087b0b942c4e9512723641b2908e2266728628fb1642d44ad336444ac9f9372a24e4a198620e2945aa522a24cc48d913a44fc1f6c29334ac6455b1233a4948c32066541f571362daa9a5041ca949495e48f99f47c958e31d262cda9731735dc4e55f2de52c99899aae2aea48e50870d2a397121e256838a1a0611634d211515e442c9c97921e41cc31494a55d1376a44fcbc90f2de4ccc389131a394525230da254289412ea2656116f07517e36c588b332a5e4619491775745b83aa3e9f94113a15e47c61971544a3845a0e43c12a95a6612a3982ccc528e214b895d12a91843895a0e5c48793340c23e5b95b0c61fc4d90b18a1443a9235953d0858a52d49c9411c6054d683a8af3943d8528710f6168508e5069294b10a096b31a61c6d51f1d4b790338a30a9084d1c61ecd68c302a42842ca8a7e5c471890ab65857d1471374fc74af22424e895040afa5e41d45453923e28cbcb0a294618e520662848ce523e4fc5d13f21647c256a8a6e40ca389ba465e4b0aea0734fcb590726e5cc8195b3223a42cb2a20e47d4913723e2bcad8c309925c4dd47292b2a1a20e1369b947083ab6bc8871372dc4fd2313f40c3949f97b2ba51c839212064ad3313f296484ae88b2ae4cca0850a568589f94b6442744c8311b21f4a69210ea116488e558436c9b9034f52d))))
(br 97
(k 9 30 0xa68872425852b2724f4868b0933116544a395d644a48aea521069e8692d65a4a090d2de4cca594717d6a42febb93d3222948b1a92fd2b2729f885aca13f4acab9511c65cc2fa5a2a222c86a3227e28e86ab629a2ae4b4998349d21969ea565944ad0d1b72cc2ecfb12d08b4f4999752ca544a197917a4353f0a6a56294c98e32ae2a27292e1b721a69a429b83b94723211696b0e16117d64451a565d4b995d2f25944ac598e5326a49410a34b4b689fa7a61c71a2a1494dc5950d27a454398fb2422bcbe8b329c27a2fd3f2965249991931648503137286534598851423ec5e93f2421f68a89fa7a4e481a1e095a42434d314740c40d3917625a3148aa6621aa190f096ade4853712161c5f4c3a52206315190bd206464a4862a5a4a53d10357451c9b933595070908dea6a4e53709e5fca695d31e5cc7188d9214346997b1614fc6594310d18a32c4593542c4dd65062a6e434a695d1465cc719572924f890a5230e5989b89b2a216c5993f1965cca18d3394524a1a2a1365847193d1669284b843a5226a909151372c44dd870e351c4f89b9493942cc65d210fa27ca5a4a0be338a30bd0d22c44396513e28ca743c0ee9b83d27a28cdd9af28e34cad98b21e2424f89ba8699886892a1e818869431431a622d212ba21a9295112d40c5a84590f3145d49f0e261c8592941d63)
(br 92
(k 9 29 0x4f48b2ca0959166c8730da6c4a497b2ae5895b0bd4cc0c64e8bd30a2cc3888b18a5d46ca0627a4288588aa7a294bb0b129a22c4293d149494599032bc2cc4f492a069a88f88192223e5d895a36214bf04d8b1274348990e21ec2086d10a22c57a1a14d24a47c5f95b26e5753f22a4d45789197a51c4551b1b32369584ea1a13a999d217940c9f8c528e4dc838b31f647c8592b22a53440c85a7a4cc21cbb15e434b511908b15e2ecb50b51542d5030b65ec1dd3312b26a40c3494d55c55c9b1572665b8c38734dcdb13f256197615215342c9491a4c697915d544528a1b0e0b1485471434e4525412b64dc16a6da661495d44fa3e1b45345297546427c1a4858b126634ca093714e90ada2565249998a2a24dca390f0d35741d4d92b64cc5389912e2143d9412f42466d951133465651d31334aca39212f28182d53f27243ca789f8b547c9185aa661ec30ab99b62eeae89995b50436c4651f21624662aca9e89c8528b508f8d242c358ea2f41a54728290883a0625648d5115130e74829d2132a16a35ab60af26e274ab8ea5885a8da11656c5393708547d6512b1874dd1918a868584a4a7e2ccbd96f2c62ec7182fd3f0b32ed8721e1ec4ad0b2822568394b0b151c34c6da7a0b74fc6da662464cc9090725651c43d430ee242a08a492e34c6945559)
(k 8 24 0x8392348ca08fb27263c3f2921f69f850a4a20e9a85ba522728f8505230b251881a7a2ae2e8a183f16e4a4628fb29a4549c93d12931e5eca4a0e47cb101faae40cb78918c529d2b0b525a438274db25252ca68510ba4d44d49514d2eecd83a97a29436c7b03e90e2d4458959f62725658720623e8393e27e9e82d8348e512d2549287d28440d791230e45e8bea32588aa0ee4644548718913e2567d92924a4d436d1f14a1eca119f17448d0315941c48ca0a7a136518262962dc8388f9353ec9283314e57ce9095834a46ac9492c64a4b48a1a722f68f8e951c4a48195f14a4c82444d9f65a4748a312352c8c93916e21a6d8a58b757c52c9194e2ae3ed2d053b2e81895a8e8d84192312b3ec50d8713f47c5384f5574d446d4716e41cd9)))))))
(br 131
(br 137
(br 114
(k 7 22 0x1890bb2fc5588119a272a896924a07b1c5191893044885d93a15e594cb33654c3e976594578cd26e17a5092511658c2ed5118252c938910c532c4849d27c2720a4c393b2f24b4a8976494628b52c44850b11926453c25a45a964ecb489913949c4e55329a25c9289ca8e1769b84dd2d63c4952113929e4dc9288d1328b9c616a574e9)
(k 9 29 0x42c16e859592d22ac4a8991d613ecb8af30609f1555e4a698330e50cc4a16157504529612ea554b28bc932ad94f4b456d3b1413644b56f4fc5bce32da0c33642ac9b10e0ea5b83aaf2274b2aba2ba42c71927464575470afaba5f4a394d1721fc578b52a625cb594127652d3d1555444e42fd410c530c51cb592d2be28c55aa249c32c9f13d2aa2c49304f98656d4d18717e758aa8b509b30cd90c3196ae85e8c30870c527c658bd17236496a7e55c3996f14685a562d209956c504664c52e4518eb2d632e9385f95f52c56d53276574968e327c9e8579b246525023ca097aae89f18a5949295110e49c5acaf48c1d6a890b4a4274529b21f4408a10951a4398a313a2bc5586d2d4ac92d0b25a42d4e904e8fe0d23ac5594b23d5d17927c4e4bf0b51969484e4bd5342f4b908102196aae99a17613e2f4668b52f23649b8ab27a4b493a7e16e49caf1572fcc31552825349e8c499a164348af17e284b4a4a0c321638d551761d45a82dccb51c9693d14a12b2d4cd0b50bb28458a720a130c3a89210a5c85c9752f4194574cd3a449cbca4a27a0faa08afaaa624a98eb17a56496865ad638c46865ada0d2334c308f07f2dc718b9186ae9b245a4218a0b94fcbf2ea5b48c9230bb4e427e6297b2b618a749252322e4b4a9a2324dcc31824ac484484bf55c27e5d862aca2f65b8409866247492113252d2d13729e23c58d391262ac5f840aae1fc92a5213f314bd95f23258cab8cd8ab2bc6094b5bc2fc4fc9287b2d622c4a8ab3425d4b698731a24cab96f484a99191824ac9b8948bb51c9709499a51ceb0c317650c908aa8a698aa397a252272968bf2be25ca18c327e52d5d08f1d616c2d45289310e5d85da6e48c4946b07f20c2f85788330c4942dd3f25cd90bb08753c9085f12323ca994738d17))
(br 117
(br 94
(k 8 25 0x5915eac8458af5242549f1595a42557511552c102a49392fc4f54d14d0ea1ac658ad10608a5f9811022344887d032588588b50a11264d469a2a1f45293209e9b51548a87d0b22944526a2344d94e13e5792a2a86511a30c998850d32868a9912c22aa3e8bb08214430871124c093514a90834c5521a2044853d31a2444c98922a1f4c08a525a132cc8b742c4544fd1f0912fc588a703150ca7890a1a1491d48511f4e4a689fa6613f4853d12128429ca52e42542552d2ea45c9591f10212a588b524e4cc1f4154814d45c8a53a4256aa8b510b49c8a85aaa64ccae85792e57ca790f12b1fc50c951a547c4fc9997640c57c5b88345c1143f8c3a4e5381d41c5552ea3e8b695a20453939162234294650b721422c95484d9)
(br 129
(k 8 35 0x27cbf26a254438a329e43c608cb4641c52b13308ca6615c3d9391162d4a78c11865545511e21c9594e2662749b0c35eca195f13f33e4d4c394f12e57c878a11162544389b19628c6314348429d4712b23417e9994719a3f8539212bc4ec4588f2be2d4a488728253c3f93f19613a1fd2b29a43c2d42fd51256a189f9562e432ccd2420fea3855986186469620b12ad170af24c18c4657714a284578ab3164ec2fc7111a26c2797b29253c2e887146334c496949427d252fcbd96d12a1ecaf9392b22c43b8a715e21c9e87f133464a789f8b52ac464c112615661892ae62342ad1709daa24b85593d2be4fca895555c4950f13551c26d2115d14e5949f94f11a50460a860fa19a9292132cbb14d24a3a4969432aa9384c8c3127494494bb27214e95858a42186ba89589f22c5749506728cd9)
(br 134
(k 9 27 0x464ad86191917e5d94b29e2643289092a28eba87f0a524c2bea189f2965394110a32a29d2b12b2d44b4464bb4d42c44d4bb45c5a45d8e91720caa89492a652cbc94d5941725d8bf1329284b8969761762dc4c88d304b794f0e23a4478c79a611e4994d0bb4841725d8e92769f86584f84f9325f91724a05c4644127e53c128771690812fccd08117e4fca788f60c2fcb508c93e5c83b9d21d23687484d8d24a8928d34849d09f29e6044084e9323a49c9410815e44b88ca92534909629981fd3917e2b21c8cd11626a4e83f866a6a4aca083fab23a5511411811fcaca7e0f6335430c12342fc66a42126388a188524a1fc9993f1565543b8cb1822fc579a68f93f10a5e46953b2d62ec5447d0994d44fc8b0bf51c23ca711950d2d16a53c2a29fa3e2b234d5505faa27488fad213e464b911f1192fd490cd55ca6834d5126a534a48bb119304a196f2ae53c5c8e928e4fc618cd4cc1949d8b526a55c99953182a088c92e1865544b95f2a647ca595d28e2ec3a8cd1412fc1a52d14e4cc4fc954850b)
(br 139
(k 7 24 0x15f23c8f9550fa2844386d126254b685f13f29e51c949492724ccbb08f30c5b44e55f25a5584e48d1dc30c74a3217616e5598212e19a30c5c9562dc3345b92a55474a6a08f2dc5d8af0ee4d44d4c12aa30c508b629695852c568b619a4b8c31ac4d427c8c9864182accd16d4cc4193614e13347c8c85d0d6364aa87f1dc408b110e2326184fc8723e608c098b2324e44a5552dcd3)
(br 144
(k 9 28 0xb11a623e5c88f10e3225b88fa4e2ac858c315f21ea99162ec524bf0cb2bc162458b9126504ad94923e30a949251b225247c5c88f5645d8bf2669f8498732161166594b2b62ec5f85fa6631807cc31562849e84f23e1566991508b42c22c6315e19a3f8050b732c27a61962116438458d31cc5d8bf5ec1b2618529625048a9252662ec5d15919a3a44693329230c9485d12632c8a83a8952c432cbb1b55d2824d48a8a30fa25caf90f23e1fc2945d825c1b27e20c47986bd88a8c30cd1f43a87f0c421c8b0bf49430d490bb3642ac1cc6ca664a8478c30732fca3949176538bb96d0fe2ac538951152ec8d09532c34c930cb174334ad024a2a294968479a90a10f4691b25890211e24a554508950a130c93a7e20c1fc9714e0ab2ed1f15319a8789288591629c3f91f29422caf1dc2942dca984ea6a9284e94e2524585daaa14a588ab10a0b94d44d853a5a26a928b72fc5049aa2a0b92746caea2663649a86b1d228c458cd14a4a456835a16524aa92b1421b25389f976332879861d23649513513f2dc4d8ab2bc9f0b71a6142658951762fc668459864cd39)
(k 8 26 0xaf0990691329a9390cb24c489591d2162a496b0b7334951512324b82c9b227e2aa589a61625c8669760cd47cab0858a70d622c5b8812b22c4498a11d2364952944fcc311e1294ec9697e5d866a3e2a27494f11f1d2859271553044ccb70cd32c578658bf52c32c7f0cb22c4987494b29c08452aea1332e474a2a2766189d2166546c9793349c8ae8e94a4a089a97e53458885ab2135254bf94d4ec4a54929657c5245ba4e2f66bc7495b5544a4b29861b2b08bc92924e564a78e92aa0fa5da5a9f8a593f2ea19a938c12f236462d4d16256450915292182aaaa62fe3a48f8951b22bc4d4cb04e97e2351506b49c32c9316217e538568af14b3047f08726c2965f81f08a97ea8abe2661365f8b69593e0cc94125a6bd812ee53ca58a5a4e54c4d53309d28c5352b14b1b2c585daaa2846451f11f0feba85da922768a84ea3229c9f3064f525))))))
(br 147
(br 113
(k 7 27 0x4c8bd96e174468ad18a132588ab53ce532a5a45193324246494890b0e162a482b8b113215ea48592324cc5b94b2f428ca5099a426c8578a72f6524910a726a5c84593525225ccd0a58b1394568b715623c94855159244a69491b229a6692d14a28c5caf211e3945b89949419c4b8570ee5948595326a21c658a71822dcba93b2fe2bcc3)
(k 9 29 0x6923c1f91914a27e9484f2c49692508f4cca8825d3f3642059108f2741625eaa605725c5255140c0d640cb521c36423d214e4365650874d40fc43a561034fc9585b2a64d47498a0ae21cb28530d6bf88194e13a304ab97b16a28c28d3509aa165e4b99253342d48315925c545030e96aca98818a34cc2d4cc9b22fe5e8b1a922b2878a709713a43c4590b2aa9093e16a4d4364bd14e4648f89a8bd31418c950951b2b28154bd5542f54313f266ac82d4d945426e1595552142c8793b23261822d210b93348c8ab4944d466a5a17a3344a98223e304254cd24a53c6290e18a4e422c4d90f56429aa799a19a998a794a2f69692522a16a4b89c97a14a8c9ca5b82c45e9164544fcc515a4a4318a311f3646196b0f64ac53903136578a5814c9115e42c8f89713529c9f14b13e4584f8af14e5349997526a25c52c810b15e49c8fa12b42c9b0af2724644acd912e57ca694906926c3593364426cb714b2725e8c325207d5045e8a114136443d5f2462669a8aaa7222c5a5291555352107d12a2aa578b71334e44c9ca1625b414e6ca4281825c991152822bce50e5314285491022525888b26611f5552b133534274b714d2f442c958bd30c2dc588710ba2ac4a49b939284a69331333945ea4216229c22c8715e2f52d062933254438969622f5035642429f9512162165a4c509a47c4a8e512109a998a6ada15e2ad3514f29a9c94904ba162c46c86e1ca0ca9089f2dc49440cd918c534a78b54a42bd2d334cb1550a511e618b92ca2069284794e30442d2d05391e62852a5210e9a91508b09129d1f08f2644e4a58b12465e8958c69623a4928cd1b223d6f10b15632cb708722a5788f866922282909252464e4539190b1314e5023d2116ec78cb2fe4d45592b0bd54ca194b4ccd3))
(br 102
(br 157
(k 7 25 0x4e50d26aa8943116564b097515e272b19372ae52c6189a97914a21a349b12b60c530d5727e2c43153315b42c42c990af3652d09aa7ea989aa9a4f4534b4886a6a9289c9692ba48c9b95915e948458bf0bf32d2b10d29a4949e89509f12a2dc48a6a4b84d4bb162a48574a694927d0f1351332b25a4458bb314578b92923644c86ca4a48c46a062461c6a59030fa2445645ba66206af95727e1628787192e1765f896a164ace5)
(br 182
(k 9 41 0x18a29e4e45f8e555c2544f2ca0fc249632de998998c60dc3091709f23ca89432ec3f85d10a26a2547291a2922444696f06e4e43f9360772ec7108b97623cb189b0ca214b902048f99129e4e44a8630b648ca58b91064f87706e234b7a666085f95a0fa574229291ca3041948111a5185d8ab2de234b192e1461023f9321392521847484a9325f9630ee27ca794a12e7d8488a50fe458b189b28e50c9e9512426c87288f2c4394629532422348592b25247ca88852ea1564e88195a3042ecb92c622e47c948c11561fca988325614c9f0bb26c3946094618a6c8484bb27a1cc9716252c4c90e16917252d3527a524b18e52428781c43da2e534a59472a254c4b49c88a26c3ed2111a14c9192b27a4a44587d9823642945f8ad08a308991625786c83b9562c43949909f18a9989709943c7d8628ab25412a9090d2a240c918609ca51c308fb2eccb09a92b28e5fdbf0b114cc584d4e52bc23cc50c51b445c8727a22e819291172fe2b45c89713222e8f87722c45c9eabe11e25c578b12ec5fcafa160810e9394488d21ec86857216314438b92725242c93d0a61f4bf34c21aa192926e5344784789993e8b8971291fc658a30b9a6a8f84aa9254c9e89693552ca88be93510a26a5ca4213527c9198727a574a489d43c0a49c8c89322d2389c12c2272bc839292729c62de28e1d2a89034b49e9352522b690894881a6eab95309aa8e5784d52150c34cb79492164cd2b0a8a52364749592ba524c193d12d51c4396f5fc2044d49d28625c3a4a515a1c43189908142c9c94915e5f89a92943cc3)
(br 177
(k 9 32 0x9b29e18c459af3062452311e1dcb798703e1a41f87b0b650cbb08f30cb98544c34dca5816a57aa26584a4af43c544578e313e51805e3b9621865d8a502e45c9488134c04e5d89f196af84f84f9172be294468d6a4a5bcbb15e1b27d94b16243c4b4a30b11762bccb13947c1f4578a324a32ce50998ee6984f8d948c9493d314534a5a162b628634c8f19657c56caf0cb22c4951f12915b484d294a29250d8710d55c2c4e511f14c4949915f43c608950c31c64dc9f1435449e92e24222e47d9d053494a88518bb3940a6729a613e1868b87121624a9089493222ea18d22f252430d173043944f8c3146ae86292a1ca1d24a94a08b4953d13d26e4b44f58f27e36487a06438748c28a69b247c9494312e2ca9289b0bb574a5a2e12ed885ab5e63445d691831d21cd33094aba4b4a68ad8ea21456ca514361c294e9484574b294f272564b095121652c4c89293e368a304b51713c4b88b146584a99691323a4575212544fc9992928613aaea1e0b624a909a60bb45c48c9d0a322c25cb12c21624c8a7a162ba8f858a4a7285c8d91a61b2408e94f4b7)
(k 9 26 0x50d234cc452fe5cc4cc593362669590b1f627e5448b12b584bca9a1caa489918647c2868f885a563944ad330bb524bcaba2920eaae8da1165bca89170c36444c8629b229a3a88590a56c4dca18bf31e51ca997d27e615ad0e95d4d497914d5248f902139574594a4937216364628ea4a8b08a1312694148392fa6a4ce8154a1394a4859172254bca4222e52495a522061f6458bba462dc949494f416c1a467d912563a53312b55c6c8a30951ca4c85faba1ca5787292b22c13e35a9f9022bcb29861334fc7292b5844acfb1a51ca908b2a7a9685452b13f5acbc9952ca38c5d89589c96b4fd1f24652c4acfb2ae27ea4895a0609116255c692161645b8e91462ae4c95d4b447cae84a9f690a1a1d221a5ec4f5511b25888698a2549a82449ca6a51ca882a99b4b44b5231654cc5895f2ac0fa8f9232b64cc2549b0fe09e4dc4d85b2be2988d0e92d45759f24a18a4d47b15b45c4b423ec298a4349a9224f82eebda5a27e8f9592869696927226d330fb1942ec9f1332c4c395f08720c4b53712d266a58a5a461d24fc5d858a5aa890f12d26660d2527a12345cd92dc2ae3e8af2f25248ba520b22644dd5f3121a41a4c527a2929a848858a3e9c85ed3f3645252932c27c9493d2964350b0b91ca22c9e872a4a15e8688691e26aae8b10a52342bc630fb122a489b10d48c1165795d50c8595325211e27d1738d4f))))
(br 157
(k 9 28 0x628b5099a3221a3a4baa3e2544d4968c21d25e97e13ea785d91618a7d84350b26420662a462ba17a999c62465742ed3f1326c88c9034942c29a95521a5345888ca5a48c9c94f1162347185f892264e50bf27e948498b10b51465b89a9f60b72c48b0c12ec2d46113516a2dc9d27a13271832d0d48c2c5030a513e92853d4b21e0fa9192507e40c9a84a97e10d154fb2a6628264bf2b42b6a08e31464f44b91f23251ca98b108b26a5d4749bb146264a588353c468fb0992a62346096e2d4bd25210632c719b2579893025e4b69612b25d445541071574a18b71032649e8af0bd18cbf0bb3142d46d1331dc454fb08c97a4588a84f91f2fc4693d304435230868b727d2505e919132494a48c128ce305e9466c97209d23e4a44086313e5f862a7e294a9815e5f98a5888d2163ec458d94ac2fc519032163048a8d908697e4549707e2ec3d83145da1a4dc2fc96a06214369552924549291e2064588185897a12e5d89d1b2454af09926609d2fd1926e4e446474a5a25a2e9752b213c6c95d292234858a327c4648189ea6a8785fd3f4a422c55c5ea7e3148a8d90ee2164fa5626e11e4b93538c08d40c9d0bb27c579471192c4204d90af454858e321cc3)
(br 97
(k 9 28 0x1834fc5d84590d34c4c8c1554329650a6a7e4345da2e26e819572a210a3a4544991c62c4594911b2050a8e4fd5514638c5d8d91625052118255d2d0a110a25ab2a7233227e28e878af176909512aea195d0b10854b5191172ed554a4c496d216908af0bb1dc4fc9f12154cba89baae17681861d21206d2896aa225ab2886a322b6435392ba21e4fd4329451d3d0664908e32ca52a5a5848797d2a61b42fd5d2922329e9434cc242574a510e4342b65293e2c49e94318f5548b83b9512bc574d28ca958a38d90e228cab86c9762fc5386504d1762bca513e43c27ce312d4cc8c97a0454fc2c54d2ae544b785d28228caa8af2724f428c7483895e27cbd09117a5f896aca17e4fcaa8b215e27d1911954c51c4ad3922e2ec9fa1a13e2fc8c93d286266958af2a65552931450455d0b0bd34c488aa97d20427c5f8af4a434c579573144fc5249f4ac1022fa5a17e17d4705da7e17c4a4e910a2449686b2a62745554718a28c958af2842c41a5212522fcb78a315e5b8479c6544554bc8bf07e2bd431331429e89096126687a2a2860d32bc8ca8e25a5a49290d0a221a4844ba6616caa9d7182c783b87e2de2f81fb0e31e23d170b7a6616d9b0bd55c28ec79f630e4f851caf54c1af51d8f40c24225d472aeb98459174dc4b48bafe25a21a06923c4390242c4346d1c12dc4343d2c44b49f15b069565292ba0da298216588ee2745b84e90222c75ca493e29a2c93925236e60cd908107365cbc89f1164a49b96f306438454d309f2e632e9b96e2b45a8d622aa1a4211725c4f98218a4e4bd07d91e304578974f432e698972ae45d0309b8d24a4858858af11690840ab6172298ce9212ec51d0d12154c45d3304f2665e9033a53f1472422325e97b25226ea1851d2117a9f82da662424fa1eb1935)
(k 9 25 0x714fc8b8bba1a494919292a64d44fd3d3142f491312464a489911f2d61f4558a72464fc589491324649498217a5189185ea1e2d49a9750ab5ac4f56337620cc18b1ab6a380fca398a7485e95a27e2f4d90f640c2b2164c127a29c4787b0b10b25e86091a184348a51592444e812a348450f6ac8e526a464710911ca2c4870b125248c87b1225a33e4a4c53a42b28b8629f66c81645b92a2ac588e92843046c95a5d8b49590914b49289ca3212a9a9291322062c53d13d2962d4464b15245685b9b26585188c9152f45893f10e2de47c3986728e56cc191512255d1705cd3509e58c8c9372664e49295d22e28c9f2ec28c74a0652440cc10bd1629e88f8ae8e323e52885232185295172a21b2578a69d22424cc8c94126e52457ada22e628578874ac4acc10da27e3153d0d940c4849f874aba504a497611f574578d323228d650d918a34c578bb2da464a491f2a61b4b28ba8c54ac2f5032c4524a393d23250c859a916e27e878a390a5f89080c451af65e94f2ca17aa08bb09b27c53d0b0ab4ac1a6524b689b1d250c95a2e3489e98a22e60895aa28aab217614a858550bf51c2956310b2140a15d55924651ca194113e58c5da3e69448d650d317e4885faae2ca369350b994634cc524a2d4998c1434b9)))))))
(br 135
(br 87
(br 125
(k 7 21 0x14f15313f0db4f44fd5315346d4f13d25c58c6747c53d4912629e24d4b06730c5385453d1c629ca594d272ac8ac94f45c484acab62b22da4aa861d25d8b52b2a793d1963044d89a96e28c2c4db2c656ca489714e485290cb1622b45c89f9823340ae6591f274438c508736418a8f92628653caaaae30cb0861a9a9d8ac8e91b65a49a8b90b92ec5949aa7224252a3a1354745dcc387f2cd25)
(k 9 25 0xe549c4f8bd2c256c75893a8e2429d91d17948c49c2dc5e9d2a787291d26449cdb05e94e9c8a598624e818949514fc8d93512114330c6693f0c340cca95913216a29c5e85da066551d2b613f32d230b32b6948459431669a89091d3464d4ad9c617e15c719b608f1546d8e316a2645989faae23a8a84ca6a29c5dd490bd51c17a3b8c510e2dc5396228e2c68ea060ae29d2953d3d093a868b90ea3a421b26687298a1cac08718ee28c748b90b728ea78a194745c2c4bf14717e32c4da5222e4f865a0625238cdb0e5252bb8a79471b69e88194f27aad8a193d26a51cbb0315170b71764f9030cb3942ec8b08b0b732c650cb10e6d8749224f45c4c294956d4f18625ca3a7e26a2be9f874a8626c5b84fa4e2c472a3a1762425b93d1862fe4389728e45c2fcdb3ad2515b1034f436d290954ecb185fa8e564938c313b47436ca399618a728658c31d6474b18db4d445ca789a93a3649e8991865988e93b24c2cc9a8b119651c7492508b5fc24d291ca1ca6195924e538a389aa7a30c5e85e9625344d54b1162beac94924a296938939d22dc53c5f95b45c494e550c4949e8939ca36cb591b25223a9a89f38d1903353b2648c93909951ca18668db1169a8bf09329c22c938a726a5e85f8db18a3349a96622a22a2a28ea7e116b289fa860d27292728e464948a70db1323643659f4d412a2a8c526a1f4a38a74e54f16b135615210a724e4546691926aa484c86c85511936c1444ca3629ca485ea8e14e58a9e1324b88cb2a33490a7a17a236598d916e314668909961968e8a39ca3ac2f4518952422fcb58cd4d43945baca12646cab9b60e62cc7291d14e1b62f95a1d64d4668b71b64f96a16e48cad9632be2e4a18c199a1b6a4865a4e2a26c93d1274844fc295433ac3946c98a1ca49d474951f))
(br 95
(br 117
(k 8 26 0xac97a2644e8a507b13b28e8596b13b27d3529654c53d352b28f93b12e54c8d94b1626d9030c62dc61853861a7a9089a85ca162f2a38cb29e5fcb095b0ac8e2ab885a9230c908b74fc14e8f89a8fe4846186316e9c853ca39212c255d3511f524a593911f544a98c35b41322945b89f4d56504ca165b4538c323652cb08b74741669493611f4fc2cd8707e51ca48b72a630c9090350c28647d3509f29c81861a7a16aa88589b616a5d89a8a190342cc68852b6544b293d12a46c9d4642429e8b725223e23e5ca6a8a85889916e1f48f8a511f27c5e94728640c9084f94e474e913d2ee6541dcbb23a47c2dd3518750c1549e94e45454d2112e51d25)
(k 9 29 0x465351d223cad9592d64e42ec16aac834a6a6d8c12b629ca491917a8f8aa93626aa38a98bd46c4e49aa2e2324949a91f4dc4dd430bd26e51ca193d0a346d0b13726a50c9e89321629e4d53340c42ca1a42252484d59991222f49c9331c62869e93f22a6189509d0b22f4a895522e2329b92922a72814a92aba408910e251cbc96117242c58535103264495852b2a789511f4e45754914324c4d4c114f4f46191b2422863149a8e52ae30c3d89335661c909332723048d94945c18647cda96518a53c9c9491264a430d1b4d47484851b4f41f4c10ba25245c995b4cd02ccc32a62964f89912a36c8184fa42334488c14dc30c908bb1625453d1212e42a255cad8914dc388cd1724849c95d1f44d51513d4cc3949ba860a52a2154a3aba0e4334a3921097645350c12dc748bd29236c30e51c5bb662f4b903e94a728a88b94cc2d4b119f2446cc5ba2a1329e89a89a94a62a3e16b4d4a790330e42c3a8931622ec608b532a5e46d961169524c69592725449995b4653b0bd07f0ea1723053d42c42c2647f47c5884cd3d29661cb29572aa21c9309e9772ae9f91f16e2543a8491625941265987f162a89892c25a8bb11f166348598b14e47183587f1764cce90b74942f5190990ea0c147ca7aca16e9992518646c5e87d2a238c464499392cc50c8fa2a9a8254b50b525c8a89b1622664d4931192664891b36c27c2e4c10e92f44d94e0b24644f50b14f186ac94b2d214e9c850c97182998a88fa14e9285db0e0b25649caee81830d3d48450c4dc1d4a8a3e8c84b8d25e421c9327e2329d8e9242494589153951d))
(br 91
(br 117
(k 7 26 0x599252ccac93a2e44986595929c5285988b2c41594f4b3584484ad0929963b8a31430b312132d252ca7489288da42ad85dd2523a49c8a9570ce5449191b27229c9b09ea6ac584fcd927c29c9a8cd2864c8b505d89e929274538a1286454a88551162e52516251d4f1353041669e92a2ba46c9191d22a2d4bd0609252cc618cb4642ec5c9512323045e86b22a264db13f2b651c618c110e254909591262c44a4b322a4e517)
(br 102
(k 9 29 0x2ca4a44a9712ba124a193d1860e22a86193a2d2208ac9213642d44f94324a474b28450921443888d2422544eaf212a9c839a362ca608588931b2308b1a2e16a4e4fb069584494b907f1632d41372d48113c16294a4a2b2388929b2242a58a593a2c54d2c2474b28db2ba4d485861a7a53c4991f09d3644a86116c1946d93527a1fcfb27209e5c8728db2645185c8b51328d89097627a3ecc10b326a4dcaca2ed783ec9524e484b095b30e4dcb191b15a2e46289b0c12cc2649d11f16a5842a94b1662749f12926a7289b8b32c226e7d95d30c8baae15916a24c5326a5846286b14f50cad85aa6e1845649c93d24a4c84b3564846f472a4e1ca4fcb30731b6c384e89930449cc31291721acb49392b28b8529f60e52c45987109d2b427a3492925c6084e88f2644fc950c342c5189487331422e9b84d2e432c9312126a534a996530a2d48588b8aa6cac60e64dd1b60c1464dc991361942a94718a50c9094d30a5849e8b31290c545c4a4b32421632cd3d0ae27cbc865a3e5a427d6523a29e5d92749413a909f629a1ca4e92923a2e4b093d14a998b5121254e9)
(k 9 25 0x162182b297a8eaa64555929623e9a8499d210e464c50e50e526c9a8a523a3483051f5ec3a46288ea3eb88629b226a3a4bb11d1872f5210c53ec3a49091932c23a8f8a6a665e447d2323660ca584396a5f4b292922a4d4475212c29f95d11945c1824393322a0b522e4d43a93b23e608bb4dc7d88f2c232cdb11726a614728553025c4ae93f19628c908db4941392f47484d9b21626d8991f62cc1026141491953c5e8fb32a6084aa6a13692a3a57462a7a0a79b22eca88671212d51d27e4d4628db10e574929171cc314574a70bd3eca193d10a5642aa599825ec4784fa7e4944b860a2e13b314aa8a53a425d2116208b45c2c89d13d48445d2726a10a4b851d1716647c4691526a25c9095b5745753b06b4cc4dc1c4e927a5e9b213a454db2e42cc8b855517085aca60ce527e1ca8e8a59169b8a18b113c8a8589473065842cd1931e54c4b93314b49c58d7b2ee1628e971176928495435740d69f8532e25848c99613913e8b9f62f618a65a7a22e32caa8fb06b14e20c3f99f3224744b8bb5ccc192709d13e25cbd9665853512533226e23c5385892e1ccceac60aa8e8aa8fb56414d8709b9368b859a3611e45826d3739456a4214e31429ce528cc3)))
(br 75
(k 9 31 0x13e5350b11f4d4a891517a2baa18aca3a3a48c8ab9c619a758608bd19a9e87d8c21263ec8b11b34e538a1a2e11a38c7d91927a9486685e96a9b866a4a5989b0fb14e1844595522a2548c8669722f47593b2662d4b10a75949f9334744d9032924a48d95d13a5b42f83649b4549d8c111d2540c48d8712665b46088d13a26ccd14e2aa8b810e49a7626e4fa6a1369284faca19a4885e8cd0fa4948b9d65d8668bd1821665388b11a45c9996b2ca93849cc10a74741ad3b0fe234bd96522e27c478ad162162488d91d63a4388cd2643984dc6911d564af88ea32164474bd0e345494838cc10ee5fc4887f2764d48a89f1062f459a4e3a44649913745c57c93a4a22e759b60ba19a4c8750d22165a8599252748c85691a0db3345513527e5d8668e619ca888b0911325e85ea8e242538574bd13e264929d61353347d9820752d44ccbd1d64d99623a5444593522e1cc8d8a717a1b27586713a58c9d9271ca5282ccfb0a6a2e9b8bd05d27e2c4a49332369e83ecb513c658a1aca26e818a195d2f21643e9951c64dc81a322aa5285bd171d649c81a4a1063ec9f0eb1c62ec81a6a2b250c3e8910ba204bc85332e1c4b085891b2764c9190b232ce50d909b8e32cc9d07d2ec438a114a2048d850cb34f42e45505990e1785c97a2e24585a89b23c58c4f53f2361fc4f04da7e2744596213638ce50d940d2106526a1c47d9592ca15c23d470b24cc3e82c54326a71899142142528b50e32ec304729361022d49a9b20b51a5610cb27ccd03949d236908588e651c8c96529c40c9392926646c7584f2ba54c9a92128cc3)
(br 79
(br 155
(k 9 25 0x45cd917647466856d0b136584b99772c64a53f13a0fa45cb795123229c5ea6a1d245845a4239429c5c90b22e2745d89519a608668a71769285a8a72b653c5d8598b65ac998fb2761f64edb30cd2542cc9b0bb45c3988b314564b691935a3a5651b22b494a4a264494c52d619c2b89b26623a5d82648199a608bd081a4a544b107d5244d4a71254849d8fb0e91364599618a334a592124e0cd2d50b2ca1828f96b1f61668e83ba66264459460d60aa91958c6b2165dc54c9aa4e4754b0b326a5548e96f4ec1d88b16133435e304474b30baa595517a22ccb0873ec21629c5eab23149b1653325d8b98e528c6645cd350e628c5d93f4842965bd0b17a484ad30c2cc58c4848b19a6185c8ce21656843a3213c658bd0bd2542ccb114b172a885694619a22cbb0cd1ca45cc538c494468953020acb28e30cb4645d85daa24fcaa8a78fb24e2d465a6a19a948458992061cc9296d1662e4669360b91d49d95512a2644e96d2ca4a4569271c4db)
(k 9 27 0x21cafa7e58c62a4a6acb78930aeb98a689f99719a2ee6295f494858bd34e4a54f14e23a71890a6a2b4372a221c4d86311628c529551d65cc9d92916a2e4494b317a938c127230e1d65989a89a99153ca88e92b218a9da4e18a53d251352429c8438a7a724d4a71630db4ecae93519c1ca9d88717a2945395a1964e4a893b17253cc08a314a9986085c8eb2cd3f1652663143e87b2163b84fc298ee4842a21ec771f48593516a3044589094e5d84cd7738d1f0668bb2da26caca663049d93f27214ec3ab60eb0b536c8585aad6166ae84a8ae1dc1d2a789d2ec9496515a0cd36c9915113271a3e5844e55b1362b24a4a72964ed570525292cc9a8e345c52c2e4c10b94cc5e9290b331436c4a89d2b665c929331625d85889b23e4a5570949668b82cd1d24a4a4729c622e55c7191f4d474a3213927e5dc9394922a6acb78cd5cc2b9212b242c5d8a32662967193b30c4d45653f18228caf8bb29e56c4fd1f2da26a9c8cb0ee24a8e853a6612a32d3b0cb36cfb))
(br 71
(k 9 25 0x16a274728910b124a598ad22e2e43985990e17221c990b92342a25886b13a254468aa24e2422e4818e527a5895d2ca2648b88756449893893266284568994ec2e4db081846a4a3ecb92ca2d4909171963144089517a5d8819651ca5549293d2e25749f92122e2344389351c27a498bb9b603e274b309d38c2756d0bb1368d846a8e126628599ca28e658629654dc395270e513936ca309b9b64c99a18a2ec408951ca32c5e94e27e4f4a894306c8994fc8b89d21c544a70b132c29c8b0a746c32c670b129a939d613b1b2122274c524a5747584a49d2721c48f8e310e49c5a91b3345745c8fb10e29c9c8a3234b31ca594a516d27626c339252b268cc39392d24fc2b9332aa53503252216728cd2362aa90a6e17628c4e93b0ce7d85453d18a0ceb18fb1ca554b689da365e8a38e538c7589288b14d24a728a4a6e40c3951910359449458d214552701cd63242234b593340c9385989e68c40ca310315c8d8bb1873aca70728d61432b29b9164e4aa9271364549084592124a1ccb094938c4dc90ada071394cd1372ec2ec8716329c8d84092526e7d88d8e32cc4dc6293340c52ceb45cc3)
(k 8 28 0x1032922069a81e1dc5c97a172ca85f08597a758af92635e468608ae154348730c126c6bc4d9ca27423a908b124e40c4c87f2ba5949293513a254759b217224e2e50b0fe5a85e8c145c2e43188b09a274518b53021cc7589b21c2e46ca8e58424c91075881a3a148a8875b5ec795f11a17a3b8469665743ad350e93944f49a95d0c24c8458e62744745a9221d622c729212c64988e88e932b08759b72a263cd18992ca40c6093723258c8586313a3954732c196264409d61cc568e51369486c9210aa26c5686b10e2c44694a11d11d284bd0b21a454456895364439170622e4468a31153044889d2ec2ec2e47289116a589651266286589a83589102893a3fa062144194963c4648109113a0cc32c51236524a396309c4dc5711b45c2644d9592524dc4289d3944e48717610324a4d49ea6e5183145126a194730e51465e8428731964e5210399022f4599172ca2c4a109d14621ca19170cb51c28d65234c3)))))))
(br 139
(br 87
(br 137
(k 8 23 0x15b30c0d26255b12a2f4569611265653f1234e493861862a4e4ac5c5251d6a384e44d9592ed210618a08c33155b33e24c759213122b52d096976186ad8ad25620c758db5bc50c939233043145f8db1662f45a9721ca4c82fc959ca58c4d8930e536c5b8a197617ead96d13927c1825db0a30a598a194f28eb8855c9b18a0b64f88b1662dd2d1d60ca28e5f8e914290a521764b448cb1a8e31a748992d24e50d1752c64a49084e5552d658c2fd2150c4fd2517528e628869392343149c89296e3acb79572523944baca2aa1623150d13a4a49189715ab695f47c594952116a5d4484cd0b72e4165692ae25a9192b18a2f4ac9712de4642ed6d11a25451d2716d4e44b52905947cd9)
(br 117
(k 7 22 0x2926d8e94d43a4d911f50412a9aa724fc9189d29a4a43051913623c2526d97629e36447a5a23e2f4d316e2564b4318710be2dcb29191b634c4789b16625c36d1f4342dd250d916218b3653516e2745d93f30c29c5993f11e2dc6090e15a30d21)
(k 9 32 0x1f60a7314ac92d2cab0891b0a030d2156cfb0ea22c5b9b21f6589470554c3454a68d9282142969394ac4a82daa3a5630a23695ab62dc4ad4333417a7d92b26c12b30ca48b33144d9610c550c9c8e94340832b61c4c3166364a39575645391b2424fcb196525a4d45b88f30a9484d9211864e44352d19f4d4949762421635b49090d25616e3299a8f83a54d25a4acad0bb23e1866c9292961843a8c512126c56d2d22a40c538b32c29289488f9212c64e4a693515a5c91b12e554929b632626a4aca490d3349089b0ea2ec4851f11f2b22ec9097716a1844c9290925843a8e2304488ad9722868a8b4aaa494bf074896ab2ad929286254b78db27247d190ad0cd0c5136cf8a11064548c96e2644887d27c4888b1320ec4788d0e62ac41877066a6a8f96522a1f652c4592a5bc589b20e2284968291b2c488f866966524b903f14b1f654c9195f2866c8b91161ecc195b15c2ac96a8e16e51c3fa360fb3648a89127251c4596f09547c5c8751625e85885b98a2645c85ba361668a87d28e2b4c1095132538454fb2aa2aabd9892ae26c7293513560ca494709fa3e4d50d2be252b18c296121a9691b0aa9f65249c85ba5a5349ab2213f335250e52b44b51914e5d8ad8bd8ada5a52ca19491542f5390bd4d44e88a87e23e4d4a511f5944551b1894a44a4b312d2b446c9913925a45441a8e5f85f9972de2aca088d048a724a492b1219b50d6511f3ecaf8cfa46162b184d8bf274a58a717a4b45691b36c3a4494bb27281a9e07f2cc27d251474648d84fa562ac28e9598607f30c55859a9e3b8a794329c584a795f28e48cb28ab15c4ac53ade17a4d86c8a728e6982f5151a62dc4e94f172334b292536d27)))
(br 91
(br 117
(k 6 17 0x15b56c94a9e5fc3a4939355044a53911357c8995b252928411622553f09fab65d86c893a263a46d8bd12ab089c8bb26c56ca112955429c44c7712a4e54704a52526a51d4f5bc56448c53a8e868c09354cc56d15)
(k 9 33 0x364bb28e5849c96f4dc4dc9089499a5844c93663caf8e2b225d44a8db13752c23c4d97212e8a852ccd3a426c5f15f2cc3a51f135186ab8a70c30ee4dd330770bb47cd30a715a2524d8b918a55c4591f3ec1fc4cc9b8ca594ae92d1375545848f1331a622c770c54345cc99a3e11e21a3b97b2c6574a196f2ae5fc9083ba3e4a4969731f62ca6999a2b625a9993614316235266a6e1048691f2ed5912d0a1986998971a64e48fa32176272478951b647ce30ab17651c2785b25a4a4b79431393ec1f63f96f52c47cdb08b27c1dc5f015634a7e66801e9f99a2a94b0cd0dc5a8a508b1942f84b0c613952c5b0b521c3652d2322f48f13f08f2ec5e8c11423988304f29c7185d93619c8aa9e30a1b22e48aa9e5a4948831426445387f2c2554718c31372de7da3628652cb28a7a4a116a388c9560c352cd912e4cc30ce314f2f450cc10c136c51ca199a46c69a4e173594a794722a38c1fc998cd4dc2664849c95526e53d5913e2c47194a2e68f89b12e66c4fcab92d26aad8479b646c505252fc5046d4589a52e257ca38b91b2644be96529e584a18438669562d25d8a11863a45ca4a26d3f0a0a42ab83652507f27e5d8bf15555c4daf623e50c748bd8fe55cac89b2b63052315507f36c5d95328e48d3916524a20caf9232aa5645c8c317a51c9c8bf2c226d0d1391694854d09b17e55cad86b3148c81b856a7e4845f9394b423e9fa6e30655c25cc791f0865cc328630be20c5faf6948a792d12d4dc4789917e1fc5c9c6094aca4592d27e50c4a5ab1b25841fce30ce66c38c9b0e336d2703148b1274fc9690d33eb98c12f6554a19972be24a2c55b13f19c51c5f16558456d4f14f15a55ca999f1869488c92927c4a4fb0e60fe498bf52d13))
(br 95
(k 9 25 0x2561a6a597b21a6189f94925a9989ba0650c4dcbb09147c5555f16518a1654cc9a93a26e96834c814a4c4869a722e434c43976172c389992147c34c9485ca424b8504e940c2b5492ea2862fe958ce8bb1562ccab9912b616d2d0c543412a438b347c48430d431cc4849590d26c4b474a0626e39486abeac99a0c31332424e90d5649a9750bb4b4e314319d1395b43a5653824343a45912d6444ccaea924842baac99525a30529334266ac97255450d155dc4b42fe61a6e4a48f8ae9c650c5da321760bb13a2e5352862524d9494fc40d6d0c5206ba9551c61769694722aa788f8a3aae60c489534e447d3f2e225aad896a5264cb08b926e5d95f03487b156388b68fe214ba9934842f89b9c618c5ed190e51434fc3185f2d636c3d8c11c6264ba90d2ca4ac9b91925c16d4b44c5a415636d134fca582eca3a7e5dca596229c719291d2524ba91920607f4fc589193144fcc322a4b469a4a18a14924c948c513930c294bb1494843344914e2c4b4ada18a3a9151c61fd1b)
(br 79
(k 9 33 0xd69c93f11f4dcd098d246668fb0c62b644c818871fc30448d5b26c56d2d0772743142ca9693726c4eade1365884da4216d28413cc127e524ab92130a1ed29091172204c495d29218c4e49b2d21fc588fb12e484e308111367c7102c98a5e86692d23e6c8b183b90e53ccf8911f69a85cac20911821c65ea268c97652c938b692709a9292acb18871f64ac5da9e18a1883353f0ee4aca50bb4b4cf89fabe0624d89498219c8c89c85da5a898afb1a14f18a6685dada19c5695f132364958712328f8468cf98a304a59272e44d48f97a19a719661621370771cc4d89b96a27ea481b9825d8990ca2b4cd24e20ca592b4cc27e4cc488ab1331dc568592de1144c87d1d22742b495a3e08b47d6305d0765d83151f4944d5273345e8d91f620cd31270872eca701a6a59494ac478a7a4a48499a4e1825da2a106226574aa90d292494969662e43885997a1b2b286ca4e17a5389093f25a5d84ad1f2525885d85891f2cd1904a4bb3349b1211824fd330bd2aa4944b89d1768a8b99552ca57ca994b1d221c6c8a525226c8a8a724a699d61555644855b21a3342c62b6749693166bd9725a6cc9083ba6a9b89bada0fb19a9b88f22aa584d44ba7e5995705ccc54fd13089a7e4552715a26e8c83f86b1a6958ab9c632e62c62d5724e4d44188f2f65848c9492c60eea595b4cc1327d869a6e38c998bb242538aa97b2ae4d499845a524848693f292594478bb3ac5cc5948ca262b2948a0a4e364958314e91a68a89594e2ca3353516313f4b48992b4dc55ce31914cd7f09489f9364acc51763643656109b58c2ed5b15a454ab833a66226718698e325c38c9b91e0e9335351332529384ac99ab249c7494e2da4549a92748414e3588324e3345d88f1d22b4eb5bcc3)
(k 9 29 0x3f9a60834ac7198628630c4cd2b2be4d8a1ac22be36d55095a4e3345e95f20659847ab62c6454bb0e31272664d4c34644cc478d917630cb9093a8e1c68a9651b6574c09292062ecada4a0e918699a1a23630cfb0a3a4e28e7183648f28e55cbb11936c95a261624544593515b274a3925232364948c315f2cc5d9d60b2a9aaf89a89995b534c195d2ca23ca497322a3f8479c625694921069a8e928a383fa6aaa83f9f6c785552b252236a48bb2424941363347f21a56cfb2324d426d5f04d91e5c82f8d912b6748c8e917a938334608fe23ca69732ae2f45d9b624e89ade08f2526bccf8871a64d49594330c26c9099a21ab78fb0c346c484b312138c23cdb2269b8a18ac9f628e5c93312a17330c8f1431f64189b8ee1863a4ce8d90b0af660c358d22d45c90328e9283346197326da50748d330ca38d912650c608bd62426d5f0b0986334b31631f6558c2859ac29a82867498693824d3313a5cc9294743449c699551824dc4388d1262f4528732b44cc9b8bd36c0ab1b65d8991362c52518651c93a269f8698cd26a0d315a5ac4a95b2ae1fc6c94333e66a7e19a4846516a121564bd10e2b24887594a4ac1667582ad592f5150d3172998ac9820728ee4fc599bb0d667c7599a21c2b4d3286564bb09a956718bd8731ca4a49b8c121a5947183f8991c692a264651f2965647491e4d43b94325624ebf8e308f1cc30d9f0c310449c9b0b790330c8711611e5994f16a08f2ccb90c32066085c88c8e31271fca19861b24585fcc330417c609362b630cc516a5887294321a6983147290d1161ccb29472e22f95b0fe3044554f57c484bb0e32540fe939b614f2ec999352423051f0c109588111a229a61565e89d12a17a464948b536c34c8711e11a5d8a395b26a2744e447a9621c509862be52469a420fe53c9b3aca7)))))
(br 143
(br 91
(br 102
(k 9 29 0x7f1694346c8aca420729c88698232eba89081a27e5789992a072728999461cab18b195925c44c90a360234fcb314f4d44844a8b32b29382f2a893221a9c9351632361b6ac8834cc5655d0a79b64cc545594f45649c98a27a204fb15d26a58c9e8b14840a23b85d90b14ce515127a308264831ca1b4919370823152911d1ca5685752136446cb355c4341dc6d8b355c4b93d15a17e4f9212e445818294aba252b486d24e116ac8acb0a124a885648116a8e8999691722c858a7224a5783491d2728682743a8a51a489824a724a89f89ea42564a891b3644a42fd5d184116ae925394650928e21c47510a2750d1961166288d27a2fc56820962052214468c513a7049f2ea1b69a834b123041c88691b11b53c569271276749e9332723ecb90b28b94344693d2a65fcbaaf21271351c4bcafe5d48d90213a1f65c9394841a44c8811726c84fc5c89f1263ed7f2ae5989a8d91840774e4b4aca474ca89d24a3143284795a6345f8a88a22c4408c108229e4e45a51d1a4308594990d2495751696249a95d39424e728b29595749a84cb82184ba834a3a6244e88127a304955045743b8388773945c84a5651561fc5c91d2b45fc5510a29422c6d8ca4841dd3502d2fc13e4c93517e4843f8728e22e52509d2b217292a1a15a1323b95e1b658c9391d26a1dc658bf24217e348c22b2474569f61855949291d2c64d53d34c2f64fcb1a4224269889aae0ee9988697e282a78a0aea47421a4ccc097714f474b1a7e34c5c925133275650b4a6a938574451164d4b28b512a27e2549909d55c498bf27c5e5290a0a1aac82c84ca1a1b4234b90c2a884095d0d653c4b8a791e13e658bb16f286116b993a2ca49c9092a12a5284e97e728a78bcaba49c5a8d930a4845c8a523a5684d5634f4e9)
(k 9 29 0xbb18a2f4ab8658fe25c5f891957286282bd8ad2be58c2fd1d2aa3645e53d2522b653c5f9571b69c86daca5a8564b50b52ed2110d28c22c6d82a96a2f51b11b38c23a5e84c9b62fc5186518a3082ecdb17e3642fc74a4257525053cb33046d91324a06b36cb50c12ac4185b0e61664b845aba2b238d2107496ac088d844c7f36c4b97e19649c4b9210812fc8c93a15a102909b223a51812a349b62744b88f15a2c432d211b25d858cb98bf276a785ab2a4946c95d13a9a87495914e4948d9192e21cc5d8a3302226a98551b26290e1b67d8d30db0ea18aa382c43b8ea148850e92543084f92e27a5086da362b427a62b2a1b63a4caa4e24a24a9090d0fe28cd30552ae1f6a081a54f3a4308b20d28c8628ab9429c86052136429ea391b12e4c87d8ca9426086c97a34a2ecbca1a27ca995b2be25c919571a6c298d10d594b19271c628e8a9950bd1323b9290b54845c4b29f646415c6da7aac82a88508d284569191321a6bc874a4a1b624cb504a9b621cb11460e92f4d9474af26609da7e4e4a898315646cbf046474045570be2b4b18951ca2ec4846111b2cc5792714f22c266629b214f4d4a88451391d22fd1d1334642d486ab248442c6caba226ca88c93e5e85d8a9a4e484a70e917a7d8569190a34747295d1252fc578749322f42f4fb34ca5044cd953c4995710a1ac438a32420da1e8364af0d928245a4a2b6bc95d08b25c0d914e45ae66985cc6936c36436ca74cc13b114ada4a46c5199d2fc2cc8694f18a8c86d90d1b25589391312726aaa91932e4fc4b93330422c9086d26a55c4f897266574568a522a56c228a12aa5e84b8a313a1263a84915721412e9fa6627e938608da26649c588930da58c598b60be27c898e60755543053f22c36caf09f6044783a94a4942ba1cc578a70da1dd5911e494aa857a764d45291d34c991211415ccb293926a21c588a79b6274348c10ab38c598c53ecb9))
(br 95
(br 117
(k 9 27 0x30e6d8ab166254ba88ca764a49e9552ca5044652b24a4fc9091505c83896a29ca49650a74649f09f074155510b513a13a2e4550ba4ec6085a92a464db1331729284889d335350578e2254d882aa320aa3084f93a2b4b294a1874fc07b154a71668c9215dc4344aa8e05521c4a89d13515c27515282595430572ca1a48e90d10e1ec36ca728e2542749f2641c4bd03913e36cb118f34a08996d51c771625bcbb95f2925ac2c481266868afa4250c14e4e9b60c26684d492a8e9f84d4a8a1a8c88d851c772b2464a494324215c474814343d8b125c073274db162294a391921c2aa538770994d48c92a12e304668b110e2acb31fc2860ee4caee10228c4d4ab14a12a5a93d07d14a2e4308992f42749fa4212e56a8e12a4384b8bd1562648d96628e0eec794e13525cdb94927e4f88e95f242524b594327a53cbbb2e8585e84c890a824b8b8a6a4a427d2523662c9c89c94929c4845ea8608327c5e8430d657c3da661329f863c8597aa385ea7a26a2c45304f9332922149c8ee5d4c597b306244c29352ca5bc5454324a2aaaf93f36cd3)
(br 137
(k 7 18 0x9925c5e9324e47f27612e9b8b90a51725d85a8994a5511224842e4ac93915112112a3f90e2a23383a93210ed3821c7f4dc54d5f16f4ec25ccd50c1725d8b4a7e2644fa4a0fe64cb28952da1dcafa8e15d2f608aa9aa25184fd592ba28e4dc8e93d0ce2cc528ab264b594f09f92e20c5e89f90e5a929146858cc93d26e4ecc48550b52e45cd3912a3949092946c2d4434a0a723944e5292d2494c5)
(br 142
(k 8 20 0x8698526a26539043aae36cb29552b6b989727a13230e539a642c1669ca861728a827d6f2829d85d8d32ae4d44f4a726ea98ab89ab0e4ec464ac92e504858539a69586149a97615621c5195e17652955159454b4899216a790e3945289f2d24ec568b919a071544af0992824e4ac93d24410c578972d4264b10690870fe2c44994f2d4bb0b10b92d4731933321d45689907d0aca785b0b92ec21c9f0db5940b53b0b11cc578720e20b11a4b51d22a84c82b2488facf9a69f8348e92861d23f8e515a36c59a4a0489b62ed771a656c5dd9125612e9f8a8a8214ea1853ce557c28213ed2aa2176afaae27e25c3893d4ec55d3510d1ca0e69f8db4dd33)
(k 9 27 0x1dc8c8bd2565544dd0d29248446421aa89491ca54caf2521532bd3d11b7148a81c53f27ab285251b57c0ba4545395e5949495f5b411e8ca661d45a88512a20caf0e619c48915266204598e5162a18166ab8b12bc9997a0fe204a192927a395470588b90e2a8886a7252a9e1191f45749912e2949088ca6646ce308c8528aa264b92be63c5982d4af2a6438e310215ea3a6a22a17a8d90d1ca2cc5a98a11b4fd0b17514a454909331332f4d30728579b6438a326629ca3a4a0e22d427ea3a6a10e8582d4578e214a488590560e4970ad50451c528bd3144fc528ee17a13a2952112219c9c9a62824951516f1a64c825d510ce0fc398911263042b89f22a5044c93928c1dca08ae8b115d34c6294a36ca9a362429b8495772b29983481c97a464998a517612e4fc9f0bd45434d250971c4d293d08315e6d82ec9f21c1ec9b96a5ca761291d22e412e9a93e1842ec8715e3e855ce513b4d4a78c54cc185650aca165445787118a5a84f94a15e4fc991354dc132859430e6154518bb2ae157264a515e27c5b53509331413ebb93714a2d45c8b692e2653316d276184529a609f5dc3155753d0d0b30992549b9532ca53d3d03ba1a2669a84890e26a908408fe14f4d44393e29e4c8b32ac4dc908b309d98a4f8ab494cd))))
(br 87
(br 163
(k 8 23 0x232087614538773948694927a27a589590388f65e8a303b8b92ec9e91513f4d42891924e21cab02c4cb6152105eb0a2b48c8a729ea985d8bd14a29c8a95712a54caf92750c418a88ab1354844e50d23256415cbd2460fa2ed572367195f554ac94f2325b49a84f1d21dc9e90d1462e4ab8a517a3348da5618253c3952717229c5a8559962c65e8ce1ca2d45393b2422f49592612a2aa2f42a916484484d917526a5c81f4bd2423889a85892a659250bd4541c4b507726a5d8458bd26a9f9d630a4ac7595914e49cd3)
(br 187
(k 9 26 0x2aa21c7491d24a14e494a122a24c2c4c10c149c428950bb1c42eca52322e434cbd03b9a67d86d9f64ecbb2de2d4a19af0774e44747d94927a29286aae58c3156913b554908b693922a72c9d94f36a484b1b0e27e1f6ab8b52c6cd84748746436ca70e32ae4186588349c36c1dcbb2ae4f4908b557c2f4418bb24a4645a87111e10e659d62f21b65044f8bd2323b9a62a83ac9394f5041dd5f0bd4548c92119a4a422d3d12629430436d271a64c8af96a0db2429c94e5ac5049393f55c2cc8713f3ed1b05e93238c4387514e28c9085e9d22ec2ec949950fe3343aa9230434c4695b17a484b90db4641726d89907246474869ade38c9f0fb23234c609265689f8ac966474719190b34ac9087193b3063a48a8b113266d27059a4a6689d87b2a64844386696216d3d0bb10e918469432a22e48c85b3ac29e4f8e916250c9e92b32c2f4d33642943045c8b1234334bb05b1c4234b316a24474846a42132172469b20aa5e85d8a71213945e8651f6698a1895a8224a569493ac4a49da322762ec658bd99a3acaa9590fb34c389254f497)
(br 147
(k 8 21 0x658b317a1212f458a4a46c908ad22a5249a9b619c4d4a50cb34c9d836c7f4ad5f09517a23c36c772ac2ace30d911b0cc830951664b854c338db07b0cb2ad5f14616d4f1321063b8c492534c154650d3106364ad00309d5bc588c10772ac970ad12e5a8138c522c9f032c478aa558929062426c8e52362b438c6c92e11620cc114a1b24c836cab2d45c84b96629c8708b08b2643d84f9b21541544b9623144544795646c12e599130f653ca197a15527cd313b16b4ad3f014a9e5043d82d8ca2444e8c117a1dc5985323629c5a9b62b86d8528db47519)
(k 9 25 0x758a703f9d653cc997b2823ec478671c64643897a334434a49152b2594aa93d23250c758a732c1d6af93b28253c3897b13e5d8b79431769f8395510e232eb49552425648c9392461fca795321c4fca89551c623c9e94312a2f4598fb58c6293e334869413065542b9232b650c9a83b0ce4ac5e84f2a64e45193d1b6698bf95f27662c9197b33e54cad94f27215c438eb1dc5bc2321dc972862329c92b11536c4acd9156af84a8cd1223ac9f15b2769f8e333e2be4fc33429d15166959390eb53c718770fe2b8af8972b458c75869a7644cac8ad2862aa44cb1869a924ec558fb16a5649a877272af8c2b4e38c3fa4229e628524589964d4154cd15a2e45b4aa8772b258cb889a9766c83896a1761b24b9d616a29cc117b0cb4fc4752b123272469551f61f69a8aa94315a6c8fe26a2352109f09f93e6c98a2a28c90ec38485410974d4a498b3062a2b192927a554d196f2ca36c459532b64e49f84355f53c0785390e8d85693507497a0d26089ea725255f08d2641fcb51391d68c8599531f6504bc93f13a25c909b20fea781555f0bd4644b8d92e42f42f43b89d57c48cbb16a20cc985f37e25c508e20772ec7588307f2d4608339b64649f11329e62827d4f3ae4f4315132426fccf8830c246c7d8ad12e7184c87d8db1621d25294f0761663e89a93e1b64c8ee50c5a99a1b622a38c9e9b513a564fb0c126aa08b30521c63949705527c3ecd907d50c46c7dabe13a364990db29c3643f96a17a2cc609d60b33ec3d85b156628ae1b60e21f47499a44c419512321b2314b315a18a488719421b66086d94e2c44c86d972176314669351824f81f52312e7283347f18a2ac2a96a0a74d4eb21d57))))
(br 83
(k 9 26 0x2aa6090e938439462646c9712ba4d4748951ca1662c4910c54344985591b36c36ca49592aa2c4cb1592943046592e1b632d330999b628c4e979182394488bb19658cd310b18a49c4f8e51822d42a87f26632c5d97a1a6398115510bb2aa25cb91b22f44a8a524e24e59836d5139436c13e939669589a95142c53c99a7a1355449e90e0e54cc9105ead636c699ad10e2e4528d927a3ed391231a64cc730bb29e11a5993d216b182f4b30bb36c698e5454162938ab1271ca2698127a1cc608bb12e34ccb4741a6938b319655c8d8730fe4ac5e8bb48413e2355103b8a50554f44513d42c8a83ba4e2a2998a393d4842cc164831943646da465e88d95a1160f69a92321a194a490b24e50c4d4270d25c836d5146427a4693a16609912a59a162c499855246564434ab3040871fcb32329585a87321a274b291925c17a2465891636448c9f17624422cb31322b44f4c123213e99874aa213e2349d10e658434909622344c865af2242558770b956c24cc11021824f90b34ceb)
(br 147
(k 8 23 0x504b30dc994fc598e92b24a4cd0b336489869982182132669d62943146c8c12e41fc2cc771565e82accd17a24a6c8e9252294608b91042e46995a0ad0954ac5e8cd226599652d423c568a0aaa05334d2522c0f69a8b523a3342d8b5a4a254b288b1945642f48f07d2943f8950d65ad3302acc518223a6c8ad0b6599650d94944d48b19944c998e51d2a78b582d8ab53caa8244954d42c4651354cc53d251253a453d1314f3944952111d2265683e8991225e996156194959331d619a2a8671461026081b935292af8929551dc23a4096a16a9b8ad091454334569a622a5c9b61ca294948b32764e519)
(k 9 30 0xe626a5649589daeaa88b9149644aa8358570062ac334731662945ca7e0cb58ce90cd1c61cc5c93527e555210b926a8a8a484653b2665955124a5541f5213ac42c518cb0fe4544ed1d12b3ac8c90e749250fa244c89750ad484aa8952b24a48a83ac572cc334929192c42cca316a3044fcb90eb2ac4556313f1563ac8c95f2ec2ec5582aceb19620c2b4970ca06b2ecb94fc5188e9ca29e2cd630cb1d69585c9f6438a888311925ca50c512e71b0e10628c558c5976d382b45d99a4a49c894ac64542525d9623229f8469334ec57c91059925314b913f2a2388334cb1c6ba87d8cb172474469d22ba4cd1904c8568ea6692b10a15c9d8aeaea5548a8c50ce1625e83e9f6294d30e524a5d49f8bd13b294439152aa2d5210d32ea2e4599910e92346589722a4cc4a84c96218221c5c8b35642651913f22c2cd210b32d4af9d6bb866821cc13ac2341fd512ec54d330531c44ecd303baee3383ba322f619d5f12332cdb05e53f54457d3b44c2162e4719320e32ccbd09d1b22448c85f2ec14f2ec56a663ac5c91336c528334ab11325c488d914a17a8e8599d617a9186c97217a338339b62743d85e8db1c448cb11394643a49a979172554338990ca524544eb25638c948d923257d0b0b320c334558551621c425c7597a2b8fa07f2ec2eccd0aa2b42991910b2c48703f8eb2642cd0b0772ec1dc5515a464c10898fa20c2e46697616cc50898cd1fc2cd0b02b2542ccbd0b31c44e5191133142446690b18a1cc5292310e5943354f14f2e4759765aaae27226426472955166a08aa96a294544b91133ec9282d53f1768e8545850e22d4608e317a244af8ad17299846a422424744c8fb31632cb69412aa524a8a6a1132349a91d16232cdb03991d2c65bccd0532822f8ba98232c5e8a50aa8eeac8999f66986d8e32822c69283b9a6244898ad23a5553b15946537))))))
(br 147
(br 91
(k 9 25 0x48470caa843ab22526d8d312920cd195e2b29f8eb0bd2e453c8e9163344841fce52941cabf81fc8b53cb314b242479827299a1ca4c8d31461625984ca5a474314a51721554fc4fcb51464b4b793a2de39432cb52ae28cc30b919a9a854c9f9626d872a660e52665a48d91d5949693516636c950812f44a52108113f2642e63f98660c5a85c97a4ccd909911628c6986c9661846187296a32c34c598c31969a8c297a09f614ad0c1a7e3a4519355bc2c4438b0a964789fa5a8581fc99186146a99c69b8748c317268c2b26291d0d22c45e86ca4228c13e3f97f30caf84f93634c34c5f1b61a65c86ca5a159394c112123d370bd10b2cc9983f9ca4844849f296364418d31b630cb791b1563ad5329c196658d929e5844dade54c3a4a70af4844dd3b1464f9ab30650c27d330d951c8a8ab1c6151332bc86d1461a45392117253c2e51515338c545350348e91fc9f2cc454998a899a134db06904598a66874b32584c48b514e50c4cd1d1c672a4a0e521c15e318c5254518e91625342ccc332a1ca315251251c65c82bce536c47a3224229a85830a85885a5abca7e4e4365a113f242c18c78b9a42948589b61727184582caaa5e832cd90cb30a5d4b4961162534a1a429284e4cd172294409591b24b442cbd25238d510494cb554a68ac98654c9193929ea38a892909f2d22e43292d1d6544c192528e3653f59513)
(br 83
(k 9 29 0x1c62f41b271a4230c4a56b0cb67c32ce534654c36cb5206a1861ccb4d44d5950a994926a7485cd3552d4f14f23c394b18c115648c6995313e15d330aa996454a988b31e2aca59230e953d471734e4af9651a9142584bc891172b28d9564c19292d657c918a31294845a8bd0772cc594e30699611c6aaaa613e6d8aa8d9252524628819662f54f1512aa58cb096b2d26146596525228c6c83a4cb5bcaf8519a62de90832d4f0be718db4d430c54cbd1965542e5351d234c6c871a4213e6da3a9b8b98618950a32168195f11e2eac28db4dc146a79c62523ac4c98248c418ab15e96826c528fe1365d4b29471a4628ad16a2e43394f0b35245885992e29e57852916242698629511b2818908b138c264e50d90532de618a795e196818831d629e5c85896a22c4dca39512a6524a190334c4cc9b3a41a6a587f1034cc908a7a8e558619460fa0fa998e31d6474568b932a6da4a1620b132d3318255ca5881a8e2e4314d32a629440ceb081a6628ca594730c1d6819662a234c659392ca2ca589b22de2f4579c6122494a19ad0d22e4518db2da2c459a921b623c628b34a51915516614f0972c4559822f82f9b21969083f1b61b2698af94a50c42cc517a30c20c5888198628c5a8b31721062d44c9212f42f4a50c331440c729a62425546ca7257836d5501654f5651d099234264b124a244304ac871966348a1a321b65a8a89213642acc50a795f5544695e29432cac8b130c0dc6d94f2be5ac3484d14a3645aa6a18a0b1545554e47f1250bd454488b916a1025984a959162464af98a3642aac39b124a2446b1375ac4552127215132c62ade121087564375fc18d33099a425584a8b115a528909512d65dc484d91a65fc3045dd9f26a4849c9372062cc4890e42cb79860fe554db27d2b)
(k 9 24 0x52d2b06628ca48751625e41d9251362ac5fc958bf9772f66c99617f53492a26226b288a8cd18222a5a9b60acafe4ec2f9391965b4aa9432ee5ad2b34c654958d9b0e5e5af14907d44c61a5217218a454bd2ca1b6948c117f30c2f4d360c8c825d1512a21ca088b172304588609062f51524a5242c4c12c246c56865a862e48c85889544c5e8a30e51966985e19647822cb122a6182a84198644cc509299650c338273641b63045e88f10617a9e1b22d62aa6c8ab2be65892869996a189291e48c30d130db59436d290db1b24a54f15d6f0c505922a6caa244c9f83655120cc312129ebc8a79510cc44ca595766c53d2909282d84b0c66189916222d4b50c6fc19abe11652c8a9350c34944c8b1236c189f9132ac3145f12b5bc30c8a94f24a4789b077166254c1143206b2816245a523128a9cb0ab2d4a08990b122a26a559612ca4649498613e4a44188b12ab784f95a18aaf89089f2565bcc28b7abe2969a8a8a322acd932c1ca89a46252454b289924a312898cd36c7f0588830c521c3a8a58b625c2d4ab4ac3d96511a1327289fa522529a84b8658773944186311e2b48a9210ad4a46c98624252865865962818b914334c5542152b05e62ca197b16a226479231164543a94f2f5470a79ca52c6185e8c30bd3144e8aa8e528428421c7d25426aa59322aa8a86194a958618660fa948a591e28216cb30ad2966d85689b14f52c5dc332563645995328e5bcc3a8613530c16ccd0cb44c6086d92a2e46c92e16f159394a7a86918458952c24ac5c95517a1866c9352529084584d8a18cea08b916f63ca79235242724b49a88b2fa454d8a566544c92112b504479492ac2a6618a8a56534a489516628c6da320fe2c4388479225a451895a260d29093516636430ca517b2e432c4b56136c55565494e3)))
(br 95
(br 159
(br 137
(k 7 19 0x15912b17225aaca7a2869c8afa6e286c389289923aa89471792b24e45d85b97216ea182655d0b94e4c28bd10239420aa227a2dc92b225889c834976b489c8c325624c8e89f2425045916921a5941a4e507325aac8ac8b22f44ac7d13e494c52a2475691221f4ae8d496a2a2bd8b4a760e2908c52ca2569e8a0b1213ebc85a97617a12e4f9722427582655d4b50b)
(br 117
(k 7 21 0x99a564755132e9e9512dc4ad892f62669a8d308f50c27a4ac9689f2ca4ea522422cc5e8611fc4ac8712961c3a49ea8e04aa1a4e94716a4ac439295dc162aba060b72c53b14116e4d45987d2aa3b821d3510350cbb0869625948d93b5254325a2445a9792aa4f4c39350ce2eca794710e2e4484e909946c2dd2929227aada1613e56cd332254c5a94f15626cd28ad122524959352a250c5ca662cc21c9ea0647525)
(k 9 31 0x27a56c4aa7a56c30d371a6294ce86198a614a785caaa5d45650d24a5052b2ca18acb935081a9e9692122a18a1d230cbf95d5dca8862a4a34c4f5972ee9692b1b61f4658b530a53c728629d219c564bb2a21ca928ad1251fc4ba6e4349a82b93750d3313d0eaaee4dca09254ac870ad95153c9592961c4ac6690d1722ed4713d0c14b4ae88692e21aa38bb13753c564b90b34545e89ba6a2569086185da5a5a4949215dc4a421d2b0cd4dc5c94a8584dccd16a19ac3a361ca27c928b117a2cc8694712a26c1ccc51594544b9551264f44393926a2fe9091b2dc5a422a50cb594f162ac86696b29e57d7724a61d2b1774a490935236578434e924a1a6a38cb10b61c51c34c5b2422d52b062a663985292b19cad8ac9491225a4699212f232c948bb32e56c9992e256ab89988712645485a6a0b9494ad89512621caa96e095962698bb94712662892a521d2908a8a1a65c5d9352bc53c435492c221d1b0a39212ee65c869a62dc5d9355cd3b0bb0a1a7aac93b0bb6a4a08908b55e45647d17933aa88b30999722a2bca1a16a61848899494c484ad335a465c9285b92514cb287110a2b42287d3a43520eabba5661c4d4e90e946cc494113d5e45453b4544542652b29e21c5e486a362dc619691d24dc5919f2d64b4a087d12261cbc97714f2f2504ac93b2be8692109a93225d550b756cb489983f9861626589e96621ca789992a2664d86193e2ec2e4bc8fa9b84f4cd2822c4aa8ca99f22a4ccadb266a4335872762aa619511715a52b42c46c434bb4e51d)))
(br 137
(k 7 16 0x71314588314a316295861a7a30a948b29c621613e5a97621626421cbb54d3d28e4a48696513b27c8594b0c6216a985990e50d6b11b0994644d9b62a65e427d2b21a474545872d642c970b525246d2104da36474858c52564f541)
(k 9 27 0x2a281861a068c941434aa9392044c8b311e16c388b74b44b52910d55c27c8187f2523045e8a898a6988692d15117256c62a064a4a48db256bb8998b71b617a9e92921a39851a9e14e42d1b2a2275192926a45b96f2ae254608858c516a9585e93253c9491b26c2e46d88112a314948e525a4382d26191925a53d590ea254b11474d4434a5a4a10326629e9e8c32e44f4d31ca4946292d2444ac4b4c338c564aa9392da4d48d9762a20e50e634c4b986998719225a4434b528625a9485ca72206aa8872ae53c6152526a2b25d886a362b44a94a26a2d4858a490b0d24a4929392820c553ce909b2e4544b51824f84f8f606e3084a4812de34c3d8b515a1643f949122282524749392529593d15925a7282c96638c9298621a4d47189aa065049c9252861024d93d1a61ec4d52911e25499096a1629e959252723948715125c30c26c991725251b11b11b3944d50b2dccd04a4cd162968e521a5249c94716a176aa91b24a4f5211a12aa4f4a797709d0b52945c8b717a5bc244b146cad8a49c6186b48719ca16aa98b8aae29e2d83b8e613e698db18702b2a2aba5614b16655c729469488d8b52ec43495a8211b30d2109f4942828693525a1729e8ac87323654cc31871222944f8971725055b0a58a50c613d752d4292489620ea4d569193282232adaae172294bb11949456d2140d3b0a7256564968bb11b3944e55f2a61a6a590d2864643045c8912a62b425cb1081232594589795dc1d45914f3a44c8c997a2dc2d43f8751cc1465bae22ca2c4c307d4ac53c6155f2a630ca194b3025c4b48452ca8686d8e54946688c8e528671a6614e4ac264e34d4166434b28c0aaa5a54b2f2584ac89728213534c8d8c34b44d4bb0c14cc4ecaa94f4ac4acad42d1d)))
(k 9 28 0x236519211b209517c5e8518b927c608b54ec2e4970b934c658464b923c58c9b17611e46c90a6629e2166ca7e1ca3eca993f21c3f8b1827d194349f94d0e9133394868a34b49e8a98812969282c24fd4b1625ccb18972a6ac92510e4f57f0fb1469d89d97f4d44fcb323661834ce50e92ecc59432b614c96a7e314b09850e548c5a8a78cb4944b4612969989692a0950232ecb8a6626c55c773166d84c8b946c494b313313a1fd3d1f617246cb292d1d2176929472d28682cd3f0bb434ac97114f4a421a999d21330fea793f57c4b4d363c27cd912d1724e46c95925215a6994354c4947d88b1a650ca39292722865a92336a6948d87f1ca24686a420e553c2652d1d25d49e86d12a504c289fa362d446d0d1f650d0b14f4d448c48d2112d42c23d1b26a54d3b3341961cc608b915a2785653326c6182791609e5e84da7a27e6c84b846d3f13cb313f13f4cd231f610b29e9fa6a32e50c2d42e49b4cd2104d93d12d4ccac8974fc1795f5fc2be13c48533246434b08fb26c8c82f14228c9aade0ca5385e84a99a0cb3347313f21c2648c8e92725dc588690961cc5ea7a17a6c8a78a1a7e25c8d9662861969f91b30c21d6f1fc5bc46d0b23250cd188d9667185994f36c0d6162c58db4cca586da1a28c5c89711632c6984a9423a45993b1531a67d85d8fb38c38d352aa27e2b2398d92c254cb2839a5a29e9a97111a266c28b90fb5bc4cc5d93602a9d8a99592eaa0a164fa3a0a38a33ec85a1a36454cb50fb11eb88530c25fc53d630bb15f46c969434842c4db08f2ae32cc38fb0fb1fc971572424747192d0b926438c9727c55cc308d91e50c339871461fc1fd4f23254c8598f22c25aa98a31c619c8d94f32e50c65d2152c2ec2650b12e4f44748b15146c22c9d09716a23cb295536427a60b622462d4c51b10972cc6116521a6188e8bd50c30d2d0afaf250ca099521a4b5214fd13)))))))),
(br 148
(br 128
(br 109
(br 82
(k 8 20 0x24235c4d99a2b42bcb745c3452330a60445d6517e4ec2dd1f2362261323451b0ca45c8f87d1265487194f17e5d8668a79ae44c538689d62bc2a4bf0d726d2d11b23e6789082652d0fa45c4588f9a25485519a228678d112e2ec0e8bf14e1147592b2d245c9995946429c7d91713216e6887588f96e25c9091326658ca695212e2ed1911f16ec288f8a90d744c998fb4b43344b86925a4cc9b5144ec19e2f8a710629e6b8b32721d6688a7b368f84ea5603347c5b97e15e2fc7b0bb4cc7d84c4bb17e126a28d145d35)
(k 9 29 0xbb0bf1948d94308528a25cb71962366889b0bf04296623234893264574908a713e554b70fa7586584b8a3126329ae1f62a821416e4292f654691363dc8b8ca9ae5f49d0c115d2dccd0898eb1ae33454aaa508a295a53445c16cd706b8549d63486d0831043f9492b21f4a68ca14e2a8899360aa1944d0c10fa2649303293b0fa6b91332c0fa1521f4d716ea286a1365683e99a28a44c5388f2462ec4b8cf1ee0ca6b8fb09a4cc8b92129232c458ad6144e8a10508ba4589729e534ab94725e45c228fb1ae29cc481749b1f42243698232a0a49d0eb3a42dd1b1545f89911f2a5552c45146b99d2aa3a49e89d4c422c1d65f93223e658a31761ae59865a46184264a70bf14e9084c9121162a8fb11f3441a4a10a10d22ec908551a23e8b287b45c3ad314d4194588490e21643084d1425643e95510a4c5a51ee6349c91b3562a42144e98131a229211d622eb4821517654b587ba822aa9689087f0aa4586594e11e2740916533c30890a7a152588608fa2846913d07d554cd1555345695e23e2aa759370e621ca692f0d345c162ae9ae1f45546693b262578608cd50c2fc5b9a21a69e84b4b711f46d1304299a2bc9b14315e3ecae97b14e19a698ab0b12fcc48d127628456a4223e35c29ceb1121f4a98758bf4c49985ecbf48468a6a1ee4fc959232924d4b194b1364cc4b9961625641a48546475))
(br 104
(k 9 29 0xad16e10a4f49a99d29a21c208931642d4c10e229c24ceb0a730c13e669a9224c115a214858d305a5b4598514398852dc4393e112518a713a16b514a91391d45b5850a299a0b24f8ad2925b5270b71542dd3508392613e47d353ac2dc658a730c8d02c91a1b4248229521843889d2b22d40c8892ac106b294510e6143687117e554478a70752b4448a315613e5a9a92b226a4e8a2196304d493d1552d4594ad16628c5489aada2e89a8eb19a1965a95510a3e8cf25a26a2dc4bc8399618639883b2a26a9195506542cce86189d09732d59065a0e3e91b22e1963ac5689d97e1cc51a3e0ca2dcaca260b7194930eb14716e1f49190e428ac8bf1d49905baaa634be9192462ac2083aaca6a4ae85530a5641d5132da15a2344b8a31762cc609852da5654d1d630ca28cf152005214aa9324b49b0650aaa4e2fc9796508fa6a4ec710a41265a8a244c2dccd01896a2dc6682197e145450cd2b419a2cc479450a41e85125e064758cf156a68c308f0870f60e43888b13a308512422ac3ea5a25a16ea68451864d44e9910899660648f896a7649c679450aa30c7111607110a518ba0525a8a68a229a1c8ad46412f4e46525a0344b84d4a28523882ac971864b466b3a0521a86695a19a468aa93a07124d4d0243ac6688593627c26cf7276234938fb28622c4cc4f842a161168f88d2dc11e4294e1f421418cb738c1c4519861832142d88725ea685f88f1261744689f2364b45b94d186679120bf20e46c4b8f74ecc988b1c649c4ec4291324e12c318390ca234c496e166a688d92138a27c518f725e624cf12d14525a5b94d1362ac67a9e13e29a4e9d60c647c9d8312d44995215226a5189d1c616e8984296610a25c3f88b13628c538933ac514aaa5e2b23d85b95619e618ad264a5)
(br 89
(k 9 27 0x1823044f93245c9d84d12623c5190e11f4d4af0af1542bd310c12327586089e9d62b4b708b91a4d8938852d42642bd1730c16a9a8c34dc1429385a95e1544d84c94d2625499e26a4645a85a9366b8508eb2ec3ac57857935064718b710a5f8b599a16e49c8f8a58a6628548554851324ec5f982284554cb1ae09d15436a6a10e3dc7b0eb1ae26c7d0a4aaa45c5f9211425782745505d2145f89927c5344d4452ac154509860aa5d84992108545c2e99a13e21430cc123467832ca908a22e49c8989394e57426cfb3045d89399e30d450871ae38c4d93d2266346792119a9189588f95e2dc4783e9362ba679370cf2a48c8bf314690188608cd19e12cac8bb146149391f4cc9ad30a0240e89908fa8a1fc4f8cf11e2ec7195530a4f4508bf12e2282295a0c51aeb58bf1c654896a4627432c3ac9318a48c8d15510b5157d0cd13a5b84e897484b10c511b137264bf17622c568a114533445d2b0cd1165e4958ad4843e84ac8b33c484610ab93724e27c8d90a17e8f8510c22bc508cd2d422c55d534b438ca712d3ec4b4a695530c5540e5216642fc534a915745c7d8b512b28461854a420d2749274d4a5)
(br 79
(br 154
(k 8 27 0x195304870c13dc628a30e90f728435d1f15e1822a9450c352c65861a424685b4d7176564a28f724c5f85f87d18621c2286b95211a6093a1262dc4688fa422ca7495317e758ab9210e45d86d0baac97b13a4cca29311d62342bca90c152c484d71261ae7b82b2328a14842a96e15d21c6b98a156274bf05748d1943e8c53a46903e93a13a6088714414e438a10a92fc5b8cf1461ee578518fa10e52cc31d24c82a8c523e174758749ae5241887d17e24c549452d41ae47c890c31ac3e8930ce33c2bd4b2b229c5087b0bb174438224af17629c499d228a628f70a72fc4841c4d724624c5d91723e2dc288f72e25644385197e0e2548a727433c284c323e28c328a717e24c288a92d4a5)
(k 9 23 0xba47c5145294f4b442d452625248b25e23e4995905b94547c4389b1d60e55d4fc1169fa4611618258a32029a16668a51d635c8c9274cc514939f623e294938390ba48c579192d424c49c6929c6191311329e47c33d452322fc47ca70cd29a859330af3ec6188f8679425a88f8cb19e1d49c86798a52cab93317e2d45d4ac2d447c935544287d1124e85d06a0e45096d08a25a3ec7b84493a30c2dcaf1550e4678aa48c548ad1270c30c35344596e2c430d0b1524ac534cf12d2fcc28ad2943ac4294e0cd5343e8ca16eae86249c8ea2a45283110a24cb50cf18646821c758ba35c428a70b12dc32cad14a2fc2949388d3343a4b508b30c2c559515210aca7e164194a915a26c26d5d0ea1d6919190cb44c5089d0a9246428af0a91f4618ae96a5549913f1132ec7194913911952cb69ae55c9086997e25c52c485392924fccd1133dc524aaa6614a2bc5b94930c17e9993f4c452c44d3115a13f4c426ca95942a86294216e52caaa9e1f434c870cd5b4246668b1226ac890b0a152304b51330b148ca497d1332dc4591f35c1a65b9861421a4aa932ae860843aae23e9f86716526cb785b90a4cca585d9ee29c5584da921767185fa322926989913f23e6b8c3514142698af0b735c334a50ca2b48c96d18655c9194949d17))
(br 84
(k 9 25 0x992bc234329821821a9ee4bc4bc53a8a1829889b0a2a5e7589790a23e594cf09928c908ad0d7262514b7057aca5d85b89b2fc0fa9aaaa314d732a4c4698a11163ac6284393152ca281953528a3145397e48c4bcfb0af4842bc5f9761ae4689688528a234a68fb116554515212dc35c6299e1452dc4b4cf1563ac9785398a9384d4f724235c4588f25e2345d8cf0ca1d6a28c51f4554908a2a5e2fc9b1a45543048f845996a29232ca176628bf0a2a2e5949925a898ae91713f13b24c26d2b0992dc4591733aa289d1272562764998a10b5141f51f2366549388ba260655149b1121b45d14918a4ec4588715e574524452ca24d2d05256d3152309da7e4ac8f81d1322bc9684911229a264351c65f4918b7312525810c111717e62aaa049515212c44bc4fd4b1ee44c75821c5d22c5b8629623129081b8c54cc2dc990f713f0b75151f2364b4579212fc3ec8b90a1622368b9c619e2144c8bf4aca50214bf1462ac6b97108b45c9a97d2da529491360b414b35c8989b264cb09b2b45d836b12132ae87d18a284b5)
(k 8 30 0x30d1320e0d25787d1264b43d8ab0ba0f65d874a3e28a7d8679ae26c5394a32c534295552741a85b90a5e42855d0a11860d25291a186154a28b70ca34c1a9551c41c4ad0cd0ad30c752849a93f10e2aca298928e48c1689327233c9e8290b20841a8450ba32ca49592ba1c45696a18612730c8f93727a2745b95d0da2341a81a15e3d8a28923ec32ca70a51d426c9f9a628a5a96213619e5a8af20e4f45393115a1472bc2e9962ac2ac839a629689857a6a0a732c579d627641cc34ac0aa578a2976484448274c535c2bcb50d7264568e30479632564d44195e35cbf95d10e5145b9862142aa6298d1562d45348f85a8ba90858aba3a44e86291a2b4428a6a8a1215548f8ad34a314a2965294cd45c35c334ab1263ac9392d27632c6184996e0b717632ccd1ae8f8b791b27e49d230a727a52c9f84c9ae9a89f8d716e49c9e92d2bcc1))))))
(br 125
(br 137
(k 9 38 0x13a2c43958f25e6acb19830ae284968c52e623c528c329636415ece97331e27cb1983485270e619c0e52bd7b242604318d91664ec4f92e4dc32c6b2e224e688a32161a2ae95b2a624c5d8a785ecdb12e54427d6f2b25fcb9a4e24229427cd14dc36d870bb4bcad93b1b23142dd5347c54d1b04c4b1af62a4a292f1429393b2ba56c6c825c9d112514d113b5c432d211272b653c3f8ce21ca986089b1a22cc618b14dc30c4852729436c528d91274848f15b24c1fd870a115e25ca88932ec2942b95d0d126c5988713a2c4484c30a12ec112688ce24cb705b93754c9398a878a28db23e186728ab14646c9794318a49c5da8e1431272966596f29a30c4992d276514ae95b2a646d2135c0af30a08ea78b52865d9473141fc0b257a965a45496e1ca618296458812ba4b4c5186b984bc9f09c9ca578932865149b0e616e5688f0931712bc9295d0e62acb692d28a30cd70c30bb31e5ba421826d8b28b709f4b4d10bb18a53cd914315a3446092e1862bc548c125e2c66b96f1b62cc2e62aa6ba7252c8593163c5949712d16a688368d133e2a49094251c344d949d17)
(br 107
(k 9 30 0x2c42847f246588592ba5a42dcdb0af2a43583f92631a368569b233e9a92d45c52d451272b65146c89327e286618cf29236c6592b4840ba5dd1716e4d4919311b69293b1214cc5bc6291b13e1b4408c30ce152484d31b24c4a292713124e35827d1721c6593360c236938a927e2ac498cb2662966994f19ea382c4a925c45cad94918250cc793124a117484ad0a91860a12a453058ab648c2993527c989254fc4fc6189f93e328929692ca574a89452622ac618b726c276544a19272c43a8c31172dc2c88215a2c43b0a91434845b8c609320449c9f31ec18b695511734c9d90e1214fd2b047a964ac9fa8e286136a49731274c44b533246196a389fa5623c2bcb705695e8b84fa4a6d86d93b2461629993524246ccf15b0b136427d3328a18c369352342a4a584d96e18c958588ad16e2745a871256c88ab28e4d467a9e8a85893f2429b8484af18224cb68c50d64c43054926e2846c8a79a61526792514f4ac9d8cb22c46c4acc51152dc6d8c314a4849b9460a134cb48aea36126aa824d172bc5156525a22e2a4a528e15e6d86991b152908c499e4946593b2a297845c969524ccc288728e0d24bcb68a533e53ca394517d49d3f09f0af4bd5309da5e5dd2b12b48c2a49393360c45d5d0a928c4589f8aaa4e58c4589b2565dca9857a8616e6984fd271a645c969862564e4cf484484999274d50716d27653cb193125a4e4a292724613f1864acbb9531a633c9c94515e839354853d)
(br 97
(k 9 30 0x43c908a484ea1e16216a43a7e0be3994212e28c850b192e28c6991e0d24844f0892422d47f2429096a2344853518a26d7304792e3f83294e42c565a709d16c49d9d10f60445c470d31ccd907308b96aa4a8a12f2ec4e91526a1cc5193f4b4564a4858a5a6788593d11750c50d2f28e314a884b9a652c11e38d1711750c9e88929693883a6a22e9689f99e28dab10713f43ccb1494c433d3b028a1e21e8b96e27e0a743c2ad0721c41c26a83a927484d5074543a4b715a14b15a85ab624e21e4dd6310f4fc6788390b56c16aa49372ec5348395e29269885a5a9089d92726e23c6c96f10a20e8594613f43c56caca0e54c9ba5e0e343c85a6232227e988e949425ea989d1a62b4bd9072e61634dd3f13f4d455456a962b2a28bd94b5f41d25295e20e4dcc096e1355244d89715e9382faa29594fc9794b56c25c69935494524408d94c51727c27ca484bd1712f20e20e4b93e54445cc156427d3104ba429d8a31072bc4c44b0a8a6e9a9474ac524989632562851b021ca12962bd490432d4364990963044e88d24a4c4ad8a504da2e4949d91b21629ce915a26a958439772429e84e96e10e264908af13c5dc9f91b33c0fe9f852a1e4ec9689e92b14a33a6e24e43c9e95526e11c6093b25a32c678c509712cb12cc12e2dc608d90874dc5d8a12928792d12114a5943585590e4b4304bb09d23ca389696e25e4fd4b15543c285312928b8a38b70ad4bd3d0a114a67897a3613e194524852f6518508979022945658314949c1ac4b0a351c28d3516e1422e65292d13a9085d99e839a22fe3a450c8a8b7242ac89797f55421c9685295e93857b025e45184b490a2e9b8569962e69593d13749422a74a6215545c9fa8a22ea3851a3615e4d5491154ec11a4395906b4ec5552109614e9797d06b2942dc810410ad1accb06596e6282d94625e929470a7112a48ac965159524b143ce5)
(br 87
(k 9 32 0x20e58a7e0b14550f13f1667485994612e6094327a5bc4f54b1a62929886796e29c91859a3627695874a2e14911533c7192d27a4953b2965ec5187f1364bc959432de48c698a70c145cdb095a2a4f52110f07188929252d0f1626093d146314c388f90e5349c92525e1fc539212864ac9186da2e5bc528d3176729634e4da92d31248c569312865449d9871171513a50f2ee22e839491b226a9f88b89f07d30426a8390f3a4bb09a9b232ca911752c1ca589c620e16e729464f445d2f10706293e21427cb10e652c3d89910621c54a2e4f4518cb2766988ba5627a4d4569311522943e87b2da26c4e8d496310e284a698114a5b41f5892622b44793513a8b8e336c43c4d4aa91531a26cb488516a284988ad31252d171462346093d13232cb30a92562945b91f11636c5993533c33c748be9a65245193d2a218a5ba36a7858c8b923394b993127e2ac8a8a308a982228870e318a598ad1151464684f8b222a5491b26a29422a62826cc545cb70a32740db1a48906920c9e8c51c646cb110f29c2f6879630ab4d4968a547c4d45ba0e1462a4d309f1a66c8a597325e5a452cdb32e5dc43ce512e21e9d96310f29c5256f14950c65cb7a7e2b42a44d51f41c5bd2314f27e48c5691f4c4cb06d9964ec5fd152862ac58d1f24619643cb70ea2b45291748527)
(br 138
(k 6 20 0x9f21c5b8a919626a8388f12e38c2dcd349c9883f89928a48c968930d641c538b71c66084d9461a64fc5a8a322e43d21127524b28a310e4d8b116a54cc798128e4b44f8a727632cdb0e61d25d8cf)
(k 9 36 0x22e08b8d2a490b0b73145088ba5a4fc9b15947c10b2dc5990e234548ad1822b2a59a216225a62ada12d22e5b843a1e4fce30d12da518a290b27a2c48f93312e5587485a8c50b638c871f421e608a14c45d89300ceac86927c4c92d13a1ac468ad27a9389316228cd90b134c4d4cb0c11a624c34d1725a4d45994528e5bc3e91f2563646d8cb29c38c29cd316216c6889d1462ec5686095d28436c7d25a26285947126364a791f0a731465a5e26223e878690b53646d8a716232c8f0b333c34d25034c872c63045193111753d2713224c9f8d91a22ecc087d11e43c67a3624e29e5bcc0893146514b726632c9b91f17633d2310f10f2dd3b1271961a45589314645c588a71a611f26e54ca191721c6596e2ec6791b4841a216e4d49d2923641965b96a38c518a908734c21cc549cae95325645c5d8c119e8385087510a364518ab0e929c730b70b51663650f25a16ea289da7e4bc4b8ab1d21af51447c9bada5349889ba6624242cbb28614521d4f1214bccc99e15334547121176344d31a650cb288f276a28b719e1a69a890aba51c9b8a2a9e2f6979532662846889d88b43c2ece31452b4558a330683843c9099e5889a89b94f13541d0b27213a364508b143ca192f083a8a5494729a6284eccf4ac43c988bb085a8a5b9ca1a62ac59859a622dd251212de9191b041d1f5145150f26e51c978c51324ac728a116246ca70d90923145492514e2ac4c8ad0be52c1c4b311e2dc428699a22965a8ac9c643c988a11d22c5170b721e47c0f4a32422b43f8629173a45088b9b214658c728b70d21b27493114e59862a7e46c344970b322e53ca18972e65948f96a0d34d49da0e16e29cab03fa163949f8a70f67186ca5e12134c519629386784f9520d25b89b28649c2dc5b1a62765087b1262b4968ab14e4bc5892336ca5))))))
(br 131
(br 104
(br 82
(k 9 31 0x28c4b426e8599a08ea18a1093a163591908b51433451ab62469d96e16e4382d92e1ee30e8586b23e50cad8a6ab26787185a9462285a92724245c9f97b28a25cc1a5e4ac27c7b10b25e2d45195607a23e6688b0ce29c1f8872324aca289725e16e5587b34c13e519430fa49d131d60f71ec668eb9d60c5aaa0f6a2aa645c4390a19c9f8428e620c0f654c8b92b2ca5543996327e8f88734c01518b34d452c633c5193b0e68f96d6245944ecebaa24fd0b05b4d43ac47c8527c3344284293b27442cd328e19a5152f0ce1461064288f9a619ccc9d6288b592b27e23e4fceb13e5fc418a302d87255d3b13b4bc2a55d14533d9b13f13f3acab03e90a8987584cc6b11e1469d94342c28c9f0ce44ca28519ee33c5383f0711cc418ab04293233c7b8830e627ca888a1463d89d9529697e030a28a8a44cd91022ac9d85595228cb70e21f4448eb25e4684283892b062139464f85527e234278eb09d10a338730bf20c3a87b08e2ac5148b07d1346983e92e0811f4309b20ce508428a10a1364b712b07d28ccf15b25e514aa8978f633c45a86156334e30d92ca4bc96873121284a706ca422425090f04a674b29370d632a49d3f13f4945ed1719e24251835a162165f8dfa764645591e6184b8b506328c3d89da1619c8b93f1562a4718eb116284538d311a2b493)
(br 117
(k 8 27 0x182668412265b4bc8852861f42d4d90752243f92108fa6a4688b08123c259470c328c6989a87d16a44cb695617e5384949f15130cb29550fa29c5a94211325ea692d2ca25eaa8851a629c234c124c0412a63a86b304a68550851c424c1913528c9c8aa8439822ac34d5d22628c6692d284554428bf25a4d4518ba365590234812ec334ab12629c5f95528648545125135304a90ac82d85a5f8a904b1f42ca5fa5e1742fd1310b33423cab126364334a10a990a5185f8ab49499)
(k 9 29 0xb510f1763584bc6b32c2645a9421425187d1452aca18196569322054529223c538a10ea27c9198313a1a632ca686093a25c6c9772924bc4784e93eac89a8ab5b45185ba262b22aea2a420b7214a91451463e85b96a43a4e0b2264bf0b528a29c90959152264cf10f07310a5f8d31161825b8679762aa214a307e102268a295a23425c564c113a89844d450fa2ecd90810608ea2646788f27e574a692f5641f4a32265940488d3225089a85525a14442897aaa2fc898a315a5b44105089d4bc5b8bf26a28c20a4a0b70aa3a8bf1462ac6592d2265b456945484c30285352aa5346c8b519e23c4d4aa96e438bb17e1cc2852517424e42c7b8970fe568990cb5149293511a1653620d69a9172b24f8a308910245cc115542c27d2d1b250c5697615a30cd30a313447c6590b22e15a32c9f0ba10656c929553649d82149750cac92d0418ea54c8b83924a10a45c8907523c3685f03fa16569321325196e14330c92893aaa20c38ca305d21430c8f0812b47b8658fe5085b85b13e1842dc7519650c28c42a1623e274a28451fc2644f90b0f67b82144d525264510c12ec2697e0f72a207c9f1161f4448312925b49a8e308b28c2692728632c5096a28a47c3e88faba09932d3511f49434c8f08d52426ab79172b244ca10a288d6244e90b29a142b48510fa564be9792da5745b99d20452431246a4a2a84085516e5945450b4b44944d0cb2d4ab33427c4087525645c93)))
(br 79
(br 139
(k 9 27 0x554a48b729a292484aca7e4ac56d330cda7e9b8cda5e0b619a8f97e157205410a492f2857d0619023a4899a125a4d4ab0409760e64d4c3162304748c50a121c5eca291614a3f85d8a52fc4cc6193628aa78459633164bca795b17e6b89ba261062d41ac4198629c304d716e13a4b9d61765aceb4b4999af14a5b4929632561764843f92f4dc4b57312e2fc5ac30d5926aa486b8969d68c875896a6e5b8748cd12e2dc6b8a712b20cab9b212d285130e30bf2dc4b90a0fafe0ab06b2eca128a5b4b989aa3e3648c8a915a1025886c9912dc266aaa4219a5f88f81a9326b850a26b488992603e284af07f2165ecc39570e6156759630a92fc538af1863ae47c5f8af2aa4e4b285f8a25ccb19330c54dcb70eb2668caa62269186686697619a758c114a1d6748d70af44c4984fcc320c20cb714958c27e5ba6e2263349716318235c9ca4628a28a9f9494941ae9fa2a137334335631ae48c498eb4cc314b99494bc8d)
(br 144
(k 8 25 0x918f72d44992d1560d23e96b10a32c35c7f0d719e2ac5b97711a4d49399a1c62345b94616a3dca50cf0cb1f45f8a55642d50f0f716a1ee67a8a0921334b54d26e5244d8713324e47b97628a10a4549b216176718931452dc35ccb2d2234ac9274fc58c5f8b71c64b45d8cf5042ec4e8b516e24c96a2624e196a08cf2bc3dca70bb17e2842153f1465a4938d715654c2a8b719a2bceb1530cd2929f87b2824ac32c5a9ae33c32c898d943c5ad2d16357430e67a4626a29293a6e1d65586594e27e52458d372ec8b0b71464549a851a5a32c5a85290a2da71856d3522657885a560a52149d0a125a568509732264acab93f19e2749b96d2f2ac8528752da22c9a8af22627e9685291a4ac7113513765432c8d14633c56c9b2161369594508e2aa878b48adaf69784e8d92ae93896a264089f96b085564468af524c3)
(br 83
(k 5 17 0xe6a49d62ec3ad1f17e4cc3accb12616e5489aa460c11d69aa9e1d65896313614a3ad2b11a24e7b92f)
(br 149
(k 8 30 0x2fc34885142364498ad1621fc4688b0bf28c11ccd27e2ae6186198a2a299892aee1864d8c893b2a433447d910fe234a088b26667d6d0c32d654c23a1633208e61af62b22fcab0c526a5dc998239ae55c6188d32c47c6b99e08e3ac928ab1864dc45875b1e898b683e8cd16a4cc514cf24a169131565ecf707f05b28c998f712651436451935142928658a344c32d1f0c10bf454619d6bf86588a9ee4948989a9d630c30d592bc28c4d9771563145349295e564a08c12265ec4599928a32d23)
(br 159
(k 9 25 0x3345f9251626145483f9ae18675892a5e114bfafa6287596e928f71d23342aea293624aa8820466ad663c61a922762ac4b9452c6859372d6294b997b2763acad9952046b8ab2fab68be85d16e87821666afe2fe7591553c53c57569186524ad94522aac83e0c52e6bf93721e6146b9251523ac5f8f725a9a8102a485ba2a4d44d4d71ee3345299507dab12624a8f875854b2a334116758ada4a3a4294cd11c618c0b3218a3645b45d16e6b84955b4d42fc4bccc8cd19958ca68b1655730c316d3ac4d4cd2e6658b68b116e4d56507509b2046b860952a485a8d729a1ae8a87d0b13349a8c32ca1952ba8f9151864c8a56ac294668ac9867181685899a1f4528e94dc33458a9e29218232d1f29e5cc6289b1ae1068a83a8b625c4552f0bb2fc9b8628bf26a365251ee0c14d41d50b1622945f8853357f0d457835c7496e3ac2dc6b9823343147d0e95042bd9b11f2ac2bce309b15e2946c8c53361f4b68eb156ac86690e24a9786b9ee0831a45295715621c6b89b2fc56c9d9592da61856cc321638c4387f2823dca7a2a1422153754c5ac24a668e32048a8d70669025586695e12e528979321427b8ad0999026084592635224c548a50cd22c92937142614cea6a2dc19a5b9d22b61d28a89aa4a524c3066a4a1c44d8850da42c4e8a922a574608669322b46b8c52820ba458e91863dc872341622645aa8a16c628b594f2dc47ca2999142558af28258c5142c54f4b4565490cb19aa684d4cb4dc196458ad1322a453cb1306504748a516a438b49452b2618a48d74542dc4c9ee4bd27)
(k 8 22 0x428428ad11a454cb0cb494494759760f72d61cc4999e5a89d97e2b210e618891ae18655c66d3b0fa61c4ed252921866586588914660887a6e5f85195930649861942234314518b71ae14661a4e29e28c878c31ae186758a793b1ae33d270c361c5a92511a57821e9daaa35a9397f2b66048f849d8953ca28d791f19e2944594f2a25749c9815642bc3db3e2aa2aa4c95b14a524c38bf97e24e6190f23e186578a896a17b1ec8b64432c42cbf15e2ec35cc12aa224112608aa292a684494d31433d3914d2941d64596ab689987b0eb545253343ac6188b0c328c54497097232578b513b54c3143e8990fe15e678eb1869385d96d4dce92f616c1a8ab2725f8bb1c6234678890e32846c49ca662765b8294bf564334b6a4e09314cc11372fe4c86b8c1176438b687d106579253dd35))))))
(br 84
(br 82
(k 7 24 0x1a643c2acb70f49688b1533dc4986fd3f1a454d3515e1365d89283e11617ea98f61a693822c3d3141ec5750b28c42ccf12f2b25349a85faba1c52b01ea2e8986c94d25a24cbe9252c4116a69b12f224c8f88517e17e3e8af0e29085ed2d17f5144292536254c3152b0af664878ccaba0fe2ecc1a421ae364b19571a6c4869a4e5e55511a16b2dc7593303e9b25d927276132958ae99e28aa7822d172d42bd7917b4958d)
(k 9 26 0x4389b15a554538b512711f524608c527e588bb0e65745f865853a4e5b89308f26464d2b24a0a344d3b0509251824089325644c4b85597e54c9088d06096265843c9297e4c85a95510e5b82e8bf08d24c5b88275851513075956628c108d24c418969c626e53844cbb4844b4b49362645fa2e1b22d4c091725a5541531f525182534ca96211a508b69262424588c9322dc2644d84b99623e558cf11e4b4b592312615b6449d8ab2ba49c7596e19e3048d12b44c1245ba4216e45a8a6b8928a78a79255248b862a825a4898b745431527125534495811154b4555212bc24e5583acbf19e49c0c9451822d49916e24c1321cd592762fc49a160e69082bc59234208678c528c2fc578209ee484d74d42ad6b28e2053f162302929ad12524e51cd68a75a4aa840aba27e0489285797e4ec2bd5914e55460aa60ba1684b4ab242a68398909d624a578aa9ae32a4ec92aba29cb723216234c23d1f17e26c6b92d0b724a22caf45c35d2307b95e16e6b8c118a4644ecbf28a2d2156a99d623e8587b9021c615e4c8811a63da6a0eb24e4cc9dab222a9791324255444d2514e2d4a114533c21c22c438ba29c4192105d2ac4d862a261561c8a2a4619e4089d913284322459629587588b2262848a8c514e012579351322d44d4aa867ada6b9260bb33c558bf0ab25c9d9450af1ec4789b14f49c4ec578d748c454478a129a35c5a8cf0cf0f45f875a4a1564293b2041744088f5541a6a28cf22a5346b8b554c2ec50a6a1ae49a921ee2ac2dc494f72bc5151312f3040842c9ae0af654a123469))
(br 69
(k 9 25 0x614b6a72564a0a8e5fc58d453222d65d8668a2a264b4106c892d34ca49352b2a78698d629e574bf9553a423c4b4ac9d69b848c69a8a2bd430509a61744d86d1ae1434e5131023a45b89c90a47ca49ad2fe30d5319f08750c970c30b519f1fc369250b73644d8850d3524cd1260d61a6b989b10675847c5d86c96e6687f29e14a438930cd5cc7585b1061a655b2218210e669420c52acd70b516318a2ad5d0da1d6c292d136524429350d308f2ad4f3a43145b8d712e5645089b17657885a829f8ae9d69294151ca698726aa890b22e47c33d432ee19e29d372d652442c5789e9d69d88b858aa2ac815a69a3e2945388f9d616a678588a516a2b48b9361829d91351451c5793707f2167bafe22e44cc30619ae3a41ae9297d286534cd2b219a30d0b0c33ac564af4fd2b24e43c1862a8cb1c647ca487d04d8b709b32d450cb5349c96215530c8511324c32c5694e28c34c4fcc32ac2b4d7058a8a6785895e0712753506195e3dca38971d628c499451a633c6b84287f2fa1ec518ad2749a9120af19e9a8b114e2344294204995a228c316e33c9b9591362bc4489d1425d84e88906ba8a568ca0b733447cd31460d2618a711a5746b89315613a9a8ea10218633ccd226134578d71962a65584092614e508258a38b7334368ab2aa1fc0a435081174b110b1561fc7b8d757432c508af4d40b150caf12b28458d3f0cd514ae85f0b71fc175490b747c6b8cf14e216334ab1263496a1620f60fe2488f10a29ca10c32b42d4d705799a3ac9c8b1a8a2d4559952fe28c898b5a4e2aa958b69634fc5553707f1863ac5586951c25aa6a6a29a5548f94554c890a18b71a6b992b15363c5151f15623eae8b9a6e2868986690a7482869f947514519530bb34cc38a11ae1ae578b11373ac5549b8eb22651c3a54530c58c555451d65b4588748d2668534a1564d929521)
(k 9 29 0x43817ca125c5388f0b1524c30d347c0ba5d98a28a608176528c512626c6092d514bf058a8a58c6d0c36ac9a97b2d6574b683f31e604cf983246174bb17e24c8f96a27e515690279862fc968931565bc5391f55c28a2f6978a497e4b4358508e62ec2fcb713729c5248f30d330d917e55c7f14525e644ac8c32c610e96869932089294bb0fa2343d82d4890fa4b8969d2156a485d9362926c84fc8716a2eca10bf5dc2dc4d87f1563a44285b2b25545095d0614b48f19f1490d34b4bf18123c30d6f1494bc30cd912d2dd3333416e38c3d95526a6692d22aa781269f8fe4cc478a497e1b2a285ba3e182338c79732c656c5294f4bc1ccb535c2fc978932a6234b48b52e621425cd90fe8986188f05b2ec30c9714d25e5a8a71ae185514c10c3182ae93524a18234cb99372dc2d4608239862ec3d86291e25a5b897334314a689314235c2653514a14a8f8c307f23c23c970ab214e909691e899d60eb1565f8b719e234429272262665d84e9b20854cc5299a155534b10bb22aa086685fa6a2953f1332b419a3ea8a16e19a5583493a1125291314d2844fc850ab4ac47c4297e16e568959265a815629a66194568758614545294534c2dc3f94512e2847b8a292716228cd304f32c284bb16a16a5692b29c1c46b8a711a4b46c8ada661764d83f92d44c2eceb06992e2d423cb70a526c428bf12d3a4156698b7162568528e926a4e99a8b8978438b661c898732c62d450dab16b49c284eb21e17643d73053a1eab86791516a2b8ab94938e15cc0897ae64b8ad9ae1b25b8118a182312f5257b1765545a90f19e6ac8f0679a695869853a5a5cc9a95712f3ad1709d0c481526a528ad1622aca0a5a5f8ab90f12e13ccb14d28a142479a517e1952952d0bb1427496926a28a65856b3a1b26b8699272b222e46a921b22845fa2a9f9869093b)))))
(br 133
(br 82
(br 143
(k 9 27 0x1554ec759592624dcb6843875a6e2c4628ad1ca15a9893b0bf3a43a45fb4a464aa85ba26ae84fa5e19e958b6a4215a4aca72fc4f98b2f65bcad9573362248c9633222a46898d2564bcaa9131d653d170cf0e52ed4305f9373ac6996515a28c5b8cf2c654c958a72a243c72b0a0e54dc9893b29e9385d8670ab0b510c64c4cb5256429ed4aae5a4a1a7e1762a8c394e22ec68c583917653c549692326982051727e5689f95924245cb30a7902a881a4b522624c3e8cd0d345ce50ab0b333c5d8a71d643c628d322c2fc33d5722e1a653a56a283653f24e394898bf2f648422d450bb4bc3455108b50c2425f8b318a2ac5188b3ac31469858a4e4bc5d94e9685f85a96e09e29c4b8d31424c85099e132cf8270b34fc2643d0bf1d49585fa2e2b24583886c9464f8388bb2ba45c1a8b517e9084f94f22e22c6c8a111713e2dcd12422e8909ca11734c678bb1322ac5a84f97e16a7591b24e50c33ce5117484959d21a22dc3a49f1166047185f0922ac508bb08b314728b333535)
(k 9 27 0x6897e34c758b30cd10213e718d116e3dc45c8f1a619a4184f9d226a538988b51863445596629a8989aa861a2c294213e544458b346434c5f8b311613474869068aae50d352ba614bd9132a6aa8879521a28989b5946188f12e2cabd8a71d62ac718cf0a9137344bf16626e26e66a7e152c082aa8b93f55c698bf3326145490222e49845d371a6284bd8931d2544c2b1e4289f85b8c31a633c6bd191522d5650862acbd9852ba4d45d87ba26728498e516e2049a98130a38c618cf153464a18a70852fca7a8a25e29655c28d270d22848b8a71760c345d330b33ac97a6e26e7196313750c7b88ca8a14b45c5d851a6e11e7588ba4e5e42dd5b0bf4bc13e7b9ca50d13034a66166758ab25e3dc5497b2c649ca2a7e96849d5715621c478bf14d25e4d5434840d6688a2a2e26c3985b05686b3349315222c908a318a4cc186428e908e16c6299e18669866a620873dd130cf4bc4fce315729c5fa561350872fd3711917e6894512d50c7b8a18c34c42fe8caf62ae56d5d0f7176395130cf12e50ca297b2c646ce303d23c2fc89a5e2fe38c7ba7e48429eaa97d2d22c49a9451ca22c508c518617e9095715d33c71869a6e2cd2b0e349d3b15315d2a69892d30a15a08aa988f0d14fc54d650b71d293854c96a4e60c5db0a9b82cccf50c2dd7b14f0b71d29b9434d433c9fa5e1274dc9f9c625c22c4185991e08c5885998638c53d57126116558d31760bb4dc8712e28a30c5d94f50c38d2f45c3448b88f44c50c8ba420daa6e9f95114644c908c52aa4cd2b0e9155083594b189b2ba3a53105a99e2849795515261d2b1261524b8a2a76166484b117f27c968688b54dc33ca30a9a6e938a78d144c13e4dc2cc7f07a4bcd12b42b4359632ca5bc9699112e21c9789b2da558d33dcd9))
(br 117
(k 9 28 0x34c588e93045a8530d628a1068f8cd2cc9e89a98a14e4f46693b21ca994326e0a14fc4f96e13749c9b22616e2ccd90c523c16616c9f0fe5344295528626cb588f10652c9b82cd1f21c21cd32fa4f4d111f4849789709f24226c978b32ec49cc30b69792b6554a894b2624bc54b0e4f48997f07e54c1669faee23e524978b14dc4dc5b0874b40fa8f93f4844dc27c7505d214989a22f64dca70a926aa78b289aa765b97e0c52cc6892127644ca59330c622c9f89b24c26a1a29d9492fc7488d2b62aa9089316e1a29e84c8b74dc6288b18613e16a47d4926e4fcae88f0c51265b8a117616e6c8cd0b12fc0d25f9324844d44c93d3442fca498659a1e2624848c8429d213e5a90f0b33344c4d90ab23c29c2ac8f9d26284b0479d217c3a88b2423349992f24c3046693214e438c598712621c6697625c27c3a48f94e21cd310f18a23e53a6e23253c448a91425543049b10e344b28d917623c62a260c54643586d2aa2244f89899a5944b44f93126c4c8a71422a44c4c1126226ab8a79a65b84fd371972cc4dc8930d17)
(br 102
(br 79
(k 9 28 0x6c8a112e65982b28d91424ecb197b1955750f0e352c5a8aaaa210f4dd2724229aac89b09b39498a6e63cad96319629e4c56514d49cbe93b4fca2838c5b931146599b13125942d88918932c4ca6a2ca49c9d8cb4bc4dc1f4cb3a424eac9061367b826abf93f18663ca78cb27628cb31c69581b25a92f4ac2d86511226c4ac6929e31420485157514535791354c47296533c33c5749a9550f7365370e518ace887a762567486c95545c2ed650569b22143ea62165214b708127e2ac748e30fa2cc5e54d2f64849584ca6a6587213632c719262ca0ba654628a34dc5a8518972569d8f71356249091728a5f84287332e2b4c09351464ec699271961ee5f88b1c6968b282fd530b69684092d34420496942142be8409ca22e56c930b74ec958a292d4842ed2f1968983949595d22e25d6b31e43c54d370934fc9d94505d242ac8b48e50ba4844b9272a21ca43c93921554214b50c3a564848793122ec68aa9c12ae53c9f95d5b4166d08bf15a53cc19a73124fc7358f14f49c9895d5145148d204264554810fa3148b860ab248458c2a96a24e53c5da8a11a11a2eb421c88b8689372b25a4732264ec5557f0b528c515270e91961943487518a644e50bf1062caaea9e22e5987282ea8a4b52115d234b719129e574b2834aaa5b43999b0cb2ac498658fa38c4591708324e2046896a1a2468a1089314224bb16625660846881302365314d51f)
(k 9 31 0x27e16a08b20cb72662b4898c305ba3e25c69a4e1f433c9b484a793725e0d655c5a85b91612e8992b09730c3d8871361f51708f88f9065b95624e44c458c616a29e8b9ee29e47c498ab5944dc2993d2ca4d42f8cf2ec2848f827e90a9a264cf2aa53c9788738c2d48ba1e14323e5b99613124c24ce322649c9b87198612eaa8cb2422ee9585aafe1363dd6f13d1269a850a9e08d53c4e89313665c2f8e322656c2d57f14246cb79564ec96895a3e29a53c3dcad0c34d453cc11361868796e024e40a9a5a92d32a214a111a30c4e8b1136514cf09a9ee08b33c3a4f7196214a291b2045895525a47c3dd0f1822dc4d4304a12340ca4093629e43c4295538c2145a8c30ba5690e5982ac6c92b1762d48b1a628c5092f0b343cc50439021024b8f718245c274ab0ba2644d80a4b51d232a8b8892662647b92622e2665d8a326e4852d0b732cb297e26a13514319654cbd8814f454d5509b22c47d171064c9132625b8e31761543282dc9b25638c3e8bf23e5a85f96617e2cc264ab2742d4594498d31961eeaa91f15645c750b343c2649d1465684d91325638c8f8429962ec4e8b30fa4684c9421362fc658e32264ac598ab1462b4978a130cd123e34c34cad30e52c879331a2564ad8f709e5b8518d34dc6286892d2cc2dcbb15630c1065549689b26e13cb717618ccb10f2763dca5933116498e3061116958890ab1f416e8f95b26e2b44589b1c621e3e89fa564b84fca58b32dc458bb0ad4dc718c350c47c55a5e23e4b44f48508530c5358918a16e7487d1762cccf04d96e0d66992b1c63dc5da2e29e4bcb791f44ce5))
(br 97
(k 9 35 0x21e0e5564394b6859286514364972649886088228c1d51324227a4688b9d21b43904e1b22883940a84f90e5bcad94314325d351173a44d5210bb44c690509324780e51924e44c4d4e32862cd7d050ab234d2b04b90e4581ad0f286132978a325622cbf89604b394458878e32de9a8cb1d256ca192127a44c59ad62b44ec10a4c87127c569491125f84e84f8a72646c8552620ae9823a9421327286092b27e4dc9686316628c8529a1424ec89afa14e27c8d15a09cd1090a1e5881ca9a8a11b23a49917628c318748d21664589f8d314e22d2b0a22c429c2c4e513f344344bf12c50c958a724e9082c4e51462fc4f52113f4acb28511275f4438d126a1382c4e54bc26a49cbc9633021c442bae504a49312fa1444693e678711324f88d086534559491825ec278c51d21829389b9462b43448516226a9e8630c138c4dcb508712e2fc6c8e91622ac29cc525a46c2196617e8a94513b0a34c55b0d14bc51493831a7a1c69d89ea7e14eaa8e939416c394e322c1c6879274840fe6bd3f26655c568a71763154313f18a2cc5a8bf0cf2d667cd09552669b8ab30e4d455ca74ac8984d4a109f36429d192c650c988b195924ea485dafe26e4c474a7e26e44c8f1a11334dd2d14926e4c50f17e8b90232e2b4719631465fc28cd11625144dd3d0b35ec43d8b13d13c2fcb29571a2ad846d0f5541669bae213e344588e91965c45184f1442c45fccb09e56ca29912aa28c32d0f1d27285f89b9334fc51a5a26e28c438e917e13cb19451628c921121166a191309b9634fc989130d32fc87a2e1431361f9ab26a4845994517f44c9d90f22c26e729152aa28c9a85197e3444fd27242644b19455bcb7)
(k 9 27 0x53c5b42ccb697755ca59692d64bcb19ab14b1ca31865a7e1a2b2871a761c696a7a29e4588793e1f45486584ec6c94933c4f46b0aa55429ccb0810d2608c50822347289e92e5989d8c538c568d314d2d64ecb10688e52cc4e8970d632c538a916a224718ad2dd370c38cf29a4b4b58d933e53c3653f4dc4dc96b4613708cd328a2ac41aa60cb394688a313e22cb78a92b236469a4216a15627a0d29a963564969825943a89d05b1591fccb0d12a425d530cb3942ac9ea421524484f95a2424686094618216e689c618274830e9aab251432c59a7a2348d9891d228ccf0caa8a554b105ad4f5647185b9624f4728e93151f22e149534b293d15a28c508d114d2aa4f83953d2dc394ab09f55c316a496629232ce91372aaa98a4a4226e6c91722e5489f2ba1c45b93f0f712e2dc3e81b8bf45cc114954c27ca92a2a492712e38c678b729c308ad13f27433c9994222c524659d24f45189b8a12aa30452493282598469b217e45c7511509f4fd2b0b70f71265d8a713a38c278ab0d633c598c115228c5f881345310e527a4c832cf714e33d2d26c1762dccf96f0e622d531c624c574969a24849585da2e5ec34493ac624e47840b361362d83fb0e16645c9705d96e2ba689b222e3443198f25623d2f0e517616cc787316a12ebd92f0c64accb096a2e4dcbf022e9b90e5b8bf1caa58b788718253c1d4658bb17e1744089925a1f4d112122e27c559574ac458658568fe7282ad2122e478658ab2566c85a87d13e1ca6882ac7f16e6584f9764b44b86897e23c10e6592d364b33dd13)))))
(br 135
(br 137
(br 114
(k 8 29 0x5749f4ecbe92f11a5544491527a5345683e9324940fe688a321c5883496a16a498498b53042ccc50c522c07d24cbf11b47ce30c493118a24c348ad2fd6508ca9e2d4569250575892a45a8d22c421c991166d86d8989a2264588b52a61a22cc528874eca785fb0e10e4694d0bf3141f4e327abd88c87f13b5c44699928e5746288f2426186199a29e2a29b8a31b64c4a293609f36c4c56b11651c719632e6186b294b11e938939592764f44d8bf11a32aa88a38c216a6284caca53455436d5149416a3d9160f64952f262116294b295927a2cc4f93127661893a42578b29450ab95e4f93725e3444c49b2ba51c0e4c30891d430c8104b9865a84e8c315a2bc7b95928e5f853c9f13d49c9884fa6e262a392515d4bcdb0a788149ccd05d15e2d4a392531411a3e89b24ccb)
(br 109
(k 9 31 0x5f89d8d111658cab8b60fe1f51f51c4592f2ca5349c84fa6e4ec2cd8708525c15aa614f47c8f04b976304c788f2842fc630971b12ec5f8eb0eb214608872dc23e12e5d8a1624624850aa1849b8672c628a609971a41149292f2a257839a7a1662bc8a94d1c626eaba4e11f5743d86314223c5788f99b0fa23c813342fc9305b9424dc55c8530e1a2c484f9521a44dd2711e60454cbf15e4d84956930e5bcb19811a25b454d5d29a1532dd452ca65c47d3712632e49d7f27ac283087f2da36e5b94727a27cab8cd32c594b595334e63c4398528e16c4289e95e344938c146411f274274978fe5f88b07d2ec9e84cb0226ecd83f94716e3189da3213a38c4586926c2649318909d2dccb1252724549e8612bc2dccd0350a954c9e92f31260855c7d15115c3093d0cb2dc154c126e16e32c8b12525c66962b883055709db7a5b9270be9829c89c93e29e2a4af13d6642725789d4946549296954466ca9ac60a992e9e9250ae9784e89916a8a849ccb29e2ae5d8cd24aa68b59571a2495315ec344b596d2aa2aa5349c94533416e5a97645426cb1aba1a2c382b49d2ba5f89d8b746d21)
(k 8 29 0x27c47c2a4bd93d24e9096a2c446971132314264c129e05aa425f9510cd2dc6089918a9d83dc9f2843345d9b21622c65a996312514484b113253c528c118a4592f1370d92f69088b1214ec2cc9d94a13a4f845ae62bacc84e93732c2c4c108f13e3046294216ea386714d544c32ca28a9296e30c4d8a927a4649393725e52cbc97d2ae4ecac96d16a23e2d6a9aca1f4908b88892a615356d1f11f3ac17e44a760a95c4a8996242618e30c12ca5da8a4c454c90995152294a113d0f72dc98985242bd84653d17e194279570fa4c4be89f1964ec75185242264d9075196274509253122042b44e8a1334c287d16351420519145152a3865ada25e47cb505b9b228e8f8bf28a1ee9d88f93a3ac978c30d94c4364e3125464a5574d105ab122ba294c388728e4589b13e176cd85b97e4985b8b327651c30d3d30e3148a94f1322a4929652624bcaf)))
(br 117
(br 143
(k 8 23 0x11e9f8625250c22d45397e1ec4685493e27e2fc46aa20b297e3353f14c1948b0a92242a4ac93b2ae5b57b159554a792703f97e0992f61f45a9492fca929e304c28c50cd24c49c8904f99a468519169a8a4937306544589451d256d190694f45542c4bf19a5149fa420b327e4d43883d8b3264bf0812ec27ccd07b15c2cc8d02597e65840a9213e22d21028cb34d490a4e4f4d15744c8c127666c508b312628ca788b16a4f455cd10892ec55c3487b10606a0f63084b2fc9e90e13e344550bf0feb28a291e28e9b84f8bf464668a78b149cdb)
(k 9 28 0xa31825b48d8b724e4fca293b14d5644ec6ca6224c6d86d9275ec9084999a1865886c9d22aa494bba7a0d927c8a8cd04293e538931525a8304a71b29c89291913e5d89893d0db464204d115e4844f46189b13e2dcaaaa62769a8a50b72644d4a4a4a1513a49e93b2622765ba7e2e62d4494af10a4545d0a590a296578bb2d6c589f8974bcbf0a524a0668936445888d1173a4518bf1254f44393914a2d4b35ccc514926248468a8e13e1d28b9471521d44686084693e9885094a1173a4d9060a2e6682ed1728e564d10a397e4c8a288ba6227e7493928e29ca98af2765b828a9f93eb6852cb315945c988b71575142cc68a768c858a7a27a90ab627e5145252724a2644688ba622a49a8578a4a4e6d8a30599b23046686d95e2849a96e1762cd3d0a90b736c5311711723c5f0cd0c52c49e90626a9d89889ea921f44c93510660d5707f15e27c6704e88f334d10b70b74f4bb9252fc2842c5492724c49e8b71b25386d8b116e45d4753c574bc84d54b10a5349d94f1425fcad86696698853cc152414e53cbb94952c66a4a2ba4952f09d17e9e8af02fd2513e5b849a7a4bc23a7e0a72dc5084f30a2244d9552b653c8c9650ea524978933144f4b104f9624589f89f93b22cab9273a425e54a8e1163445395d15227d2132c29429cc311712eac9650d90a3294d11171a2c785d0b9986a3861a9212e548aca7e18649d6b0bb26c2146893f32c2cc518994d41624794718a19c748c10b12653b13d2da4d52113b1a226cdb06090a5749293533261ca385492528e3485398a30c9f8cb147484bf0598b9986cb9572a66c45f8cb0a9ab254854aaa32e9e92715715221c5195317e9a82cd354ec5549aa4210a2fe9d951116304599472a62ecdb2dd37))
(br 102
(br 98
(k 8 23 0x4e9232d427c7d1c62846589286b33c6197d14a24c494b74fc2ccaf1392928d8c10b708e999470c1a4a322b19490d93a458c930c116e30c30ca14c42925995e8b81f53f13145c5a89f9622943048728ea28b191f2ca514a98e91829385b8af0da102428a791213e3f83ea4e2cc518c116245c2dc608c316628c3f9654c42dc598609262b65195d2362784da8a728204c313f1ca1943993a2ec3a88914653c498b5162304509474f427428ce50892fc5996d1822d42fd170ea09e2bdaf13118247c7293d55c2fc7302793e3684951f4e535)
(br 147
(k 7 21 0x1624842056311e1f40a22725aa7a5989a9321b49983f9a20af1fc9f07f4c44859d17b4bc5ac2cd3561c2bd531d209e1965649d26a5253728a11f26e1ec408e318626ca48fe1864b84f95a2c425cb79660688fe8f8a21f4518b595e6086589996e0a21a43a8a511a2251f0b7564278cf1c6304274b329223e524b103192f4f4988b323e578608991f4e50e50db2cd17)
(br 91
(k 9 24 0x4f417e9eaae5342764ca6e17e928264cb13c494b309d4c42cc6c98623416326a8f8cb1ca4849897e2c6264d10bf26c144890bf30c6bcb56242fc2651f29a4e49898f1b6d982892129653498892b2a56843860d3526e30c4dac62b44293b0ad0e42b5b312519474ade1352fc478cb27e4846d95951c4c57d1251fc6c88f9ee2769faba5f44fd4d0e5554565830bf68c295c91372b22e89d8b2a7eb8832d654f44c42351f4d44dc9f88327a62c9891f26ac783449f48414a6186929e56c678e916247c9e9661d2276729212623185f85fa7ea382b2aba3e1969b8aa93623c5958326662458d2528e4c4599b6cb84f88f9324986bd3f2724c4d29591ca5f4a3827a9a574a28b314755c23caf0d93a49a8609268b86184f90617e4484c55726ce288f13160c5555b135262598988b51944993315b45c2cc729d213652c6196f1062cc394c79651b64d4c597332c5d840a6222e6ca4a16629e9a93927e17e989590972d44fc909d213e9d84797623427c9347d7b)
(k 8 25 0x262a287b93f1451c6988932de5ac4fd5309956c8d84fa661cac487d17b5542de3da4a14a5549282eada524bf0e317e438304ae93f1a23945f8af4c4a294927254c4ca2e24a15e9887b99654c36d892ca2f6a48d911721c5249896611a2942e89f24a45cd153c9b0d12ba5249091713a2b49f8450ca4f45a8528b55353728e24a4dc9f11a1d47b8990c61cc4fc7f32c4f54f0c316616a4f9c6142528a309fa9e6046197624c54c4f87f09f1f4518930ba294688990c64e5591371c66784b92514624c6790611a51c929170fa5785789f14f524529372fc2feaa8b34eca28a28c31826bc5182928e36c2847199e56432c7522e0fe4986097e24a5285995e11a6ca629a833c8116a28c234bd9662ec6592128e4dce909906593e0aa2345297624c54c928a51265784f93214a264bf1650db264b50d691a24ccf0469a217e4c8af16a494974d4344728db11e5dc49a8e2c51f))))
(br 97
(k 9 30 0x21cb793f0625fc9c97b0bda622fe4cd3b26a2245a9391322bca497e18b2fc6285fa96478a49574bc27e5ccbf236554ae94d2722e697825a9249c5093633e4bda302769894916c594b696b2aa5244f8d65f8a71312fe3d89b2364cc4592709b45c2fd8b09da625252f65c2741ac4ed572cc9f85b93615e8d8aca4e12e4588d25e2ec394a74f43645789ea763945096b14a588c492f16a5ac8ba8e13d2fca392f085594578d9316515252b44f9592da5149a82ae4e97eaa9272922d4448c11421824fc6b17b65c4c88d1312ee515250bc85ba7e72a8e17e19e2fc6b2764cc9393d28e8c8278bf1734bcc889fb062dabd89eb2e2f68cb46098af672afe08f1946c96d19e4586bc292cc274274e50ea2245789b14208b1ac9f314304b132c1f4529252625182dc5bd955cc9c94517e908458a11825447293f13d0cf5645392f2662c49b09b13e598908a11ca4fc27c9f8b30e6b1850916a585a8c15245ccb5a8e24245cbb0e525e988aa8b32ae54c5d8cf4ec214594484a8a7613e538b1654a384289a10aa497e27613a484a10c12ec5194d1169a89d90a1ecb695124e4d427d9d2743e94d04293e4c88b11a19e4d8ad182136508bb0cf52422cb106911c9c8b191251c5b0438d1232148d7a42296528aca7a51c588479024bcd90b108c8b152c449551362b46885226a90827d352fc9e819a5e5b4a3996042acaa58989965246c8a514245c4594d2da276cf89b05b9666053d1761ca978b10e528c9c98a9b84385a8a14dc9f96d09b90e598508ad25e3953d09f15a278728961a22b5471590b3464bf16226a17e9ea4226e364a50cea6e51cd8857a4e5455505fd634f45893f28e2957b0bf13e26a9e98a0cb51ca4a8a1763164d97b17e46caaa2e2c61ca9a91715a2944f92f149196a38d149413c538d913e22c2fcad1423044b8af4c4e3)
(br 87
(k 9 27 0xca458f74d4588ad0db292aa9575ac8a8b59192fe5f8b313f56c9e84f53508731447ccf11f26ab595b0db32cab89e9ee16b47db103ea32bc8728a513e5b88f2d449454d2521cdb0c647c5184c84397e598670b329c2cd770c122c5fcb10db272545470cca3e14a92ad20fa4f86096e16924a6d99616e2c48d09a8ad17e6d93f15726c469770ce2dc53a7a1622a6a493d1ee2d4749b214a4fc4684f8b3494b488b28e4f45398a1622dc4385d0c222c6a48511a6d42347d1521d436c749652a622c438b1604538658b726460547147147605bd03a94d28e1487b8fac484d4690ea314bf11926a528ad3954f13511f5ad210cb14939414ea4aaa38c54d4725e4e4a68ac87525e234568c50db6553d08d1822dc6588f9329a86088aa924d43a4cb1474645cd3d0b16d45689e9b22954f17919690832d1f28e28c6788716229c478e537660c6289b22a534a588c9d2b5a4e1472ca55c9396d2b255460846a924e49aa9e8b81940fa93a9e5e48a87b947494116658bb27e55d6515a6d8494cb11620c478ad27ea595b0cb29e598930bb1165b89291a0d2294e907536411a36c8b30453c4d4f72b68b87288505b9ca4698a28e1966d8a54bc9e83491729c29e469461ca0fe5491513628c0fa5292f2a22cc4d8cb10619c518450ea4e87290a14a308499d226a2c854a922b45393d2fd31)
(br 93
(k 8 27 0x56c7d1522cc6749aa6e234628ad1365289ba8e15147ce913b22c4ec9a91b13a304a69370ea4bd192664943f88f0ae29c689172920d20d2294f707d24c55c9b8552a2314518711b22b8c106913e36c45a2e1ee3145188b0c54dca115a1461b28b88b1b63a86789f1fc4bd470bf1b23d82a87534432c3152f2343a47b91e03e97714226d5d2944e8590da524568d11822cc8b92e1963a4a74c429c4d91715a23c498d9196344b7054a3e2dc9097b047cdb2951926e5248b9620db4944e9831ee23e7492113b564364b51824bcab81f93b4642cd3711f24c478e322e344539490d24393d)
(br 82
(k 9 29 0xe50bf1b6394c59ab2fe4e4c9a3e52c4d92511614e0c49ca06b55c629892da4f94724a1ec7d25e5941ca4e826ce528a4dca392521462a2e1251ca22ad222e3088f92522e9a83088b88a9983494e10a5197e9889a8a936452d270a38a393a09d2d43d94f28e9b8549621324b88f8992dc1528f8b73dc16a6d90a34a464930971893dca39194c427cc51194ccbf09916a5546d8e915a4cc72a8a36445a7608c9452d45149947c23eadaba2c44ec47c47c692d4b313931417eae8c51661fc4b9d226c2dc3494e276998b28b52144d4d929a1669284ecb318a0348a91f55d0fe624b297e26c429331b229d31137185514ad94d1369099e26a574ad8ad2aa494365312844d49893713629ca284ba8a1cabd95929e0a49d8988c627c388b723654cbf0f727e54cb30bf276125191b12244dcd921456c4d51925e514992721ee6149796d146594ad0b71b2ae8ab93b14549cb50852326d85553126a508508d910e4bc9a94538c4c42d498b162d636d270bf28c22d7b0db2b427cb30bf2f63d851d452424e4568a356c8d83d8448bf1b23295b28e0aa7b8ad16e4853b053a6a4689d89914e564598b732e4c4569215742cc6d92738d1f15d28a1ee4289d14648cb895310e6441fca29b64bc5a8a1494d1)
(k 9 26 0x25e548a114e678db1821425b84986d0e61fc4587512f1ee678e31b62dc289651424f8d904995223c29c7b87d27c214b70c52849e89b9252ae5345b99e1d42a4970a9574308d90e50a11843e9170932a45393a348284b70752fcd10498d225c6d8b709f6242a5251b222c6896607287f2f65f8c106e548a71a21845086d8ce1b63986792e166288a30d114e4e8751b23d84f8b31b223c4b8b72b445c1b4a798232c538ad1a21824b89f9b228c9e91a4eca49371ca5ecb32aa4d4448ad0b34f4418a996e16c6d87289d8db2d4568611791f44584594e2766293947c2344c8db5fc4782d84594e7184f458af61167282f9b616c29d4911e38d4f09d1ca22d210678b747c6d91908d4f436c750cf38c5149908d16cd109d08319cd908c9668b89b85546b15229c418ad1355b46287d47c6c94522e23d6b07f0a12c417429a448d124227d3736c6c89b89928a678a793d1b6bd84dd651cab589093d2621a48b94929c1624f4c111a264214cf18a364e30c107536c3e84e96212e9088f0db2d44f49917b145484b70b7314cb26d27))))))))
(br 137
(br 139
(br 123
(k 8 27 0x8c9812b225ca096d28a2644f931102574bf2421651951d47195d2fc515a93265f4b68498c12cca6aae057a865f9764b42945a8bb25a1acb296e2f650c8d0bf14f15e234b75cc458bf11e52c55925256162b98bb204b29a52de25c1365f93e65c23c8b2da38c514b31552ca5b45895311a5accb88b29ea18ab93925a5799a2f64c4a19422ae5044389d24250cbd846ada1ec388e50b73051f15728e50c4994b15e2cc4599314248438cb516e548b28af16e9385b8bd8a1a8a5f97d0fa5bc2ecb325a1ac47d6b0a52ca2ec4c86b5b4515250b352c534358934ac47d7316b176718a13442cc5acd12f65bc5cc8f3365942ccb12324ac468a91c62bcd9)
(br 117
(k 7 28 0x12d274c111a2d45085f28e2eccc8933021fcb298731e0be458359b614b26e4652d23c2856f0bb21c2ad2f0b72bc8f8599b21825484088b0934b45ed390b349cb786d23e4bc5d8a931428a4493712d464a58cb95215e958b31973349085cd2d49c314b509391250862a3e18ab69ae2e64644f8af25c1664e8bb1423648f87f1b661cd1)
(k 9 36 0xc30d73145982ca5f9470fe504ac8a3a9a30a6b8629665c463d5513ea585ed395bc6d87293629ab686095218650d210e52425bd2d2bc31461aba35c6293128667c9b841a9e4b42391618cae86d1023444f97b16638c358932b6284338a39b65fc5f89b2dc35c3346095e2fc718d11cc394598ad262504ac95328e56c549211b68f8b2a8a16250495893186153272264c48b12566b86116630ca796f2da2d46688d242578e31a26c89717b0e50bf5145089096617e9ca86182408a29a219c5147315615ea685fa320e54649f1552322854b0c15744652d0af28a1a2358c31364e49694f2965b8a291f1c65746189d1ca5949794f27252c8d11f15e24cae94d0fe2aa6086710a2747289b1424b4a794b2a42fc2c8b311a5344d8a93155705b0c50ad3943a92515e5f88b11a29e9189d0bf0e52bc9b14563c2aa4f94230e47cb71410a155cab0bf356c088fa6e1233156f11f0af26e61c5f88b0af1845aa72b688f8e50932dc97016cbf47c688ad16e26ca90970810d62843f8af2dc53d571664dcd90af14547c6156311f574514d92de2842fd391562aaa68aba4663ca38b6a6e9085b84b9b28c818a3446d9650da2c43089d5eca096d3122b48c8e31525f872a4664c26d6f1851025585f8d130a2b5211b22b65b8728c523254c9196f142364b6b0e13e246728ce0b62aa53c8f17e5784658d4dd2d2ec2aa668669b6304ab8609022e6b685798a16e4bc9f09f116332b298614227cd116507f11e26caf3944c4a09432cc6154509f2961acbd8d70af36c22c3596e0dacba5a0af4b4d909738d27)))
(br 123
(k 9 26 0x7f2fcc789d15e564a78d914222c46aae52c9d8d91325042bc2cccb53c32d3709b2d453ce314609f276a89312fc2042ae5997ec485f8458fe494d70aa962a382d5451b25cc9b94726228d194ac335431c149c05aa2a6589f4ac9d94d1162566b8d92864b4939521025d831856a4e16a5095d0b112649ca90459622ac9b0b154c2a49f1432943a85f89328e54c2a49f28a5c45588b2ec2c46c91a9085894111654c3684594f17e26cb30bf14c2fca91761525785a93e4944c96e1422645a93d0aaaa62ae4f8b729e23ea09991962a4579663524ac468b72e6c284acb35c42a44c8a61d4c12ca1451b215c3392512e5994114f0a117f55c3329a4b426ccb2421362b96e0b7514c114116632c4d8a312e28a2296a0b755c930a187f2dd650c107f2dce30a5196246498529c60d614a48c8b19a53cb19571965b8ab98746c48c4f47c2948f88d35a504b28cd16a54c9088112651c296a799b1364dc2b9471825948f8a312e3f8519c63d849432d452a65343a90e23e5a9ad0cb26c6696528eb78a983f15913b2a58f07b51c24d4109b5ec26cb708fae21084d87d15c4945d09323e3a83a8a925a908bd89b19624d311574acbf08d03312e5b94d0ba5bc929760498b6598bb03526c509252ca264284750bb2349d8a988d47c5b47f1522327185d88b03e63c598bf10626ca596e2a647d2727cd1024cb30faab8aa8c12bc344bd9521665a8334af2ec1764f94f4ec24d6505aaf6348668bb4b42945d85296a1322ecc11573351f057932345430bb2f62a27191e0fe47c4596213e2d49c94f28e2bc5ec232d8aa60d251424d1963c2a44d93e25a554a190a2861fd391552a6a394a136544d098f0d24accd09f0fa608ad08f2c451c40a4a2ba494ab2fc5942c4b31323452704cb365ac4595d2422d44ac13b1205713c81099564175650a915649849a3e1562d4bf32ce5)
(br 107
(k 9 28 0x25e2bcb582a4c15744f8a513a2bccaa563345c5512caab8548c161c2d4c512f664c297923e17e2ccb185995e9294311f1b24f496919152594a18cb1d69b8cb89328e55d4111949c2744c96e13e49cc3066a3e2d43a88928e32c6287b1266246186198918a534a28cb2862a49d92d15624c9391f5bc4f89589f574b288f22c3122fc8f96e1d6a1865ada0a52dccd92d22a2c45495e0b755c9f15d1262bccd8cd5bc61832c61aaa4f4a691509d364282aa96f2da5a4558a927a454af49c3ac555274dd2114305b912aa8972324aca8875a8a14547d27050902a684f4939122a6a68ea16a9292d12b4542aa49cb49952249e94d0ea15e8a92d4842a655c2d9192464ac6688f13e25c658fe4b55d05051b55c575512622ae9d8529521564588da4a4ac2dc6594d152264348a551c50c3aa2a16f2bd630eb4dc54495a5e07f2dc65a4e4e82849911e1f4578a29522942fc4f8a915e5a85ba4a15e2849707b12eb1892a5e24a5751911f4dc2bc5b8c10fa938484af256659620971845788b24cdb)
(br 143
(k 9 32 0x15e19a32c970c28592bc5b31e2a4528b518225ca9a4ecd8a7a465cc514929561ca5949d92525e2a587065af65c4c795314a234928cd11625ca293b38c24e668b530e50c9d95b484246578b328a50cad8ab24263c33ac62426c854a360e50e527caf31449c6d88b24a6885545a96549cb88a50e62346287f1669b95d13709f2b6598971561529093b2365183f8d124e484eb14f2ba36c988ad27a54ca0872b0e2ae2a4b31514dc28aa892510268857a4210ea198f2ec2a45588d18a32ca88938cb39491925106a3828e234bb24e57893a42336658b31274dc6295d23c5142d4a38af2c628eca91b146236a98b4aaea88a28a295336ca915325c5753715132e4e49f27a2ae628a382d4a79762b45796509334455c9f19a2c5510db4942bcc50a893e518ab95218a2951b39418521d510eb4dc628cd0e52a52d14516a334554569529097e2ae25aa084484395a1d4988bf2b2284d11452421fc4195524a574498aa19c54c24cd117c25c908e62824949914128c19aa98ae2ae1a25d9550bb5ec9d8cb1b149cb89251324f845962131344a91270b558c508bf1a4574458a31762763286891a5545889924a528a994508b4849686894a574ad8c52f6494918bf276598ae8a51411669292d10e31493893aaa5951b055a361823f89f1273344e8458bf2c4624bb0b1176568ae9272a2c98cb8ce14ab885fb02246bd8cb36c5746094f24e28c36d2d2c65946292511a264e90cd2aa24654cdb09732c484abae2264608c52bcb7)
(k 9 27 0x31e2ac5044589f10a65a4253c4c88d14d0993349e8ab9624c4e533a1622aa90ae61b628271a5a06907b334c3941142bd99915253c9895959432cbd93111a504c786593e2a49693a1572ca6d851ce32e652cb2931242c795954c30490a2a0ce1fcb30e329438cbd8a53142ccd9050ca3b5e7284fafe27a599ad30c36c5c5571872e6594498db15a32ab78bb3322a49696324a728958c650c39471854aaea98a395763c36c6592b24a2957b09716f32d270db24e4d8a38b5125394a7892af6256ab86da825e412e7298618a4ac4ad7319c26c6317d2f0a99214dc4196a49c428671271fc4859715711c4189ba462c6d78b32e22ae4b95b1463ac9f09f5ec65c285271371d66d95b53c25a4f9214ec8d8a7a8e29e0d12423f9634dcd90a90cd36cc189f182314af1265b84598902ccaf33e93a825944c8bb1474bc7292512130c0af52d271b62ccb793b12656c5daf6186628978b32e24dc408d953c5055d12727c8f01392e2bc968b797307d0a94c44c8b527aab9b612eaa89d91e19736d4313b19c5443b18a63c0b62a2314e554c499a732e438b78aaad25041f54524a574bf89dae21b6b98a89962768c855d152a455cb88d12625fda70db3ad2b05792e58c630ae92b29e5ccbc95509726254aae3149f16b0855549e8db085484c284eaba58c484bb0bb32c32ceb0a34e458c7584d8d105650cbb33e484a58ad18696a6e0af63c5bcc59792baab8c509e15e3186912f24a5496d12f15eb993b2864845b98151cbf)))))
(br 155
(k 0 0 0x0)
(br 158
(k 0 0 0x0)
(br 144
(k 6 30 0x36c5f8ab2ae2344d94913a2c45092b30e574548d927617e6b8cf1962babc8a2ad6504998a29163942dd2d17b34450d350cb38ca691b)
(br 138
(k 8 28 0x16e538cf1315041523f95e93898aae28e5049924a15e979712ba4d426c2ac5aca39552b22ae3487526a2c4a995ea79254ac3946d05990e132578931622dc9796a262ac92d30ea18a711e574b586d14615eb984daae5bca3871a364ac929b61492ca2a62dca096b15a264b326a9392f51446ca99430cb2622052b146514730a796b5ecab9452ba1c65a9252964ad3f12723238d2314116a38ca293e1ca236579760938fe7192b07e26220caf1322d4748b109b2dc4f88f24a8b82dd1725627c548608ba262152ac95e2d4b69452fc4c44f89895236cd305b8991965784195223c3197b28a1b44093f12b27c5d8bf1a69d82c4418b336c4d8409465944ec9d051a56609351c12ac49848cb527c595270db29c32c890cf24a508ad0b124aa784f8b11564681f4ae96d1464b4498a133c6089294e54833ccb4c40fa60981352494988ea286a08d309f2fcd7)
(br 102
(k 9 31 0x304852fc348a11566544c54d2fa2bc6c9393022aa4948113107297e53c4594d50ce90d91a25989892529a554a59391fc5cc98b5a0a14957105992514d4c5431626544f8ab5dc495491551574c4a494d56428453c599472fa4cca99494c4578929764685b94f57416652d432ca262358ab95627c14a9897e2246da8a0e950d6d09894915e5f8a111223535055a625146da4e1b61575542cd4550c50d2732a264b28a695613672849aba1564684da4a2866c83fa6a2624f84d47f2fc284bb38c574aa935116224c796f24a4bc5094f13e69809b214b332e4e4a58fe2841fce32aa0a528aa197e34cb7869a5e2e62849f0bf394554b695e28692826d57266bd8508c129225cc08db1122645f95916a2bd350811621aca096f25e27cae8992f6234d94ac5552d0a2a8665c36d732f622c3e8a11c65b450ca287f2cc2cc53cb74d40e63048d1632dc9f0aba864d52b1352ae5782dd4311c53c1829a9252a65049c9c62b4ab14326a23c4b9652da27c5d8398b71acbf0b72fe27eb9a5a14517cc58472b253c4b82d97e17eb198f34d1f)
(k 9 32 0x55c4f8ab1c667ca52f651414a5397608ca3e1a647d3126a0e2578389c64b4a50e324c2bc318d115334c4989713a44855c8d95d2963f9522322bc75092a8a5fc4f95713a2a4990e5166274498a90ea5897e1ca5544c844a6a166469821a60bb27c4989d24a1d44494f0962ac588928ab2a43097e22c2ecc11b63986d069a8a2a48d94b1b64acab8a14cc969a629cb29572e63a4478e315a494598a913e0bf0e22cca513e9891b11f2ec508529b66b4c482106611f34c718b317e588d1282304b7119143292ab85941a44691b2942aa5b965304699452925b49290a5743521825b97e2b4698a91c629c9309336c2fc919760a755c308db2bd3105b9a234c9294228a9693612515e5f8ab1b65cc6085147187513a27cbf16e46c6089b1562c66daae2a447cbb292284b50a58b30855644b88f1321ec4592f2943489d1422863e89315214a9891b1562c4d906d9a234c959731423042a6688c11b6598e90d138ca490e232102a28991ca5ccaa9310699b2528b11592625b42c86b11223c8c8d916621c690a51f49a89f0d33a42d43a4b71622ac4f9392842d4af0d14b527))))))))))))
(br 94
(br 154
(br 117
(br 128
(k 8 24 0x691b25386d10693891132524ab94f27e26e24441a16196918971261668a89ba5e16e3455b05497e9594314f21a48caf0af24e0ee558532be1ac658958d12cc2cca70d148415c93868966484b290b65c2bcdb12151c36d371512da484988951221669c848a922723a9591525f83b81ac910ee2a44a89bab24c4bf4bc27c9084e4992fc9ba768f8712aa62ca78c512a4fd2712632c09655a3e1a24b83a92208d47cbb08b2a4344d304f8c3484ac95e02b2fa938c52dc5f49784b99634c5793214ac081f4a593e2bd3b10b0af4ec9e8a916e5f85f8af0e24dca69812ba30d2b09916e5245492145507)
(k 9 30 0x43c25c484a747c4f87717e54c4554715f17e74853a462168d89eaae21e9793f2c21034849fab62428b82fc53b2e43d3712721e5b82cd9d53c1b624e74a9e56c9f85324622e2bc53a3e2e6a18cb8ba9169b88fa5e23e2dd4119625e1dcc310f4f443c538c34544dc8789da3e53ca891512a5f87487498a544a087f0c51a45d89f0ea2bc49c8795115e8a9991f48591f29c6d8af24215e9f93b29614eab86283a17d29d470af4f4298971b11ac044549962fa53d5b28621e9b92f0a70c565c61838a1e5f89e8b324d0308ba82624a68c128a25c408953453104f951116604a5917242858af065216d88b71a258447d4f1264542fd434b41d22445485517661c699512e6344594c14c49694d14125a5647491b102454d918f2bc9ea922821d227a578a9484be95313d172344608a916a53ca70a730c4849f09f23eb28484a749c6844b8a729e27c628752c28589c96b43c4848f8af2ec2425790b24e4f48789f12e1fd2f2920e22e45247d16a23e4094316e314be8a90492864c82e89943d150aca2a30ea491f29a4dc549391d29da0e206454c089916a2cc579171262944549894e534688d92464dc8da561491162d4950c4a2a538a90a91a24556516b2645c85987216e268698ac97631e578c516e2165394d1662929b94615e1465c87f27e4dc8b8690ba2544085c93230887868a3e4cc458af23645c97042d1f13e518aca1e60c1c93f5440d23f8539172343a89728e1ec45c5b2ca12e9b94d2a64ccdb08f94729c9f88f9765446c49f1515242bc930a74cc45d7d10b4ec17232c5daca48cb73a41668f8b533653ca994113e2361529fa1651442db110b4b43a5490a93144b5330c54c40ad2b12d16c1d45b84ca1e2cd152fd0d))
(br 97
(br 95
(k 8 25 0x29c348750f63445c9390e21720b94c41a838ab23a85847528e0ea9b93d46464d0710b5241a43a8ba19e5d45916307545d392442b23a90610d3a4acaa245c4187d2aa604b68cf21ac996b0f652c9f90b0ca51c8d92b12f454a1907264544678c393742c83a8a09fa2a5449911942c308388ea2165c88ca3626234885a920e26288ca7287880939139132678712aa50c7483a83d9325c8679470cf55c8390120c33c4c94327a55c8386924243c7490b1064086790713740c9f8e51ac4044fccf2cc404af08ca721a48a85d0e23a4578a390662a7613d063454809321cce3)
(k 9 26 0x1949088314a2645985710b2022cd3d04ca1e2ccd910128425e838c127a2ac6c8d10665d83f8d93a41dcb906912d42cb78cb2561fc2e859041d832de9390d2320e29093325a34d0112f43c2ec809c628a20e359632761fc9890f16638c9594945438c939d24ac468751c64b48c93b1f645499a0234c48b4216a25a978ba91a2647492b0e92ccd909141c93a5e3ec698b507525c2b8d90fe38c8787111620c5caca54441c748a122a0fe20e488d616c1892d2a23943990f1a622c4198a24e4ac8193319638c2352111722c43cc112134cbfa9625e076484488c1116878e909c9f07505049141c41cbb2163a4608459321327d9511074545c93e364b193107e1fca308690b3a4209630ea28413c748c11421d43188790265c4684ba4e9794b08b9193a4d915b21e5d89b8d62420994dd0f28c4849b90b1f618aa293921e8380fe74a2e28c9387727232c6087e1d2418468a507f2ec9f29c2441ca2c98a4542486507225e6c87da8612e349210d920cb185a89f38c2353d0bb304484a707dac616c388e32761463b93d26412e9096614e41c3292b08d0492951712746c2347107d3049689393220e8c853a1a4fc29cbb0b32d4e92bc4dc4c48c9014bca384dc6b49c5d507115119127454988d91a6488b90fe9e8839760b343c1750711a49caf03e8fb10b2844c50f174818b925c1b297835a329684645d05d3ed1b09f08c9324b9074342e41c4d922a4f43d92d2861844085c92e0ba508cb48425c2352113e2849c94e26e464398508fa23419c811074341f4d106b19441c9908aa0ec59210a58d649c7112e2724646294e14e988539b2216b194612b4341c5192964c441d2716346c41cfb27e2ae26e9391b23241d0b3a4cf))
(br 87
(br 167
(k 9 27 0x21e464918b724e45d731ee4ac838458aa0aa7487190607d434cf0cf3ec464b9159172154750951225d83e8b918438c5c8a917e1f8879b21f61d4488e31463a2308370c62945a89907f09f41c518730953ec4c8fa0fb34a6243e8d254c088a308e5f44f9163a23a2298f61225c80985a8d222aa392f2063142443f2625f8504a320c4546c91a388a70cf3225d93d19e1ec2c826312ab92b0cf52c5184587e1f69883b8e31167b8a71320f741d4712f1326988c96e1a64fcab97e11633c719472469381c4cf40c454d91732f66248084916a51c398951b225e468671162dc7487f08b20ccd83b9ee29d1763c28c958f720e2a4314e922e1526d8a19472b2272958d927a38d2f10d2e4364b55342928f96b0962ac404e90c629c28c7b11722c33d0d17619e6d85ba963029e82ac771b697853a322ae2d543053a2e7b85ba1e0c234c9f8732623148f8ab2fc47c1dd1727e27c458fb17636c3eccf0c64882ad1f24e22c539c617e81ac618a18aa895b14e3a47d85399e21e1f887a320e27182445514649c8f90f3dc4653d0fb24e43c7b87ba3229d1507b959454c10cf21e12a7b89f36436443471264b3)
(k 9 29 0x1a524245c188b0848b128a83e93e07e518719ca0342442506729c1544916e0fa5481f98a25cb293d1213647488f85fac64546091b25e2449f8b711550448ce30b64ac2fc8f96639429d8f05388d3050f0b328e23e458e2534172598aa97e17e8189094e3645b83a97d1162425b8ab9d241881a3239451d0f10d4ad1720c8b8fa2447111a0e4a495129628c6d8b925e07d2e4e304aa2e1b25db0e12a6782e49125c4bc59897a9a3645185d1642348b9d21b22e4d303892a5b88a87d2a43a4b094e7da62090916364690a228c3a92f12a3423090f0fb12a488728e20d915519119434a507d12e4c92d16a21e12a23e7d96e56c808bb2962d69f96f21a2e62a45ca2a57c3ecb32c216e2a4748ee2d64c88f9c64b49188791527a464918d955c2d51b08340c9585d8e90e33ec2ed3d146838c48b520ea3820e3d96a54cbf07b12d32a8391b1c6364628773dd3b0458b747c978f71b611c54cb305994e95853a5a2e69185385aac28a8959072642cd1b083a42878b59654f41a4e31631dc2028a90320e12a36c5caaa2a45549913120e9580550125641c7d101206b193f504256808a525a484988650ea51c979651a62dc87a2e0fa2465987b0ea12e4a89f10f2dc698719b60ae4fcab0d92941b63ba5e18a2947188d13e2544cb0624236ca73ed27))
(br 92
(k 9 24 0x87917087a3228a8b9271614dc2351f085b42ba854a821b29ca420b319e8c93329e8188b96131428d650fb3a4a88358a114f42d3d05ba4233c3393f0a338c5489141c5d447d451d22844c89120e53d2f0cf11929cdb01f5031468c93f2ea554464d31522647493d2a25f8678a729e4acb58bf02108634ca0a4e34c3a51f17e2847b0cf22c9fa1619eae829d1b12229833d871c64f4b5a4219e5845f8ce1b69183ea3243c29e45a9a1a647c5f93f21e36d170518fa45c6c86d15213e458e20ee20c7193d1b628c5f86114221e539192dc1b2ba9411b64849e8bf12e5648c917051584d109099e49cab84ba2e29c3a4b72b21d4488548cf52c2dca3051a9a878879b67da6212e12e5f84f89943c5984ba42364ba89e86b49c1cd1b09729e1ccd30b31526d818d073022322650f28c4fc5989f14e2c24b90729e264519f68a81d4a325e184489630750d34e4bf10b2cc264db18a0bf25ca71452b22b24c99e2b247ce911506a2345f93b18a54830ada0fb4bc4589121e29c6d8a317e988244bf16636c4c8cf53d0d)
(br 82
(br 134
(k 7 19 0x2d43889510215448818c99184549992d24644ec691372a22d5590a96d43ecc514e4bc1a4152b098a204389892e24e45a84ecbf2ca3085a9322e2a88a88a93a54513916a16a20448a3242c9796518a072a896914e3a89d94f23e4cc7d9373323a4ac87b96a0f6918a722e4bd01)
(br 147
(k 7 22 0x349212461f6b09371011225992b1461ec29d030914b427c5848b2964accf03f34c484da8a91d233c629651461ed071074bc4046c8a338c8d829c6c8a929e28d6142c40c5b853a16a8853d0336c3650f2d21b21b27d8e90fa2a4518e315636c6785094e3940d2808e321e36454ab234531)
(k 9 26 0x23e45d432de5f4af8772c25fc3dc69ab62ec813dc5487113220c69a3e818b1a8e16ab988fa5636c2dcbf10333d190f70fe2ece306c9751a21dc679712c238d632422dc85a6e1b247c610d95441dc4589716e40427d570dc598d31c62ec508951b656417e27c3740c2cc718bf1ec116548fa23272a2e2162322dd5d33c22e6c8c203d1a46c8e519e1845096129c364d14c4344244539610a71a422ce90ea38c688a10e212127d691461d25b84b8b72a44088d85b9521d589165565311322c2969f6ba97e8188ba1638c40ca72a6394206539012aea18819b627e7d85b8a134c42c81a8e2029195127216ea593315328c2324f9451173a49195113254d3715722e95881a5a2c61cabe9372564e4719712a27ba9e0712fc36c98812a865c45d8c50990e47d9235141d4950d128c908611b25450f10b17d53c488970252645f8a92421850710f19e314a78db1b22cc71872866266b19752a234c9f8f71190e22cc5bd3724251c405650cf54c405630bb08b404b71a62421dc7194f0667b84c9192ea34cd147c344729752a65953113f10733c8795d266544a387b1ee8189b9074b447d2b11f0aa364599191b6484ae88126240c5950f48c2dc5f87b19e3dd1b08fa1e13e679073ec2064cd1921e314549691162847d8405212624b48c8d12dc3082dcbf26447c599b20a10e4d30b355c2644fcc397e55c47ce904aaea9b8ab90f52c4cd07099284cf1072d24c4a29511b258c9f84caea7189b9072ec364f742d3b15902b239a2e9887d16a348859523dc4c453a060fa3650f0d948429d190b08bf2322a5170fa53ca890114638c6893316ab18491312a22d42497d1427493913241d2f)))
(k 8 21 0x548c51011f4624a110620eac8658d22920e8ac93219e2168096622a20e658ee2663dcd908b20e3dcd104fa568b883ad213341c599f627a8789b92b36c29a4acac89f04128c6d93d33c27a7da5e26e8c84b8a628a454879610ea14c52c4a8a31dc4bd191f4464879a21661fc3ec9f23243c41a2e16612a4f85319653ca08c50fe184458d29884f83899e28ca68b30b348ca493328e3646d91b21e9c84b422d01564a482e9b243c254cf2d20572ea678971560420ba2acd9312464951969885987f19e4c85a46c9491a293a7a0e69781c4cf22e2acdb0db19d174bb0711669c8988bb1eea2a3e1572763e94718943cb596527a2b23a88c9a24041d4690b3184bf))))))
(br 160
(br 128
(br 117
(k 7 25 0xa32b28f9151748694326646c89828cb89532764cca793eab85b29a0e947d3f09895a9b8aea7a2b258893a8e52c24d2f2fa12c2dc30c658d330a40c9f92d49c8f88f90b24c25d1511551c4cc4b29a4ac2dc5da6e83815a9b96e918db1570ee2d48a883a7e40c8684b1660b31dc22d4720e8f88f9062dcaf0770b51222be54a6e0928389ba8e09251d0b09b314a88588691d446c5a9072dcbf)
(br 137
(k 8 25 0x4c9591571762ad171d24bc4fd0709eab2658d907f51c1168b9861224e4bf14722a4dc59a3e1c65482b93724e57cab9311961228f88f07f13e364b88fa51c619075ac51c4f93b2862c6839572be56455d2f14b45c2bd3109f1ee658a895719616a59a3e2b22644d8912fc930af14655d5122e2c49f89116a5ec5494318a1fcf70e32ac23e388912765981f9b227e939a70a6aae978aea0e1664c88f9d220e6594748c5648a8992464e49683097646c7b8bf098847b2a6c8bf26c2a4ac88b10a388a307f0a3434ba93b27a4b4b88d92ae32aa695e1361cc2a8d92362a4b50ba8551ccd12dc15ea384baae27e8b82bc8553445cb311622e5d8968bb22a2644b91b16622c770bb2ae2347491b28e2a51f0bf4dc0e61fc6522a2144a89b2dcdb)
(k 9 29 0x1074f50349c4c8ad16a2ac2c47f2ae2ec12a2d49fa4e57cb312747c33d3713f1dc4b893871a362d48f9371a6a38ba93e1231c65a4559a149c5996b2a62ecbe90745441c454d91a622c9d93913d264b69372565948fab219eae88da9a19e5350b21a24e5647ba2e19e4548f92612a6d82ec818754bc5b8a31b24f433ce90cf48c95874a5a27a0f71b466d07564c595714920e65895ad622a6788d03f22e27a47a462865dc1fa5a1661744b4d327c25c6784ba7e5ba4e17d49caf97b27e54c9583f96619e858918ee2464f89722e24e4f46792b564ae89329a36d6d0679528693606d8532444553b18a5553109624c589470ea544249391d21146889916a2dcbf06da622768690319e17e8d9470bf3dc3dcb69432fe5ec679572622469f94738c45c8da9a22e2629f9233ec1234ed0d22e6152b07d9234c49e93913146cb71171d22c4969512d636c5d46da3628c9e867a7220c3ed3b12338c45c969ee19e3dd2b08b9b68182468b91ea38ab90322e5f864d5f29a29ac48e3276544bd92b0ea2d4629b522a97a9e27e40c8ba0e11746c7b9232cc21a2dc5654f35238848b3262453cc49852366543eb7629eb494712e2b45b4a92920fe3482dc712d2988d91623a4ba898a5a55d1f05990748c9591f22e06312cd328e2467187d96e22eab93f49caf107081a7a939170cf1d23f84b5632fc2fd310d317d1154bc9ba2e25ea390b2a24b48d92b06d097ab28392b25a938aa9075b41d53117411b33c95959262a390b20e27c2b225a2e5346508199e49cac95515e19e4550710727d6b04e4911a43e97d2a20fa7485911a27cc515521646cbe9154ecc3)))
(br 134
(br 117
(k 7 18 0x51c126908485472bc598c513f42d1f10b15eab8b729a16b2262446889b1028584db96314959211b62c5370af48c194314af2c23444d9761665f4164bb16e4cc2345898a1628a82cd1f36c4ac970b14dd1747c548d311f25a8a95f1392c4998b693e594a68c52ae0ba30d0b07551c2d48126e04942c8a95918a0924085b26e26e9d9572fc132969172dd07)
(br 137
(k 8 20 0x36d5f2fc4bd471764e4a196d26e5442a49c94725a56c4c8af1c65b89793742c2dce90aca4228ab28c517e2445cdd11572cc3a57112e50cb685f8ab9651cc8d8b91623147492f4dc2cc2dc7111b4856b05baae5acc3a168f8859211a71b68f8549764ac55d2f09516a314a292f4e455ce90b715e47850cb722c2bc5b95f53c0f68f8bb28d7b1630af4e46f4be839a8a9f85896a2dc584ab8ea2ae152565451d2b28c10bb27266474b1a18a0b25d8c14b51712b24622ea3a9657ce923e1fc478e317e18a8b89f0c50fa1265a9520b2be830b3212d24c599320cb24c5552151c6242fc271d22cc6904f9d251d710a19265553909117625a50d5915225c2cd1b11b11b685372fa51c12229a561523a5210e95c4314a8a722e8a18732b21c44688b152314be9720e21ccab89b21653428d2d0d1484654b52dcf7)
(k 9 32 0x679524cc498290a90e32fd170ea10a10a9d87116442d37117116629474c41262422997e2c49b95931645c458c59461eebe814cf72cc45c5faae2a2a3855c4d8d33dc5888b08f14cc59b60932fc9888b16251c7518a0fb2a43087d0a922ca39391d228a4b8b11322cccf0489664f9720c526cbb2e20a90b12e4cf48c1a61d2498a312e0ea5f85fa7627cab8ab2465c869a9e174408c119638c5da0e08511f2364b87d9524843dc710692645194f1171d4b91021fc4a8c51822ecb716a2762553b1c42a5170c22c2a48b1131304429891325449c8e90db1622fc8d9512d23a49c97218a228250f728cab83a82d99e17e9d9951163ec718b68cbab28386994615b4bcf72a2b18dd86da625b8bd85190a55c4912f07145c7f05ca2a23e9d9661074ec46d57554071454c489532aac8a90c29082a28a9721c6b28c551c3dc5447116e5a8aa96553448c62b0a1575cc12c47d732aa0ee8a8b50c5ae68b93f13f55d5929a12d5ccaa9b60b136d8909fa4655c2aaaca3e5b82ccf71b65549f8e90b347c2dd1517e2c51b13f1c62f66795716657cc494d4c4554479032dea3854947246544968e93125a4bd8b5272555630491ee184608969572f6978609626246d862a720fa748b329a5da9e578635491225b4ca9692a24c4a28c51624dcce84b8d2534388c10518c1204b0a8e1024c8a19724e41944085516a2349d9d227c58caf04ba8631641d0b1a61c63f9511074cc454bb12b4dc56464cbf1c65f42ed2f1d28b85898a15eb88ba16a50c2fc9f89915e8a89c8bb4b450d5929620e51d2b0bb19e9b89bae246c2fd3118b12e4cc9f86b11e52d1712cc3)))
(br 138
(br 133
(k 8 23 0x9706915549c4f95b09f53ca2a0e1869e81752f2a652c9e93f4c41a53b061ad64c8839ee24c3643652725e4c51312f0b327cb797f29e5a46288128612c9e9313ac286498cf11e3dcb909b1432e48b9310ba124a78c30912a47597e09f3ac6194f24ea481fd071212fc41d6312f2e45a97b27e32c2651329e17e988479f63dc44d270bf545472ae6c9ab2423ec4c517176172388950692045a83ec8d2649e8484b93943ec3ed312a44c53b2ba1d6a18c10cf1cc45cad8951ee2d44c8a946c3ad2d13d13d2fc909434ccb7)
(br 125
(k 8 24 0x1c449c8d9662ae9f9712a6578972fa24c4086d9272dc49c2cc178588ee578db1728b8579170d648c6d8b117654c9988158c15a5ca421b625d4508b9212bc730a48772f618c4ba4eaf8b72f62cca987312e2b94518a1272bd3f1462426c84f8d624c2dcbb1491268d93326c1744fd2130c2924f5272a64fc4f89eaaa15aad94326253cab8c34ec30c5ba8e15e13d12c1752156426d330af2dc2dcb912124c11e2e8712042c4cb09f53c28c2e52147ca3a0e39226c579211622ea6c94709230c4c9851725144cd6133c47ca8923051a3e5b8932c22046d95d28e58d13)
(k 9 25 0x2ec196ae8e2554ce86115e5842ed4916a0e22c248a7e2aa16d17117286a78999275142e47594915e9d852c5647149c99aa613f49c5c92f15d6244bdc113d55449ca788f25ec585ca2e172a28a7a86b18759271021a93ac5d0612b42e45d95f2b2a283106132c49cb50ad1c449d3d4844eca38fa54a8e27e4b8c52ea1848d9431463acbd9571475c52f1074b451d230b52a69389f907182724b892d2b25b80c49697e286578b927638ca985793f49c49cb715707149d1b15748c9910716e65c4fd2728620eae97b3642fc5fc8d96e31a5795747c0fa264b886147c918691270d2578499720fe5b8939b259849cb90971268f88112a14c8388d0fe23c4f9c91632a46645f9470fe1a4d889f3921c47d1275641c5894851302d53b22e38c3089e985264af3825842485241f46d41c8f85509b5649187198932a23cac95e20e1b89188a1329e847d4924650caa87118426d1749c26c9da8a0e623e9f8292aa7042489685aab251d5d08a1542ccaf15d5c4208664a91615647d12358c38254a421851315924e03051f564b32ee10439b0a7246059d3822c65484ca0e23eaa889a762ea0b36c4af0e655d490aa966a28b20b349c49cdb2ae2861b659a4614c8d95d2764bc2441557b30a2aaa99452b223e3e8a2aba2a47112f41c2cca194f24e44c49d3f2a627a8dac623e24651d2752449ca2a2e20e0c2898499552b651cbf1c64f5212e4f712117d0cb624ce83eac227c2c8ad18215a33c5b11a10a4882e8bf16a4085d9c61c6204c51631c64c85649e92f25a235634ed071070965c9311272ccc3)))
(br 144
(k 9 30 0xc22aa4acd92b22c422e9f93316eb189516a2163dc751592a422eaa91f06d4ac26d8b2ee36c91a4e1f6565431274f422e4b87527a49c4f9d61769b93911717e13e9582e917524498bb1d619ea193714547ce90850472725347508f2d42ed451c61465f8cf13e09b3641d5a12462dcd495907b9d25654523e938aa95247cb794b27e58ca389f1864589711f6a4938a9286524ca8a30c3534b914516e13628caaa4e0ea699231760ba51cae94530d8d0e327e2c46c92a2ae10a5c84da921d4e50b14b430c678b71724b4a98bf23e9e82c45d17e4e44f8248aaaea1b47504fb16a6845a7a32c51465176162969d68387d8a48d949c7591f12a2a4ac816a61a923a4568850e21f68f8731b62a45caaa1d69695e1d64f51b11f0a32fc7b93712a2d442ccf15e9d8534b50552fa6a433c2e51f22c33c8fb4208b4e4b10cf4ed452860d91713dc6785c9a2429810e26a53d07baea47c589bd382654c48810e21f46c9593521595d55d1d42152d0711721d45f89311f3ac2e53317610aa285c9a22d44088b90730c5487b92f36424c9f5542727b93328e56c9b9692b22c46c93b23e4f49540c27e2e4d908508516e36ca38e3176348a915a27c5f8653421b446a8a1eed48328852b22fc8129a28a3887496a0f72e43e88d20e5b49c88118d23e214e929a1d29f8bf0d92bc3649f8bf2d4610b693f3a4579450af3642bc412b24a85c8bf08f8af146654a68ab2e47d8bb2dc4a9890b75641c4b50ad51c2e9231023a86549b1529686cc6c88f2c62ad9935223e459710fe7247d9c129a2344a8b52da9e82e43887f17e28c4f89516a5b4a69596749e9a209711a1d4b92c513)
(br 152
(k 9 26 0x3a95b45cac8e929636ca189b09b2dc565270b29592ec45c5da7e1dc9d87516516445cb90c52cc2e52704696e4bcd908bab64b84fce92b232c6d8c325e4ecd4a6e0fa66c5c85ba6e2ae16e9bb2e1726d8cb0ad2cc68a3e8981b232c9ba26a28af29255ca592d51c16e8d9274f42766297e22e4f45543a8b913f5749e92f16547c27d370b95340eabab122caa28579b289840ad215ea494338c99812ea28bf2c6a295b2be50cd092612c74a2e5ac6853708ba7e364b48eb47c518b59371264fcbea361b227d4d13722e9986ca5a52c09f1553a489afa8ba4e1762ac96a8e23e9e8b28938b2845b029f8bb44ca786997e3444fd3309b46c4fd3b13f52c5192d27a2b646c5953f47c4a96e8581d4408bb23e4b4514bf16e52c9e8a69452e42dc9525e858af13f24cab9232b251c6d99e0db45ca59272664f4719ca0ea23e578b321632c398c31d22164b8eb28626c5c82cd1f27c1d4bf12355c46d3b11f4dc1d24f897ab22cc3a49512f2bc2ec8f9b628642cbf45d03)
(k 8 28 0xaf08f0af45c919ee62cbf8cb2b6524718b72b25244c8a90af3a49f89f29a28c978811b65454f2664f4a38cf3ec49c1f63154f1264cc71a2e2fd6311724e61895a8a2369d8eb0d317e33c45c758c3314548af96e65c51d8918938ca287492b20629e5854d29255c1c4a4ab22927181969ea9238d631a211e9f89f96e3ad2713d1274ad3b41c1635ac918c30da9397b26655c598eb17e2dd43159081aa2574b296d15a27c4e499ba238838932364a485243a95e8b8b728a2a51f16124e3dc4f8619b224ea484f9473ac244a909ea4e5b89ea7623e49a161632ec3a4599ee0b33dc718b12fc8f9430f72564fcaf08f29e2fd510e91261c49f0b29b2548518af2ae5c4a194f25e4f4b592b11e54c7b84997e628ac8812863149e93f49c45c2bcc52a21c6939431a255c4fd6113222e7493d25e25e838cb1273ad2315117e162939b61b250c5d86c86d3a4264af2723043dc8512a216548a32dd13))))))
(br 166
(br 134
(br 162
(k 7 18 0xb298a8784fb121628c897276232a892b24218a5c9330c51192c4a59211a68388b8c52322c50b1a12624dc30c8b869a664f94708a1f4688b51829c85890f0aa24ca88a39072d4999d21d23081fd2b26e484464e32a20c25a8e92ca14a9789ca762a26889da667b8748b2972136588ac92e2a462830ae218a9c85896a12e9892133c2326256518a1726888d2722045a8fb14a484b7)
(br 152
(k 6 12 0x4bc315171464cca58db242654a34052f0cf4dc30cc51c61b63ad171515942dd0b11729e54aea2725950f08529428ce29992722ec678db32a48519)
(br 90
(k 8 28 0x12f2765c4ab9372de8c9512926042c56d0b21a42b8a19512424ac9184f94a0e4349575641d43492e53c51d1311924c2eceb05da263acb71170c34650b0b107d41c5293322e748899470bb2dca489723242c999071fc1021c5590294756d4be9712864dcb098134a5d53b2da0441c84d2725241423496236ca799e09125c61048a262c4f70832463ec898eb27e5246782323eab248cb12da4e444d5f16e2464ac9c93613629461038a32a888c92614641c5b93f28625c4992f29244c478b2186748ca9821ee5995e09744ca9)
(k 9 28 0x1ad244c506144da51d652c6d8412422343e8e9154908e2748db072304208aa1d20a83a4691a27144d0e91741a8490b22343e8eb1525250113b1d45895912353c912d244c5b98128e0c42096d1496540699918615eac8488af1473dc678b70e62a8698ba1a64082c95215e758125491220612446447d4e4124c316e1642dc8113934415e7b8b709e44c4f8931f642c758c32e40fa11a51c9c9692bcb905d15e6187f13928c408d133c755d4244315190eb1a61845788319e2dc20e488f715e3f8971a41ee6289715e2c88d1172a4284488fa1861f4e90e95446c4309623041a43d05934425044c758c34046c4750b32bc608fb1544e47d055144b88749020fa204978a311e27c5b8e31a21643a86a524ac8b102bcf71a63a8b4a160ea8082a9420aa7185c96eba8a95541a4748af07131230c4b88b0a228c268d11d6124a50c51848c852aa22e4468b11140d22492111628cb49130b23a43dc584e90826c4a497511a1648c87d2a2564551a2202548251820d21e8ca14931448d17286604819893aa584a89572964bc4bd6911730c688b4a6643c74854a3244c22955089aea48cd88610e23449991908232aca015cf72e497ab244c3f8688cf38c2e4688911f65248ca9e29e38d5514f42c3eda515113b684b48c215e44d1709ca26117245592920db2268b92f19e22c9095e304104d1404685330b934242ca491921e554c310111742ceb0a79720d2618eb1a245c5a54b10f15e48c6d94f4644ecf7226b2822c2921e34c166148f72442e86b1590fb0a4a312b25e2329cb622d648c610c3144b888115217299853caf08b28ceb31485))))
(br 128
(k 9 27 0x89a9e0c553c30da34aca88a7abe61c3dd5d14f3445246d95d1a2478d304ad5926e61862a26234b688d9b61b62ecf716d38c2bcd345c314699032ba18a95a761ee5b861a661ee196628d32a257c5b9632ba4dcac95b2924bc99a4624615ea799e19e524348c32b226e206aba5e5744b9331d251c23634a1644c31aab88191e1ac718b722625e36cab976206ae8d30549b66046295d3428d862a66215174c44cc2dd131863444f90321641ceb0d09132940e55d182344289491620d2b09710c5604525951391c4c495128623630cd30cf42c46cc096e2e2624ca9812ba314429492a446c9ba622ca4c4e94b43443ec95881a8641ca511e25eb794b2661528d8d325a22e143294af44c13125c57aea2a4898d30e257446ac6286286528a9246246898cb51ca51662ec249391c62bc7491307a4b4688d911315e25c3fa0e2a4a3aaa0e23a45087515a3445494325a4cca388d2dc2dc2dcaf20e25c6890a2725242ece92d2564978b11941f65288b20e50c6988d15e2c4b69a52ba3445b8a933c3eca1a7619144c9c8b12e2624ca8d31525a46c94919e61cb59334fc117294e90e2234ac8b10ea34c6c987292574999ee15525e6187f1334fc144d12ba75a420912764ac9b92f1a222ecaa260ea61858a86154ac87d1212b222e898332a22dc40c95a7632a5989dad66144284892d22c56433da53441a4428fa1134b43e93719e61c979525281c433c6916226da50a5244688552b26354f0915742c4898af10a6545c52f1635644bd170a336444c61a96113564679953dca88b7315191550eb4dcac89125625c3eccf0aaaea174c31474c42dc610fb4bc41c678e923230d8d0c3236998459653dc2dc44d593453d)
(br 144
(br 108
(k 9 27 0x1d6ada0e3ec9c9592deba8b733a216b093308538c95861a7a10b45d3119108b32252b4a143246baa8e4ec2627da36464464a1a1e2163ed271ab083ac2574408711c6674a489b166ac90b23643c9d93d3dc43c678f724e4f44d9071d64cd0309715e27c2bd2727240cb592b2661d611e61c9988514625c2959113e5acc341c50c7310f46c5b8939a220e7baaa2863ecaa8a92562c685830c7d14a24e9f88b1262a468a0e20e29547043cc358c4993615e50cb70e315741c87a2e2be5558111928e41cc193333245c85b4a1f656d5915912b4ed0311720e3443f8a916e5657508f46c50c598e32b243cf72d41c68b8fb19e55c8197318614327e27c718fb22c5d99d045a864acc316151d070c34bc4657d0e349cad89591964c14a30d2b4ec27ea197325a4e49198328e216ad8859661cc9d8e32dc2dc8b9d60f7574654b916a1442299d0c22a43887d15a4e41f5712067484fd892c25acd29912ae52c41d172e26848c93927640c41d2b0fb60d6d11924e51c718b74c545)
(k 9 31 0xd32163a8b32623ec998212aa14a348e51261ee2aca393312642c2bc2ddb51d627c618d30eb42c751a133c33c970ae8ea26838c751f4b903494a4e4bb1192b4468d090218616e408ad0fa7481c6898c8a0ed09891555645a50b20645c654e95d4205451421d6689491520ea13e14a4c4cf0974cc7b834a262b271972144b88aeb120bb1d4d10aa8ea1ee5788b12642c7181a4a52ec2e43d0691941a4190526247110210243c7b90719e2843dc9190b1a5491491072267b83913e2841d41ca662b27183a97625cb882204b8d25084a2a42bc3445c9ee14a5d8970d133c51d6915542c186ac9310c21d41eac22ea2a5890a16746242ed595244d0cf0b0ab24589710219e5c9c104a0e4ba8d125a6449c8839a614a8589c9474c4428fb5142e43dc6790b294148408c24b457949266554ca9d20d23dcec87f302294498bb1f6144b898909233ca289987b90aac84c4613a430c349020c238883ad27286784da163dc618d115a8cb1a11904ec93a326647508f1ac3e8cb1194ac598fb2dada8e50bb55471142514689491523a49c96a21e286858b527646c818619d220e5788797628642c878fb33c26c931952ea2d4f705da72898859d62e28c8d14f40fa508810c325c1544788784b96a11e8b947246134128cf0bb16a729421143e8d216a9d84f9d63dc578ad0492340c330c7585d0424d8d30a2204c08aa0741a93b0d60f4568831420943093916aa499d0fa3a828caf1f64cc36c8f13e24c5086999e092468aa92e574b90234fb5243087d2264f4b68812662d46516d51430c1476547d0815143d8458d21cc3f86b27a50c1f47517125c30ccf1965a8b315a2e51905a8d25542d47d2a4b1))
(br 140
(br 139
(k 8 23 0xb1ab64e4609472b261c6c9372ec56c3b8b10ba578899d216531527058a264b84dcc308b41d0313714b5950f05957b2ec4994b4bc0ea899391265a46c94b1d22e493889962b7843c579b244cb313111358c5c96929213e9689ba9650cab85da5e4ad0b0af25e6989785d92327c5150725a2dc6092738c2ec5b89725e6d89c8b98b729e16695a265dc44d612920d21f44d8b15b444d6307f2eeac8a78898db1dcaf0a791e2bcb28972b244cb914509f4acb096f2be525231133a448d4319743c2bca98d34bc26c3648f14738c5786296615ebb871a5654c38d2f11327c4bcd349cf7)
(br 97
(k 7 21 0x51c71896a6e4bcb888592e50ca98628bb1c651d1329214949c858bb14938cab811e5892240d3712754c4dca492e2b466d65040aba8988993e1c62bc338b32065b433c418e316652d4329427c1150328d0f14922654c7711323c9baba50c749572da5149d8adaa62c49e87197d2bc40cd112e2726789dad628eac8b28c549c594b192752507)
(br 104
(k 6 15 0x564978cf1132623a9450b563442cd92ca25e4ecb292716656498b124f43dc28a9236c1ee85a5610242c9895320e8182287b0b327a8992f0d927c294b713642c9d8839724c4850f709159571)
(k 9 28 0x10f04e4bb3dc9b8cf574699624c4248a487b8bb20eae82b27190f5749f0a92b2678249a662867862892d088794f2e2524819b20f744d51053c2114a40d5d1b613e33cbb1a6304750cf20e9d83dd032de304a4a4e2a6524b78b11b65785292e10f2cc2ccd921432c564f70a528c4f4ab13e30433893a9221e6d89386ca9e57887a6e1b6a8860a8a19e9786795341c50c8396e107136a996316e5ac398a312627c4783ea765c4959c61b2ae83389b2ec4bc95a1626e176a885d9ee50c958830812cc4e4af29e176a3871a4e2869e8839961c66d851cf742c4e4a98732dd132d417348c9694b5144f9ad2e6296ac8cf33640cbb8d92d29b96311326eb084dc44d515cca19472363648195f2c687aba2069393d0db4ec44c8195e24e0b344c6793b2d22dd371395bc4e51b10740c9693d54c204c1a62044ca54dc1d287a62ae93b27a2e50b05b89f36268c489471b6564bb8d919e5293d10a58cb68af206b882cc6d8f72d485a9205292d54cc7852aba7b93b2622ba26c3e9d248c2955932e2163dcb2976216bd85c90b24e898c594351c14aae8d95c49e8939075244dc678939ee6d86d9432fa674858d796d51c41c9394762c51c690912cc36ce910b276548939b5204ac9620b93dcbb8af20648c9d85c8e928a58d6528e26e85867a622a69e8489465640af40c8f13644cb105d524c553c272195574a78cb28a9ba265dcb18c58b349c52ccf1762269185ba7a5b415d665374c443c44cb715634c5990b27a5c8598e320e5793b13b52448c2924f94b4dc9895127649c9eab219e1ee2ca678489a66746095321e938e9146146988931562ec27caf10b2cc4b873276818b285a874a1e589b60a998a8998512e51c85ae2b583f859a9e2e44b8cf216226578d34ac8b))))
(k 9 28 0x4bc24caf1273dc36ce90fb23ca386caca14a9b93345c6795f1525c4a888d92b40c5b93b28602c8ea1848ba92364c59431d26845b96518a6d45294516528a3127b98313f52c51923206394ae949584615390f70b224ebb9435542b2578589865249c98332e50cc48f76445247b8a31d230d8114324e5853b41c13e2bc749431468392323675824e514d91f64ad612862c4c0883a9229275895ae2858ad852aaa204a792f1f6ac98a3223b9810fb2725b87b97b6244e56f2be1c693838b0a2aab28d10a11843dd711593a4a19510a558411422c8b94530a594a992729e629520bd85197b3dc75ab2514c49712cac89c130a57ca19270e9544b1216898578344cf49c4b97f0ee256bb99722e4dc2a29794b26e4ec9c92b56c15e67a8e2ba45c9f06c8eb45ce905d87f33e50c978db28a3ad1728e52c8d8fb14754451d2708b4f46893744c3a49c9532ea52c22c5798a5448d8a31ca36c6894f24e4f46796e1764bc44d171b25242ca5791746c2bccf38c49d3304791b1362e53714f12d49ccf1a224e818d09650c21d4718459b2206a78a13a22ed170508d240d2f0b725e3448bb122662369792618122e554819d24b4cc85508b9d2628850b21d4a893d2041a440a9222ea3a161863ec26c26e38d955747d881aca11e7286195a23659485a2e1475248b95e978509165ac38d33013d5d4bc81a962b2a78978c69ca2e4b28d94f42cc154858c113e195170b30f42dce51961f45d8b2a923ec9789b99e15222c728a31765455d3a4394ae939182a28ac98908d4e429ec4aca3a44992f0913ec33c4797224e9e85d96e6d86287d96e214aa9451ca49c7195728e89a1e98969)))))
(br 172
(br 139
(br 134
(k 9 27 0x3eca19151764c48994514527e978bf0bf38c74896a3226287869a5627e8085ba9628a2dc4fca299529651d2d062a5a5152311943c3ad1512d23eaa852d2d4ac514f70c516e5085948c9874b49fa6222a808e20fa25633a978a3a5a0ee8fb762e4b4a7255c172aa91318a27e3156116f5cc2ca9698623ead82fd2d65c57d4b28e28a3ec5f90f226a189694b46438c69a9214e918548c31a62025f85d9c6464878a74c56329eab96b2265ccb795b0bf404589551574ac7191f1133dc8794b27213f1a425d652aa47ca58578b710a2452d0b54e43912b0eb284d31574644b54503922638c8791929656ca298604995e228b296e2728f895afa38ca49750f758c9889713143d8b054a5a2c4b499d0924fc9c8c31a643cb58fb2ec47c4acd32b61765094932638c878509523125ecbaa9e2e68986347d12e988b294b4652f63c1c4488b511f3ac4b8a194b27e8a82fd3152487895a8a1573152d1152645d8578b92269184b96e3a431457a3259880869a7e52ca288391629c8f8af9d6296a38a292e142ad8e2913286286a297628a5dd230b143d37)
(br 138
(k 8 29 0x13f176136a49614c42ae4da7e1f6cb8b0ab60fb34d7348415e98a9e14e2ed6512148c29d470d94b42cc2ecaf2c49987da9616e2cc6b16102092a598b12440bb43c9b38c38c2ed014bc27d2b050c479f6348e31221643f92f0914042489914e6d8c38e35142aa958304690b28089595e264398b2a8a7b81c453a625d4b08c51a61245b9451c615e8097e0952dc508e3266264a28d347c2bc5387d12223c4f94b2664bc3b92b29e256524f70f70714c4bf0d317e1ee5b8e32668f8b10a7a4e4ac7b961264b90389725549792d14218358457a428389084d96224e3ec671b2149124bb14e3143989789f34c6952b0d4a4257849d2f38c1d4bf12126213e718bf43c4845f8b9a5e49ca592b1fcc3052d2b1365255528a4b45b96b12f2ec6d9212464cc938b30af4c4eb)
(br 150
(k 9 24 0x27c5985995e49c6d8991822a4314b713734c2bd6f0628e2464394898d1584c48c12ec3149c91f2c447c5b8e51a62ae578771242cc6192f1a20ca4784a8ee6c827cc523e34c938b71a2509490d94ac27c628989a614a598db11e26e5b8899361662dd450d92b66189894e1b22ca618b349cfb1032321d6939572422c46c87127e57c548d316e2454709891318a4645296b1025d8c110a16c44cb70ce49ce3081881b2651474824952629212ae2c43994716e29c7197e1974dd330a49650c556ca39b11824e45b91f29e5d8a709632a53caf19552c11e61a66176818a38a717f3146553323e2c4eb09b15e514fb0af18a2c44189b1162849997f0a5514d317f2fc2a46993928e226719333950712719138c45871a8a554315491132a469862b5218a9584595e2266c8629131528f8588a90b64cc2bcd91242cca108518a15e128579b25b8b28b33a44ac2944fa264cc1594525e4644d8931c41c493913062a262d88ca3e554368a70a11142bcd91a64cc75075484f7)
(br 140
(k 8 29 0x14f28656c979bd1272bc919372d260474848aba2cc988ab98614e2bc90927172878214b915e498d1049cf71d25849793121eb28d31661ee578719862d2d09c929429c54cf725643d8508b1c62ba49a0e1c689834d331ee584599852ec1724c8e92c41c65c8b147c4dc0e4c331261495a020e344c950c090a1244587516e34c52895162204489b12c22cc5d98a1a62cc7b8e317f50cad84aa1e0e530c939811a6998998e31725f85887110a9085bcf72b62cca18a71a64cc5c9274ac4dd1f0451822543e8810912149587b0e2688589761610f6b29a923e43cec9c517d0e449c9f3627442448510f30c958bb0e254ca551431ab288b25647c71895a022556d)
(k 9 32 0x1372ec628d913f44cc48a796e9889b92e29e4fcaf040d7b4c52f0bd936ad8ae972097554b48d92a44e43153f3ac54d6f13148c2ccc792f55c9588189b2b64ac54a6630244cb991f2ea2bcb795b29e5a4818eb2fe2e55f04aa022bc1c8a51d62e440cc52461d4b78d925e4cc5892b34c44d4713f27257c978b32ae48c8f9473122c4958c317e262899332aa2bd43080889af634c58a724fc979472663ac6d92b14340d2708b52c26e5d8bd9c649cb68aaa662ca6c94343c5ec554c3068aaab4a0e24e10a1d4af9431b287a9214743c284ada7e1f44997510f38c8f8911b255cfb1552267b9451530baa925883894313636220e58abe21ead8b90755842e56f0a1a267b8e35541425898d5ec1c52319d0ea5ecaf94b1ee51c54b420ea998718fb49c1143aafa0e22d4689070b138c50cbb1865843dd3318f5f4a3a722be50c699271ee38c899b2071294508952ea0941c96e186286898b914a1255d0fb16e44c6197d21e2aa7195b26698830c7b8d4a264cd551d64e46c8aa95219468931172272529610e2b681741422aa7216e4a8bf1c6aa8650bb294575950a12d41a5610b736468a020eb28644cad8d328e47d4516e2bc809312dac48a38e315e29c999630626341289b2020ea5f4f71491c624857872316404a493131249c3697d246458459522aeba96d215210db25e4fc9c88514221eae8ada265b42fc89881b1648c508db1822ec305390c53a438d33594909071ee51427250962264e5)))))
(br 145
(br 151
(k 7 23 0x8f90305ca2ac39331a253c9c92d0e324e28c8197b256838fb21a40447d3121e4d90714e40c8090d23e21aa785c92614e9887b9a239449ca79461c6a584f53156c41ca7a562d47d99e1364649691521a41c7d8d332c3ec9890f20241ca79191ee4b48a97621e49c9f90d0e62d47189ba3e8984554f1b64347d93117629cba849d154849c89390d2269688a9a61b6b195e226264eb)
(br 205
(k 9 26 0x2663ec44c8c94920643c838d12669094f133394484a79614b41c56d07b20e46481a7a29e5149e8d12265dc5b8fb2cc15e908b319e22a7b9072da4e50112d4c4292908264f72863ed1525a16e8990108a93e244a48fb20240c83a7621e9884f9d6ae88785b8af0ee43cb32421468393143443c7b90121a514678b129cb288ca9e8389b11947c53caf11f1a49c8eb14f49c3dd3f14f1b54fd131073ec25420caf23e1f44897518a52452a02106404b115d23e27c728fb28a40cb519d4845150f049cc15dc4f89921e614a499318a69c3ac812ea364b0a2a11527cae92129e3949e92d33c2d49d94f07b44c44cb12cc49ca28958b314e8a8a2a421488f91906da3238838a022065991311323e9f87d90133c55c9fa4228a878ca19e4047b8d133a2e4758af16619e8192127e4544fd1317743c5b6945cc7d8b999e5bc899870b34c43dd8b13d28a2e48990d47c47c89a7e2e641d6158c5142a8524bb4649e93320628a938869f619e9c93111319e728898b920647c9393b27e4e4f70a2ade5b441d0d48537)
(br 232
(k 8 22 0x9d8a526253c5c8e52423649995d10d4544c53d1314b44fcfb27221a27250c2d93d24275a0221a47d1906d90f2e467a060a7851a1e5baca2445885b96a16e9e87d0a19192f652cb790f594589970a61f45a8d23947d87b34e898909030b143453ccf16a4fc4f86c96b30e38c53ccf2dc50da322623e7d95e206196679130d94fc4f50129227a878a1939485270b2a7a454408d933a5d48987d1012c4d19392421134e48c94927a2dc6790314e0fa5c852a8a242bbaba23e2ea89a5a2ba15e1f5131ec30e2c5131c61dc818b311f5dc404a722c5dc809a24cc50d0f3dc24443573119394a58939464f44643f25628aa484b4b7a4e408bda262264b55d15d10a5c84b4b14844f4ce9b22da9c89e92740507)
(k 9 25 0x26e3ed5d14e25a5b8af292244272899ee2ba5250727c4c51913b09f4dc9890714e8693d09110a524d29851213649e8c52325c8ae93127a72890a1e26616e89a2a27a16a809210b14545299d0fa584b69311a29382bc4fa3e26e938b73ac232a29271012dc23d2d29e4c49f8a28e525a53c9f8ae97281840ca73ac1462c45b9712425249f8f727a96901232394af0b715e7d8346938db2bc2d4f71275ac2dd5d2660e2a78eb45455c51ca716a2dc2e4fb27e204344eb2628682651f21a4c50f07da5641c999371b226e52527146232454e52725b449d2d07da8a49c6c901294395310e533a6148c9490b9454265011f63055d27d7734aae9391270b6bd883b0a36c49d130cb40c53840d9f2ba7b8cfa2a07e24eb999e276514b092761c575570cf58cb786793d2069f88993915d4b4d91391d62e4a299d14f55cba943202454a48cf47c574a79572929888189693e1014548fa7e574454b90b72ae464b78af20e27e6ca261f622d311c425ab99431d652cb795727e5dd0d1852624349e93943c20eae9490a74349993911f3ac4354f15d4fc7d9270aea32614819ca33e9e8899b29b85788f8a713743487887a663dc451392444351327e16243c96aba08a2dcfb1152c6294b511f0b643c115373ac34c53d0108f40c5d8a709394e4b4eb1ee5bc878a795e2669f8a196a286868869f6348528f72022ec6093925a3acd105390d20e3ec688d323250d1f24e23c49d4f12216c389130af5bc2bd9f1ee43c7b51d65))))
(br 151
(br 144
(k 8 22 0x1ee86867a8a186a38718aab0e878bb1a628a54867b6228a7d82ed0d19e3dd5b09caaa72834871962968ceaba0c3514968d32865746755b16151c989b21ee20e4ac988d925a538c340c1727d85494e8f83893910f364b503f9b234c5d8a312e1743683f90a25441d4509a2849690d34456ca19a53165dcbd8b920639496a6636a574c6a322ea0e21a4af8619424e45faaa1b24ecb51634cc26cf723280820450986169214b90fa1b2c48c388546450caf07f6c41a56115210a5a82d4ba8d2204a28852322a45d1012ea9d8ca8e228a8f880a6612e43ceb11957515)
(br 155
(k 7 24 0x5751328a2e49d8d327c47c7197e2be868eb186186678aab4a23ea18a193221a7d87194343c514f715f28654cae91341c30d3d0552d444d4f2022029585f9071d90fa4c444ce921a56c6093d43c61d5710d68c33c9e90d25c5454f10d34c8f8ae9ee40519)
(br 177
(k 8 31 0x4d8b96bc7490f464579272ea182a2889ae227a9f9612b627a28e38d5d65427ea19272ea5fcad9611d28395313d28412e8995b20e50d8b18a27a4651f0265435759d1135545753117b5a4554ab94727e15244d453325a4ba9b52ca32a4d8c526234d0d065a1e2d50313d09115e36d1521a8086293124e434a2b6221a9c92d14711950c1ed8b2c254c508c533a3a45d8a8a0220eaa82ed3f4b443ca52b64c449d0313d4e441c585470af52c8795f28640c6797527e34c595450e35544553119d31425a8cb6213680939434c30b2a7a55443d0710740c7b889a02514232128cf14226c3a8bb2c21c49c8992be2d426901434d10aea7a394a28c58c52860fadd88797e2aa53901454a396133a55c5ed2719e1727b8b294a1a696880a3e4e533)
(br 56
(k 9 23 0x44da52323448f95512d2064354f12d5446c8968d12562853d0d934a29499107654998a890d24e8084b51333a40ca3aba12d2a2304aaba236ca995711f29e7b8af15151c9f901081435152ad432bc9995d1762046191f1d6294819572a23649c8bf22614a8096a22654c9591f19e25a869f60a1aa68a85caba3a4a28d92aa3ec8190d272878bb95518a454a791f17e1f457a622aa28e9890f2861f6a89031152029e880a7222a968d308aa02574a18d328a4b48197e49c2fcae90d2565ec4f91f21e89851c471a647c5d90119e27c95a321a232a86919055986b28d927e4cc4c857a02266a289983eaba8a85798215e7da0e21a43c8183ba4e3ec9690136dbb11507744c998eb08e52c81957107464262c493d21a4650f10f2b6a887d8a92a28f84998220e4348a9a603593e83a4e1f61fc3147d1b21f6879512322645a8a8a0224e1a62ed474544995e0d34543e88a89396a2ed191a22ba4d8a51014e4a29331151a241c4f91f2665752d3dd8f)
(k 9 29 0xc523225d072ee4ec5487f2a21cc9883f9c62f6938cb10f3ec5cc8c9364e443d0325611e2a46289b43412d28c5d94f152838a51c634c4d93e2764650105ca0e8f84f8773ac3acdb2260a94c48a90718a4b4699031871a61865a8d143441caba265f88c927206524a293d0f63449c855a5a1728688c9362b68789d9762d4808cb3dc43c8191f098a1e5eca925a1528988aa0e26247cb0989272294839132aa808899070ce25c9888aa1e29c7b857a024e429ccb155524405031d69384c8b52ba3449c8b921e44d45083aaa644688c52925449c91f206698de91528a2145a99543420e478e92624b42e50d09934c2e51f2a2186808ae95721e32c5d8b51ca7b8698e512a3dc5d9654f4294c54644fc7b87d23e4cc879510c339450861c991621326086094f2bc6c8950c32d45385a9b64cd1529215e968a78a7a265485392623243ca51272062d4998a721e4ac8fa7223244c518a118253c9f8bb1ee40c9591f2764e55d0af2ba25a89850a2a464c50539331762a4a88f70e68a89ea1e47cb49395142f6968a93ec454454af2724b4549d6d288a22a2668786194941c9c92b2063449689699e206554549011829884ba1a32a14c5f95e24e15e7296521a40d4f05797b44c41d271d617644d3f2ee4e46d8b88a540444cd1107266a487492d33c5552b0e51554550f13d40da511918243c624a18eb2a28a99d2ea4e443d312ae40d5d0a488aaa636c8195d2a24e54f21e514689ee2964b49f8b2a1a4ccd28ddaa627ca8863113404959f60ea264868d103a0cc5092b1f64c49d95113e40cd311910f22a284c30bf1f44550713f49c4cd5513d0fa554af1153dc4654915551455539071a4e1d28ca5a2262fc578aaa66524ce92b2064c45095215e49c8c99d34c53cbd89932a10f454aba32404a29654342ca8c9312562fc8093d1b244cd1069a0e20e938ada6251c4b9332024acfb63c5b)))))
(br 163
(br 97
(k 8 24 0x13f1b250c9d9451a23ecb89392428994921a4dd873122c4c58c112138c2fd1311954c4c53d1313ec305371432641fd3f272878869154ac49c458bb26ed182650f57496829d150a127aaa9130ba3445293921a5747da0214e1968aa6621e5fc9f8af2562329ba0624e6989b8e92062bcaa9010caa32868972a64ac1a6aea4217ea18c78bf4cc6593922631e4853f11926e3050f1433ed070aba565149e9332c652443d272724b47d8ca9070bb3ec8687f21e574a19872668a88783aa025849c88515d41c5294511e32a818c5a6628623c688e349c7292d484cf)
(br 88
(k 7 20 0x17511549c49cdb20639414929e57a4e8094513d4fc8685ca6e26e9c8578aaa9e4fca293d4ac2e4679f628a4548c92229249c53c454b51524e43c9f9031d24f48c8c114f4dc9d96314f4b49c99528a2d85a89b8924e52112b2424f426424537464808c125aae84c88c9724853318711f53cd2880a4e5745552125a2029982fd2d41ceb)
(br 61
(k 8 26 0x71a0e2fc9e90119e4543264e4a522a878678a749cae89c8c997e544a18a8a1a2a433cd91c6314938fb1d25c861cb994f47c9992717e43ceb08794a7b883838a624f429d2124e5794a53c5c9072ba3eca89751823ac80955127514749311034f49c857a5a24e3ac528691d24e49688a2ba8988ca1a08a17217a3e0a53ac1b9131ee49c2d4af2ac3ac898b94dd650bf24e20e8a91f28a28a9c99529e57449c9d8af4b429e939152ba4e48088a96a3442e4fb1273dc8984c5634344514f1134c49395d16c43441d2d2263dc8a92716a3ec7109894e49c678af09c8fa49cb51a290b120d34dc5c9390af4b49988fa622267b9271f623e3ec44cf738c2aa9092720243498893a3e232a788c91357440d2d1f652853c5d1a243c909451720ba9399e25a17611d032c621e7196522a4cc8091317d19e4b88a95234c7d8f736d53)
(br 52
(k 9 25 0x4344345f8e320eeb9331ca4f429d1523243c40c99a4e0e94c49e9f61d65a85a9ee21a1b2528c527a575450bf14e53c748fb09936c869720a229c878e30512fc6d8b50a749c43cfb1962ec7d1450e92e4868eb24e3ec9f87da2a2fc2fc912ac40cc98c7a0e38c5395729629e8793f03949cb1893a42578ae89c93175c6d52118f554115451316547d89091949c2d4d90d917e96890a9221e44d15145097454868bf2e453c23d5d08b2d45f89724421a539390d922a968b52bc574a282e47d454968d920214e7589117e25a5787b96a558a295513247ca487ba324b461ca72724c461d2718d18f404da9a507165d4f11521a7dabec4867933081a32ae8970538b946475a0e4544645c9ee2ba8082dd4f49c4cc8fb2a21e614a28db1ca4fca490122a2e448b0e1562650d10d3ec2ba459270513ec9ca261d65a85251525a5ec9f90d2bd654b50d2bc434eb242132388bb0854c41346c95220436c5b9072664644084594a4a841a2a2846ec97133244159951215745b461d434dc75c45ac60b729c8a8db1ee33c698971762fc9e8c523224441c2b2c6a28578970972a45b85b8e227a4c8a12e431e2d4a530e30e9f896a662fc4cd490e96045d9a52c6558484510d62d449cab20e3dc2acbf08b38c484bb12765498a2625a4ac9091916344c8a9950995749989392e314698aea0e18a5f85799e4047d0bb19e29c8390f3ed53)
(k 9 22 0x294a192b23238c96852a3e1061fc71aee106a785290729c2641f51327a5f85f9194c44049691549c25c458c11ee3643ac7118a34c908ee14ab188f8bf21e3947b8484f722c5088f8d61f69f8529521d63dc6c92e5c81ac8094a1d65f93d1f62e441d150fa1ee878e3176172538c61a638c5d8b50a73ac8783a8429b21fc2e8591422ec368e91822d44b96e0ea1c4bf1544b4868b527e4e49e93120e578a78b51d63946895d28a464999031134c445447d0712c47cfb1333dc31e98a1e2325744c93f1a25847d9551424048994a2324ed0d27215e4e46c8e91d65748a8388af2ad2d59452c87889aa24849c9330a55148093b25a21e98854d2d2422d4999d614354d1f08194a4795f4dca78b941c53cf723e5b447d6516551441d3f1d224e9d890a261a67d8a492218a1f6dda7a2ba485391bb2269888fa5a07d29c628710b62ec4895f27e1fc6588f20e8183ad7712257c7b94f4dc4c447d3d2da4eca188aa4e0a2b28e926e4e45dd212be878a193922a6247b9a311f4ac9f9310b748444cfb17d5943ad952760b6578b543457)))))
(br 169
(br 91
(br 34
(k 7 28 0x968992a2404a29392424c48c8f724e2d49b95d1b21ac688bf1660b52bc698e520e4c48c9060a3132898b30d625485057906548a70af25c998a111908b4b444d3718a4c47d89da1e25a9c887a6608b4b52713136449ca2a0e2aa8084e4d928a5747d8a112a1c4514d1484a51131153dc454a294e1ee868a92724844e4d92623ec5088c98a08b226434a31d4b9060d1349c5d93b10d22a8393315e43ceb)
(k 9 32 0x27a4ccaa8af27e2aa6c89ea8a27e44c5c8af4543dc93b0e22a4cd4f0d94e444c45a5a4c4264454b54344f42fd552ea80887898a3e4dcfb0370989b24849e8af0e227a4c5b10d92648b1ca4cc6086d04d2a422cb51d60e22a44a89922618c850110562d47f1443dc5a90121a53c5091514e4cc44cfb0af3ac4d8bf2ac1b24f50f26644c3ad010251334f48f8972aa3649913d29ca787b8a70b544c758af4542c68095d4e429d3125a0b545453a1a2f621ea78bda0e50c9b9f6cd852890a7e5fc9e87317e5449691f2322e44fd0d1153dc47caf074a4e2e4868d91d64e490a1e24e4dc9694b21e4649e91513f1cc4d8eb2b60d626cbb1c61b25788fa9e24249d7d07f2fc7d847c8b24e4645f8a13144fc1ad1f23243ca78e30a62fc579ee8986616a1fc265331a229c7d88b1664341c51f1ee2263987d95e11f15e26c75a2a49d0f0f723e2767d9330d949c364d108b254454af16a9089f90721e4842085529e2fc8f8d30fb34a5c9434dc574fc5d8a32f6314a78d329629c7b92710a2bc4348b1364e42d93705615e7d8eb1b227e8788aa0e4ec4fc9390727647c9b8d348445483a661f6454759134044cc9b89bac64542e51f11553c44d3115e4ed190b1a261d47d88ca1e23202b4656541c1a6aaa423643ed011d616a49c538fb21e13126d334559b1211c61167b8bb13136462893a02132215150a52542626c4853ac1d6d88529a216a8a8fe1162e44c8f7106314af1444845144653349c74880a722767b94b0e62bc4cd3f2ba232869315f49f))
(br 103
(k 8 23 0x13b2148387ba6e28ca793316b4f44c85ca3e28a525271214e42d4d10c33a421a7da5a0b11f4488332761a43a8bb1d23451909697513220e9992b30c938f723e12e1ec30c9946449ce920431430d0d28647c578bb40c1027d840a06988629152622647115d133594c68d92a22143153924e1ca988909f610a4e52d10d0488668c93220e5144850f27e4b49384cd0740cc3294574a49310e23a49c96d0c34348193709147c9e9852ca8088f90729e26c879371ca3dc46496848aca93886886a9eb682bd272d441c98a7a136998939a224ea288694510740c5a8fb21e1070ad1910d3146c8c6a025285794f2624cc8190f28a20e8c8d15f441c41d2127255ca893d10f25ca58bf2fe4c49f87715b2329b8e50fb4b45853312740cc317448443cf70a547cc388ca6e22a9687ba9e29c9380893d30e4cc9f8f72a2286bea0632a3948a9391f69888f8a5404db)
(br 79
(k 8 22 0x242839512da20e3b88ca6e4349c85fa561c69888aa5a1554c45790747c404d30d10b35ac464af30e34c998bf3dc2668393125a1228f89b1072bca78eb1a234d2709b21e2c46c887a264544651f0a92023653f13f2ac464b30912ec47c9f889a1e4b88784dd1f44c7f07da7e2ecc513f3ac43c909392bc47cd311322a4fc465452924b49c93b2663145ecbb15e29c699ee0a938c578c311531486889a323444b87f1d68388f8d114e26c1dcaf2664b4a788aa1e34c818eb13341d270e447c938e3166485192664fc9d92b3dc12868a5a142538898473145445fa72242be8538bf186838839b2142808405270ac7d8a88d943c1d29b8b91654fca588fa8a4e47d845a5640490931434a5)
(k 9 23 0xc30a749c89a1e26cd188ca6631443c1fc395bc7d8d312d10149c9993122aa787b92124e9f890838ca343d070b30fe44c2ad270ab11c1dcd316a29c998fb0a74dc4c4bb0e341d1f1571152262945a8692c67b843ca54cc55425a922e62e88793f61c4ccc30d31ee1ec62826a2a43d071b62ca465370710974647288a95214e26851a7a14a808a89d60fe6987512a314452fc2568391329643c7b890a7e4f45d93912b4b46d8879f624e29d312bc23e528b31192e4959130c553c8095d1194f449d1510714e618244f74e429d2d0a73ac5548393d2ae4645aca7a2a2cc5a8879d2578839f62fe2bd3112b22a4849988ca6e44c47d0f1c65f87ec7843c4720e20c485371365fc7d93b0eb4cc9e94f25a2663b89b96620e95889a6221e5382e4ae8af3dc4190f1f629d1f080a5629c599030af2268f90d26253c47c89a6e0b52a52108fa0e44c689032044ec9c8db43cbf0b64287d14221a4895d0c32d430c771bb26459893a9e2268f88788529c2fc4d8a74dc49c7193d2262ec484a70c14cc968939ee4ac2fd1f1494c4810a913216caf090a0e29c579f60632141f49916610a9b87718a1325088a13638890890a7e4e4a789095e2429993d0bf4ac3893125a2cc29c83a3e29e43c3b93f2061fc48a6e26e5d83e899116344999371a64e425d211764b4809ee25844c579ee1ac4189b1f640c1fd070bb43c9e84ba661dc44cbf13324e958344939ee43c83a3e17e9889e90d25a9b8baeb8ae2664349c93d22a4fc968771f614e80853a0e2ec618909371761c4549271b638c9c90743c47d310f753c698539d62a214a9590d2864fc7183ad074044654f1374c4404544db47c1869993d11f4dc908eb2728797e2722868a8bb26223e8194b139206c393f1073ec47d0f11525a4c53d2bd77))))
(br 97
(k 7 19 0x11911920233d3724256cb792d0bf4ac33cd30ee38c33caf26625655d3f24261c60a2a5ecce901232344358878d133c33d4514a4e49693f2064cd2713d06093f49d152b62949c90d2ba2061026295d4b4182939c62323a4529132ec49c33d194cd07)
(br 178
(k 8 22 0x1152bca78d11ca5749e8a50b64dc0cd310fb2e44553311f4344ccb70fb24e9683dd0d40c40507127262be84fcf714522c22d1f1513445a9bb2fa898819371a329e8690120e2dc89a321a221a969310cd9f68a8b70f75745a896a664f49c85b89140449d7d2062f6434b588786640d1958c5ec4dc4b5a51ac6c893a924e49e95d11f4044ccaba6234a8787d8991963146993d17e21a5c8951012d4578d126649c7111529226e9887ba1a3449e9391154056310f40c55c9b8a7a065245b91346451)
(br 88
(k 8 28 0x3524349916a6b46798d17e6545482656b2268c94f1ca5b49b95d12726e40c809071a61327d94f4f4628e90c10faa488ca8a21a6b44554924e41d751751ee49c758c14b446426527182998758af256ce83ec5d0924cc89a421ee2e493a721664344c88aa025b449cb50b5514ae94f1274e4575210af33c488c8a5a12122a3a4a944c43c8f90729e8c8678b511e1d23e8fb2058915d2864649691f1a62bc938b92660d32ae5790f3ec3ac86a0e18a1528991917250c47cb31a6a786291911553c939332ba2ec2448f33d9b)
(k 9 25 0x5795b2de4042dc86a3e3dc2dd5d0512ec2dcb30f734c1d5190b920e254ab8831ca32c698b30fab584786615e1447b99b49c44c7b96a0ea5f86c9071ee2569391f2624649707da0222a578579ee53c3dcb50d336434a8796615d2dc5a84ba0e3dcbb0b52fd5f06720e0d14651f1b238c808f711f5443dcd30878ee22c28c629332fc988b92061ee578eb08991e6589b9661524b84b9a6cd89990f49c7b12d149574575312021c6868989ca25a43d5108b4e45545450d2d424e7d9071423dcae8b92d655c398914542265aa3214a4b46094913145475a66133232359612da4dc148252ba2ba9c92d1b24c844cb724e4645c9a22722fc454689ee43c99880a4226643d3109132c4cc4550747c544eb12e23e3dcd30fb15e93822c388a92944c8552661a4759152fe5a438caf1133ec264909191d25c8a78b51f68f92710f22a7296ecd84594527238c5852127e40c9587708a9f6839570d953c9684c97e2324acb511516a394869213dc2aa8aa4e2aa2e48c9453442647d8bb1ee34434c733045255d6249f2943a84598a5446c886a0e4c42bd011ca5741a4a289f43c434458f712e2989106c89115257a2a0a54351904a8a51a41c8e52ba514a89370f64c852a663441a44b8238b60ce3885a95e13e8a85285b1dc2bc879ee22a28a8f8d31eeb18389192cc4c48c8992c2525371f41b6578b516e4b4689332ba5149b8f7744514a496d1a24e48092109f21e404a549c574429614f447c7b9212322fc9388c9a23a4454991314f4455332e453cae90f10f3dc9993713349c1c4d115d4044dcfb09f96a5786622a2e45a88aa9e5749e8d113143c9c887a660e28f898a6e21a9687ba061729088a95d11643c5d8e521a47d0715ccf)))))))))
(br 184
(br 117
(k 8 25 0x1491625945296117631491899113246525452ba2a497a6e45423442c8995122a5fa022026c82be8090b4dcca96d1229e84c85b9512ae13ca28c525644c9093b4dc5088b4b41012dcca8912da514659132863149594928e4bd3d05d96e96a7e0bf29e16d2f2bc2dc515132462bc97a721374845790d40c4545b8a727c14f42c91a924bc29c5451526424686a8a14e458ba8d12ba4fc5d99f25e36c3ba7624642cab88d3a4514a3a062a26c8a910d26e9c885a7a28e2665f91521a4e46ca422164dd130428c11222a49fb4a5549693d2064bc4c8b52bc4ec969211b236c529152722bcb347c23653ca489332a4ec90a1a30c5a89096e2a44d890aa62d2628d9121554485152162429e89b91b5741fcd127e4bd0f)
(br 137
(k 9 20 0xc309ba5e8c8aa92e3444583f84584c9b2ae8af2dc2ae5fad627e7d84ed3d53c46455c6ca5a8594505fa7e2a4968bb1465ac7d8691b218657a2a25e66455caf4345144587f48c22c918b12de56c8a90b18690a76a9a6e25a9f8fb1375444dd4527a16e9181a4b76644b52f13f3a425d8721a25e9c89c89ea2aa788692d34425a3996b29e4f45f87d42d1f1391152fc2bc5747d4649d8e915217e8f89c9b2284294b713922c434d109751430d211392562aea9ad63ed4715726e162908465374f46084dd5347c3a50d15725e18a9da721152644291f1374842a28ca722844e50d14f1327488a9f6a382655d48c22c9e98f2c64fc309232423ec8a96e1194e45d9a28784e52d1532326c8a99522bc54d3d0a531e4f5470aea729d86c96151427c911192ba8589593953c8683484f9ca5942dca510f46c54d3928e2bc50d4f0a54342445b88145432d451151668f8b58b748c99096a322329588ca162329b89fa0246ca393b0b348c27ca112d47c4e50d10d514d11212564e422d3b1364fc809233a4f7)
(k 9 32 0xa29b2394ba86133a614aa961162314a894927e5948d915122344998de92b5148793325e2dcaf9470d1544c096318a56cb0955236529151394644bd492428684e48d9632aa515472665756d12f14351d3d04bd0d11546499a9e5b49f9212564d88793327a46c8a91f3ec4649e951404176749212723653721628e13d51c2a2a3a1e674b08d9206232749551454352f1213ec51cc79872a254cbb90d236af9812da52425e22ab190256ccba6628a9c8b190f5ac4655715b2862928aa7e2a29584647295d27a4fd631390d1a8e5545d93327ee291b1826750f1f615ac790b4dc4dc9f0a3a368089793d27257840d2f143242514c0939266236b697f1f6a395327e61ccb8adaae554a492b5f44644e4a295b2aa4850d1453ec9f92b15e404a530c2924e5630b23645485fa3246c8a90b0a2a1a42c8a859332364959211522a28c8b1aa626e4f8a3aba5b5770a3a8a45997046c9cac66790325642d870a3a169f82367dac643480aae0cf28c508bb1822a44594e47c7b8b74b413d4042bd0d13d4bc8188c9221f65b89ea1e2a54f1ee4dc7493910f4852314918f4f48a93f0fa55425655ccf3ec4648a90f4bc4551f11f58c1b2545190d92dcb509716b47cab8c52cc1629e8e948455c5b9754e416e7da5a23243c264a29390d2344508910bb594968611a63142656b434ae830a4229eb48a910f3647d827d6b1f66d4b2868aa24bc998a129e3a45a97d2d247d010869334b55529485842d1931226e8d96927a4e49089f1474045d8d92ae5f442c9092f137404be885a7a2faab93936225eae8a3a6667867848a3208ca5e5f95742d150e91014649c8d917615ca38ab99e818678af26646d6b12d22a23cb98cb2665ac528e327246d3f12127a4b4a38af14a4dc869f62962328d9550994f48a933085484ab8fb1824e50f30d3b)))
(br 190
(br 134
(k 8 29 0x12f1d227e1522e54911b5554f2d6344b48a4a662922d4a1ada2928b8811192a22c6999862a2266a49361521d28ca5622a43c8b89b2464acb4b2a0b130c5c9554842a2919332564841729091541c6256116e2a24c9d633a1d6ba9611664884ecaa8814844296d0c2314a79692ca74420551132528a890f44c544694a8aa658c46d5f10f5549985ecaf226979072322263dc4694716e46499a2e11758cb993f2ee4aca3943232524a890f30c6946857531450cab9072324cc44d4716945d8510721e758579135b4544899751ee19ea195525e34c294b70b94cc838d2a329da726247590a23443cb929636c899510fa5b42e81aac210a688a11610ead08c48aa3044885915166414549189294ca8c512a22e5248a9020d60e2b288a94636c4549522e2444559518a8c8d09894e531)
(br 138
(k 9 31 0x2d20eb5143ec4094703a2dc87933286aa9651426449d9990af624a2943276594a394b3eccc88b8fa136b593329e42c54ca30d33ad310eb1b62c44c9071f6ae89896913133c758af1462c49107d3dca91c916443cc30aa604665510fb4f40b2a8a262a645cae8a79a14c4a2841276724c89812c24ac43c8592f2ba4ac5949889f2168b843cdb33d8912b1634bc489812c44ad3d13d28a4bda90b4a7a8384c94524e6a4f706dad24bc9885127e998aa9453322ba58a4215d4846755148cb9038a622343e95d1325842485903e87263c9d94f0b2174cc8996f4ca8511626041b5510aa4f50108797241ccc98913e4ac24e4c9ee4c43dd5d2c224e13e95a261134ac1b638cf719e5c85c94f49c988b75441f489a4225e10a9885ca8a2a6938bb18224e9194e07f1765892117219e6988512221e7289094612e41c9386312246c59a261532649f0cf4acc313109584114658cc28fa1d4654b12622e438aa2484af4644648993119114f4c4d091717260448ba227eba8a3202232ae8a5ad222e4849192f5845d454d2728e4bc9f83eac2aa8255612d24c854c994f446458d2127a4fcaa8992ea408465212c4d9)
(br 128
(k 8 34 0x3420e228d554c4578ba9b2234488cf246714d28b530a0fe529473529c98115a3041395549d853322254368f705a5d4c09230b25a8c13a4365491a1272b689ca5e1435d454c989972b61b4859172ba51ca4aaa604609b530a244b6b120723443096d292305610c113162474aa20c31d62bc979272da37a684b6a421747d36a1647498518a604ca8411241540ba33caf92334a51c4a9a91f4488754e4b108b9131862bca8a6233c45ca528e3dc8384124e6042d56d0922c5650979625b4679612ca30c489392266642c43926214730c4593330a2d4d4b425546c8e94f44f498ad22620394c5552a412f2949985291746cc29472469c96d256122d4852b7a694ca8250fa1b43ad5d2a2604990c509eb2a314939652544e4912da29519)
(br 140
(k 9 31 0xa52644bcb91270e52a624444c99166a78a395712e29c838d91824e4b68b930c4ec91927216b58488a193220e42c99b421ac2085c91e428a19a23a44a842a621b1684c511318a54c54c9b0ea34439895262408b28e5524314b10489863449889315e2e4898996544e4579496153d0a55848194f13e6143dd532463048992f0b27290b37a13314e7292730a1caa990b744208228aa524595811622043a8c532a4c43e8d15449583a4810e5102388d91a22c5210a38a3a9e14ab98b710f4bc919614e44884e54f40cca9811034cc43c40a620fe9584c50321e264cf040a626c4ab8912c26248392b19e858caa4220ea4aba14329e6c4da9952ae56c729471823a495aba2cac493118a49cb09491325b4d0a2e16320634d170db29ca99572de226a789393e4ac9986daa224e628e907b4f42266c88ba4e264c690317315353d652a256c45d3309f48427d2b13324232c598b5a4eaf899a7a12e2648f11308a2caad84fa064aca1a461332e495a160e349cad9232ae3146592b272a389392b2042942cc9118a544ab8c4afe05e4d9492b64f42052111748c49c9f2163d9ee24624289889aa642cb1089a4e618c49272ee206a99472624f49087113624e618e933c49d3b0f71650e2484c699e44c5d8cb0a7a7249cb70f738cad8a788f4f4574a98c5382684689213025a4ca96b51c604c88b94cc2953b0bb14a8b8af93b42c49ca989728e45c8997f06727c609868389093d306604688a51b6574a799d11e30699826a2e3142c4b28b2a727b8314a53a427aa989718a394938e311e24d130c308f2445c8a52663154715d2423a49ea6214a3dc9e89ea424ed0b43d45)
(br 76
(k 0 0 0x0)
(br 144
(k 9 29 0xb692a74821ea59472864ad550921f5a108b081364a50610d0aba4fcd925eba8529312569c9a51311eea48528ae902e884e5553441d4a12c25a41b1554d293316a104a511a1b4088251310e4e483515a674229612d2524b68852a42140e5312564ecd4881a7241c6796934a5c814ac8947316ba89dac2524209c5302154c6b1224e2ba879071275ac41d332762aa49cfb1556c4254a134a2d4ca87d04bd07554899a54e4c48a92d2588214759d22d4294748852a46886346984d1ee60cad8926745a8e910a3449c8cf52418458b421ee71a163ac528d11662dcc597f2e638c7b8af98144c3ed3b0a9a7e57c5b8f756c56d230a5186316758699028b897943634604a48a1a16c1889a8e28681893aaa27e30c678b72b645c688e30852b49d83930648c9c98d6446a46a50b4c42728392728e3dda103e8eb524b136407d4e4b12625245b8a5082184184450d9214678391523a4b951411a5888594245c5787d14a214289913126d4749612d21c4408753941a65c86c986162899310b10e44b93b0429b24090b08394e43ceb083ba25b85549390f2265895e09b364a48af172284f7054d391ee41d6b32a4cc408b51f6d08204c30cf4c45b8731ee48c9d8eb21e234578451422d4234b93a53d)
(k 8 24 0x3889e9b22dc8b96d11721644d4510b0baa49b513955410ad493333228a6c95221e49c5b8cf24645cda83aaca5c8549b10fa364c512a02145caa8519134e43069c94543ca581089728e30c5c92713b2345288b90a748878d92bc18a7495214b5559915d33c206878cf2be42c7d9131474ad3d1131d20615750f1b64ac30c5915e4f450b52216514818748db12a8b8af1134ec51457d1348c28c748db33c1f443cd951c4e4a98389d29e8a2d08718712a4748d111a304d0a8a6d41a9751222ca43c539750823044bc8b8b72aa548712143a4ba93f2261d64fc698a11228587f18425c5512a0a322c75071a1e44caf2362ec38c608a8aaa9c8a894b1514bccf6241fc5486b24629ccc89108b214719692662a69e84ac30a1648c8194933c8988792712230c6595b2864ac9d8e30e94bc2454715d48c8b88596e44c9998a155184184eb3420c49513d164555510aa1d481)))))))
(br 128
(br 52
(k 9 28 0x8549c8690b0d63a462b5254c30d3b322624b081d53910a4886c9392645a49c93b4bc524fb02fd1b4e46794b286644c49532063ec7b89da16ae8458bb15e58c9f92747c4bd1706d12a4ec42a321764e4b723252c9398722e2142e9162a44b8af186654c898929e4347da260854e4c89892c21b48b91f18a6356d09d9531b245c8ca722723656332a53dbd093ada254d09912c25a45baaa11714238cb693f1b69c93b1395ac5aceb08b2ec5489112e53c7d8252ea528ba8e96040c35252711750c9d87122660497a2a153174244a990b14226c4b1536a42ec52c2455330ca51275ec55ca70c35742bcb7030a9e6d89c90723e7587b8b736449ca7a7e3024ed2315d0d92dc5748f25e47c6d84c97e27e57a2604a932c4a1a23647c8985b186364e90cf1b249cfb4b419e4a8e90b736c29c65a3e29e9786d9f61f63a4554d92942546d9221b68a88d98619e15e97a1a15322c8692f1f61f65751f44c30c898b72fc34c898db2ba234555390ba25ca48a104a0e24a8919221b42450d05d12e604c4aea08d36d150974bc4e4d91820c3574e945d31)
(k 9 29 0x52a7e40c56cc313918749ca8aa62768f823e4ca726890b10348c2d6c5b523eca789c953091664b48db4643ad950912322a4749892a2c08819611040b64c93f1a2554509032dc5f88f13e2bc5d85791622649d7b1612269f93906130c538d1142528549392322846d04c8c323c10667a860728f8a118a2c44647512a488458921322445b9a932a0b7264a521630c44d5330217e9b9d61322c852858a321442c8eb2a23ec410a50a7a269f951232654478c59226c8e94b42d449c688a12ae16caf8f71b62ec7494a254978d31826251704ca360641689f09f48c538cf1ee45c5b91f3526544dc478c512e53c6d92313e45c538f719e2dc8fa322a474848ad25455d0b108d9862bc7b92710a344912a64bc4f50b32a47c8b858aaaa489d81ee96ac251852aae1643f8c092230c758b6aa23a4b4a1a1470c34ec30ca1a4e48c50917244b492f2aa545151170c10468ca2fc519151b61c42681c94a1b47588b2a58918930c9c89c942364ae93d0390af364749491821089c8c20e92ba3898915a29c1c86d1d630c52895196524c08a231245c33cd924531))
(br 134
(k 9 24 0xa882449922a58d9932a3dc9922e724ab8a32c654ca393b10a124a512d14a2a4618eb23e41ca387f21e6548bb1210b2652f0eb099454690653a43129691523e4ecb58b10d2164584e91472e47d83a57348c48891a2e19e45cc35144b42c5454cc4b45891560422a2fe978529b653cb994b11f5d44585b9362ec47ce9182296ad88f9d6a28af2365556911f0722e47495325e4ec619133021d2288b1236554cc96b17348d3708b276624294990a629c588264bf1222a2518a39622768d8a2a9626e28d0f30c4b42644553c033a6642891514289470a51c4c48752e41524dc144915144ccb91623a46098945c28ea294b22e4dd230c328e978a792f1632ae9d92332a45c5c95e8c86989712636c4bd8911f0d336c9190713e454c49d61d64885f92f14e5788b92350c24625c8a98923250cb923eb181a5453ec2bca29191f63ac97a760852e4d98759363dc9790b1225dcb185129e1729d875a8e99843d6b11b2fc679613121c6ba8579d245c97986a482fcd49950320a41c875392e89192d21c417e38c8514e524518cf23206524d2f1865841d4539192942144bcb92c20648d6246d8951a90c41891a162c852ae14c6d9232e4611133445088c8c3292284c112222e12e33a4897e454578b70912547d8db04ab3a3885f99e12f45d890af29c36c8b09125eb091309990a1c4469451491943f84d117314458a72a438cc11a531)
(br 138
(k 9 23 0x4bc49d132866049d8e509fa268d91915354446d4908d304265330fb25c7d8a7a5e304c8a8a2bca48a2a2e3ac618838698fb515330fb266508939472764bd551511f6c08b6292142999220496248ba3e27e376244265131f628e6c8b60b60c9952a2968a887d8a32e44fd810b97442d52f06930a8c84c8914b44655d0db4cc4b5170af2aab48555512322a24fc5d8a91b254d130d29d8e20a9a3e7d86ca2e2fc44c5fa1e21eb587da8e464978a398629d310c896b1b65c90f0af1b6988989d61f69687d92d48c1727d8e626248834a9620e9789f9273dc4fc9794f392664c295d0fb4b51312d28e4bc5a93321e8c844c8ca8e3ec4692d22e34c71897a0e25e99986c78a181f90f17e989191322dc9691f2a616a89898aa222ec0889a4624e83883a7627622e50d2710f0d945d3123648c4ed191324bc969132a25789f9231494eca79191514bc49d0713b4cc36c46a622a64bd132e460c5ac4da1e3ecc358c2ba4d8b90cf5249f85c92f45c4654b132172838b513115d4bceb0b725e5d5271273dc49cfb0a9aa24c4968a7ac23ed1305fa0e5744f8e522e28c5ad4930d0b)
(br 88
(k 8 26 0x15d17225443d2725a8c91b1d64ec72a4628c3a91b2a24ec97a8a55ca791f26e54493a5a232a98c317251c5150f14525c5aca895e21e51cdb0e9395134e49691f29e4bc248e321e3ac939333626649d8e5142644b5a0e2ba5ac8b8751262bc5cad21162853f30233a16a9c8c11272543a8af5244e44e4f7302aa85754725e654464c326649cba8eb139514c88a4a762bab488cad62929188f9723949f9814f408b2e45690f33a1d44a8c51d2304515390b94ec2652d0ba2ec4b48b98625a578544db26c26c93464c08eb40c104fb)
(br 140
(br 52
(k 9 33 0x4890705f86e529231361167b8b51372fe2fd1306994a27a899322265788b8cb13743c54d0749c18a1b9271432645b10721654d3b10729615e8985fa1e25c9e9b330c42c9919e44c5593929e124988a713e38c459722266c87125a2ec268728ea22e38a5c952174628e912a1165a8624250254e438c9c9b228a8b869a6230e9d85b8f713e2fd130991d222cdb33246c088c48e917227c3b8e30922ec4288b2727288bac206b22d2d11f17e1dc478e92721c8969393143894a1170d34dca526646c33ce50a54b43a44287f51c9390f0e210a3a9860d49132ba4c9721165386d0e21d4c0861a722ec5aa7a22893872a1e25a2bc7294f22e2d51327a2266d849d2d3dc36c87a7622691844d5d42d2f09cb0a27cbd92d074aba29d310529d2818858ba2f64f52710f36c51c98898a9e49c7189696e2728390f2168b8bd8bda724c53b12722634cc898123636cb094f0b74c453a46cb8858538af116878ae94545c395370a56ec45d0710b22e969270e92d69d8748d92ba4a898a4651c43c6252d4bc674db1310ba2145f92f1174b4ab8af24e43d1307b10a3649d96a0bf16e8590f264294c086d28a5a54b13324645c8996b28e6fcd49ee29e38a51442d69276b58c2a6648c714db32a5745d8b510f6053d13332a574214db66452c728e91b64f445d23147296c3857b462e6ae8ae9033dc44c8b9073065bcafaa62ae54c5bd1713e2fc8fb0a1722bca98c582544c6193162467489a5e14a254ae8b766441d3318325e54d691032a69da72b18c194b25e51c8f87512a3dc42d3d24e48c5391707527a0e46d97257549)
(br 76
(k 8 28 0x5f99b126998729862069687285a3444ec819b610354d270cf53c38d130cda0691899b0a226ae84988314550c8f95a4b425d6311324c978ba0bc1cc5b0bf0841885287a03539551172286328528655745a8951131b42e43b88a15a2d44a8a508a226368f60ca294579513a417e4ed450fe43ca791318638c1449115e1725385caa23a48507292229c678af002a8aae92d1640cc87913091574a891b24e4bc57849a5a14c9d848a4622e9c9851451645a8950ca4784a16e28cca95d2ee58c1692f29e34c6589f10b1271ee24cb71a6a2851ada13e968bf1534ec45c7185928a6184b83fa1638c498770b21b48f06994a3a4b68cb13e4ec5192f17e8f8af02d065294a708512711e4bc9d9a62bc488e52e43905397224ca28e30b91ac3993b15e4bc28a35a160d66185146343c2727ba266542fc3fb020af0b4c10e50ad2448f1453a53d)
(k 9 26 0x56859113574818e54c42e8a53422bc6186c90a254510a558412a388a902230d6d1a13044c4d10710211b213638b42344294c328e714608e9514344305a10e4092a287103649987b12ea994a24c8391727642c62885744a39611525c8ae9221b273422ca28522e4ae84525e1221c83165c8850ba2bc4aba2244ab8bb0e251c9d829294574e516a9c82e89316b51549083835a2e53c87a8a11749c8f32228a28e488d91862bca7a2646c1d4c89ca1ca5244a8a492297898a162629d8988209866bc2986d2762dca78048d922c2288b8a2124ae8a74b41d49798224e122988a7a5e2164593b47c0f6458ae92729245c578ad30c1d449038aba6c89314e2ba214b91171172164ed6b28e4b445cc32ba2289c96a3054307b939025214488715148592f0394c4d11453a5890711522e4ca93b0a312f45c9d90f0a616c0248b12a25a1224a8e228a5a8a29a23a42bcc1624db05915213611f2b55d1445a84d92a16a578428ea1311143894a2ba488ae8d11821c85c9b620e978e948c1a26a4c8949093245d132a5b46291f15e104215310248538722bc289c539ad09492ba114728c5272244b90513044c52f1d22d53d)))
(br 152
(br 52
(k 9 28 0x22e1b24ecb083155d47c3f88f2ae6c8af14227c9184d8bb3145cd1f19751c2ecdb45c574530a54bc364c311f4f42762dcc52fc5142eca93ed130bb53c2462fd171b649c5793d2365aca796938c36ca294e28aa48cf2662ba13e8b88b98a1c6b58b70e92ec38d3305fa2e9f897a7627e8f8979b214e3149ba922769e92717b22e5549ea8e1173a49c8db25e918978b71f636c6784d99622e5ace30a74f4998979861522dc539472fd8f13b09730c7da268785d8a71a6214628539d632c6189112a4bc298b092e1164d853a662ea6c87492f27c0fe4ccdb25e2446194333c50c32d1f19e9e85d8cb11736c9e9331868785488b87531429d0f2fc4dc87a768182fd172be5ec9f88b8bf5748f99f0da0a545c4889b18638c7d8bb1163054518b236ba8a115311f4fd3d19f27a15281a8e0eb5149e8c317e5745296b44c182ba8c3206294c48b949c57445d1336449ca38eb29e47c4fd031cf45c6991b1966cc6093d4bc6246ca5a2361d25f95d5250b)
(k 9 26 0x27a428bf2e4a781c44a8b94e5130d943c56889a163ec1c422e108cf23647c9184b27a394611862140e48b972294e90d921e06145c4e4c313943c390af22c858e529e4886d83fa2650826d5d25a49cb087528a2b426c7d85790f44cd910f22e758ba852094538a10da21452889922d483a48525a42c898fb1b6514ae8878e314e36c898ca1b4a90a2a262262953929e4cc4e4c30c22261c8899f6272878a29cd14a85849d130b745c429033644a8266728a52a49197525a4f4568315b11d646c8504a25a19c3f8a31162bc6193d1942ba8b9b21844a9d22888bb5245c538cf1441c85d25e3446d8bf23e6c416e898bf1230689b2898c657c8f844da145c2e4519ca1a265849a669c81c4d9254017a264bcd92668b95136229c8f95a1a9113684d942c45c1c4568d13622545128a3946da1e017b622341ca8b8e218c1c4a30ba32c511b64cc5c9521b2c88ba849a5ea48d48d486319654c511ca2544284b1a91741c9833222dc9e8db36215ea49f628460ba25a422e718a89ca16e2a440c3aaaa8f8c111f3ec44c5b1911c638838c852760950f0509ca9c872872a725d83ec9c9750e54919e0da634024b924e43cb48a10e234430a161c62ec8fa26568a529e30c6884590a5a48193925e10a2a4a70a52444bccf08995a2450f04d952608024a91c461d49061a1643c3f8cf14a216538d12264e4bf5141228b8a511653c618a720654427c250c2284608a30e233d2d12a11f39410a728db16e5391710b236aa83ed1f1949688ba2625422cbb020872234c13a589))
(k 9 32 0x8b364b70ea4bc9e8bf1861ee5d92312622e71a2633c539330f734444cdb1ca31462cbb96d1ca50c899231894ed0714b27636c9e88f26e45d1b0a193281848c6912630c6094316e2b4508a93a40d316e33c9929474859182a8889ba211716e28cae89b14256c9e96b1a22445f89f2ee7592f24650c6789789ea3e45d2713d46ca98585074ec1228391f22e7b87589f9b232c5f8b597b1d641c4985924647c9f8772bc6d93d153344344a31233949d85289931256ca89432ae3449d8bf06528d5d0a50af45cc30aa94a9788b84593248861a3689a7215220e0a7584a519e2a4d910a2448f8820d92aa8991f182ca84bc1ad8b11e48c67ac236c45ce513f644a193b28e17ea990327a47c54a8a1c633627e919b246c749891263446791f1b6574a993b28e7d89b824ec48a91264c8eb09931689ac21646289b89f22633ca99b214a5145851319e7d8478bf50c46d4727a2268fa162c253cc490714e04a74869025254428490b245c1a4c51521d581)))))))))))))
(br 88
(br 160
(br 128
(br 109
(k 8 31 0x5496d0453347317e35c6594b2064ccd9889ada4ac47ceb19e15a6685ba5a23e7ba8a29a2dd97117154c488ba862727d8a307d19a3ac8b13a14311a328cf176334a48eb244514194cd0fa226658b319e2744593622e2644589d0fa1ae54aea1326981743694f28a2a913312664758d72f2564748b31962fc5b8351520da46c9d132aa82298525647cde85321a6a49e92d2da564bc8351322445488b0fa274af1591321b44b8898e62762bcbf19e24433c8b9164cc33cfb1451f4244aca8627e47cd32546a417c5b943674ac847c996245184c99e3ac568bb1a61323dc6b8bf27435d750d745d15)
(br 145
(k 7 18 0x9999634cac94f2763ac3ad2b15d33c4fcaf27a2ba8183484919612aac8d31151745a82e9223150d1492b216e8b8c5206938ad09922a2552d29a18a4e45254d16a5649e989175574568628aab684f83a8fb2241a8b316504f88a62a720743dc6d0895c445d8916a434cd)
(br 91
(k 7 25 0x9d86b84f95e4ccbc96310e1aea290b15a26c758a289b27622c2f2a2952938448aa4e447c4b9669f8fb1865342d4d71462ec448951a68f8af27222ca194f2162cca68fb1363ac61a1a18a15549c9f89b2bc9993717630d1727a032952624629151a4ba93d46c254028550d21d48d8ae9794348a94327a3ec628a33324e52d04f98a6245a97924e4f4ac97528a5c40685d1392345983515a274cd)
(k 9 26 0x8a0748c52a5472aa21a9c8ae93e0ee2f85799a3e8ca9471a4b28b2995332524890652348a87495a1860da31246a2e1525a851d035ac71854afa1122a50d0d227c491392ba9d82ac452cc1dc514a916a27c5685656515a27c3e97d19e3693b33a2cc9929a2b2514938a31a630c9d89f99612ad090317d4ac3dc8b8971862fd0d1ae06d4351b1594f45f51525a0cb1ee548a320e3146687590319aa48418da11e56896a5607545c968ad0be38cbb97e22640c4c88d15abc87b8bf434435390c52554708fa2a314a28ad27a2fc9696613946d4d11f1273dc5f8264eb434224555333342f68f92725a54d130cd0a39222d45986b20e6589517634c7d14930c2a42a47d12a40c47cb51632649e88da9a41c9b866a2604a50c668a326e9386696624e619aeb58ba0b5434b288f24e2fa9e94d1521ae8d92d04dc7521a092548d35945752b08f9aea28869ee0a9514bf11b15423cc50a1a1a5a8ad08f41d4710d02e9524c95310e6c45699d2ea8a88a8c52b2152be8c319a22c83aaa25a2566785fa3e19ebe8cd42c314455271522349696609d564bb05492b2a69385999a0fe869451d62fc434c308f9152a48d9ae152578b507524e32c5f8d31524345a94515a2cd0313723e49d0b09d9ae1fc9592720699849d0327e4549694521683ad62586d244518971362bc448950af2ec8590705d4548d86b97e2669588689f2d44346bafa0be226369321ae75835c89a7646c579892565d435c898af264a695212e35c7d96617e81825d1f1ee2bc8b0d72261ae6288f15a2d45da2e1967188d2c622436a7221cb894725e35c3150d206116b497929262447d7505d5548591b12e06d5544b86511a4ac818aa2bc5a8ad33493))))
(br 134
(br 116
(k 8 26 0x34c950fa6b84fa2612a4c8cab0a28c12ceb09553c22635c7d152184678919131ee2cc679514ec33c990d736c11f14d3312a5b88f91325c48c4a89f12e26cd351434c3288216e32a8984514626d590cf16e3dc8b0951161f44694d1d628cc28992bd1317e624ab86d1663ac858972aa304a18a906a2343088b3025b43e8d345c5145d9862e41f41288186b867a9e3f8a3ac62268d9512749c8128a9174275bd0d720634d451454ec28a329860ca2488d0c308a40c9d8da02d8c21b57b1322dc2497209d2e42e47d276234899461951462a44eb1a6f4a19812721152d49436c8f8f73025645b82299623c4ec8f97e4946545f8a9514a786d8a916e08a349ae1521ae6596d2462ed4d05b9161b4c30a89ae27c4c86d20e48cc08bb16e5657d2d430cb68bb09b53c47841ab21b6349571332fc53c7f08d1745a8348ca27640840a8a3042bca9069254e5)
(br 92
(k 8 30 0x8b2dc2d8ea0af1d48d04688aa285f8af29e1f49586a1d55557907526c5154d09a22a4982504786d27e2bc4b8f725e4ac4cd4320e2cc993021345f8bb3942429d9a60ea55c1d48d96e15ea385ba3e36c3e89133a24c46822a8a9c81d4991592dc5f97d2d651c1d51f09a6047282542c2bc12cb584496e5344988d0af2453931448c8d92b32a5b4a290b24234d030909caa485baf65b93a56c22aaab1a334a6a765141c9392f20da4487d03b8da4686d9760daa886d8c207d47ca312219e0a5230b71cabe86993950c1dc34a920a492e1ac692b633c51836a8a23448951246318698319b613a35c8d1225f4918a340c5249b11b0d30a45b8692bc5948f94951c1b41c8b728a5e4276a291a114c54944940964d88b16e16e518ea07526cd307523442c5b88d25c1ec468eb11222c6d9212bc2fc7296528a2344d07553449)
(br 164
(k 9 25 0x28e5f4234d71461b4599214944ecc113b0b4b688aa660a62459d0c13ac11a4883a1aea68a696a1ae276608cf3ec2542e91609a718174d71025ac3286d11624c759362964b4182918d31224cc3152511a50c4d8a7a5ab190b099ac6618b29254bc42c609d60fa2769294f1d6595790c14dc1f52106295ea69120ba0a318650c5d314206a1a4a2764bd7b16b5e44955f2fa2463a9bd0b1a4a9689284d34c0b589125554908b533448412234c5a8c1af6b192127636c5ac9b14730c35cb34943354326e574858918c35341caa69655b43145495f0c642c699891364988a82eaca7585a8eb14b1ee628cd0cd1746d96b0cd1d6b28b289a152aa8e5304690cd0c359496ab219a136448c3103025ab23dc409361fc1fc8b1462368a8b19aec486693e5b45953b0db25431235d211b612a2d97909b334998a326e6986b8692a41d4b2a9e0cd65426c693043946191523426c30d5913e2a44689529e8581528a8af2fa36c91b12194b284d0ba22c5a9d62da48cae99553449)
(br 8
(k 8 25 0x33c51d0b0992dc1864c9162aa3d8b28fe0ea6689d10b2444e4b695e12d594aa94d24a42c3fabe1f4c087285f92a674a692516e0945a89d1c11d4248650c41f4ce8753020944e91a34d7918a1a4124af0c316c8f90b1321f4be94716e30249b123346085d1220c4b281f4db0ea27c4a84a8ba51cb28b5b0220696892a462dc34c930af3ec46af20d3624624b5122334b285d29a348a989524a19e5a8d31452dc3a892a5a9c8ca89121615ec092d4542da4b513314891790e52343a88b0921b45189d12e50c858c505226833c2bc7d8a299e44c991475b4858d35e40c126545122494c087515e3141286d22a4697f0e09455e4bf125764ae92b3321a4cb)
(br 166
(k 6 20 0x2bc8191b2667043281ea42304a88c50c124c65867a720cf0b524c890ee40c4bcc319617935ca91d6a282a5450d4206cab321144947513a1527295d)
(br 188
(k 9 23 0x3d4b4c12aa3945443285d11a1143a83925a3e84d83e9ae1c62662cc678b74eca907d116498a38972261288986a3945a86108aa285149560428a5492212d5145a8c530c30c7d8c515e27c3e88b0ee1d46795516a668918a2995122548812ee11262869afa1772a5470c31ae468174cd2dc0945789b2ca6d8a283a8f744d5103299a35c028929280ca548c316a5f4aa845304eb0e5495333345b8623ac494b50cd0643342d1516748586507d5b41fc951252a45546698216e25c25d1309b05d194c1116394494c31d60fa394cd11f2d41f4455142ae32c8394b0b63dc9d88b5144d8e513330c758af0ea4685a9252fa1d4919221550c59905ed4519e91897a263346187532e274af91b24ab284a9450931cc515a12ca48c6d8b70a3186728a39452ca28c4e84519a3946dada1ca3a8549252452d2643343287d1250c42649511a12f26d450468fa6984a8cd2dc3347500a87291a1d43e951176ea8631a63aa1c84b03a16a5b8321b64884698a0750ee3143286293e668cea8a19ade89511323eb683e91a18a4891208d1141f4cd0c222c4948904a51c1e82296a11f22c751ca1ca6289a24a28ca794731a6144a8c52ae3ac51c754b53912d2ca33a1341a9651a616e6da8a604a8839a427642a4e518a09559)
(k 9 29 0x16d0b76546b8932ca5f43e80ba9d913246b196b28e2dc1cd5909b4dc8d65d653026f4be834b1a152cc95d0b7624308b51632543a9ae1ae2286b96604944d0b1812c65ac9d0730a295235ca897d06ace95d3321143a8e50926244e8521391a4908b31ae544cc88113a1f4db0810d7254135132163944e98220607f1a41d4bf0ca4e8578b60e6b18548fa1520492a4d71ca544c49821ae59865a164cb5215d06d0fa19646a4a42ca90ba3944a87516a0e6628693324882089918204a2353930c132c493706a674b285d2da5445d94313634cd88c111a2d46286a48a9431744c8c116a4dca9272484eb1991591228a8e52fa34c6284924aec809d624c680d0a40e9d5182054269813620d4a899d2ca494248250ca2d469834a7226da918a668a28720ea2641b616e619030c326c6d1320f70b4cd0cd2bd250af2262fc5b99d0d24a83284a90358cc11131863041e895049521514491632643a8930ca982348a296e8a8ca87d0955141f47519a0fa1a4468cd1950b040c3aac654c858b19325143059509933c4949797d2a24aca2892c491f2d423ea2aca03e88d12a2d4d598b265bb10b6541a461ac640c9092d2ca67420981152cc858c35d452263ec4583d1d607d6a44d8eb1ae22c7db761044a9522dc85875186334c08691741ae549131863ac669d94dc174911250cd26eaa8898d748426c69ac61945f5712060b69682dc756f458c911555b4554951712daa282692518246a7213b2c6b69152a25c4c295723e4b4305651512fa929373320bac090b31489)))))))
(br 138
(br 92
(k 7 25 0xba8578e508a4bc7b86922e4cc9f12327613e838729ee2243ea4a2342bc4f93230a89835d730af33c5d8a18533dc5f89b1274f4db034cfb47cad0a313a25c6b9131322ec9d9660d21ee72a165b9252ba1b4be89d1326749d86b18a47caa91327a12c518839ca28e7b89296627624a938bf36c1ca8f94929e918264e511a36c485132a645caf1dc594c4889122154468c52ea27c0e99d2923949304690b45c7d84f8fa2ccd9)
(k 9 33 0x122075890da2041c8db1a95a441c244675272c67d9692ca2cca99134944947d9321251f50711723e6085ed2524e304be89951444d0b6a49687252536450d750be89122e21c5a88d246364b5881166928c1132c489691716a3648583a0ba5b9521b2495d906c882248598aa12ac08494db18a13625c2288713a1131363144b877106548b50da21ca3a4a48c498950ea208990d75742ccc11a429e26493b52127276d495250c089ca13a3945493b17e624568490d35cd2105449920e35c8996515ad48551b20d25498124250c089bd664132d4a7a22658c244b187b8fa50c6350716a2e28b81d16e5484caea0b62489286d13e438cea16204568126b1a2e32a674ab8cb1d62ec50ccaa0e1242bd854845f50b2ea26442d451462a448ad21b62a4b18b52fa1d40e9a920e0bb36c5f8cb11a2d43a97d05ba76ce8c349441c93a2e1255cd2d1855d433aa2aaa25410ea295512424a6d8911a626c618eb1ae21c495172a6c08c095522e674ad12133a858408a903ea4a6152150c25c6d89f196304996240db5a5814f4890e1a461072461152518247cdd9951264cc2d9520d72a44d8812a624cd694b37647cfb16362c5ad810a920ea78a3a2e4f448c9d9ca2764f48f90748419e7b8c518247ca193d32a3ed270fb12535cc29970694f4a198112215e8f91716a0fb49dbb1a62ec568bf36c49c7d96642c51ca18bf1962bcd493b0ee1027d8b330c18683885a2e75a921171860d2578d90c99f62486292223e3ec5d52410749c45cc3524a197d2a22dc7b95b25e4d94507d907524368d92422d4998bf28a3266a4c329eaa83493214341ceb0a944c0a5b51074f559))
(br 144
(br 92
(k 8 29 0x55892459261d44599d1ee1f6baaaa206554c314d65451d8d09f29a6c8a69ca2aa2282487a09440d5d13a14d116654ae8ab1460aaba8ea0e64992314340c5993d1b63081ac8faaa3684486d5b45346501a2faa2822c751f411642c8f8d922640cac9472ba2493d1b624c4b96d28a6743687d13a3483648f8872ae1f5550da40c83869a8a2ec518651ca9c82b48b22645c598db2da24c668bb12e1b44e83a1b61dc4583515e3344e86d166114ca95d27a4680354d28a1c835cf70c0a8e8996909b1ee4dcb70eca2e6c8569a616e47d0707b9b6a488f96312c49c50cb74ec17e8990346c44c8b8e33ed25)
(br 188
(k 9 33 0x604d72ae28e365270cd4e465d6d08b30c4f8af9764dc3dc9bb3a1ee96a264bc9989299e28e5f824e3ea4a514ab8932da67424a89a724b4b78bf19e4bca19c609f494ca8450ba1d4cd04496ea28aa9c665c758bf06a24cab8a28aba4e9c846a861b6ce8a1ada8986ba5a34d1f08f92744d3d0c099512655c9b94733a8983d13a5b4c6ad209388b2fe5a47b9965b41f59516e0f41a89d1252ec498fb1252d44a85a9452dace89b91a898eb2a4ba8e506187d5545f48988d15249c234c34944945486a16a9c86cada312758468350fa2ec758c308d1524d8549a60c349489089124625570a5ada9688992611668d395141d63a893a4a5553d1453950714505d0eabaab204dac65b465527061aaaac8619553ac72a0e4ec668955245b430cfb0895147293b19a56819e30c5f88115412aea0d427ccd1265f42fd6d0c21f41258933a514468155071ee27c938cd174554b308d1145146511f25428a44a2628a1c81147d2a4174b50c33950b0d9050c7d49c49d4517d1a66b85ac7d274364c311f3343356907d52422430c6b8fa3aa4a28ab68514892b447c950ca9b224a49cb68952253d065a4a4f42a93b14533c5f84e9861b25a89e90b23e5a49195729249c7510726e36c9195728ed689e9d6ba86251f56424ea291f4e503)
(k 9 27 0x1452762dc7d85502aad28982aa4e30c1542d09f1d456c6582520666a4a28a858e52da124ae99915a05a81a3dca19470ea6a589089896ada334a1b121944919547c9b8fb0ba4f45c54715eafa3e2865f94d14758c51ca596313ead88fa5a8993d19e34c7b822cc3226838b18cba3e8189391f1273dd3b11327e4dcce89e96e45c7da369282b53d28a4a89eb325542aa2fd1322e16a6b99d1d620e61861aae2869d85d92540c44caaa3620e44d4d0b71867d82aa8f94332e534c6a2630aa395b19e66a7206b40c6591f1454b45f5a90fa01acc8fb0ea2342e95527a8584eccb125514438939a62fc2488f92a15eaa8d714d2d4b48eb2a4891b214341c978a914d49c50d6d0a1a4e2ec5f9632ba7b8afb0a62c11e9393b42c41c9516616a57c49d0b17e2ecc089328eaa893a3e2464ecfb10346c8b851d950f74945343d16d47c568678ea24ac293f2aa10251c5a86924a58c96a0e45c2fc930cb16a919ae1071026a436861a0648c568ea7588f84951f26656d030ea5f4a391b2466687b907395490328ba2aa334be9852060d4ae82545d17e2a49680d06a33c32c2d2065743287d1ca16f1d4eb276baa924e559)))
(br 146
(br 131
(k 8 24 0x8f85aa7e4499508a5e46c8af06ca4e53c34913256c28409392442dd6913951411e2ec2b53f22634c0881d2566cb8207d614991892d222517032c5f95315a4acbead25145187d1033644db0a244448520895a4409232aa5f4c292d2a63824fc6b88d19e32cc289da56275890af3145148f92b25a6986c98940c51444a4e12251c8f86b90e48c4d95315e28e8b84ea064dda916b1a611a28e4882e8c5514605130e624e5ba7e30a91af254846b164fcd799d2ca2fc0e97725644c5bb0a35cb189f1363ec9d8c523e49cb90558b949c968af0d3a4e698a32725a45d85782e51f0fcbb867a064b54f11a27e9d8bf3941526b94d2a65bcb493f1235f4ca93b2be1ae4085d16329ea38c317549d49)
(k 9 30 0x5f458d233eca98d499a1526c8b31273a4618244fb204614db0da51415b5146ba2e8f8364919451b647d172e4bc8cb046c2a47324e5b84087e1d29693916e3f85b12238c938971ee3b81f91623495a7e6842bd7d08f8d724625c95a7e52c7b8bf3425f58507ba5657c6186696e368578d75ac1ae549810e181ebc86d10e53cb59511024e4b196551c2fa9f95f2c62ecd08e92d630c234d754c1cc5b9b21ae2344b89b15a4f43dd2b2f62fc9386d152599430b71d22d4488bda3e2cc51d6307211a4086b8b3514595231652aa9c8938a94b449c4094713a2bce0b422b6b48668569ae6ca2e02bd275a43eb0a13a749ad302634189450a897e4bc8b91f1065944689b1c622d710cd2244b89f88d2ec204a2ac61023a44498d46c47d390cd4b45a83484b9d22246d0b49531c659457a7e1ae9389d0e346c5a99512e22e5d98d11f4b44d9526d816c6c8a36144d8c50d92dc0e89f33a4bc5f8b30b747ca29728983dc8d87da4e52c2ecdb1665a5171524bc4f87d97735c658cf2fa2fc8f96b5240820da748b91c65142e51f45cb49493941b69f82dd1b1766b4ba9392b6314c396b47c46c6d92e5bc36d2f2ee33c2a4f70f74aca19371a649c729494ec45cb587b99e2b659456cd71d260c698c0a7a5ec1f5510e568436cb953c205452860d949c335510cd2bc5194306587749c4386e25c1341156b11a678678db23c1fca496613936c4096a1b649c97a8a09d35cbf1270a79962d25f9ae4bca295208e6b4b913724e69836c8d1525241fd6b2ed1f08d9ee364b59511963346997b28656ca2ac60cb334334d30f75143dccf15214f166678cd0cb34c544b935d2311b34261834cd72be25cbd92f25649c9b9434ed03))
(k 9 31 0xd76545b8912764f4b686c9ae53cb185799a3ec8b895075244498db15210358cabb2a32a068b35241746590b206b6aea1d6292cab3219a2ec61891166292254488b335c5f8b72b45b42b5956d40cd1d4549c916642cb8a9260830455c496545b88a0c2982c4a8a11361446c7da922cc6d8a95341f642d4931432a4a8af1463342e93d2643153904a8fb0aa1b449175174e298b33a314314eb05d30c314cd56411716e9c90727a44aca10324e0cf49d0712742c31439524da93d15a45c4c93939449c44d5925e4cc56d0b3322b4d996b34224ca381cc838d71d62b289a7e8f89f8c10aa2b4ad97b0e6918265132cc41d431854f42a4db16d4e455c5f92f09936c2dd3919e3dc629b32d62b4a3ae214749cc293333a204568eb2d624c6294d24636c6b8cd072a486b8af2ca44c7b8db46c41ca295925e2045699d2920cd524308c3072265751711cab289d87d15e4a88f9430a322ca90d32c657ca889b46c2868f94742c6554d0914e50305654547ca794327a5ecb89232362cc899b2bc8938679450634ac9f86b9822ec5f91741c49c8b9f620e618618665449d91b12b1863268b899a3e2fc8d8a315e8188b9452ba35c9d94327a30cb710710347c8b8b3236524ae9d618a2dcac9450ba18ab29950aa1ee9585b96650c2cd5109d2a26d825454a7e634599951656157944ce9))))))
(br 184
(br 128
(br 140
(k 6 29 0xba92d1ae2fc2bcb28a330ca52f20c44e8ad0a61863298504229cde89917565499899a7a1b4275a905d4cf5347d04ea9aac82a54d0d4535490eb57414a45d4d25a6289989d9ae53c898c34545d4b5)
(k 9 46 0x50c0f44541946b835d1536caa8e32fa21c4591260891917334304eb0310e485a922742248a8da22a07d454c1564304c5018a2ab488985f9d635c3e95915e29cc492a06d14e6088a5744f432a9a25a5284586d12a5949e96a0fa1825cc30497186448392fa2eaac94d16e294b4860a7a2b289a8a14e276292998a735c978b72ba113292ca8e32ea22c629334b46756930205392f35c89a2aa28eb16a534529522ee2549bb2a509436742aaacaea1f4578aa38c5f92b3b2724e696d35a6349e97d13a1b44690d34a6142292d0ca514d898902bc678bb14656c66b4a5b495945534ec9953626141a55525a2fca513f0fa8a82855921a1b4468450ca6c452b5228a554a92ba29c5aa4222a2340e88707a1344e86d2262544b4af2ba6240c8eb2d22d45294d18948421096952cc81f41f4c128a2749797d2426b84d2062765794d1d61b45286a06945436ca2aaa38c458a113b6a42892316e07408aa283eb2a4a84b5556b42fc4a94518644854afa14544c9b92321646c4b87d19e45c6b8c321a0f4aa8ba2345145149b21625aae88d1a625c4e9d93922ba549331c66a4650c128a4dc958d328642cce9130ca5b55912b2d42fc6b8694f49900b422d45264c289d0868a93048593f0c144d9506540cce8a504a28c6283eb12534515491d69692111a53c668552b2bc89689917e3ec618a2a2e5741a845136534668a5169484bc8652b42768f9131ee2a45990312a46c47c8d88d1529793f0b748cba85518a55413335d4728a2644f8a70a796b35d1f2b23ec598c52a64ac515131362666184f92b1b65789d91f33c4cd230d31494fcb293311a508bd8c54bc35d7d09da8a5b86b82fa5e9ea2a28e226a292b27a2a4629234dc2669591f42c654435332c625e8f92335222c9b95d2264ad170b529419430ca511a274859551525242a8c5534e9))
(br 134
(br 116
(k 9 34 0x2864ec9790f30a26ca19652aa534af13b2869288153c33c8b16625c4ecb70af34c9c96b2ba11a5389d96a48c9993728a02d54551c2dd3b0af54cbf11628c24a9d93328a25c3f99e1162743e9a61664685a9360fe2344d94d19e34c8d93b3942d49108b1b62d4918b316e25e6988f29c33c36cb5464a50d31ca8b82bc5a8fa6084ecb514e48c9993732c5248a8525334944dd3b0a346445d2b19622a0ee9595e25e42d030bf22e8d8b730c4dc07751d2532c9591b0cb0732dd1f0cb2cc5189707d3041f50b1861b68ba261192165a88b1462ac5988c8b52ec4d89511a14e6584b9a621e5794d13748c48cb722a28e514a693b4cc2bc5ba2e17e4ac9c91530ceb04da8a6048b95312533ca683f94515e46c8f95f2aa54ca49152722255137a0fabe817d1725eca8a39864ec2763e91a1960fe28e46abe54c9d92211f2463f93722e54c9d8598c323467ada12b1360fa469826044b89d12233c3492a07f33c578b529451c759631ee55cb694b20654c8d8b2aa24ec9797e1862d4de97d2ea6a4a896522a655191231174548c861a7627692852a722725796e2324bc918a2a72524a894d2fa15e274ba9652aa53c4aa762fa2dd250952065289d917244544c334cd7)
(br 140
(k 9 27 0x12f14a46c5a99e595572de2c6a596d13b5441e824ca557434aa890b22e758b6a424ad4d3526f4ca8308c34b4ac8308c345415e8a89da9e133454eb1516946b85b52d5949912f276276618eb07a1b4d898d35a6f4d492b2924b4e299522ac480c2618cb1ae0f49586193a14a4085a912a68a78b709094a2453b1d6634691a5544de9a914d564ca86d22a22a2eb6a29a2ae544d715e50cc490f2661b4de98d24258cca8e2a5a5648ab0a3a25748798d2ca524b7957266454a89bd3522ba5292d32a1b43498a0af25a4c92a13e0c329451c5a9ae3ac16a1f4a54ec53c9da5e0d22d46512d28c4b45a963276a98b68650fa33c6596b28e52435062d298d04eccf0cf2bc8b8f7122d2822cb530c698cb15b5241883d5342457d02d86b28e52851091194de9ad31a0941883d2fac281a4b51144c86d075a5a4a8348a51162bcde97d07208b12d1361fc2288b1dc4a94a308b519e28c368b70ba62a721025944489694f2445347d12a1864d8488b53ac4ec2bd4f13a8a85454f0b56547589d12a4c9390356f4314594a69862fc5a9510bf1f48a862a9e3dc6791e25a534534c537a5f45b95135d75)
(br 76
(k 8 22 0xaf4eccc8b514321e7594f0c15446785649689b2864dc878651a4c309b12a2fc454a891f19e4ecaf13a3e8519ae35259444a4a24a2545a90f2663ac6b89b0fe6a591199244394cd04d8aaa1640c99832a5a4dd950c60b6a1830466b125446b88a112194919372665acb70b523c2e831514116a289133a468b68369ca16a0e816ba24bc2fa5aab235a5f49793605a1a80dc5d5d42885a8c219ede8b68ca254468285252b224c608891f44884a8e508aa2a7223e2ca4d8b72364bcb59592be42c4945f8cf15e136668578c117e1ccb730a2752d0451f435c5b90f06a2755512516e274af951216554ac87d1fc4e4b52345d0b4598cf186544928a312e2dc4584bc9b3340fa2ea1606a3183903047d514968b71ca2281f5450141449d12d564448b50c579)
(br 68
(k 9 35 0x1ca9698222c288910a2986a688d06ba9a528a2a3e14d14d4f13323e53cab91b0c14b5510c1254394fb06529c19ea680695e5a803460a8a3e8a393b10354c514b1a3e56c4ed4d12d57c5799d13b25ab2a4a02e96e44ca8a4a1f43f8b51ca26cb690b12a5355507d122182669450f426ea2a4226643c7b91b2ae4dc538bf0cf28634c5394b48c53c9b2160ba2869298624a8a899866a6e8b850d254b443ceb1252163151f1372165352f14d1ee57ca38af13b48c8f92d2aab689992d21e0ee8b89325e42c919c51d659430c8d23ea28669ae23614e9192d1452be8b8d32da2fc858951373ac3ad1f15135c2766b92d1ee8a84588111a6294d3054908b1ee2dc7b94729e4bd4d2ae554a289304da9a8196a28ae285b9a644c43d6512f1b43351705ba4a8d89d917226555ad23e0b54952b1470cd45c7b8bf23e9681b4656540ee3685b4542ca2d4cd242094a6aea1861e851ca52ca5b4ab9152be5440a86532a064aa92d0da24aa29ca23e2928a94716e0fa45c61a8a1dc4586d2a25545a816b5a4aca684d9ca6082dd250c153ca18a50c15341e8fe0ca334618eb2aa8582769290324647c9594f22ea283709a24a729cd32a5e4908fb29a29c494650a25b43e91a0824ab120b2a86a69810da254629151825cc8f94b2663acba9372aa4b5990818d624299835a76182878af16e14a898879163dc16ab9a3e53c44c35a4a29c1ca22c5a8d63ec7ba2e0d71ad7d06696e22c3685d11a1f440c9b37a16ab68899ca1b669866aea14a4a8ba89babe48a3625a28ab58eb2da44c9d8d71371b4be8b722e61812816e1fccd4941286520616ed28a72945e4e517d31a36c5388b34a615cd1255d42956d1820f416e6d8328c6304338a3122394b50a52542dd4d08b0d2628be8911b423e485790fede8a68a50fea2872860a8a4684783b99e2ac668eb0b535c718af17e1b47d51d39)
(k 9 32 0x19e34c6d94a2bca112d2442bc2e8d33141e820ca111e24c9d8c516e144b507d27c25a488b696aa4818d491b40c26287f0fa6142883d0dade8b68220fa4957506294a3283e94914a0c4ba8f728e1a6758c351428a3e8c514a15e50ab216a44c184af3945f42445d1422945b99a0b532223c7b86530a3ac8995528aa6824463cba88bab24b88597e29c578ac8fe1f4c329e09b494d714d3ac50c1fc969372dab999a24a0fa6d88134c2bc955240cd244c091528a19a5099506110227c5d0621165a83d0ca38a36a9233a4a841226574cc98a0b518a5096e0e32baa696d22e4dce29471ee47cec92d32a55462945294619a66781d1ee2cc4994a1b4668651ae0f64f9490a52545f89d92f32c4885f8c30da194a2834dad32c4a8390b4645130e31451fc8f0228cf50c0a92f14c4944944128e764368a11ca2545d0f75344cc174d318644c718b514d32c9b04594254c2e87b2ea514ac82507a3344f82696a14a278509ca2cc11e508ee14a3985094730c1344aa92226368a492262826ca11a6254458730ee3344786d2dd391a41f42ea4682ea8a928451d628a6994d1b62bc728b72b20771f47294a2d42104d94f1d61b47185d27627c4ba925941d6a48c312e35d4503a0d47281b98a09f524458b715e25cb295533408130c668d227c3387315e35c5186d1940489d17644ccc89503228a469820a5234244929491822bc5a96b54c26d2f13b51465c489a629eb68a2a9a0911ad850528625248183d15e3045a92d19a515470b311a6288f85794a72af216a16a24434ca1a9a24a2296507f15e2e8629421a623c4888b29a394578ee19730d0b04898a42ce30af255490eb18645462b3201a529130a419524a6d95917b17449869a4605eaf8ca90251c4cc978c10ca1b4c515f2cc5941f4d74ec3948a88142c454a10c515e4a8205251823aca595935a5948a8951154916e44c5295d332485a9)))))
(br 138
(k 9 31 0x5542a44692d524d71967b8952321eea78929ca564ae892a8a54c308a71661f46193d10b4849989e865a4a3a50f12f24646cae93314e62c5986791935cdb12f3ac21e92a2e1ae0af604ca95149435d450d729c27692ad624a3082d4f724442d6d10b24aa787b87ba9e364cf13b264ac87d26616661830450a168b8eb4ac4fc2bca48812de6d45691b0ee5d4ae92525635d3b14e2769e92d25e1ee90875a8a2cc43ce516b0db3dd5326645d1f033c872ae5786792e574aa9252964848d89d8c524a8791708da7e43cc314e0a321e48459a7633c918bb30a2b48d95729653c4d9172dc52445d594b49984ad231331a6b1983242352a597d16e10233ca48b54eca893d1492faa782e82ea466c88bb32266b48ad35c4ac67a160db19e4b8a12a242c9191b0ae17c3e8871222ac538e522e57c32c8f29e18a518bb1175648788b96e47d473ec3a46b85fa7e469b63293d2bc1f5511422324ea8e26c51a4a42c598a385fa7e4386592a24a4f8224bf25c17e4caae24a24a5f9ee17e51c91a9e1966c8ac83e93e6282bd1918426451c1f4db1471b6748bb0d75a5252162e82fe9599654c87ad606b9d211a4ca7e3dc4b89b2a63ac628bb14652c4953d23246c6c86d8c242c4952d2dc264265191b2568a28890992766a40e8b72a4ac8e93044949e93f28a232449572d63dc6c95948417e928c53942643b94b28a2846c9192364b4958bf10f4842ccd7196594859861524ec618b312536c51d5313b4b45b89b15948464d3d29e52c8d90b3ed13)
(br 140
(k 9 27 0x13209343cc50c514d43ca193929e2744b8d91768b8ae96a2bab284d91f36c2728b8ca23e12a9d9432bc3ac12a75a1e5489d8a6a1e4e4968eb30a9084e54d2767046d98b33a3a42bcc532a6149991f2942728b92149457496ada21e7b84ed0b24a4b475a5635c4ac9ca9e52cba90b2a259414a67a8630d3b13b57c30cbf26621e30d3d13d29c30d57147166b68ac936574b18a1a2e24a22d2d11727a574658bb1162b28794d0c325c4ed2513b5b46d89f29e48d3712b3dc51d1f11b1b65b4c59491964acaf95712d654c29752ca4f4314999392566149693d0655955112b26e5353b13d13d545a91320a699e55d3b2665747b91f2d48b84f53b0fa574baa9e14d694998c52ea6549eafa2464dc0dad894353c29e52aa62a6b5852b2a2669d8a78fa45d2535c2ba5f89ea1e53c8f89da460874dd4d15e12247d2d2ae0fe15e87a2e22e27a5389f12e4589994d5f435ca68a732ceb40c1ee25c52cbf15e12e6c89ca868b8969ae34aa88db21e0b2a2e53d3915ea38a9a361b2918cb14f4ec45d2f1c530a45d2b0ad08b45c1a8c50fa5642545d654654a695b13e57cb78e32163dc6585697e29ac2a4215d2549904c9b6484ca8bf1ae30c62a7a2ca4b49e93b13b4bcb98c312f43c244cb49513)
(br 144
(k 9 28 0x1131368d93f1136f47588d99a45c6954d30a2368789595e5d4494e516d4f4ac9450da0772ec2dce312526c678a6a7a27a44d6d2660a74951f1431174949791f40c6911f17e4bcce94d2664f46693f15e3948b8a31031a4d30539132be5b47290f1162bc4a9334e4ba94d16a45cf705a85d2564b44ad555647591f3122550b0528ca40c878a71862bc5092d0a55348b90b2da654aa9750420d45a81d0245744944a9331a6aa81d02aaaa395590fa19e5a8acaea2aa7198527a6242901551321e1f4b193b08a394b686524a3dc5d206294ae945312d48ad0ad2aa5e43290314e30c3e95916a3ec226a28f716a5b4998fb22e46d39067a86a688988d4acca87daea14245caa8f723e1944a91367440cba99528a9e85297d30a4f49587d1866545a9892ea2ea7d9172b2515a9071a9a4f49d87723e3ac898a52aa654d4a1e12a0d438c9597530a4f54d1450954f4878b729a2e8450ca1a4bc8526c8495131ae6140d71f4495830152dc9b95f2d622c7d95744cce90324625416959216bc82e9d62aab686929a5480a55e54521644c555692b43287d2ea2aa614b68a55340cd50c6987d1ae5d4daa9a664d48a526e15744d5545c514bc9521f64ac9e96a2aa1f69e98714e45ce498916a6141cac499a47c9b89528a6a4bca1e19a16344c659031033dc4da8a5a47d85147b94707b3ed0f22e40d4d1631f66249d9a627a8d8a691356c514a986d15228c5791b1f656ca69474b457c8b92d26e4bca69331a65dc7baaa928a28a921e67442c89aaa624eb1250a550c7297b2ae4ecaf92f14547cba8899ee15e30ab995745c2bea2b7a11345d6d1a618628a5a8509ae4ec75a062da4ed9d4e489)
(br 146
(br 129
(k 8 29 0x1b59114230a18a668bf2564f445c919ae1ae4d850a723486b92328a4c84d8a2a2e5dc6290f0821489189192214548d39292204a190f5e423e525454bc5149e8d75340db47cd727a514264b193d14a91b0217628a8b8cf25629c334d319647c5e4bf1492449c91225e34cad8f72ca5349184d98a2ec4acbb99645ce90d712225c9790f08a5789180ba8b92347d452fa65c58d5b2e65345149b25626e9784b95e2467b90f2a44bc8b8d32d64ac6595b1ae6188f93d2562fc9b91746c51440a2e5dc9f8a293f1a63b85d10e5ac659972ca8f857aa2524594cd2b64ac5dd3327a2ee6785951f12b545871174dc57cad9332ba544b28a91d22bcf71890fa5749913d29a514b292b2f650c1f85491f45ca8891aba54c1a68fad22b4d71170f735ca895f1493351b15315e1b45a8e519e5449e933146264a497d21e2453953c27e6b89712b1122fca79373dc568d311b4f46197b25e50d3b)
(k 9 24 0xbd94f2362c62bd3917e2be50c96a8a47cb48e945c6586d8b727ccb0320a4459511423a43151f0db03119a5b92f2bc314a286da9e468a2a860e917d524a195e29c5293608919a579ca28a5957903dabe2bc8f8bf16e50c991451964f45f89b2a20a4bc91f1325985291b16a28c3391f2a622c9f88b95e56c3349f2a259491a72878a695328e524728a314715e28e8b9652a246c9b9792a62649ca1e32c97933256618a28579b65943b8971464cc6591b1a63dcca95216345cd70658af4fc9e94328a30639465a3e46c32c264cd1ae514274668d215e7188793f47c51cbb36c11a579160db2dc9788d13222ca18f715f394628a16bc5e48f922132132a99660b71432fd1f13631450a2e0b745c26cae9ee46c518b31b63152d06d9472a29f91b1ee9589f85d8d496e1f46525a1b40d72bd3f654c08ae92228c7b84b4d4922628a389113622c518f71472ec9194d1dc50c7b0aaa8e5345187b46c28e28e6d97643c458c55144fca38488db43c5d8f73022cc6296932c2bc8d92d4aca90b193e05b3151716e22ec78cfa8e19a45cdb34a21c1f4114395e4284b30b72865449911f51472a721470fa6583b9ae244a988b13621c4b96f14646c27d2b0cb3dcad86598a1ee598e518627e35d173a51305142d8cb4fcc51461544c8cd11a18c458e909f32c9c9432442fcc30b736ca98568514a3a7e5f93d35c35cb30d71393127ba562362ec978f68994926634d3b))
(k 8 27 0x22e618ad17e65cbd95f2a2a49853222bc5655b0fb264c48ac8d730a2fca88e35549e88b95213e3ed2b28a5e48f9431d60a535cd71425e4c495315a4bd1f11f58c4e55915e22c3189b1ca14ea28cd2361a66183ad1f17b4e51711f0ca3945093218aa18a68d72a50312b2369d845cfb1666c847c7b8bb16e4a84c942534c8825466af23285f94a5142bc7b8a10c262827cf722c132bc8579f65acd90fb22429a4595739461855cb71393dc15e9c844916204148913143049f99d26e5b4489c115d664a90c151456ceb15a19a4c8458a93651713f17e3143155d14230d2b44c186a488929a5e48f82a8c317eaa84e842149224408a70ca5688988b8ca6b40e9d92ea284449322763343051323e524e514931422e628e52a43dc4f8bf0fb4ec53895a2e244a48a495a51c6c8cf2550b)))))))
(br 166
(br 134
(br 107
(k 8 30 0xc331441d7b49460a921944e91330a4ac30ca524230a336b2a321240c50954945c1865285298a808629f62024485289293a5c8408998c5202204910ba0c4248891d411a0ee45ca5574b6818baa36c598629a612457a720ea464ab9250fa484809796542e44e87a2922755507d22e246809511495b4908a91d21f61a63e97218a4652b0fb2da9c88baaaba95d4e4699c136a6c4be9792da1a4c49810314042e87332a062b285ca421d44089729214a45d1909d5542e4c50a51241d43d1822284d8a92422e4488c333a594248b719e60430d012a2314a793305f45c92a8a03a9028c84fc9593b51d031452dc33c9f14956c2dd3310326c2048198a1961a44884898a2945b95215e4ec9289f544b5)
(br 103
(k 8 23 0x4642d48c852a9e1468da761fc4e48da5e2ea2725a9514ac1065aa1e25646c8cb2a1393ed210d31192d56b1395744e53308c94a1f4e90b195e9289c9364bd212e628c8387f1594ac818a3a6614a8095107720e9c97909b46c4ace913b25e8c8409390c54ec81a1e2cc46c5650f4dcc30b527648c4689f13a464cb1071862ecb29430a61ec48cb729e16c9b8c50b71d2408e31661761848d09f1ca4785aaae32c4da8a2424944d8a29590d2a791903ea764848c88d574a486507a4cc5a95229e4e48c88b14f5ec5d521186176274a50458c35ec90ab214a878970bb0c225d450af314b9)
(k 9 27 0x2ea8c89d98a26c548bb11b27231491a2e24c8193313e18a5187d8a932c2d55729e2cc564b7147256759450b715e5c85b88995e3ac5c89f2be26c9593b36c5248c982072a2e5793328a2dc7590327632cd32a20fb16a2762d5191865548093911b4cc605172dc4cd49256494979034dc0b7464c513a1f416a8987596e26ccb06296a57890a4a196314e316545c2dc60cc553c46d3304898a5c8a298224a3ac528b925c314e513b2c63eca19131665147288c95e494909d909caa228aa398169423d332b208f524ac9c61425c85a9121222cc609450fe234bc9511124649711708f40c5797661a1e15e8ba8e908b52d64dc959235d430cb71757541a44507a2ec232b188ca7643c251030c320645a8a1162dccb081a3228ca48cb13b2062845d92b12632c8b1d240832cb71fc4cc528b934c2164849993f2a22924d8ba9a6284c30fe2341c84591216a748931452dc5c92e05f15e6188f0ee3a43287f0af32c9d040c578ea1a452847a8a2eaaa89096e284c30a10f430c450c3274225250a29865c87d99615e3f8c6069314a90519a638c4894913623ce50af1f62e47593e28a34c9c93324a5245d98953d070e327617269857a2e24aa29570b92cc5d869a060ee34c2bd1728a40c419571664cc4d92b36c2eca28690699769d8fa0ee2aa5d92613b314a38970fe2043e8932d42725798232c38c574cb0c546c9092544cf7)))
(br 144
(br 128
(k 8 26 0xaf2321a461466a722744683a86945c4596d196b48fb3420cd5b442ca1a26116b18cb25a448458fa5d432c34c3a95d1f633c3e942ac895b121632250308b96d2be34ca389f04b9f66b96b1ee3acacaaa6d8ad0895144689d09713e3dc8b91313d6544998513a32d191545544b9813122742486a19a33c448cb25a5a4998451f63283e88d19e598a90618ac8aaa726694545c6788ba0650c0e4db16628644c3d88d22c9589d85a5a52249694530a4cc95b9a10335c0695930a0d29588d19e226c48750420d5950cf22e11e5786513e0e4598bb13a8c88b95225e116838fa52802d124751172062e9860f46d9851171170ba348db04a05522c14cdb28e4486b8eb4bccd0751861a8f71662ec6782a88a2b43288d2762a549)
(br 140
(k 8 29 0xeb2864ec9393d10651423c7d1ae618458751b65c88184a1027b8ad16e32c3488b8cb19e0aa2bcc32245985c8756145489d1171ae3288b9761ae898968b311e55c41c8b9864e467861a063dcb6883a4e4ec312838d35cc42d2b0c322e89861859a2e6b94a22e2ec294c32924f50f03497214a1f4c316e0ba2a4328b91764788b8c335c22ccb0812b427c9d0ea2286188b0d91068184199655ca49170459964d8ac9462ac11e659c624e43c7d03d2a430c9e9761ee8984793e24c33cdb0f7216ce887861b5e9d822d272766644993932a55c9e96e07d22c6795e292312618cb2da27c0ccf727a6b96a20635c655172362c6878b927a1c64f4b79431435ad270a557457c51d6352430c8789799e46c9e927172bb85cad21ee958968d744c2a45d9964ed25)
(br 92
(k 7 17 0xa3a2e71a8e38d2515b3ec5989f04f9f66c8879ee2263dcd707b33c27e92a3624e9593310f1869e845cfb5b46985ccfb0a11f6458770fa0c61dd170d922e9289393e44c22d450d90f63dc938a31562bc2948b23c334eb0b7147294c30d911e2847d99e35d071131f650c9585294252422cd30a524c1dc6510f2cc604e50e522443d3b1173dc6049993b2924bccf12b5150b)
(br 80
(br 108
(k 7 23 0x2b5073029295d16622c7593b12540c55d17272116ba852b3229229559092a0e9991b16b674116618a4a4aaa8e30a51d64ec658cf19a38d0b1175b49e83f90322e12406957276664759752722aaac91b19943c8596d143155494959332944e4aa9162a81c84083fa062a88788127440d6d10b46c40c9587313ec488387f2da8b89e8c220e4583349f4e4b5)
(k 9 33 0xb5a063ec8d9170f643c11e2a917554679392465d4154e55247596d12b294555130cd564858b723643cd298d0c21342292b15725634c5991723643c5d2da1691551313a1f55527a2aa635250d76144f452a7216e22e9297603d5646b96913a1864d8e327a5247b1692723a8d298533c56d2302aa4a0534948599a6589c96925632c6191722638cce96d292c484acaa94aba832c9b08390f22c3091726635d2717627c1750b0c325c27c7f0812dc51d252d415e2b267897176525072161d49d92521e44c598b51172dce51a40aa88b174b50761dc59985147494494630fe348928b51145b81a4928af11651c3d8e327a5d44084d13aaaad21551a4d3312292c68ad06a28e3a8458d312646c3f89727643c519131662b46d87516e0cd1a45799e7285205aa922aa58cc28fb11a32c67b024944ed8915727a8986195a22e938aa1ec49ce50839ca1fc8598922649c8798503a0b41e8d722e21638cad94730635c9e91b05544c879b155434cc18d72b4394394552342aa2a8c330aab8248f603d524b53341d4aa84596a3e833d250e61fc9793f24e45c6b90b2ae554959332940e53eca495b2d643cd29176c4c4887b0a5d48196916e9c835d132d24cca48ad22e27a8188d0ba5d444ca55b4890a49392d42d4a512e2740355914615e1865a90f1ae18c5d0892dc3085b40d11446832c8590f22e2dd5549c4e44e4a534c3aa294ba8ba43c7d93d206b48d895a0d416a1a487a9230a529692b23a82cca51392165a8ad06a3d8679ca1a65d44e9d6cc8928a502514a0d42a9c527207f1544b8690f6728528c266892aba15e3956d0fb6643942aab21f65983944e4a50c26694945c4947d0cf5d42ec22e2a8a3a4a28c4e8838c2668af5542162a8fb17633c7293d2dc1a4554552726584481553936c45c6116e654189072165644e8690690e625c9293e0d242cac9892044e4e52d439))
(k 9 29 0x62cc322e46c8199521e2da56cc592b2764b5130a19073959d1435ac9988390f35e5a48d8cf25634cce95b2062d24b56f2663dc32ca190349c40d3b49458c9293b2b644c41ccf2664acfb0b51f6674d70af2ae46c899470af49c878d309342c1ca839132ec30cad09f32c92aaa2da2d4658939ca15eaab321474943ec3d16a3e87d87dab630c998f713345c9d90319e2d6a3a7222649461957216052b68ab99640c9d866a4e2aa6b866b622da5a99932a9e85291315e49c678d72da5d4458b530a554a902d41a840a4a618b32d65b4499231ee27c6d8450ca0e42d5391f47284915215e6044945a8ba34c18648d471d43e89b16612e2ac4f8b31ee45c54ad624c690b68af58c729851c62cc7d8f72aa4bc87976047a2e2bc1fc9b10f5f435d031664e434d6b15a1f67298627c1c89324636c42ccaa762a83ec54ada4ec818cf25e16a6b92521e234cb0348af0cb49d0712720426c469b224c2aa838ee4ac2052f1b62cc43c9f15f24e8b98b0469330ee2d50725616a9e89f19eb680e63ba0e32c968af1262fa4f8db1666b83a93d40c1f693a7622e494a392f27643cafa366686c8aa8ea75a9218623c41899830c7289f12555206668510755eca18d92462487f2163dc4f90325633c2284d06a4ec5d8831741d4b516632c1745a8b315e394690b50e46143493319443c1d50705d1a4c28651f42aa839d62a559)))))
(br 128
(k 8 25 0x3ed1b03aaba5645083a0c445c750ba0346901d19a1946d9a546c3147d0c52921c80c4c55b41943a8d226e4696d45c819ad11752445d5718d0721547d2363ac451593a5390b6959276a4aaa2462bc8195b1b654ca792d25633ca50db20653c3a9122d60898d745d392563ac4541c3025e43298a2f222ca52a420e628892724ac52869a2e6553310742c22e2f2968678a398a6345b8652d245d4f2a4ac8550d8a9e2254913a25a5d475089916565ad1131131f4ac92b1d6aea321474ac4ad0711935c9d93325e0ba41c652ca45c5b9132aa2cc529861134ac748ae89589718234c5b883af2548eb0c14e444a3223240d0b0cf32c3a53f12d4ec12cc32664bd450ba91b2162dc899ad2b24cc958ea5553d)
(br 140
(br 84
(k 9 24 0x24a2f29397d1b251c5653b2b68190f1252bc5d8819665d4858eb2ba256495130d70b543cdb12b2060d2628d31ae5281943f98a38c598db1b254cb485d0eb2ed170035032925d4b299e26ca28db2262bc758819ae21641cd306d91e5b86990615d33cb308f0b533c5d09b0cc9b12d4a292268cbc96925a5745789d32c6087a103166e8959093a921144d95733c5b88197610e8790b0d745cae8958db44c608eb14925616a35cbe89b0b54948b95b40c7590b14b44c45d5714b5745750f31440c44d1724e3044b8d316e35c6795d0d74ad45032b2a45c44d452ae21c094628b714c744511ae0f440ca48932d40fa628b52922090f2244eb1a27641c58c3e89da922bc6983398a515032ba44c31422d0b4ac2941d08b1a611662a2e1575d4650c509132c32d3b43c216a2afa1ae2245a96e0fa0bab288a1ae34c5d8cb2924bc96a8e3dc5d9a52ba36c49cb5216364a497522c2441d1d62bc4e86512d4ec5b83dd912d243ca4acac68629453042d25292b3921f49198d2fa694ad94728a92a9e1590ba629a12d25e4a9862b2a1146d843d2522622c83a8a0245474948d8fa1286285a05d5ad750128ba0baa28488c62f29695d0478baba84896608a6da9e16634c608af06a3646b9b12d22ed170cf0fa5a85a8910f41f56d0db5943145107707e24c1e8db2ba21c4186b08f2046982e8f613c398bb08108a33819c8145c5a85129421)
(br 64
(k 8 22 0x608cb44c5d8eb25e34c6790f27629e32cdb07d35c36cb50878b725a23c9b97b2ccc30c318a46c6988b2ae21e6792d2ea5b47ba9241c25a6190f12d2ec898db1453dc939731133045149305992234cca8b52e6628618bb0774b5590c524a18a93a9235d1704f49116a2acb598a2cc4389d1463646d822c8f13e658628b53ac41c7b97625c49c6b9824ec23c8b90727656c8594730c1ac4f8c314a4ec518930cb2ec2ec8704d2744dc971b616a60a1e3e95924632c5989f27650c4885513a7444944509a12723cb598a2b2a78a4ada2ec08451835382564a528a25614a544699593dcc395721e4b55d33d03)
(k 9 29 0x7d07d294ac86088f22c5d8751d68185d8ee44c24c2a8968fa6d89597216e314698d71b618a34d030c53051703e83116a818755e41ae36c308911162ec61a261b2294609571764b448889a1626c44cc309f3ac55c971ae8b8cf0b92b25146d8cf18a878879962c611e51cd70d75dc6d852a9e21ea281f4d724a48cab90f0d3514cf07d19eac8758b51822ec6589b12222cb195922e21ea293e21e0ea1f49288a58c498ad0c414535ca795133c628c11961848b88b1366b4ac8bb3dd0357444830c8da167b92524655cb58d918228c4995b12e27c9b8d31764ec24e4883b95e678ad22e24e4d8478c53ad0311736c3149d93725e3dcac8db43c4ac9386915a494968f701211442cb950c0c30740489308a818b593d236ca92b32e2e4d7081b2a49c9194f286052ac8cb0cf1962d4d710327cb68b941c16a2066785a93634c43cdb0c4e88910c35b449c770b561449d250f735c0db45d252e423c7b92721e50c4896d1728388192721e1268b9232b23ac4898a3ea9213a0a30c21b21e89d11492821294494650f749c9e83e8690c645c4b8652269585d9261745686c9223043ac928250fa628494a2aba6593b0928d2184ba85d1263146095928a2452d1b66742ed490c528a54c8182599e43c28cdb18625c5b8c68ba5b4ac8ad0c422e35c9298d04214d851b632c6083129e30c628ad024b3)))
(br 139
(k 8 33 0xa5614a14e43a4939024952d15221656c548af1ae3dcb2b2250ce088917215953cb19650ba50cf72d63ec5a90f314a395b08b28e14f23c5689b09251cac8b515e7b99a04899a51c5aa4a2245090738cab862a661667590b12525e564a197619a2cc3352315e5d4759591252ecd90eb3042c6a395930c19aa38d94e43dc8592624e246b196b18641c51c691ae4bcb91252063a49b8c12de564ab9331d64e46b8af1f643cdb5242926c9032ba36d6915915b1865ccca981102335911592843f8eb3122d4b29c128e2245c96944c2ca9c850aae4cc489811520698d23349c8c34b4c489315e28499965112c89433822b64ccc48a53a45c969394b68c895b2865b4c28b927270545)
(k 9 26 0x81a92918cb96f2920913948194516e9191650c3a5512a657441cae95b2aa3345b9374e46c86b8bb46c2369598616524e4ec6193f394a39432a216c678d92ba54c959f60d7246819661f653c395492aa4dca192b4cc55428a4fcad9c938a604ccb22704da8c52aa5d4af9854ac20e6190313e3dd491d61f65b91b42c6d8728459274ac9f94325e1ca4ad4f0b35744e48909f35c35cfb0b32dc6da260af24e304a28fa023a0e42cc51452ec608bc94328a678b713a458d72365481968389fa1e46ca91072bc634890a940c9e85796f14543c899ca26622654aba0728c1872408d236ca10e51ae41cb90449024dc9393b3ec27e598979ca40cbb9271f636c9d8d750c1ae548610aa1d4508b90f63ec8d883a066c8938a793324e1272a58f16b3350716b31461cbd90725a38ccb9332363dd230af8cf41c8d8b524e314619ca1ae4ed470d736c394b91273eca1833ce51ee4bcca96b13d24e4bcca9b62e42caa7a7e2ec51c819862c65985f4e550c49ca943d49083a465a49b97928a49c3645d3122947d89f1233dc5c94716e36cd30b4a4e44ca993b10724e998e32ba24e7b883ab610249cbe8e3052d08b49332243dd8917236c52947246958a793f2263ec72865a064dc698cf1ee4b4a292b1864ec6b9233a444cbca1e41c24b0263c9f9271134b4a29650db32c6b845107364614b30619ca1f4c2872a4624e228af1ae818899274ac28abc9430fa2947d8b71ae3dc4f8db103364d30af70443c89aba03e9968992d08a24e7297728a1ae819d215ae48449135a43651b54525))))))
(br 172
(br 134
(br 116
(k 8 33 0xa92861144989d0da5f829ca533cd685d2ca284be8a296e14c5148b2aa11f515511452444bc9b022d3714ea292f4642d4176548b714f464bf14608b294b28e533c598a10da14d3b10f52412aa789d2ca6c4aa89129258c858b316e36cca96b2ba51453a2a0b54644d8db2645ad230678fa0fa2bcbf145294729720a30da1f54f14e114a2a5a17e2165a9152724b45c92b14648c459d625e8984eca88310922dcb587b8e6328a110219c2686d0fe5f4aa85312a274554451762aa578898eb2765a83b9161d6538cf32c2e4d490f45c42c2551f0eb45422d191021723e89586d27232d4511922a5d83e8a61223acb19794b43ac5ca462ba394528bf29e9d857857a2e329a60ca22a3945d2860ba959a91950af0551902e8cad683489225a2684c88a1ca4582eaa24e4654a109b1161fc518af1223e8489195f41fc4d8972fa5a82bc51a5a12e2bc652725b8328a10652456510318b4e4508bb294c3)
(br 156
(k 8 21 0x63c2544b55d2c6d898f104e68316440bcb507511447c018a6064514c788a22e3692b6442d8b1aae348459ee1851d55118f18aec84a87d176114b306514a1c8a189793619a5b93216347d470d32da9b92105a99a3ac4d95114644c5d86d06d28e3dc26afa12a6986694719e254aa87d29429e579131d62ec0f4d31d41165a98613b1d4758cd1a65f4618310fa254264492da0e5750750368ee58c4f895114c795319e5d4334e51465f4c50b198a2dc6999d072294c692d0c55d43a8ba5092f30ca19a323e5ac2dd5313e2fc30ca729e15f4bc9b9f619a6783687502a1fcce96a26e1eea18b726430c5cd1726c30c8f9a62da4fc55d1723e2dc698eb1ac47c9d8b722645c6d893072254a2aba1b616e4c9468085795109b4bc8f852a8a12f12cc511f51c55c5796e0ea395210c5244b9)
(br 76
(k 8 25 0x2263ac618f75144584514627442c750bf764918c899e1867289196a25a2fc8f96e3b22d4cd05d5445953715e16e23e8982dcaf10622c3987599626c8985d49130c2aa9d8fa3342554504a8ea194e50e528a3344889d08a1ca5a0ca87867a4606795e2fc7589d19a96aa2bc8618952840faa88959422a42fd1f24626c47c509451f66592d0222451511f13a4ec274578c6244728b709d48cb90bf1ee48c9b8cf2162dccea021d653ca193b12e0eb2fc5a8951169b8759963dc62d0f07586e8f81baae27618c4f94f2ae2552f0bf1b43ac61936276276759b648c5186186194f28a1b99e0634bc9b92b06230ca286d2e40c31dc4b07a488ea2cc6d88b0fe16c6797d2461145485d1231f414d450c31942bc9521e2d4574cb23d19)
(k 9 30 0x32942254369850a1394668b6b52604c694714e56c1154514728a2084aa2a142918adb9a2daae8a3a9e2aaa189086792a808b51a41487d8b55e41ca194cd16632c5488b10219a9d96b23e454a28a70693ac63c6d09b2d48589692f2462a4858bf45c454554cd28a394508b50ca61a922fa28a0ea678af17e3482906932c395211464052b2a20813143a86194a0a418852ada2542fc658c522654896862a32bc8618a10e418aa299a116a886999728630c1c951292728b6a42292484fb14953c5d04189b524a28971162cc958cd1425c87d9212f251c8f9372d65745384088182e95e23c4dc9714e26e5b94512f1940f4694641a4cf2de0af4655f11925a8b9470914fc2443930c4b42bd192a228ea48691465754f05191953ca2a4617e2329daae16b32a0a6bf89f15e4ad1923e2a45454f0b318a8b88b8c36ac2dc8baba06a45c390755e45185ba4655c539d640423e454818a23147282d2fa6541489715e1042968c915244a29210625c8628b925a6688c96a0c795e1a54f2ba204a28a48b52561169092d3ac8a89d9213ec2dc69a2e25a0eaa485d28a618578a31165c82041d4a30d225c728b313ea48b9334a88408af1725f43912417432ceb03a0e4668c31361340d21687f1460d25a82125630c20819314128e505d454be95113a1d43e8b928575))))
(br 138
(br 116
(k 9 25 0x12d524fb0db51c729191274ac2dc729491b61fd6b0b5a4e4d8a4a160cf255230b527419e488aa3624ec67902256ae8aa96b2e443ca4a2e12a25ac986da7a6a4579512ba2d4a70a491f49d3314716a574999172167581ca5c9a62d46083495e23c6c8db1072ec2bccb11730c41c508d96a46acc092b44c176508a92324f51f1191462d4a28bb3dc64c5c87d15e5f8938eb19630c728af1b25b8938db25e4fc8b9331ca878658d248c9d1b217e5a832c411b4a48a706d28421ca90920bf2a45111e1d66282d4690a48ca7d87da0e29c8b92a1a630432caf2ba44c398f717e1b4478bb1723944e8aa0fb3148112b0af394c311f0eb41d336b44507da4e0a949c4e8969ca99867aba2925f85a93e404a889da7a02a2bd1f0db20297857a321f61763ea2624e2a6539660c615e2e4d30492fc33c811813148984c9662266da5625e618628c317e3045c95b23e6a45b92f45c2e45a8878b736c728a727a4cc59857a2e1669383498a1422ccc308f13a4b4a29132b64f45991918a2a821c8b8421a43e8519861d65d8a9a2636c728f7204456545741f45093d14e2645a98155c43ca297b2ba658eb1861ee1eeae9274ec4f47d9262a42ec5c8c32ba1446289d3944f49107d2bc574d95f44bc44d3b1134b4998b91860d27282a5a91ca404c293225aaa8679421554cc9d11f54443d195941529d92b12e1fc4acb509b2449e91925e48c3690b28a1362d45795310613e7d8970f6256698b749c19e4d9022562a4ca8ab0ee3ecbd95312e20453cbb44c26c95a6604ca564f9d61f65985252730c2cc698f70fa1fcd489f12a2d4a78a932616e608c510b16e7589110b2fc5250f45c0a433c991866a4b2861a5e6544bd910c352491861a6616e8b8453945d)
(k 9 29 0x34c678b50fb44c0a4810b55745451f1134ec17e898e616a32ceb22e0b55246c986152117166204b58631462e9420c31f61f45d0ea6041a8a32fa16e6caaa24420eaa8a124636cae93b1027581492b2ba809cd0aa93b4847596b29e508410fa4ac51891174808e5152575b50d908419e32d271a61020e6508c530c124e512748c124a31172441cc7d15547c53c6195e23e124d90c30ba2bc210839862fc23ca73ac30c9d8af50c154254a918a45c6d8549a60ea2486caca1b248c33cfb1866586aa48aa86983e95230d4936a4ec5b9654b41d63ab0a5440ba93883986575195d42a27d86d892484a78c31663140687d0af27427d172e49e93313f15e0f74649e95502a3ec67a564041668c93e23e4fc599751261a4b90d2a02c085549f5942dd2d1191a648c348f719e49c5784fcb532ccc85794e55440489ad64cc51c9d9513ec2fc7b952266146a8b024b4db13d3643645793d1462d42bc8992a508879860af284284690c315e5c8d49b644c4992d39426649c95b0a5b49192f1ca64c508cc98657430d2d21e2a51726418618620469524a28350d631426c7d2864ec9e81f54936c43c7b87d17628cb30a1a927289392a08790e48c57a4e4bc5252d1275f42bcb70fb4ecae9332a41862bd494044ec9396509230c5b8750442dc1042e952405130692664f44a917186186968812742a4ab92721e1fc5193328a124a88b50aa30c3a88127a0c83ec5a8c3102c887212a4c80c49687d2645254f07d1040c55d16a154408968324cc1c8c3464c1))
(br 128
(k 9 32 0xd3091314ba86299a5f45385096a0e4619450fa4bc939074e45296d32a5542e81a63a99512e2ec3280d19a349cd1260e40a11a4ba8aa124658ba0ba45c668c3514bc83aa321030e4b50692725289cada2752111f1d4919d644c679171863dc4b8a316a19ebe91919a5545756d32a24c2e97913a2941d0aa8cb30a28abe8cd117246484898bb0698d24aaba12a5a88b95e2aa1d45ab5a0fa242aaada9c91932a6044504594517628c5798d34a614068214845a8a513a2443287503a624d68352ba1483147d122194528af196cc819a4f8a715e26c498d2464c68b50a312e269950ba5f41f5452da274cc84930416a898eb25e2bc2d52723e12a2d5191226342e833cb55b4be99505d514c09322aa1a68b889b5a47cba86512217447d450452945550720648ce909f93b19a2fd5d12e29c618af19e53c8388b9ee13eab94b11749c22e93aa6185574e90eb40c47d4525eb2830d5508a594488c51821751f5451d2255490952162065a81ca2654cb29551b612a97848875246a48ae9454653d)
(br 144
(k 9 25 0x758b71c614a2548b35a20ebe87515e284b685b8cb4b49d8cd13b1954b4fb1791968988b8a724e2bc8981909a33429041d79294958cb0da1d4c30a2a9272a4e4ec7583aa060966196e2e4918510d28381d07a134b69450458ea408539ee2a450822d071ee16c9d86915e284ae8678bf40c9594a1862e4ae9f612b57451d555f42fc6993f27628c57853a5a32c650bf1868b8ca822c8c93b2064094a2e441ca10a52742885c8ca1372955d15d17b30c5b90717e3a867852a8a918aa8c33ec1944dcd927e5256d10b32c3511919633c6c96a0a1124e55d428a26c7597622e514cd23227665869af233c3164594a11444cfb10714a43c898bb1061fc409790fa40c8c8cf08b1753643f8971366a4509b12fa3a9451190d43684530c2167190332e33430c9b2e6464186a2aea14a6796a09541c6c9194cc524e517408a30c6caaa0dabe92b1a6194838d29071a6714a18aaa2e2268f9cd1556d4958fb2841eed28898b95556d0b540c2ee5c92722641c47dad61408f8d23a86992a30c6caaa5b434c618ba0e4818650442063dd5d20eba82857339422c6145551539)
(br 150
(k 9 30 0x1522dc458618548bb1c6a795d07baba668eb17e15e2aa1b4b70c52fc2bca11ee12a6ca264cca2a2e49ca2b221544095d0e95b41495114212c518cf14e4cc53caa96d2a652c5193319e7d9b62a61d64cd172da49c538cf17e9b845d1319e47c978e32a2515191274f452c998c32ba2fc578951f65149e93f19e9588caf21ee28547055d751b24cc75a2e254a2a921ee2447d8a31761745286297e5d4a487b99a514618eb19e5983146d97344c4095d14a56cba94926624e758d319a226a292b14633d2305da262265f87b85fa2e334a298a30c6989caa22dc6787ba8e24e9e88ba6e29c4c979266524e50db27e15e728eb1ee17e959231a64cca38cf24e9d89c8c118a3624a9c31276345e49c8e964c2549925e0da50893a2e544ae88b88b92714a2644fa3e4649b8db1662ec5f9d622e998678c511f24e54a8a18a2841a4813342948b8b325658c978af30c51c61895a4e9d88b8cf395030a4af2594b689daaa60ca893727a29e8996b14f40c3ed990e513e50820d6b4aca38a49ad16e28e54a3e2066193314f1ca3ec2bca79526649c89c99a274394991b213299872a7644c26c69a5691815e9d92714a818c325e8c8304bb14f34c5f8a296e6644082917f46474866a921b22b6a29861a651cbf8da0451dc6689d4cc524eb45d070a288a1321a44992b08212b65519254618cd10224449c305792aa23ca384c98633426829102728550810c12a4c504c9ca08a62937102574759552ea3342a8297143959906d132254a1072af245c8c88ca064ac2095511909c2dd990e5284114811b23a88f8d687522e3ed2717e2ec6c8314491461f4c306d2843ad9d0724644989152432c5b84f9d628c729551761dc2a9471b234c26c8f11f256464a48fb33c5f9330bc8cf394cd0a491e2fc1b4cf206304c31552927b8524952845d0d905f8bb174a90fb624619992ba2eab6872b6233a8c8a72950b)
(k 9 32 0xbf1962dc678b947c9b8cf12e51c2a92711e2ccbd8529032047b90712b152758548da44ce919d0a52d43512b24ec482298233a1157d186a28750628d2d681a54513d196899b10bb11316e034ab8af30a34b8a0d23a8a50916241a52b0a55d41a97d29e4a834ada13317d2a67497b5146292b29e30cc4875134099266548350ca818f72261d4c4881982614a78c359418a6c5030ee24c6198945c1d29b89f2de2a440d1713751c598a8a9e38c43d7316e33c958958879d68f957081a166582fd3727a36c959451361f4c111f6244ad1309ea0645d231134bc126528752ca36c6791f2464cc9794f093304659ee0c9a6e45c518cf40c7b953256ba8918e289d0ca5d45189125e44c958b30fa24c8799d0631b49918a5caba14513b23e6b4b287729e40c3e9273045a96d2a41c98917530c594910ea1a47b8b915e4f54905981dcc345c8f8a52464f45ad2722622695a8a6b423cf715e0cb18a2fc8797d26630d450ea6b4514cf30e5447b8619822bd031035b45d))))))
(br 140
(br 139
(k 8 29 0x40d2d2266a4b487f28655c286819372d2929391c63645a88b12e15e314a48db1b234cf7089a4a5d881889a4aca90f26615e52c4b88b1c656ca18f720243cabaee2964e46294921e758d48a521e4049992332a36c6c8e31432926ba4e3041143495728e6183a8c506a714ce8c13126a46189914a868a18489ae24c4b8eb23e4bc999070aea728995706d49c5790d2e4272968655b41a66c9572da2d26454309570453d2333a3046b83646191634cc9a0628644c5a8d71862246c86226e54860a4e1529682b4a52023dc47a3e2864dcce98a2b66248f8a526e2ec60a1a1823145c8f71c643c938bb186a4a8a113494ae90f206434498c12462549d)
(k 9 31 0x43c24635d15494ba8c8a7651c978ba26ca19533122bcc384cceb254538a382ea922dd4f19d3125d453b521821a84d0c12740be658cf15e5e417d4f35238c3acb7176184488ca1323a8748915741d46097d116618618353144ec22c31af251c3b8e1aa61a422cc30c524423d910c32ec4b49b5145b42e88f09e2bc618631451dc448c50ea22c0caa28688aa0244c4e49b8a7a5e434a386b97b27252445ada1ae23c34a662664d9250d729c2dd230cb2766788d8eb0c21d44489511e2ec458b521e8f88fa4e1ae23c35d2f1a622c398bb28654c4a8753dc4b4878f722654c7491f2f250c4b4a8a1a5789b81921e26c518eb1632bc5d83b91617e8091f24e21e434f70bf16a49ca715d26e67824e659164542a4990ca2d8759a6489b615e09184586aa88ea714998213121166294728a1b43489325e869252e454c1d2a2a1a4045692714e30c4e9751394b42dd130a9494a5086a0e494438b535a22c434b91862bc47849abe50c2bc9514a0875254f1a617e548679b629e878a486b9b693830c6b0864f4a495b4dc2c69693905ad272da5f53916a9e8a8a962bc9d848a9e4342e49ca8a2724345d0d70ca1d4ad0cb3a4276b58b5152544a49332ba434ca8e918ad685697614525a4a8b93326146b81d16a0d4a78a595a174868a92940b4579821073a4b99372921fc938af21e61a8e26e0c61b6a296d2964edc31d623eb185f89396313e1cc6b04b2e44a8af0939a6458518b624e9995b13352c29cab1073ac5d8608d308a24e5c8af30e58c7590f1ee2ecdb0bf21a61ad61b62fc49d6b1ee51c5d91f6b428a5388b272274a892530a1ec6190d09b2a4224b5295530a3aba2944f8bc937514b58c9aae52c49c7515d26ea49872661d608a5296b54435c9b9ee56c61cbca0e1162650d0999ae9d89395e2a230a838f74944ec9b869a4e4cca38c11763a48f86ba7a41d4f48d03))
(br 128
(k 9 25 0x46c9191513f35c619535244c91313b51427e5490e28ac885cd450b7264aa87514e30d7914540c838514cd14e294a98c313244cc0a6e22a21a91a860fb4349193f16a2652f1473062d44a9451862b527116604898a104a749151b649c6282557914e5487508d8912a42488730a2548a88915a1d49909921a2b45281749918a1342898915e21c508a73a44505481d0c60e4995746680923144c9164a8a519a2a4690a530249c669f63322a47d84522a2b4a28c51b426449d4519a3ed2f10d30d2d11b12715f1fc5f92f2ae4b4ae97b20e34ca194532281a7a22622c9392f5a42922e9452ea2b449d8918d4dc618b72266445158114f24e9789914a8b87d8898fb15d35cb58b50ba5b43356911f514978a515e8b88baa61329684aa360eea383351713f44c5788f9d65b45288f97951451c4da5a1ae5385baa616357d2f0951892beae8e311a8d9b62ba6188985ba2e938514b692313754d1741c5ad3d075aba50c9686b8d230c9d88f93b49c614a52a64bc47d451490d75751740d39)
(br 134
(k 9 27 0x13f53d452363ec6189fa4a2c6998a9a6e0aea4a528929862840f4990c22e48a9d2025c993a4538fb4556d04493f11f2658918a2943087534a4dc2e99a0e948d990d708d69446a4a0188b4ec5391729e54c114bb8fb24641c8b9474cc276488fb2bc41c3a5472be6186289143d630d71fc22e08a9dac65b54314326c0c3174929512be304c489183298241c3b9a646c4fc9b58ccd0953ac18651d6332252c2e4c486569412228c4d8c358d5d0915d4224cd0fe2c6878eb5e435c26d2308d24622973186a2863d2528a3044aa5e13b2eaa38368a31d69181b5250e4878a399a18f3ad172a629e0ce91a5e2da1fcdb12322e36d4507d98211abc9630ca2e45392609258c74a861786783ba2e47c18a75a8e57c468609ae1421082488b2a45d49106a23645ce90d754c35c8ba5e1f69d83ec7531a45c998910da67462848c36a061a97222e61a6e1722666d96b1d61f617692a762d63686451f1634944d8eb14c4bc8bae61335ac97a6e23e45c8b1171eea989f93326e15297a8e27e1dc9793730c50c878d72a23acb6afa1ae3ac22d3b13650c979370d726e998bd93325e7d86b9250b951ccf48c5b52423e2bcdaa9e614898cd2da55ca19450754ec48d8913b174cc9536041f628e9291b1474ccb91ca19462446933133206d486129453d370995b42e4cd0996646093a0b63a4334528f718cae84526e174b68610da2742944133219a4c8919363152d)
(br 138
(k 8 25 0x3ed5548cfb4ec8935cdb1869f84e8fb50c36ce91b20413ec348ee2928d86da660bb36d531275a41a45ca8e11f49cb48bf19e7289f85ba765a5070939b68787b93b20e49c9103a4db15ea8872a1e26c8d8911d630c99b0212712736d490b948c35d330b950c728f73028b88b8db2a2605450d714949c6c86b9d224c4c95d117514758a4a7622e5b849c69132514758911d26d89db024a822e6da4a13b077494d714e194448bf12726c4ecaf13b43c49c358d72be48893a861ae99a920d721e275251123a44ed6d1a91228f89393624ea1b1207da926baba3aca295209dad26d8a929e27e4c8cb16a5b44a8e518649c488b4a8a3651315114e6f49999512a2a46d94516a11336c9da4a24424d174bc3952d)
(br 84
(k 7 25 0x2664dc97ad2348f72fa48c12216d495d45b8898d7294246819136344fc8193365434d471131ee4dc4e98d4ec44d8111b22e7d832c45cbf15333c628438dab489112751c634b52466050f25a92843d250bb44d790d70d744c1083d2ea264488f71826555d1ca3acb6945)
(br 162
(k 3 3 0x32230c668c1)
(br 109
(k 8 26 0x17911744cb68899f6105390656142944ed030521048b8ea3dc369c13226044fc5a48fa2e61d5d44c969372962d2bb9331172bab18bb9ee03a4d8d30a991757491a062269d81a4cd11a2e52718916957c9d8d346c33444d5d0af2348d95f2064ec50b5a0a50a32e4699771d2ae92715d1347d90f2d2175511122c62fc5d9032362066b92f0fb48c2c68baee31e49c5b17519abc81eca799a8793b52451c2e54935a4b46145251728e6692f276ca8a896311f2725dc93889aa63dc50893a1ec292d27609b44ca889c91f40c96850a8623e1c8b1b82382bb8d7a762a27d850a1eae808a66ad2c88899512aaca8da1035449f8f721e1a447d172f234c74b029289c8bb18234cc6933146244c0889af240ce5)
(k 9 31 0x1a145cb597927a5ec55c8995b286545850a530aa988f91724ea38a39ee0a7224a9951146246b58e527626503052a2661a7214aba8ad16d08b5ac40ca70e553c61858ca3a724ecfb13954c48840c8945d8938214b2864cce56440c4228692a62da8b8b7312104e90e960422e4ed6d27a54cca9911ca30c568938d31eea398116e7046d117364614bc88ba06604e099157458c6b92724652411e38ccd17e2e4e09ad1a63148f92d32a14b22c4f8c52be50cad8ab25e4b5131395dc1b469a4e1422e83dc5d94f51d4909f29e1dc5595b48c27cd745c58c698d723e17581091a26a88077334e095b24630c4528638c6c8c513912e43d5d15d35c2959109f24ea4a2e5dcc09513ec49caeaf203694933e6699531a5d44e92f26e704d099125a53d1730205096e16e36a2e12c9e93325eb48a4aee5e4938c52a2838a4a7629e2d22ba918e92f64b49e9a12d650d8515d4e4448aeaf2654e08bcaee0d35741a4cd112704c898918a8b8bb84b1b41791a6c28d93862bec5a462fc745171234e4a199552445cb197b2ee4b49993d18a5e4188af60416c50d6317454cc30c3286d686b9535f45241292d18535c8b8b919647d2714f19a2bcd597b32a62cbc9274bc24e5e5494ed0349453cc5136684c79772be55c9393735a8197d14a24c8f881a8e12d22e9c9ee2f24a87d96e22eb689ea5e26ea8896b022925ad6912d2fe56cb694f12a4f45b8fb54c40c4ab32292aa8e521e44d1b))))))))))))
(br 154
(br 76
(br 128
(br 117
(k 8 27 0x86a662fc771222a4558b32ba2168187f1a61a62fc609334644cc9711930c5a88c99619630cb795f12e2cc3049f49c2fc8c8b614e2d52b12d24e2d45ba8e206464931191ae978d905bad61f4a18b34544546c8d31862dc8c86c8cb10e9195e232434d1053a0634c6594b1d235c49cab1032d44bd2b0fe1965f89315e50cc083046b1a21f4a18a91962dc1ac8b0af2551941c13e0646b9030db1a49785b20e1a255982244c08cb15e25c6c86096a3a40ac3887f15e1a4658ac8d10a2114968952da304329651811a42e8ee0d23082bc3d96556460aa21221c84896a2a4bf06d8712ca2bc5a8a31525f89516624c458d92951f)
(br 107
(k 9 26 0x21a574c58d48a553c558b713b1a45f8c30918c32e650cca93d4ec93af627eb689d9233ec24e658a32a2504528cf16e30c5fa0e1730b76252358c05291927186978529230fe34c4b8c11426643045596349d330cb60421a5296a15e1162cccb25e25a868c317e488348b314b2fc40cc30d35b42fc931824cd170bf1264bc4345f8cb2e254461a5a304305395142065f8a313e2cc1a49d1162dc2a4d30bf3dc2dccb27a1960ee3e94530419617eb188b40cb511719732d2f14f25e12f22eb287d51caf46406511a5b45a9d229661941272605171ee28c9795512a4b4679b224cf71a41a4bf14234cc094715e25c504750dc2ccd90693a41b2348ba0e63681a90e0650dc5f9460db1a55516b0492a415e5186e5044e87f2aa4cc698e91563e87b8b309d2fc910aa8fa2cc5b92a0913dc9c98310e254c08e917e554b503716aa280fe548b51b65b89719e24c9c89d0b7254578f716605f6649b89733654c4e46932a608c083f96e1b69d9392fc514364e95453f0971b640c458951463dc6f45a9d216a9c87b294554529634bd1f)
(br 97
(k 8 21 0x4bc8c835a0e85b025ad2b1f64f95507717e6896f1070c68a883abe316a385f9594342b2869192bc15e3a49f0eeb6818d2d11a34c4b8e928638c7d91558c107564868424542fc8a8c6514488c11b4232839160b540cb312d2dc40c15e29c3a89d206ac86b2aaa5852cd34545156f0e94cc5645650315eab89b8b315f3ec998e316eb184e8b515e5f8998d3345170c114b2cc8584f14b15e13ca70e941c5192f0e909d41d030914f441c8b0b3294718599a209f3a441d2f0fe364a58b316eaa8fb1412aa3443a5611b22e69783f9c640d1706894e3046c9411662d45b95f14a33d370871664acba87f2d657c5b8cf0af3ec4bd554e527)
(k 9 28 0x4fd3b2060c68695527ea38fb0cb1428395e17e35840caf56451cab16612240c9990727e22d450bf2dc4cc5a8cb25c152a381b69d97e53ca513e2ac6585796a2cd1f05f8d62dc4ec9742c2748f88b0cf2cc3485210e22a1151c53b33c55d2f14e2ac7b93728a4cc7190321613e5b9b20acae647c458a31065b45999e29c8386925e4dc7b82948c4345189723e17ea28930751ecc492f2462dc8589d1b2688688689b212f33c318b71b627c9f90321a41c8c8b52bc488e60a38d2c496511a2548c89f2464bc5989730428e0a751c4f87315648c3b8a3996a789191538c55cfb2bc4b8b31a24cc3582928a3e82ca868b3206164548e31d25548f8d10663044e8752fc6c89f11a8b85987708fa8a6889d14e2d45783a9421522bc094b51562cc2bc509591f6248579825549985a1522749787b1462844585bb2205e598af294097564cf1b2554319331568185296b2aa4dc4e84b2163ec3b85b0d620c6884accf0a6344b31563e825cb30da4cc718d219e41c5a9220b34fc8f89f11a304508a915629c31848a0e2dc2d48f84f91f28e2448720641caf0b30b333c8391f1822dc509330dc3a55514512241cd11571595144e8af2c2554cc947266365510b318222cb98af24651d3907b8872bc2a459922344998fa6585986b28e5047d94f2da514b29031562dc528910b33651749c07745c9191f23224441d2712e27447ccb0a92fcaf11f1cc998d104f23ea28aa9826995d))))
(br 134
(br 138
(k 7 19 0xe927647c8792f06b296ac8618a1a7e5f84e8fe16e4fc5c8c399e5788583495e2e84ec3728c4ec5f89da326083e88d2961fc2e8c10b532d4515213f2bd4f05f90f29628c2e9170dceb0af2547b86085f8eb0dc659b62e4c30bf43c9991b19d2b646d4b1590fe9f96310f53c41cc12ea10f30d2f05a986a285a92220e244a289325c2bc608b9236254a71b6182182578bf0bf53ca2a2e3dc63)
(br 78
(k 9 39 0xeb0fe43c2d8ab16a40c22cc316642c41d3b23e3221c6608b70a7344344cf10330c38c61a5e51840cc316e2e43b91f0e30d25986199e19e5789756430c3ad33216658859711191335849590b4ec624a71716f443d990eb0c4a5a1a59119f6656d00913b5859516d2326658303e8c3644cc91724a064578e332aa580eec49d652c5b925544a784b4d2a322bc4ed1f29e216049222a22a28594f2e4344b695132e24cd894f50418b362c888128e6b4929d6b4896a5e2e64ec659832ae2a48b91f15e53c498d758c4fc6653722e28ea7832a3e33c47cd71032e41722bc3fb52a88b18eb5a45443f96a1193ac578d729e51c3e9250ca48aea0baa3285875875a6e4bc4995f2de504a79574b4578e322e43c1fc5450b2324ec3e88116e38c8b8af47d592fc66cb68468cf53c4b92f29640c35d631614ecac92d22e2b253c449171d652c969553365b89d9960ee47c6592d29c12e9d9c621e3189da666d85488d12232c3225f8cf33229ce488d35c558b319958c6246328214a33d4f35a2dc234c10af564689ee0cb02c9d6564a79412a23b91b1862bc1fc7d2460d2c485ba5a246318acb22156688ea0d25c80d0690541641e8d717e1085c8ac8b236c2989301a054b88c32821cc3d83b0fa15c3905b8ea4085c8c21440e8b48750eb282b48ee58c9d94f0ea14c2d8c32062dc1dd590e636cb587b1162946b8d203492e22c3dad216c1c9721591fc529710c646c9187b2c2505b10bf5446c4510bf1844087d07d0ee2dc55ccb15e18c99a5a09f12e318308bf1563b87f16e3444082a2288f8228fe2449686320c44832c5585bab215c108618b633c4b8831a23a9410c22e40681d0a23884b54f2466d40e9bd31669428859072654b69752d2ea825ac585caae14c918810751c5592e24ccd290f0c408ab4a4a085a5a5593321e1ae518c11712bc5c85643154442c910bf1862bc5ca820725c5a508b2dc3f9690d4cd)
(br 68
(k 8 24 0xcf2e430c34a865b85921e1fc4f84a8f70732dd392e2092608518b716322c60ad2182b682b8752bc2bc5b8ba3a4cd0b92348d886b199a3dc398c10933ac24cdb0691726b8ab1c6216618cf15e5ac9f9512d41f6d08b72a2594968771722822d53f0b627c6085d14e2341ba8a0c32d47b8af11a654538cf4943e8318eb02a5ccab91f2a24b43e83196e2bc518a70af65cb58192ca24c678ca16e1d45446d2d22347485d0fa5083a897182284a29a20bf1fc1fcd719e16c5186d95e1243e85d0ee3444a81c4af11f2a65b89b9862ae8583496a284cd10b1861d657a5a29ca5)
(br 168
(k 8 21 0xa28af294678591d22846116e0f4ba86d19d32c5d47d2b223425cd114521630cc10bf28c184618388579422e8d102a32c5f8510bf1b415e25ca113e35ca28eb2b21f6658bf0a25a8810bf1f40ba4186d0ee3447187d1b627c3f86a0cb0445913925a6099a0af0fe6697512e081284b503f94216c308a712e2c86686a51433cb30cd32c368578ca12e124d112d14229c7b8b50ca664c49822343903e90b11436caa91614e42c7b1a20e23b8668cf24c5b86791a16a5297216a19e5785a9861726b8389d61f40c44587315e968d10f712d28c3d05c946368ad8ab15e4ec6186897e35ca785b9b61465c8858da1463189ca6605e5a88f94f17e36c2c9d6282b487f33475)
(k 9 34 0x107334578651ae33c33cb911a10b334b18b9186464b099d2722bc6b93b3aa53c2725a90b38c685b116133c33ca10c317e31e668aa86358c7593723242c3d0cf122066b2255c65ab28599928e4cc8c8af4b42c68f91729e4dc58ce312252c75aea3a86594f1d623e5796d26646c1391a47599a9f8a91823f8216518971d44a87f1222a46094e166a28718cf27647c19eb1833c7162cea93b37a0e42d8b34e4509a501a0c2b494503099e968c89692c28583ab6a12d4643fae20914b4a729429eac8ac8668fa0ea4a81d46305e1b41b89f15628c3e9371220b26b8668fe42cbf14e2765bb4225aa286b8910e25986786794a38c599420c633c5088d32c2dd6b0bf4fc548c13dc5a4509a20fe216618e31ae29c4894517e3445c81d0b21723681911dc611a21445c94a0c45786a08a1b4cb0cd1726085846d15e172b492d1a20a85ca4a06a244369522b2ba86443699a1e80e5451b633c6b8f71d224c5795914a6a4348a312222c6516e0cf584710a28723445c91a0af3349510b1823447b8a316e38c678af19a2554107b8c21cc3888b0fe38c538cf14632c514c10d22dc5c8950621b41e8a9464bf1d61cc1886711643c518d894a22e5b9471c6216678fb14e19a578a10baa3e5c8c4a9e48ccc88b9862c6929332362d2a09d50ac8bf196668a715e51c8d8c33322852d0b199a6b8dd90b22e494998d721e46d6107596e3449990f24647c6b8910912fc578b94ec46c2492d04968c8b9d5266092a78970621b5190148cb17e6694723635c759991224643d1d565)))))
(br 138
(k 9 29 0x1d27499e8395b23250c41d832be2d62f94b16b45ca397508715e2446c8e953c46cb313b24e8f83309514b41c6b0b91862cc6c9d60c341ca311f12a5f88391f4f4978db16b29e3ac2d68c8bf0d2232ce8a122e2cca797249c6c8599862d63ac5f99d1caa1854d1952c0c121c9f1ca32c1ad4b0ee13e51a0e0ce3049392a4bc30d3d43c1d62fc5785993e2a43acdb0b521d0f0c338c47d2f22e1669395b181216a7893a5616aa28759271f43026d8af09f2fca795b28628cb292b12645c728c31a65c865c6590e1725186b1a630c5fa0e1660b34f58114627c9594210b33c32d272a22bce902e4e524eac8db1071d68f8838cf3a449c6585f2761ca878d62169e86090230c33cb3146b586e14216e34c2bccb17e838b51b246458d431661cc41ca198724e46cad92b28e619751b615e0fa1a52723658c6d92b4bc30d450a196e49c618b325636c5a9d604a62ca19722562fc619d213341c2e4eb28a50cb18b324e3651712d2763ac1d24f9721746c8951522d4518cb10f2cc6053d0b953c32c7597e8589690722e364174af1b6488c61720c63028b9270fe6184f99613e678a90cf25427ce92b60a336465c6353c2e51f12b0c62a4db3ec1d26151f28a53c52d070b92fc6192f27a24e2169e887a9e36450c6c95e51434ca7a760972e4e313d1f66184f4c356c50c8388795e57cbf56417ea79c10d923e9395b25ea0824e508b541c9e8b91c633c8786196628a5f843cb325ea18a9083a4e4a88792717ea78db58423e33c3e983182504aca9e56c5f84ba7a4bca287da2eb8a7e095a7629cb286792255caf9632ba2dd9728a0a3a56658a13326bcb18539d22da9dad615e71893865a5638cb18c656c32d4f0608a096a57ca9a4e45cae95b29e5c4a2a3e236c09430c146453cbf0e634cf7)
(br 140
(br 129
(k 8 28 0x20c488b30c21ac518a70723023886d81dc7133c998e514e16536c390652cc604d32e45481c9d60c2a287d07125a8582288154cb181d2365f8679b61a435cd30812d47289511628a3ac7f03885d0d225432aca5482e4a351c2fc2fd453dc2443f87329c2fc34cb92ac172859661a63d8c783ba2e51c678b330c1866791f1d65794a03914e5c8b596a4f86b87f0bf53c1a53b126304538890f7514304eb0a79b61b6ac9450c13ac33d0b18619e19c5788911f1dcbf0652ccb90e51823e80eac0972698be93b15e5480764885f8e255c53865594da8731462242248109208a5a8ab0f626e1d2859861465c8e50bf186112409a60fe458698cf2a45994a1b826ead94b42c9d9731264aca18a2a0e14a7495f0d31721ec4589113e4f54f28e14e6d85f9ae1452fcf709f32c46c35d471864ecaf10b3ac63)
(k 9 27 0x5f84385c9c613a5f8b629ca58a28eb4b42ac69838c5b9a2608911dc5a8538e330c2fce905c93b47ccf0eb0c116a3ac7292f1465c9260b4a3e759961c647ca595e12617e24d3319e62ca38978bf32c50ca795e3ac32a7589319e2e47288b0cf28c6086896e38c658af0eb29e6ec5b9b604aa28579128f84f8e3186344679662860db4eca2a3e23e5992f1d61632fd9d0c338c318c2878604245433161dc7191f0d153c2e5590b91a417e6195e24c394244d159454c618c108430c358c60af5652f43c41c8fa665ac74a7a2763b96b22e604b292b2b650cb92ba4bca58bf9434cc8d81f4b904f305570770d12e48d99e23e0932fd3b28a2a45595716a48851a5a13b2e45a95d18225c9691728a5982a4bf11229cab9590ea2745a8b927a27c978d20fa1a622c53a5a2ae1f4771661668787f07733cc309f0ee41ca393b28a21c9689716665833c6196325e2ac499ca45c4f8a91664f4318cb3a428c51d0f14534c43c8113b4cc2dd5d16a4f460831196a789d9430c64cc5192f156276968a196e22c1dcb322e2e4ab84f8b330c4ecc10695ac29c9309313b2fc3f91f23643c27cb307729cd13ad0b1450bf2d44f86336a36c2dcd30725643a89d1523449e8c11961452d46887527a32c4e8a9182879ee1260d2548b915e30c65829507594678548c64ac6d8b314e4f4d7))
(br 150
(k 9 27 0x2ae7b8a70cd2fc3693318235c625451863ac13e608a285b1462743996e504294a90d13dc398a31ae5b9410f627c5492f21c5445292614a8b8910f7122538518b73ac2844e8a919a6786995e11f5b4a892b1524cc7b93b51c21c8b8eb13e17c678b70c62a49d97e22e5644598683861a6e24e28c488b31863045f93b1d68d85f94714504eab21cccd0bf3ac1c8472722849388b15e1a66097147c45c38a6e15147c5792314e304b30af2666185f8c333c182939631512c25552b46c53d4309393a54a0626e46ca795525647c678a92ba50c658bf96e6c852c518fb14e51c41d2f2066189d97e3dc17e8b9271423eca512b1865989599624e7588393f1ee2cca28bf3165b89399e24e17e9f92b25e51c0895b4cd504368aa8cf55c274b31471824bc689d6316b885fb325151f03ad3f19e8396f2964ec6195725e51c8b8f71f6ad861a8623e2fc17e518a51272dc368b30cf17e1ccc311f3ac8b82ccc31d6334c592f0bf47c91564308759122ba3ad5128a9b82fd1f2aa3449d95b2c28d8aa88f88927c678951222ba598cb0873dc2acfb1d650cd909394a304399452a50b)
(k 9 28 0x9f830ca3ac629c51c748db16a3347b8d1166938e345c5c86688d9f6604b4a3e29eb887da464f4a88cf26632c759f62cc538f714636c3b8bf0c32bc67813cc332c364b70b31422dc8d0cd2e48f8678f761c1b28fa722bace8a90d91fc53c6792f17e3648faa21b24bc9e897ac22845c8a31b647c33d3909d33432c548af19e28c5091f27a3d8978af146296688a919e16e6593929d270668a88a530c9d07211c998a10c333c2bc6696e15e7b8578fe6545493923eb88a194b2a22fcb88af0a197e5451f0d116651853cbf36c2cd610cb4bceb43c22e194458b33649e8eb29e32c8f9ae4ec2e4658cd14a19a4e4b58a895513e9398147c38d410cd2d41945394119e35c8f95e0cd53c5284fb327b84f98624e1915cc38d7b2b69ca760d29e8998e32761724fca09512ba56caa98b1a629d1f09f2844fc6903b604578e527ab482bd511965f4a094b2aa574ad9472664bcc0a561ee2bc8f8b72fc52c4ccbf28e13e47d3b16a34c2d48b1462bc959d614f3345f94b45c35c6991f25e33c688bf1271f4a941c41c52c9e8f71b2a7852ac620e9c891af61ee8b85f8b32c6364558699722bccaa3e13b35c66a3617e2e4578a78bf0b61fc578971b241ca994b256bd91b54445c9e8cf30c1ac8f8cb1b23350f0a18a72e43dcbf19630d3306ba3e4dc6c8ab08d29c43cc310f18c4eca925e0ee2cd170d741c3f9335a441c614cd2ea4bc6d9371962d4558a994f1ae538e91660a5544cf95f2a68d867a7e66c33c879b22a434c579ee172aa81f4b91222ac6c8d332e172a78a50cd32c28caf0b954c32d550b92d51f22e93847cd717e1fc4bcc794a21c2fca71164ec938b311f2d4658c30cb36417e998c613a30d170bf2a4544af3ad03))))))
(br 82
(br 91
(br 133
(k 9 35 0x6995135e6044a9b105c8bf1862ec538954c4808594e91c4a890d25a0d94c4908c2d085cb325a41b20b9195171864045384d1d22d5a113a1462ec4e91f16a38a321b223e3357534414ed88b5062184248d1224664a88d11724ecb08651513a4ab86ca32a686c9422ea52c43cd92c24fc668f72a246c19a68a6240493859868a3e3ec30a420ee254ae8a70b63652d06508a1443884196a548594619121166c8b90e22d4e90951120fe38942c48a78e53225fcad85f52c4ed431a64cc269071c658c5f8951ee29c27667a5a8c88ca363ec46474a3e33418850c619b25fc5a8a717e1dc7da422d2aa890a4e34a1528f8e94c429a3b81a9b216c9f91f0a91c4748ba91229ac488c9ee554938956743a4a116926286846c895448111f10d23e9d9071d2232a28f727e2d47d8aba2e119204c511f0c44ed3309fa3e2ed312a20e2809270812023024ea420e22a4a88c51863ec68a5a16a5088b8e91c621c8f8bb2ae262938a11864cc5a850a022045852d365591570c30b3365211ee1766282494e1c62786c8ee18a4a88699a13e2a44584f9762752d069aea3351f17e073186ab86697625c228951ee6645086509e2d462cbf1722a47103f986116668c59a625417c7d90125c30cb508b3143ec22d212865d88094216a5f8e53a469)
(br 97
(k 7 26 0x19a4cd0d22e2fc598a71c652c5c896a423a43a5010832bca38d72c627e9d8999b222eab827d0128e29ca58b322e38d271214c41b275a4a202176ab9331fc29c599372a25645d8a30c52fc838909422bd0f1630d34ed1b05f10127cad8ab8e52a652c8d8cd14650c9d90d2bc688d720e22ea38b921e38cfb)
(br 79
(k 8 22 0x2ec29c41d834b457896896a2e6286288117e4cd9916534cb48b914f3a4515191333acab82048c8771728ba621ee34c688db2ae49ca11af0bb4653b0a718a1dc5989d1b652c232b594b55c47c3997e2ec7b8ab99a3ac19468a7613d0f10714e3455108b1f645c538e928a2a45f8b916a0ee688748891a26689995713b47ca28db35c1a4668b925c4645c8a94c456c6b87f12e5cc5996f21e4ec5a88b2a275a1ac49392c23dcbd94515e1dc7593b10f2cc5d97f2b634c518e929e17c6b8e336417e8b8759ae1762d8a315e36c9d8a79272b261c7b92320e45c8b0e217e5a88b9421ae7d84e87b9b26281fd4516a25c5c4a934501)
(k 9 30 0x2ae0a74051f074a3e8389c9454347b8bb0a69124b41284d2ba4944b84513a1845995733447d1b0928af27266a1e14e5f89d8bb2d4204e30a70812ccd908b97e33c434cd2a234c5d8652024e4248c515925c20d710972e41c4a10712d4538508c22022548b0b93641fc9d2726d8c509234cae8eb2661b6969691724944cc5d87146438d4b16a1b65487d93a152314f70fb107224cd11712a8d8624890f73a43884912a2a450a1a15919a3b88314e2850f0549ee33452c773641a6448952fc334509ca0e60e51fc831722bc508e31b24045d92e3485492d11f2b24c5190a33643b90d172284929a2b28598d91124cc9c9431312767d899a421b23ec831433dc6b8579c61830d235298a1e21e5c97514f2625a45ca2e21e6ca3e1f61f65945c8cacc87b8d91f65381b23ba1e29c3dd2113c4ec1951f41c4e4e50d70db47cc488f8fb484838c51232726889094549c6246c92115251a021a22423ac938d72245c9692763648d9a633641c7d8458a74049289299a394e91690db29c2e9392761144b84e8d352c458811a2254248a29520aa404e909d28d0d2340a947d8911f49455d610b55647483a51918a5849c92541c3a8891892bc494a116f28e47d2715927658c93aa2087ae69da3615247da111b3ec464f708d4c4685211194b40ee44847d892a48c8d10a1565010a1a4a2cc8c92d2b653c7b9331ae38c9888ca3e08a8d8a31d2684ac9b20a22a4458b91d6364e884f10149c7492d06c91f464718e9624464811424c42425384f494578989f61f68d8458a729643c9b87705aa8a50d571f63ac928af1424c48da1a0e924a2851f25a46ca393724e21c308d917e698660d35146693b2ae13a5388ca1a1c61588395e49455ceb13b58c4ccd926221a9689fa6e2024852708fa763342cd8b15e55c508c51254350f15b46c3346b90721a46cfb1a553))))
(br 81
(br 172
(k 8 27 0x122186808192464cc8385f8c34ec818870cf22c8f8bb24427c7d05f9a22882696a8c8628c31242441c8492bc0e28192e0394ec558af16a2cc9994f3dc1c468a4e23e21630cd136413a618710b622c6c8b53621193dc67a9a4344644907e49ca890210149c3450721a25cfb0b30fa07d1c50112a24e7d83898a364458813a43445a8b329a38c2483919a2166192f1763dc998fb24649c1d5210f7204a8a1e32218a9895d1b634c838858b31a62ec6da7625c41cbf26634442cb51b2484878b2a1a3aca908303397e534498bb0bf38c6d93a34cb2872aa22326288ca6630c41c8b1f60e2868619331c69388392e364b9)
(br 184
(k 8 21 0x1162fc5a8bb0522cc62a1a484968a7857a064cc5aa3221a408a79f6232b488c9b216615e44a02232644728811d2404b1855d032de908af24a4bc22423462ada869860fb3344b92f2d24dc149211868786690f34440c62845a02548818bf05b43c43c43ccf1ee2fc4ad391c64488d044a728f8a7a4a3ec3147b93719e35c6d99109d2344ba1a0c530c3d91f1a23a4434fb31225c5d8cf1ee3643148d2443a47b91934c40c6186311a43c7d9511b24084584f97e20c27d1f1b634c9586c9a2234928e31f62cca94ec2ec13a5fa3e1522283d98a30c40c40d1f4bc35c930c324a2d44989d202578688d7364eb)
(br 196
(k 9 28 0xbb19e22c18c36c611061ac3296a2ac68912254184b306115e4885aa160634e4750b30d43dc679d2166248929a61ae20e35c5987715220e4e8ca224b90c59572245989515242c2a4e91221d4bf0b90650af3ecd91523a4468e511443c8395703e1b23b84911a2e45d98623217e92868a1a2ae618868951ca578549f617e30d010448c60c23b8951ca2e454a061d635c93035a062cc1ace52aa544688a92025a8308bb4b4710688b5184618fb0fa434d089d0e220e1a25f89f13a4346b8d32e41c4e90e95441c52d08c99e40cd913149c4688590f17e41c9887148416a388239b223474a020e24b42d47d2a421023292922818fb0fa1ae4f9211b63945a8450ca17e244598e52a22744389f19e3345a8453442683b9523a44048d0b29522d4830b290b30c4949c8fa2a42a4b51392025843ed2518c2da8c9ca17e688678bb5341ca3e8fb4b4890bb09f1ae6190319a1145a883089344988d90c22cc4904f8e543c838d70d736435cfb06525cb90e51f20e3ac3592b26220c4a8d70af40c46845922434548ab2ba152598d111f0e343cb9071a5e7d85c9b20d12d4558fb2a647d010eb0b529e5993124e8588183e95e38c838e915266c878ab2167b8d308924a19455ccf0ea1525a8e30734045750b12a2441c45c88928e3a47d1ae5f8484b51f6364bb14453c4851f21e38caa92510f3ec4852733a2327b8818aba763eca78b52aa49d07074ad28688c8a39869687490d21e3ec92839092335310c317e58c9190b21e2aa938d70d95a4ba8b51664c55107d1f64b4988d32a481)
(k 9 30 0x464a685c91f1a633457a4a1726c8b50c24846889092719a2e4aa9122446746c9314044946c8891ca36c5a8f729a43c2fd0d25a405510892344ac8f8fb21a53449d5528e464434cd2b61075d54f1515741a244ada1ae3ecd94e4928b66194f2ba58d3906a2026d88d09f3ec4e4e533206232892ac21034e51b2164c4598909312a41f4619632025449b8b3242134189312162d45d044a0e0be818e30ea25c4e46b1063dc5a9312162cc490fb186878879032da38c958b35a42d4d909c92230840c8f8772246782d48935c7b94f25e13e859631ca1ca879010b536c988b346424a8190f12e24c7d892ad255440cd92163a43297207bb366c5310d94e4a892121e4343887d0d4ac25487d871404435690611528c84b8d71f6998748911525f83881f5192a4b509f0932fc618629ae16a868e324e2744b84fa6213e6c9721086d84e87d2250321e2d43320e574438e526224c4189510325e3880cc5aa06434c08f72621c472aca10e7d85c89d0841f4e916624a4848c83907a3a4448cd24e0941f90f0b92d49f0fb2441f43091a2625483a4cf1722cc8b11b1534848c9b219e4e45f8714041f6629190fe43c574cf2662d4668d30a92fd0b145a1030a4241c458b31ee1f4a78d116a07d2fca90c316610e758a69ae186838838560fc124450e22769292f2c63dd190b4a4a8785488f9d27d892a1a0bf1d5311251521f674b6210723e46c1f8b517658c99a321034646b9071864ed5d2aa6d4a68891d249ccc8989ee3ec869251b2ce81f4c317e47caa90d1f61c47b9273623652d0d954481))))
(br 61
(br 172
(k 9 31 0x2c22bc7d38d1712a56c4189714e3648594b040cf719a3a4c5296599614c447ceb1371c60fc4b8752ca3ad2728615d29e594729552ec8f84924e18a758a741c0ee8f9610ca5bc718e91526d8a7841a2e15e8394334c315330c51a67d84e87d2d23350f16f10756cc30108c34c4d116a1071a44084ecc52a4268b51d25f83449f010a0642ce917e394ad94b2e441c7d8ad897a0e8b8b30bb29c6883ed5b30c29c8f95e49c1d56f11f20e9b83451f1b687829cbb09f2cc5aa1617634cf706920e0aa5c97e9086887b81d5751d21c40cca996ab297e0942487d14e1226183e8a740c2fc619a60353449d0c32045486891714e30c7193312e1dc50c930db17e3e810a9a0862fc712e427cb30bb15e2a41ee5d90714f2bc7583e90e4597102f9164888b88ba06c984a8ea1225f84ea6638c274b91074ec2fcc33151909c976334998b51863445f8f730a38c749075443147d8db17e29c6885f9861522e83e8c51a29c85789222e29c61a8a13a30cb51170a14bc5f90b26e48c988811a2122b299a16a5141ac9d17e5c89c92d5445442ed233a50d0d917e14513a22c558eb244d113b20e6186c8c329c47c7b94249c30c45cb317e48c6d89f23e22caf1a524e54c688c4b7a5d54f0d1122544458e324e2bc2bc3914229cb50d114e47c6d8b33ec24429c8b00d6543e83493a464a88a131501)
(br 184
(k 9 25 0x2d44082fd1f53c5989d2b62849989b99a2326885faa234c4dcc318a2426c8e30af3a447c909f62c69684851f2963349b8f72ea34c628e31d24b492a7612f3647491f2326b86b8af0e931435cf70b343c978b18b69768f89c9256143dc2bcdb25e34d4f11f2d43a46b94f3350311f1d2244998d117e30c6294f1523ecb49511214dd450c51a213434c4e46897e2343f8fb1862723dcd714e27c9b9120969221cb2215e4ec47c9f1866644b94214240844b5225e3352543c1a91b29a3ec599692462761fce312a1046b896a3e6a41eea894224ab099162410414e16a7b91292821122094c883125a674a58d12c20d49d0bf23e112c496d276094d292d28a0d4ce96159429a4b48918638c598b518a1124e84e9022c2b298109f4ec274d14641128f84497e176618669422d422492aa2234599d286830cd71ee16a5f859a463ec22c5987f0ba1ac4393320618640cd712a3dc0949f1b653c224bf17638c54a2e17e2cc9d9a20bb3a48b8b51f6344308d71428f82d51f29655ca3835332174b089713a4b43491743501)
(br 196
(br 52
(k 8 22 0x92a1e42c42d1f0bb3643a4b924e1ee6988f8f735c35cfb0a919a4946c8819ae17e6989287e3ec53caf10f2ed8f0af0bf42c6d8d31ee3346b8fb4bc53c5f8858bb464e18d91736542fd5d0cd4b4575552d252c698fb51cab9121125385f96a42c9695d1f62cc2ecc31764486b0fa1dc968fb16625c858c236a71857ade1765084485397e8f85d85397e41c41ccd0b914f2ecd308938c29c5d9861128586b8af3ec1f42e48b14e4f89292d57441c71875a3e4c4938d70fe18653871ade15e464f71d5a10a726235c668c30894b49d10f12147c978749f62546688795e4b427d0b1ee6cbae1862fc908b31f68082ecaf1ee35c8f8a912a31e598b90809865f87305d9862e45f90b29cab0e30e928654d1f11617ea795d1f61ae698928d349c40ccd0a71ae838c793b2364b45785f9c647c458db14b35c978d920649c40cd314e7b82eca740440471986cd8818839761766d8d310f2e47190d1f640523)
(k 9 32 0x1ee5996912636c9c8c22347488912a194758979720b953cbb0951d68388f9ae176698978458fe618508b925c2e43e9012321d44a86c8bb20e0ac248cd18630853a161a230c6b97509e0743e895142148364a720e30c978930aa3344b88e1ae6985a8bb3dc1f4e9084224106449860ee308449ae3ec8f8b309218c6982cca11122346992f1ee6c87d2bc43c5d8db08934c0246199a1666887496a0d32ec618971660ea8c8524886d8d11d21cc5a8449261122088312a25c084b90fa2cc21e8c88925a404912fc1d41f43589706a094b915e2fc0e8d32a21144e8e90ca4044a93e101122688bb25a1f42252513a49c024d70971242fc6b8ab166668619d20972e4fb08710135c558bf12e5a836ce91761766188d96623e248632bc2fc688e927c710b512d1c42ec9d17234c248698fa49c128d92a425d3b344b49311264b47290b1f62749086196a40c6b8d3089334495610b5534534728c316a184bb08a15e2d45d9b206113a0826c92719a3ec989221f4b30770595192fc1d92233490816c612cc4e4930d74b42288d09a20c4e87d08453c8787ba0e38c8d85da3e42c2ed0126250830c5f912194808db08a12e3e8b31b2748ba881a4a21e6d8d729a296598109753947d8e92e40aa27457b923347489311a514989010891043dc5a8af13a3459d2ca25c3e8468c24b43a4669421b63a46b8bf19a59a1a17e12e688b509d9a24892d2062846c9270d935c228af1a63347493e24e4ec644509761a26985d95e35c1acc308713e1d4758972626692d124166688bb25a2d4498d91225487221651c29d0f24e38c14e5da3e1a27b83a51f2fc4647111f3ec554ab8f728a2d496a1a08917e3dd2506aa885d8a716a30c6696912424a5f9521762fc668a14c481))
(br 52
(br 140
(k 9 24 0x224489b630c2fc6da02254728a911614e8185f9a60d64e85f9c62026c84581c922274c504097e25d0f0bf1652d4578d327c2d4619662661666c824c9727c718a918a2424e8891165c843cc310110227cbf15e15e2fc4f98a1725a85a952266718998c33941ac27cbf29e5984892aab822e8f97e3944a89313e22c718b316a13e6ca1617e1728f8af0bf34c6290124a2026188096638c27c4ba6e13e2fd0714720e40457ada1024344b8b324246c5a901186364929ae0bf5945a89720222c628b30e336461a8ac58244c51520cc9989d0ab34c29c7509735c5950f03949434c8b0af2d4514e50bf38c6d9ee20634c578d721a41c809812da53c7593b1d2254908db1ca20e5ca461211172fcc190f51498896881a727b8eb07d03f8a7314b08d91ca2d5452663ac5f9d22c262c808db25c202a287d1c412e838b316a38d4d08b15b45c758a71d2654af10f4940c2394bf20243c9096929a4948188b15e2426c8d34ec20e278e930cbb)
(k 9 29 0x7194f3a4698af1033dca58d72161ae5c8fb20246c4887498655c53c1dc34d4f25e8185c9f618a57853a020ee618bb11742cd921e0f7364e30bb33229c7b8e32ea35cdb4c46688593b20243c7593324a2445a8612fcc290711213a47c35c619b2112578b31ee20e5d8538fe17635c838ca1766d850cd93343350b0d90972e4579a615e35c7b9450821945995d0ee1a68fb621d230c7110b0bb4ecb995720e604cc95d21e1d4bf0db1a654a421a12026ca5a1c64b4698cd0c33ec166618c50bb42c53cf71c61ee6688ba5a6c88b9ae1f69b86a4b924a8386c8979861c48390b4043145386c976334950f71ae6d89d91b25a2bc4897e08b4847d8f72663348d8a3a62262858db2ca284e95840fb46c8bac24b4a691f24a8684950328e4dc27c20692a2e36c4a9b15943894d2de4cc8685798a0d318a2ec38945266818fb21e262d8a3e19a254e31b118a15e47d252fc17e27d3114e85ad217e2ec968d729e54c35d652764cc9388b99a22e2d4999b548c45d0f18611f314fb05da3e6c811633450a0e4493b3a4718748d746c1fc7b84598638c48ceb09f2ec27cb521e13e3587b8fb0f735ccd0d713e4888799b07f27cb31632fc49c7d8f717e6d82bc9f0911dc6d9069285f8c519a56c3dd2516a17e998a70bf51c224c30b538d0d0c329e35ca68b30c32fc3150d1d64ec30c45a424b4a987188b49c1d2579f61162ec7d0c548c2fd3340539))
(k 9 28 0x5f8753225a49285d19a5449081105e38c4e8a72624647485a8fa4943e8292ec1b89d0b61cc4883b0244770dc4e98a334314fb0bf2d42fc630ab2061d2538d730c1745d89d1860ba57b3207630ce50c50ba9225ecc88a71ca334578734e52d0371991f4a92240dc35c7514e2d41dcc31d22342d47d0b538c7289c9664c4a107d91225c2a8c314e2d4598ca0371863b88d05e4845986514e4642a9b215e13e629311065749992515621c36d1916a25c538b31863644906c98a18a508c31a6334908db17e39461169232434988b312e1f4508e52421545494d1261941ae8c89a6740c63a9b23a44697224228435cc31ee27c7587112e0e2748e50a1176698618e627422cb50c515e1dc1c90f11a4cc7d89d2425a45a8e31b2548364c31ae1863a46b82913e2cc4a81d0e2628731a62a4b489d16a4883e8711525a4758e31063ec938a71ae6d8498e91a60e43283b06227c4a8a70e92d41f4a92fc25c2eca70a735c22c6c9d21b242c4e8bb2cc728a909d1033647590f2664f8619c60389768f86116649cb08650e62a47190f36c13c4f87712e2a4bf2e453c2cc910aa1243099a1086c8619d252c4a84f99a1c427c891a2274464d708334c364f70d92a423e5b4892aa342b495725a6644189512e244bf00fe22c495d4ce87b93a3a5190ca66413ed49525344888c8612fc7d88ca1a554668a11121c4c504b8714646190f35247cd88a71a22fc3dc26830b3aba9252d2254668539d20c450a6214e1ad494d954481)))))
(br 51
(br 128
(k 8 26 0x678c36254d0bf174122618978bb1a4448a695e22e4386292a22c2ecdb0bb186048210cf1444ccbf0bb1f4ac85788a9c85f88942c2fc350bb1862fc7112d166274d108913e1144590b0890243896a13b3145985997636c688bf2a430c598618bb17e25ca70af45c228618fa1864584b83b9866886190b28a4cc598bb0f41ee3893a1665a82cd3931459453c5a99e2fc689520a92ca30d71216744345590725144ec344392441c4093421443546445ca289f8a715e18c85a5e19e9589d25a48c54867aea1768c8b50952cc6893b0953ac4e497a4e22e6b8a28d73dcd92568397319e4c4b28d912640c7b8ab15e3ec1d6628d947c30db10c34cc2eca91660ab8be6187f0976c45d59515253c99a2e21634a8b91f176314450bb1665a8538cf1768685da461762bcdb0b30fe2bc8692323e53cd70b52fce9)
(br 134
(k 9 28 0x30c550c51fc7f314c32360e67b8619a625430cd10c648855c8f9227589c868a8a188b19b60b630c508c52ac3144909124c0d2a2971246284d28d11b635c8b0f714224c5592e1a25482fc552bc142618db10624c288448e25649994512e3444086b17e2a44585498a1527b99e1ee4cc9887d99e26e6d87ba162c66189c97e23262818aca5644bca92ec3142245d16327653cb688b091314618488ea9c848b020613429c8d1102604459715541754505fac26c5650690c54655906215e3ac490d111254a5a0bf08a53d391a23dca29692b222c4b94b544534548af1421a4184bf09a216d2925272152248552a26246d96611a0891544997620c458a10bf1a4155591ae25e4b94b0212a4b908398610b30cbf0c333c0c42a95e5441c44514517e3e867a9e112928618d722c29d1708d2e4598a93a44bcd089ca3e284228c315e2a24f86d9f65a836c9f0b9234409712b22ac5a8b32321ae36d2f0a71eea587ba162b23484495e0d24ec9884513e0825c8b310256427ca91a24648597e20616c2cc6888113e5f96930c9d)
(br 140
(k 9 29 0x3141ee2acc541c594cf1ae6245a8d11652e4514b31b623e624bf13b143172a5931166d68348bf2bc2ec689860cc3aca69471865cc98869a9e55d2f23623e16c6d85f99e24c24cab94728a0943eb02134204c529e50c7585fa5e2cc4bcaf0eb0bf2cc6d88b1a42fcc343c13e3ac6793317e29c6ba0e3442fcc31669685990f36457433c8b106116699472661652ec450bb36428a4f869a7666c5f9471064c47589331429e5d8bf14f4e42fcb91ca43c6792513a53852d651d23dc114bf35c1d247c691ee1f4ab16505d8ee628db1b235c87a2e0fa0ee5395e0b63ac3488310e4ec878af0352746787d1ae22c5c8a90e259824a5f9311662e46d85d0fa1246929a1c4408c21372fc8389d09d4cc958d7166394314d30cf25c33c8b10f51c4ccd917661a06116a29632d21143098a1a4538830cf2442689d2ca25c14e8197e116968932762d42ccd9145166558628bb4cc29e4cc5397e7582ed4529e1767590f0fe5a44b8b545c47c2448b833514a7853afa4cc40c610ea29e7588b06124c6c93b34c34c599ca1660ee5f9a214e55c2687f15620c698b512f1a44e8971164ec8194710343c4dcd930d0b)
(k 9 26 0x24e938c52c65993331233c6d8ac97e23e448d70bf4ec91885a361b26186197622e9c8af1271ae42c42cc31a22ec6793b1b67d83488124e35c4497123634cb08c31b24ec458d126e75897965336624918d117e33c9ba9e2b20c522503186a889ca861422444e4cf176274584a909f60433cb0a16176c4899aa224e33cf712f35c4ccbf1a224e45cc341c27c1dcc311620cd928e8b89529e1866889fab2152364a388324e53ccf166274a8867a9621e6d8979ae3142a4698d13dc2e52b06c8a92ec5986c99e1b27b86cb02166878699561b22ccc329628e9d8564b32d252c248d310247c538ab12a624d105d8ee4ba162ae2168f84e9a22e49597e09398a3954f0d91dc29d2b0a735c3dc6b8772cc5790f07b9526783e8a72e429e548b952c1a44dcd930c3125c9b62ba28a6190f14e5f86b8329a61062ccc50af2ec46cc325611f5147d1652fc685513a5034c45a86c8af3122cc679232e24cca882bd4b43c9c883a9e1b27b87bb0225e8f84bd1735c3dd1b11f1f66d86d9d62c63acb08892e23dc5d93918653cbf06189fa6247c5a8b945cc292b17e4cca88eb29e49ce913923e2ec6c8812625a4b88b31b63dd3b0958b349c6b94f0eb2ec679810bb2fc2fd2f18952c47ca586c8693a45f8a692236d631074ec2ca50c328755a45086129636c289a1312544678491721d2594d91529883a55d2762baa78a91b6b88a889d9521d6104b92623649d062a3e2244389f1664ec4e8af29636c47cbf0d92b6619070db33d750d72624ccf740d25))))
(br 56
(br 172
(k 9 37 0x3e8c310642c11f1c6349331861f5172fcde8cf0911ee5a90d1bd2ba9c8b906d9532b620c85a6248498aae4cc7195b3322bcc18eb29e4bc3282d98624454d372561ee8b8bfa16276b497e43427661a0e49c918988c31ee6788b8a918636c939072e42fc858ee4e8450b93ec4344988122e1865988708a4bc148951424c4cd02902fd9d27c718ab1210cc979231b6434668c324e4e84e88620e188f7272688e913916a186d484f972a882166187d2ae5f8819b643430d070c33349c92709113a3b8450c327668893952544438fb09296842cbf16a2a4968cd1193a43a49510336ca884b4bf1d2998508bf3dc47c7d99e23243cd10fb1862e468a1a20e9caca15e42c38c548a10af1251728a3349c90706b3ec334399454342744f98621ab48eb10d33c438618bf1ee1172fc7b99d0dc9c8952442468b9d21ee0ee5fa662e4c5061aae48c5589323e2bc9d8bf9630b53dc129ab464a68938fa1229c82a94216a30ce911953c2d4618930fa1ccbb1f62540fa4e9b62a6a183dd9d0324ecc49a20d2274c510323e1f4498a10622546d94d28a3ec9c8d133d01)
(br 52
(k 8 27 0x21e5985d99a27c2ccd709f2e48591920238c4b840c751193dca28e920e17c8783a8e324c8092d0988be578b499a17617698a4a2361fcd72fc13a3f87507f2ec395391062725782fc3f93a124418954642a4970bb172464db0c5404574e91f412a5f9011ae3141524a89e134248a11661545c84c517202484508490aa1f4970e9334450bb0b2a763aca28b907f22443d612722ccbf0b32bc4e4cd11938c12e5f9651668584ea1a5a8b696313a2a444866a4e4ec5994517227c4b4579ae1768086d9d24c4fb06295e1c64b88197e4b47287d1020b64481dcaf20c2bcab11b13a38c7f09698a404b79a51c649c9f8b52cc48487a7613a6b87590322e4bc3ba028c9633122bc9f9271022e4628b52d23947d91b1760af38d0f09f256858c1927119205071390d62ec628d73a4224cd55cc3)
(k 9 31 0xc51264c4bf125484578ab166534248c50bb4e4b09011b68b862ad21026685499e0a90dc2113110e5449c9721022e55309588112a13c6d9c9042125191722a47d0cd102468408af0aa25c808cd1143143e82112e3944c4bb3a413a8c9612ca1344953919a2bc808e91725a82a81082fc211f47d83e99e4c4908a2b6229ea69522325c85ca4a5442ca5491912a5445f8c55a4cc93919a124594809513a435c194fb2240fc2684e9726642fce9112124084311563345796a05fa32ce8cd06289a544e9119594254db09717e674930b51229c8ab0b29d24e4cf1172bc1520a4fb58404297a4a0485c9651122748d0cd2164947d90d16a5443e866a5a2c2cc9010a91d2908ccb0217e1f4b284919e4046d92d4643344e81b234516841dc5989518a0bf4bc9313a334488af11a3089c83b8930424e901242584a89a233a464268358bf16a408911573346759927219e2ec839d21d21886295e5946852d30c0cc35c774644489519a4355724621c3acb30c32443447f0920c616ca91193dc2625c9f61f641cbb10d1f6928302759a2514939311761767d86897212440404a3235c2eccd0d12051f0bb0fe4344a8630e62cc4f8e50bb46424a722420845c80493a2ec408cd08918625c8ca4a2a50309d12e2fc668bb24c2247d8c310621c465032d62cc4a84929e112468a913e578242618af2241495124a434aa8911260aa8091f091084ae94f1ee74846492aca2ec908eb0fe2cc818af19a30c464490aa0440a93ec6193923212a02204450890812fc1094f1ee2a52d02110e27c3f8af12e3a4204a90923e81088c88c9723a4808890be1cc618448fe2ac114b315e818435034bc4649f1a224225c2489f2a41d4812d441c928fb1d22cc5c90d14f2625d9510fa2d41ee92a0617e3450109d1a28c844a5a28b1219a21a2e42116a2a23f85aa720a415501092314408911c6184a1)))
(br 46
(br 184
(k 9 25 0x2ec629426286e1d2288b317e24a4889727c3e83109a336a88d116a1842c2cd9b227240d2d08d1d28088185d8cf17e8090f12a46c5992518a548235511a22426c8b517e1843145f8d10c23650111435c7b8cf27624445d4f069b363944b89117e8f8cd0890eb45d250c25a43dc579b219a8d88ba6634487874891434494b5594344548915641221dc6c93e1164486112a18a3e82109f344114eb2b22ac59a3220223e9091909f15e6c90f14f1d6928b194235c334a292d26e6a4cc89723235c928e94344349698b1d25a48d8a115e7d9590eb0612fc2f8d724440c4647d2d468a5e17e45c6989714249447d3b1ae3025949998a2bc40ccd04897e3ec458e32021f462a1a19a19a92901116394e89235343646691a1ae3351b066a4a5650f0f70fe23e57901484364b50d92cc166a790f1c64cc5953b2d6206928b296a5651908d1653dc38cfb0a925c4b4d90bf4042fc6d86ca8a25c758629ae1524948d0cd4849b8b345c35c578975ac2fc6d855ac6394a68cd176485330d91a608a6286b85222c234cd12e2fc2a47d0bf19a7293e1b25ab3634833c9f07f25c758869a62d42782a8c22cc256a590d2763ac8b27e22e9283146ca2e5783f90d1c68d84cd0125a104718cf0fa1ae44a32112728679a21125f86792220208927cd90d733c25d2b0774bc5f8969222ec51caf40c5649996f2a22ec7191719a3649092543cc3)
(br 172
(k 8 30 0x19a6189313e17c558af19a2ec7487311f2fc33c404191342fdb12443347705234c2485151920e404c50e93ec16648a7209306922cc517e0a4228730c52ec194d30c54cc8789710e2d4a909116618c5582fc912ca1147d92d64c3b8af1a633c32849176314668e31521c817e5a9b12445107709f18a418699161343188716633c74942175314678911f64a82bc989526449090f0a2694968e516a3e821e2d565186584969225349c8598a22843e9a21420bf344508e30a12bc0e4371263345d93e1fc0e84189e0241887712e6543e88b12a0a4628191d41ac314831312847b8ab10e13e2ecb30cf12e3dc879221442cca90989ee45c42ca90a221c69895156688988f71d23147199a1065a8858d31762ac27d1f19e96845c451d249c958f72de38c8f88b16a579b21a230c988bf0ca3a551)
(br 208
(k 9 31 0x1420fb1dc50b621ac418951952cc2852504486e068ab02ec896c4598469b2166364a9101654654a1091112928ab05134c8b0bb0a41427d88b3143ed330510891dcbf0a92d43a43a88d092394908bf052618749390622847d0628cf16625422d4f0fa288971862d414a322725d86321a4649881104235c3989308922c5106a26218a8c92a25c3dcab0210240fe4492212a1481ad192fc2fd0b16a1f43648d1195a4598c31423087d87f33225c818a90fa4042ecdb1994c4728549660bb15e5096919a0cc8190b0fe20c468b336406e4492219a1f4489692fc0b6578b199e38c8582aa0213c728972623645998617630c679032024dca697528a5b4ca90b2661f42a4d94b4334d293121e5148088ba724b59108924a2ea3eaa2101284b50cd19e30ca29312da664598b525a3652109718a244468db1ca2fc6108906191253c3195e4cc5987316a25d190e44c4254e93321b2b48a906534c34d190fa2323dc45d3121a514c520e1061dc4a9071d2908718d92164dc818912422425d9691213ac3a4db12615e6989522425d0108395e36c868d320224a2ccc50c343c2ed450af3345aa7215e1b220c394e924e334c317621e2d27d88e1b24b8968e515e3b845a423dc2ecdb12a15e20cb3030c5f08e43c8914213c4b85b1661dc3986e0623e8314bb2a45a93e1035344586188b1ac1b2619d218a9b83595236c4a8494c53dc1fc5491948430cb312d4cc5a9ae0c23943f87309319a494e9216254418309661123e83e9522c62a4b52fc69)
(k 8 23 0x6c8ba94d362909812323026888c92214517e809250824b48c8309b21b2598b50bf3453908941c7d8578ee28a3f9761f4418d712e66421a9c9251d21f4c08452fc3a53108927615649a321122ed0b1128b90f28641c9c93323251c958611062fc6b9860aa4948c9811262fc4a8bb11a42c9b87312e4c4e316619a42c8784596620c8d9032321122bc3ec7726e51c819431166189b88e116254970af1765586189f1666b8b09ee112699b20e509a5f95209f22c968ab12a2c66d91f20e4fc59827cd917e5d83f8970d7365751333dc364a940427c2a435c9f1272ccf70d930cb48930698fe978250e63ac2ccb194d2bc4645d4f713e4a86c88b1660941090712a404d49392ec4e4a10a92fc13e4590715e6649294d2aa094b69d212b2d258c5a44f1a69290b29a2cc7499a62849c7f14219a4846b9031ca36c7b89317e418611522ec464910fa5a8d221a66551))))
(k 8 28 0x40ca722c8d86b20e42c618514f72165a4bb16623e75861a7633c4649c91234272844aae12a6683dc5985991f40cb498a578b512e18a548449f614e5c805b51412c7f22cc519a18a618db2d225c72829c3fa0616cb48e5216268cf10e16a4948908925420c9291a2627d88b9071311a4b95940be16cbb10635c578650d627c28a4209f0b91144a834d170ca30c598af1ae3dc8b1a44c44c4c323427c3908c8b9262d48a20952de33c8b1ee0fe8592f03d27c20c8d684484870d4975194a293316a4948c9521f644835c9388312e3dd2119e2cc859026c82d41f481224b09651ae25c7b82103a5648392b2842ec284a712e1a46b8af1522d45c8b323e0850d0508fa24a448410ca41d51)))))))
(br 58
(br 172
(br 92
(k 9 28 0x1372862de2398712f42ca8a1e19c5589127a524a78678ab15e2627193d49c9990f2624f8cf17e314698a31315d4ad8ce83b8b55d50307b29c3386d9822625583887724434467a728f81825ad0f4c4930af093a1e2bc9f10b29cfb16f07147c2489d10b50c6990e1160a13051f2dc55c40d274ac4ac33d1f16e15e29ce32b650c208871f64dd2301c4bf1864f94928613e498cd27217e5389895621c6984995e17634cfb10336c2b67d93753424c4e88b19a27c619820fa334699332ca3146c8922e636c67090a165b92b45c2e6ad8e319a33c45866a1606a8f81a8da2ea24a0e13a33cb08cea6638c41c8b88b26e61c5856369458cc125e0716946956143c2865a8922aea685349d5a430485885a06ba85f8d089d43c978db16e8f853d0325e24cb993729650cb78b709d43c43ce329aae8344aea1e56cb48db2ea08ab2a6216540d3d06091f19eba8bb16e4ccc507105b8711864eb3a13434847c9d08e2acb50da084538494851915b10f27c42cbf0524e5285072560bf58495a2e262388ba91747c2fc48a862860d4388d948427c4916a1270f619c9f16e34c678713ec2744f8a728645c608b736c5846d4541a24f86891736c124a7068976878a684b30c0fa20cdb0da4549f83892641ccf08b13a244cd067a0e43c508db0d620c314a712f45d3909127224cbf08b2dd0d)
(br 117
(k 8 27 0x22e196254518bf02d02d254254558b71269894e6088c87253448848848aea5345d9a22566c8558cd25c1564a89313e5046195e5f8a313e5949697e5d4d593d1468c8619062ac3b89323e53c6d8659161144644392a0b228c5da9a2bc2bc5d8c345c304658410c12dc168db3122bca709f23245c4094d286434498db15e1c8608ab2ea10119d21cc122e14c1dcab1762eac08b21962ca1c9861764985da9a688658d136417628c458a70d42fc5188b12636c710a72bc912741ec9995325e5044f8c319a45c9083889243c8684f85918268a7214e2dc2792f24225c6c8cd0a72fc2fc9509d2bc304ab22e12a9c88310717e534618a7232304c50b71246908c97e2a68092716e2bc47d2f22e2162168f93922e49d0f13d26649c858d21b68a8688b7364b5)
(br 97
(k 9 41 0xd10ce0d6508ab22e1ac871c64dc8c8bf0ca43c2f8d109117e3987d9a6072284770af48425632caf20c0d60e643872604aa9211065393e15e25827c871142bcb70a11063d8688fe1b23189d8d915e2785787d9424dca18e316e484538872ec2bc310a11b25181a220c719b21c4ae93d10e044868552065092e08712242c8a85b2923445d897146508c52323e82024543916e5a45195527a50c718d121cc10658723688c8d139427c9c94315632c3491620e1425d8b7146434628bf14e408a489229220210e908808c105d25c7727a2626890d0731ac5d8812842484f10b1fc104a31ca0b64587d17e314590c5272164cd01ad0313e0fe3487b1163887307e5942dc1648115665865aea3040da6094e0b23043908120c13f2fc6699645c908bb0826888c8710ae29c438cf2441ec4895e16e28c204872842ac578b73649d08a871146244fb0e31f68091928623287850a6e1f6628358a110622d0d08b2dc38c2c9021b4334cb27a1964350306310d204368a30d22bcbf08c93d43c4e8bb27e49c9c8fb394b5)
(br 102
(k 8 38 0x26210612a4592b02a1dc718cb3229984f02a1ec4186d1461fcbf0621a44b44928217e3e93d30a25c6d8f7126608290ba6a4c496103d93a4c4958a31b6262819411c42fc911030494c54905b8b28784b8913ec1564e9a216e21e47cbb3641564aa7209ca3ec296126e4c4a18fb10b1f620c988d91a25ba421172722dc62b621744f975126504c496117e1a42ac911a25241ca1a1171f612a4b89310618c4e47703489e4588b9b2388d30f621aa082ca0627ca484f9820e4af0388b24acc884b9a209a628db13e24ca885d2ca2440fa534959563484927a524b5)
(k 9 29 0x16e32c729031b623eab85b2d228c7d88098a2d26990f1224841965d8628e24acba81d12e9885d8b73641ee5d92622e39865a3221e2422dd273440d2558fa1631425d8710e61f4ba8b70c5164cf02accb21c6c8839a638c6d85196e484878d14e413a5387b19e28c558e52d252cba87d06a1742acd122a4fca497e0bf4c45d8a70e22dc508658b2304810d10b711632c6295f0f627c7187d22a33d2729e574399330d12fd3b08f9022489c89f1a233c32cd92424dc9e824a92554628591c65a84fc9f1b62447184acb532c4984f96e1ee228e520619e9887717634c2768f8f731433d0717e08733c34cdb0c61dc7b96b26212e459071f43ec43cd925433d2f0a145c40433e7b923296544499691461a5312064b48c86da1e41cc10d95042821dc4f8b7196388d308a2846c93a19e5381f86581f8db1a43dd0d14e33ca10692d42448b14643c8a85a84887e1551903498a4a81a4b50388d22447d14e5042293a232a485a8878cf176508bf14e22c4a9750fa3145910f0262485a88a9561568c8953625040fd2d0870aa2547d14e6080426d8c529a2dc6909f1062dc3d8b21423044511629c678492a29887d84aa1e3dc5589128633cd953c1572dd010fb454989170db0e427c809171f422ce309fa622548a95629c2843488b292504988c52441a4b49a618a2dc5a9b21961c45a93a1429088a82c94243c9093113a364cf49caf)))))
(br 52
(br 96
(k 7 22 0x2dac2618d71b60ee8b8bf13ea48455572e425c3f8890925395d11622a4ec98b3e103216bd8a766430c808da1174541dc871b622d0f115172998595171ae25e61ad22625a45f8871ae3dc8390127427a2ec6291b2029894921626e5b90710e224558a708b5045f9d632a404b08e516e35c5f8a49427444593b29e2752d14f24e5a85799a12d41d39)
(br 56
(k 9 24 0x276908eb2663dc3d87f065a2a4e44f85ba1a12a5d9311410d73ecaf5a432d190278f72164a90e0950b7484cd3644181b91913e5f87288b22422d2506b93a3e89f1565348190d5a4138e515e18c9284f1161344393912e2246c9220cb2744188717613a5f98616e3dc1ca40cd4a4a4c48094112a4e4af0ab1a93652d05a4af4bc9d99916e1d66c9764f41ae4f97e1412bc8693321e534728bf186244cd0af13e3e84f8fe628a784593931427cbf1b632c116c093922e448628fa16345c8fb2a2327586c99a1124e46d9221b68a89c89723286830d193941643d88b274b506595e494909331ae15e8b84387730c5354f0fa2d4a109f10e3944692309624c2f87709f2742424e849156394b70ce284364af27a31447c878af27a38c438b722a49c43d3b1f66d84e4db1b2a782424f90f1761766d96a17c2d8250ee2342acaf20e1122352f0b54349e8b713c2d44590d10d274cd0bb13a5f82349d1161542fc9324e2dc434d718a13e6c82495620c1984f4c4b9)
(br 61
(k 8 26 0x8c9b643c7190b0aa3644183312e4f4868cb04f534a48c50d63dc1ac910cb1761b65c94209f2e46c99a1764a84f97e12d1d62fc438db24229caf2320da16a3346d8ab1542d4c510e1163e8579a618cb905798a4887d92a25a5082ad2116a93850a029c8454b529a3946c8c512a13e668d319625c3f84b12415e508cd17243c5388313a25c5a8579161fc6b86d092394258bf30c2d45784898622c3192112e181314659a618a9d8e30a71865d836d694c42ec5a89f2742bceb09093e274d90eb2fc2744f8d7112284458d30552bc2ecc508b1122786d88b18c36d0d0d615636cbf2e525)
(k 9 30 0x53986488b90af21e1764e8bf36c3f86d96a126a68870c325cbb1724c4879270ee2d41089d0fe25c2249124609c498db09d29c3988b04f34c9f06d16a3144e95617e7b84f8c32840ee2249f1166c835257a722445f92a0db29c4f84118a16c3987f08e3dc4b8951242e42ec5f9751162bc9f24e3ac538469221224c44686114e2e4c50bf4342fcd30b908717e1c89130c2d4a487d11a274f70931b47286b91910638c6991521e4345f9011ee524db0c31161b45d8438bb23435d2127a2066d85c9a63dc490999222ac7d9490fa24c7592a10e14e6d8e50da2547b85798a2d48094222430c939d121e1b45a8911722ec4052110d3ac4982ed2121e9d8508d92542d4db0910c327cbf0c524e7ba721f625e6290d08b1ac3151f27a24e6d88183598a47c3e9ae0d725e0726188b2e49d0c53dc34c2ecc327a12c910910911862ec6993e1f44197e10619c30cbf10e36c838f70c349c20ceb43c2e4578f70c343c4e8eb2362acd9494530fb04f9425786b0e62726d89711624a1225596a24c18a4bd2530c36c21c9f3524645a93d1261084f8670fe2245a87327a25c57813c8736c498339861f4a717621a29ceb050a4a4f48c8db4c429c6d85793e454988538d63dca68bb0fc25e4f9b21225f89c92a24a24a358e5216454819010d74649e85929a0d6558411ee254508db0fa4e85d8926581f4458cb24236c618ab1722344e4d921620e5d82acb9122364b51611245304fa421f48693a25ccd09893e36c7d93d18a2ec658bf14e3dc3682e4891b23dc485072029c89706a4d30b927d3912635c3f89d12e4c4a1232272868142d4a72364b50b915e29c242838fb47c718bb21e10e65847cb94e452cc509e1725f8435392d44ed191893dc32c8b9b29285c8468b52bc2e49d39449cc08ca9ee394a78cd1393ec8690b2024f498a9a2723343092a1b241c9690122a4343591914e25c194b5124b7))))
(br 160
(k 9 28 0x304434c318253c75a0648468861a4e2dc35c930d124435c758c11221dc2e9276643049f1212bc890b1b2a2dc518eb2344a83e98a127244499152422dc578d712a305690c14c429242ca18c51220e62444989f04a2dd0d0ba5a4892422ac9899a2920952dccd0aa184988489a214860448468b122bcb099912627c2e92d11a25a434cd22a5a4891633149895d6a41241f4cc982494628494b56a4468950c24c4388d11640cb1243085d126164b50b518a334910912bc3356911a4c46087204f84f97e33c318bb244578a312620c229610e4de9a91162dc4a8a18e24843346291a04a27c2d85f8ab344a188d1262545b8b192d29e614cd09110d335bd103484890ae8af6a44a889164334c14e44e8aa9612ea21c8d8e527a1ae4348b8c11c646c9e8ee4dc958aba4249443435c9327a236b2a621ae33cfb10749c5a85182dc5fa9e2d93d1893346783f24e4dc43875a4224227d0b1f615627d310d7262498668bf10e35c5a8ab3051f09d1263ec678e32ea45c458c51154843ed631764f4438d3121394608bf0a1a1a6695e0a645c911d64f88d0cf30cba8d71a61ec4188b09d13e498af14f21c9385f85fa3e51883a96272a382744999e9e858c93b1223eba99a17e27cad93d4844853304ea625249e8d32864ac938cf21a858274d717e51ca48ab15e60a065c8518871562ec2e897102254658c51a23dc225011272d41461c64f8c5196405313124e48d0979724e45d8cb24c22e98855a022bc519860bb40c8b9d61252e4518bb18a47c57b021f64052d06ba2e176818b52aa6688b87ba4a2bc7d85d4843dc6696e1463442dc489560ba5d82e92e0baa785b9d6112248489ee2d44ac9398922e5ca161f628c8f8b71964bca18590ba2044a901454d9)
(br 196
(br 92
(br 40
(k 8 25 0xd32746088747c40ca71222ac268868ee2a25785fac22929388f87128c5ac9309db5a5d8e31b221a43c838d12c246c4988fa729786d886a5e8b8978db3ec2fd0b07daa25242d5270c25d4ae8e50fa1b51514f1251f69394327240c27d3b1264ac40ceb52c5d4c08b733453c6d8b71f6092458229ae3943685b9d629c0d4910718fa5d8ba8cf494334ba8cf3441ec488670a62dcbf0b728d3115d03727c9786b90e30440cab1c61266984f93b2ec27429c9133c3683e89a13e688ba96e36c28c8a82527636c278bb22519)
(k 9 27 0xaf14e28c7283309314e438499161ac4685389304a33c9d84e96a23e43869946206469b611a1766d90b0552d46c8630d628c9f1311491f4cd1693041b69391720e13c344bf09a19a22c2fc932bc8184e91a3642fca30c893a3643e9ae0fa22cb50938d927d390b521c2d5191c435c5a83093a29cc30678b522c2d8bf18624c4e99d0a48a92f25640c838fb0a6206a59271ae4f8d309f2bc27cb506b18c24a2994e1a234c57aea14e5188591f39424c11c9f22c4c42fd151f65d4db0bf3341c45a8a330c910bf10e2341ac9f1464e4609192dc08a24c3e887a2e29cdb0ce08a4f8730db2441986d8c60b42444d16a1822d4a30630d46c86945a84a5d4871ca508518929562bc498678af4c47d83acc3126358818319466b849a2a1ca45cb705b94624c41a1a13a13a13c910a724c5b9150a321614c2d8450420d50d09a24a5a83b95e5f852cb712642c618ab1f647c989160b521ca685b16e55c5350d22a1d64987118216a40ca30a343c584a10cf14214238a6216a2849111f0450c68684351f40c6093a2764c4e336c1245a8a3334090a30a343c8f8d307735c27cb599e2ec3688789e24eaa867a7e0d328c93a5620e35c818c60d6544d113f24e4545790714247c6bb2220642c7d90745c286818c31f624c1b4278d14c4232539821b25189895e19e8a85da0e22e6b8959071ae75a5e29e1a29889343441c8f8e312613a054ce84224aa48609315d42d51515e20e5589298613420c1463050b1c64549f15e1a88f8bb1c621e8a80929e2ace509f4340d4cf2fc1ec275651d6054a484d0552bc2386307e224184a102539443c9107295e248819252d4434d31032ac33c50903126206538d324a2ec3ece314c18ca308fa1e59468a3211743c689826d805531092216b294933439))
(k 9 36 0x5fa3e45c2452712e1c9a228485a026d4a895521a4546b9952622042043e8d1286724d09b530a404aa8538aa2d42895d33a594509821824a89ca9a4842556107baca6845a95116e2bc6b9612426549888149429268b521c425a9c8438e2484cd0915a420581032c318fb14e1f4a690325a4f8a10da114868a30e48a951242584b48d73022dcd49952621c44a85236a1423e90f20647c5f96529e4e4d495723e0248189327636c5d8f71469c96912516c24a28c728db0e4a125a454910908d130c5a96529e6a5610c31a2c08285251161f44849f2c228caf16e126244512160092854d04892e22cca92d0ee24c4f8a323e388869153226b83e83912428432c49ca11f4969152d2408154af2342049d8c32aa284292809d119647c518db49c9596528653c9698225447cd89812ea5a4a48968f721e524618091829c94d0954844688b922669120951b6594289151863ec92a92344254a719e484308290a3244b086897e24c644a12d21c45a8b73021089d02767596314e53c7bba2604989152446b8a30e22dc02a30cc085f9962dc8114e2d45d838b3a065922534812b6ae8908395a4b287ba4a5849d18107d35c8f8930b53ac988b71461087589d25430c32cb512a5d4a69390422ec538810aa048388d11440844f8392bc1046889210220268b2a16a13a30d311152624085130430c318e50fa12e608a323e18242cc09263025588a93e156a784d04f2445b88f9761444a9128c8186d69424642787f0820243d86113a1243ec8120616a458d10c311647c284b70a12d42487b90213e658618d6345810af24c4b8c09120e65584e9d62343dc2bc8b9421ac819221225186792a1225d846cfb22e43c81891334d9))
(br 64
(k 8 23 0x92554698e35245b829c358c509d09d16c7d22a8c85a93b2242d5270d113458c770a496a2484647d3041762a9426186185393e1261f4c125e5a44a83e9462ac5b8449422764e9ae0b51f45094d2425a45d4d113a10d525bd16e1c443cc133285828c7d17e16a448a113a4ec688bb2163045ba9e14d464524c125a2928690b30245448829c7d3142449519130268848ad217e21c4a81aaea5346093a06a908b73ac4ec1764ea0643c7b9150c34f4678930f735c47c40cd722ea488a8d71ee93a061246895d1f645c9087136a7149e9153620a5691192543047598a0c517527c350ba48827cc51462747b88b97e1346887249450a6212a10f524518971262dc699822744899a16a0aa558971962dc15435d216042ac6b0b53dc4a8a318a2aa6682d455544d9)
(br 208
(br 40
(k 8 26 0xd48c08c090353d25175454b188aac25c85ca76404908c0a622623094655c8a89322e614729611151848793327a094b286d0b92751905d9152e47592d262604910db49c072484c096a2685c8d713a5842c92d2024845d931196aa893826972534c092113a6682baa88cd09a2ecb90fa5842ed310724042e4892426c43091a12d224950a30932d44689119a254c502988793a4f85c8b722c2a86ba2e4b42e4b522a4042e51924213140c9c88939a614cd0c26c88c8bb202334c1)
(k 9 28 0x334908eb0c224c5382d1229291f2722424ed070564ac8d9171691754ed0d09da7249890a5e21a668b4866a72b18485075344ecfb12513b4e50f11f2722aa9294d2d224441d6549c21ab4a2a176455610868bf4e4a58cd27a644c092f53c49c9c9a90552d28684d14f18c53d913024f4454a3284b90cd544809310cf15e10f284c08979724f88307725c40c8d05c93e4e85caea1844c48b09f334604b50d326e1263b8579c633c3286112e2ed21061a62518579211a6234519ee23e38cad8d719a46c8b96e1462ea578b5092534b0939404274488ba99a4a9b230404f8872d4628d302a248710b51b65193308b13e8b86da2a0c249849a5e30c5b90f2e43685c9b225c1882a8b2092608954640c509a36c438a1404910678bb40c8791f0a349d252e4de8819d658c5d50166440d3d0579422e830dbd1d655417b220938eb65c5da4a6c44955109a2d496850a02272a685d2242482de5090722a4b45f8211961345d99d29a17551392224c88b21972c292bb237a909950bb067206939171753ac4ed5115e3944e5630a7176142b18bf1d62a87593a172908a190d1f68aad232a608584b497521a1843e8aa314206a79172d2484368db1ae1769d8ce93e4542250f21a0a718c8304fa76498609253acb946409f45c868591b65752d2422724695112e1225589d0c22425c99a048a4a5d4498a32e4628928c60841896509a32c6685d092988438af2721fc6b818cb91563146987f12e26232c628eb15e25cbb0af09f2448c8651742e4b54bc1725aa4227427c7d9461562d4f712105d4c4cd10f06340c4f077134186878f715e1842492b236534499391c647d5536439))
(k 8 24 0x29a4892d524368a72025444998a0411c4a68390da4e8b70aa2ba9892102d55113a40c412924bc909a90cb4c45d8418aa6c85aa4e0fa9c8c09312326d84e91a1844a83658116a68846cd934a614c09513344c49c8aeaa2332a689ca9221a57468aea2ea4c53b19a4f4c28cc9196044c42109da32d48a88921a29389b93f0eb29c5b91710e13953d0f14949c6c8a8a5e28c28c67a0e24e7d84bc270842fc978db10eaa8a48db27a2746ca76292604d110718a1f49d8214642fc518fb14943d314944643e8b5454b915107d464c1)))))))
(br 64
(br 97
(br 116
(k 7 30 0x10d25a2dc699425cc9594728a224b185d99e3ac59867a4e28c46a2a4c4224cd1153642852506794e8d827d0746414e9793f40c284558cd055364554a72628b85389e0cb3046c8fe1842243ecb70bb41c678a731441c6790d35c19c278bb13f14c2e87b21a35c558a324427c338b712e28cbf)
(br 108
(k 7 31 0x879731122348b9a92b61dcba99d13e2ea8ca423149684e855494a284b92224eac8a189e4bc5d8ab09d29c494b18e322e504ac95b26e61ca888b25a244558772ea524cd10f46c43d150d34ac4aca31ae09756cc193b25e514a592728e554a492b27a13d484b1a1e454a88d30b546c494cf09d19c5192d09d29c45cd13ec2428b8558972768c84f0893ac3282e98a14e338a31253349792b19e56503)
(k 9 29 0xb1866a8635c3394525641c75829d2103593a13a6681d9429292b1f640c3390b32c2847703d98a488e50b74ec8b84e97e0bf275570ca0ba8a822982184554878bb15628c5a97e1346b8d30f62ec859d68393a3344580d32c468a34848d917092b1281893aa213e3b8398cd16a50828569124142b485fa768685090b1742dc558bf31431281892996a08669821826449e8872ae1346899914e544651691828a9120d629c4f92122a4bc1746722e13a42c818452fc32a6222a4bc5f8a14b424e9890f10e2ecab93d3020543b85d1ca2ae8b82753117e29c5d8cd1a41c52d26621aa88650c10c11651502768593a13a8795b22e545310da4b48a8650ba1482562c9152743698a0bf2746291521e4885f90f0fa3349e8438d24b4c48c52a21c88a92d19a18a8695121e2485b85f8d24ec519152a255c819a927a5a82cc1a81a97e2165a8a70b54dc2d4bb19e2621c9152743b8fb0ba125215645341dc3f87190e25a8198225a978cb24a24a454a10a896a7243f872115284cf0979824684f044aa233ccd0cd1342d4610bb1564545992528e4dc9388709f22427d0f07329c4bcd73142d4bf04d25e22a438bf19a41c3d85d15628c5d9221160d23345f96621e83881aea5b4859590b53053d043c89544e49a2a48878d71a622ca38b316e0bf43c27c6ba6e4bc8b90713b38c55862a2a2ec690b33042fca314e18a1a42785d14e28c60a5a03f92e5a8cf0b527c2d4bb14629c2cc449821464e8ce8a316a35c6340c20e8a8538a32242798117e33c858911dc2d40e8350aa1142785d0ca4cc4b8e31122ac4f8c532c0e2494bf22a34c5d8a30ee13a3f84ea5e33c40ca709e1243285d1341ca4e843c9d1566584d14638c5d8b70cb29c274612921f43287734519)))
(br 117
(k 9 26 0x17e2ec6994912a54c548d20bf1a5330664f4434504d73142ec7b0e92422a65f94e1663a48d10707b47d1914908735228e5f88b47c47c9faae14e5985f8b6232b7853a4e8588392d09e55c2ec874bc4849288f9a22cc484a70fc4842742d8a908a5f92718a2e68b8b31fc2d4484bb25c29c544928a72165f8b312e8185a88397e34c8fa2a19622c29d1f24a24a5d899b4206a368650871768b84491a24417e4e92a0bb4647d08f92f20e224bf045931464449821244643922e13b2b628d192ec879a21822fcac93133409d14e8f94d20e43c2e865564c4aa206686e60a920ca74847c8b93a35c87869069494a486512a684544a711a3a4b303d86a6846585f8fa2443495213a1a28c96a0372fc5d8b54549f09f21e4949b92b27a4bc448a312d2ec49cb50cd13a32c90a061966b8e91521944691b22a50c698c536423417ea095922e1849888906155c4953b21e4e88b8cb0ba4a89298929c314e907718a42c4b46296941c55d0f27a6082755713332ca915b22e50cc090725a8a83490d2160fc518a72d432c598d713a314669b25b82ecc1071334a48891d22a46c8d10ca2d48a8c513322e5b92f04f91f2cc6994710e43c4b93d42c304314ab16e43c5a93f09f2ec2d4cb08734418a4392f1962dd2d08b13a90a0e13e31227d1f21e344c092129c93)
(br 107
(k 9 34 0x1f49f3122fc9d0921fc8b97d07f13a5b88b12e23e5387b9962d2468bea5e13ad480b4c128c314910c52545043149f22e22c55891196235490c533d0d09d0b71ee8a9172cc0d286a4a2a2322274a89151128696a05598a2cd0d1822d42d4b722e8d93d2420c5292869232a2254448a324e2345b91b19e21a5a93127a484cd0a716a1a4ae94f0c65f59909e94e5045f93f2aa46c9288b22e1825b8cb19e134558910c27489d806e2e85589a1c4a098a4544684598218a4985f94602a7481a96e116328892aa2d50d2a4524a108b897aaeb495122a4ecc489714629c624b509f19ea48549967d82f8ab11f2dcd488b1173342a4cb0c548c5b45f88b1461525ba422aa4552711553c2a4b5045982a48a494211f5a4a49211462d45fa4a18a24c24d154ec2765245aa1a10e92aa204d2ac54cb716b33c6087b93e18c97a32838196559f622a629b209f2825f8490b21a4488a71821743289511a3a46696929219a498a30cf2243a48c8c2112a88498a913e6c89e84f99e5085f9a61b22249e955142658364538950a228c4f9b107b224cf0371849f8a922e13e5f8a09961b2504a488921c0849d182554cd96a15213e1acbf12a5c4609511123648c8d30f628427ca727a14e2a45f87113a3642111a13e6584d0c115229c4a926628464b50ae29c658d30661a4cd95111a16a668c118d03)
(br 102
(k 9 33 0x10b1252fc9d12a434418a116e9284f2565b4a086b1c622c6987b0cf12322e46c908fb23e929452ec2fca31252762fd0d0717246c4951212e228cb507124c890b70e2254b3083a4a434818a12ac1f63892702a2441c92b1c65d45094d13e1084aa5a13e24a5087d0bb0e5625211461349684516a2cc5589221616e9289128240c4a8cf4f412133c4ccb70713dca785352d40c58cbf28243c8681547117e2dc9389f45c0551c5212aa4344f9910fac48969a22421c93a0140a8e50922445a9755641565344684a96e2c89293e24449843493903216614acad216e968211262b224cbf09f22469083a4a5345f8953021f5750712d421e92ae20e2a098a29a16916a4cc7d92b23628d250bf3942692d18a44893156a881762a845156b4892889314518b30c24b45f8b51222e86293324651c9f92f16602dc9d13ec88495644a83939220e68a3e46c645172e24dca18e5282614156b488b0e22ec5987d1a253ca08931464b49d89d96e254a8a1a0c49e98204213e45d2503dd0d314c114648c1468191a1553152723612a0fe348d10aa1b45a8a324a12a448912fc438868b333c4b827c6895927621c4592323612cc107225c6792712228c5a88d724494558c21174954d089182495071253ec13e62a1e18a2688390f25e66d3d312a483dc4fcb5116544a093b1f650d2510f25c1542ccb52ec518284cf1468d82caea21e6882cd0f32c50d0b13d24c2ec890bb23421e9296e08a2752d1222421c45592a21e22c308731762444e91f0bb40c4a88d1263ec8598a6c84f85588191a3047d90f12225cac943146a4845949092678bf16e24cc4a6213e234c2887072134308930b34ac3dd2511f32c494a11254f427c8923633c42d2110b1665f83f87d266608229460aa4b85d9f622e4cc6593729e0c47d8bf09a394628c125a494b704a98a4ec2688b1225a44b8a127a23507089434e9)
(k 8 33 0xb332c459690fe4543887710613e6982449f2cc5aca7141134aa8e33144b8679121665186127a28a5b827cc53642a8489a208b3055103159112e2dc9295227e608969a25584b8629224a84489122a0a3191534c49550fa968c1564494a90e24e83e8d31c618caa92f1f63a42686127a5a4928951b21823944589113734c65ce315209aa49550fa6288f8f73123a4a490f152658d227e1349e8971463646985999e3448d06a4cb2dc4a8b319e908274bf1d21d25d81b4e923e454868bb21e3dca0865ce945c14cbf03e93e3d83493a06529c35314194a6b3a21e2ed890f719e2fc49ccb3420f42c85509a194a3a4a1492fca309d1840d24ea7a13e3ec8b8e910625c8a8b327a13a5f9562924a811911f2ac3524e3949d22eba8bb1261944a8b3292494d10879522ea621f620e698b31a240c8792115932c1f5252844546c8c529a10e92892a9222a4843e89718c32d510cb5541a4c11c6344b5)))))
(br 160
(br 134
(k 8 25 0x1ae40c8d92b28e38c6894520e24a6ba7e65c688bb20e13ca494f13a38c81a5e1d635c9b94f1c634c4589317625c7f11528c2ec6b8eb1668f8519312dc1526b99e1525249c8eb1722745995e1d64dc4b8b319633c224d70921f433c498211764cc8a8c10925c860a8a2a29c89c92213a3ac978cb19e6881a5694c43445d115524db0c115e5b4928710a92749c86d28a344f7083a06524454a31a2618ce81096930444860ac22a45188a8923dc2e925272755ad1150d26049c86d28a3149506d1ae30ce9)
(k 9 36 0x11f0da514b912219e30d7507738c4bc9f9573ec918cd0ba152a58db1461f42a4cb08b9b25d89508b97225c4a8a31966b8498ab22e8d93d0b90cd364ab8e30ce1fc398e512e2ec518951963ac618d72dc40caf0cd2cc186b28e221636461312206206286859b2112e487d92a0d2364610351729e8b98973ac2bc7595222e392859a2908684af05572430a0e097ac23941c8425a42c86c835a064f4858590721046d9a91965a4688b31561a89390e1211f638c579170d221c72aea548b6a0e28c4493a54427c30c5d842244a489519e2cc525a919662833457aea764d49b1312262748490cd1c4a289e9ae1226888927241c439ee17633433cb90b30b323e1f4b92f651c718f749c19a81a4213d47cb718a29e1ee8184fa3e38cb4a2e206748579613ec46c8b85ca0ea485d91b22e13a5c9692923153110718a1ae8d91730c5ec9092f2862428b87d0fb314a8859ad22245a5371c628d6306ba0622e5d84f99a51c30cc52362dceb10317638c678f70921642296328636c5994909f31435ca93024c49187d1315d4748e51f6658668b9262524d14943dc5c93d2fa584cc83488b714518729520422487b8e2274c49822c21b698893b0a53c36d1f1491dc308b08d229630ce32d20b93ec8903531435c710a317283841d0b4bc152c4a421669e87d87126242c951612161962ec619f652c9093d0e22e87d8c336a4bc5185490b4c45b84aac24f4d9083a9260833caf10e41c33d2730a124d483e9ae1c4c094527a314f74540b73126b93947cb194f25e42c4fd2714518a8b8749860eb4fc6d15d0db5844494f2623ac6187145433c630a92625d8618b3292224549a20e30d736d612bc4e4550a927501))
(br 184
(br 117
(k 6 16 0x1013647484598230c9790f2421891a5250c51f45a5811251d2488578fa3a45da3e4bc92892a1e20644860a1646c25eb08e94549595204a9128690312b3151710d1829c84951721625ccd13910f494d1)
(k 9 32 0x18118520643c4cd3d26e6691f21a45c6793325e38c7295b2364ac449862ec4a86c86a1c6668bab026259515152450d3918153c2728698126638c658b329242c26e50c89256604a495130c2c8951f448819aa493f53c3066692f16629d0f10d30c47d950cd4843351b1494ec18958c909128b82ea2c90d284910cf117334e911718343c9b8e91224bc8f9f6030d812b65949198758d8927a1842c9a9122cc8334891761869995123656c4dd0d27621ea48e92de2b68b91f5a44848690f4e52514f33e51cb795d2a233c5b93330218686886a722928f9690cd30652c97a1e0b74353b216364c50879b21b27193d26e21a7488695648c958f712147ca78b31225241b4c55b446c4ed0f2a45843a4cf07d5d4c0969181364308631765ac978a702bcb78a3525632424f45b93f21e4bcc317527e4bc8bb620d92d618c97a9e604950c527633c8796912e0d50d07d1d2c489d1ee8a84347193d2564dc5b98621e9d88aa9e6087488b98229e161454a91763044bc6098607d53d490c128caf0da22eae89d29a0a9535810e9152534c095d3641d229e8f8d91764f42c861146274af16531245c4b8d90d2534a91ee1746086d2665756d0748d20fa6086d14262a0213e4346054b19aa28314cf16614925648d7527a46c8f96925e624998b31d28a86595619e4e85a4c534c40cc311545c65cb709d2924bcc48631d22550d07d26630c4e81b96e266b49391422a49f98208b4346ca8a22a22422cb79523dc3a5330619d2a482e9b24f41546247d2ba544ce83e9824cc53d6114765447c8b9330ba5845981ba46b18a78824f43048914f37e22d3b06d30ca6ad64bc4548b92f26622e818c605d246454cc95252c9e8d929a19e2cc5b8c13a44cd2f18a9f8578c3062184ce8c513a154a689a23e3054509d27a454174d96050110322e669ae04499a8790d1663043e8910cd4e4b694512647c858a91b2404d1))
(br 52
(br 93
(k 8 23 0x2ba21e9d8879171562dd2523627a8a92f1c630d8b27a2545093f1a622c728c115231666a0e12a4556d1211d6858908cd0c2314b48c351449440d1706e19c998a728a2a49d8b71c64556313d23e6c8b1925115364cc93d3ec3ec509251b24ed39066855a5e43d611f64f44aa9e20641c8796d2162544553b26e51497a921213ac8b89ca5e242524a188b30c30d3b1494f50109ca4a404879212ba29ca29ee08f94e25c47d0f36c2e85398a50c3ac578a72cc51c8b89714e484e31694f438cc309732c2a4fb12f14e2a48a8972426c8298cb18213e3ac60a1e30c9e8d610f53ca295d24a7b8508a92dc152b087125531)
(br 159
(k 9 30 0x20e40c6195d28e45c43ce313a46d693623ec858a916920e38c669911d627c93a5e25e2e493083a5e8a8c106ba5e53d990b698a49c8b8e352c06ba9692ad2c08b090f21a1c69794f62422a6194f1ae40c4b88b1d64ec668b93a422422eb296f0cd41cad903314498b312751c4a92f1829c8879b220e47c6b96d12653c6c82cd2543c7da7a2065a49b8b727a272878e318246c499b613a2c26c92520e24acc8a93226c4388250c27141c4cb0fa6240fa10a2a0ca174559121b2748928b6a4e19ab089304f6048a9750cb2a4a293b0a96c4308439a63ac1b24e98622a3e85b4cd3a5a90af1d2184838b31964f4051690cd365391250af19a449ca13e3ec334d92541a67d96920e3340288b24a274c48999ca4e4a14842ac609811227b822cc50e315e618cb08b25422ca10c325c3aca90c3454868549f609f58460999312124978af29e36c314e92e427430ce318a3a525024ad225c6109735222a748fa13a0ba5487498a488548db22a3646194b16e4bc8d8ca8fb434315251d26b8599ee9888a86589898249ca79521847d87598a244369451153642a8584a92745085087499690849ca293b1d64f5612421f4658fb2cc35c62b021176245b91216d2bc3ac911829c82a4b71d2284488c54cd01)
(br 49
(k 7 24 0x369721726c88a93e27415e658911d60fc3891b12e274b31ca1ae998d309713e2cc458af1ca608598d33ec4b84921e084c10e23ec5c86994e22c2e44d0d62247185993a48438cd91ca0fd170c21722843582e44e8a619c388439820a129c3588b1b27482a6186586c95e6685990d0e32e4a3871a661fc6585393d19aa482a9d24e4244279b510e124338971665484e9ee19630c998e902a2682c8a1224224e50cd185250af19a34c95)
(br 27
(k 9 29 0x18a18a0d64e83f986c08488ba302728619156642789f08193324e34ca136c314f70db4bc6058901286d8eb32d8110e41ca490b22a548455814844c4e90e90652a42aa02091494cd047c7db0224caf1ee49c278d719a1ee5b8a71d2448c087122a174e680d25e1847492119a154329b22ba10e36c2746196f28e45cb2a4a2248590f1b227a6289299ac08e90ca5c93918227a2ba35c3e85d2663ec09448a4a65854a620ee6184e8e2196448658c33a41b64e88910e4841ac972e42563dd2533432c4f4cd18627c8b10b1f632c6185c8af13a27c553641722a82ad25335391031b23a427cb90ee19c4f5490a14e46d91516432c1556d1392449885b9523ac4e8d940429e57499a2a292224c306d8f70d68a89d4c4878eb09d2e4cc969272334459821522d230ca49030b26586b97213a6084ea022242dcf70b74844845c9b224e30c9107ba0274939194484485392d24c461890a1672824e7488727c58c8195e166a793b1d643435861a0e47c87852c749165b8359ae16e2ac6b9ee1222d24e8d91642627492f06b434930911566698acb85d4a90578b08492dca90d72e438a2a04a5983f8871421ae5c93a18422a59a7a02a6087594915e484a794b13a4f45087140427443d1530c13a3dc252241cc128613a4172548e936443ccd0d30b329d0312514e184618d91a645c098db115074910914e44198234c9090d21e42c9e8cb0d629c494912661847588798625c1888799a2746c8b920e2a81ac8397234c4887f0b92748b0cd13a21e42c8aad22dc6c90706b2e4748b22021b64e857a4242c9e86d8e22425c8870db524174c31123dc404e90b71526c87b8b34e4364389223282624fa2e4ccb08c31964dc49ca728e1d68f8d730224e9e8a49ee22a2c9692721493dc61a4a2065a4cd0cd43c2ad070f7434c51032d2186a48b4a4215e485313956b)
(k 9 28 0x13d182262629151151f4388609522165b86b881a62748304578a9525011693ac22c4f4c512e42cc310118a7188f8c21b64c4538c33524f4628f72024e85b99a11524499895312514b48970b72a49e8cd21eb085484ea2a3a5210458af314669b216935c6284e95e12a5488590122a314b30b309f3149e93332a5154909f14b314c307113a364cd0fac08608a10c5244398610952bc4ac932c2394328d92423353903148b14e6191f25e14e2847f10713c22cd307295e244698b3272604878ee15e2cc22ceb24c2cc3b9ee08b314579ae1d60c25796e2244b8598911ae34c6298125e1963b8f7274154929311d65248a8e51a66d834c771b621c418a128a1f68a9170af22c5a46594e15e3e89108b1ee2747d9212cc32c8a93328a729492a40c55747b92712238cab24225c3285521e08b3a47b96e2bcd913404245c30c6ca1e53c44999322624e2ad61f447d1513a30c6684a154978410fa3a43b8930da13ce288941c12514c2132219c8a87116424247c97893152334211a6858ae9f624a868268d318657c8a94f15e6b427d0f24a43497835c26a066d8fb0fa0ca279c54c44c4654d921a5945952535a34c3e88901432a364908251a62d66184f25e3346d93d1951c4b28420aa9282a0a613d0ee108aa594448d90920250845793d45414d4d04e8423647138a1a913d5a4551643e80425b8671540560406b4c4248424bc669c50b2434cc9690e61b4c513d15d5a4c113d09a2a4a68cd25e3a4609650e910e2bc6d89727a494b287199ab5889524134908894e4b9)))))
(br 196
(br 40
(k 8 36 0x32ce924a22c4950f1ae46c8b8d32bd312da21c26292a421ae4943689501410867922514a92ba16e7594d09d0aa534890892ec105510e21841c4449072c26686a4a92c238c868950e2334a89661f43349386128a0e42687d2ca4c45990d3442a41c8921129c892834ca889f36d151d21653ec759453344c436c9d09a8181528a8912ba40c4d19a8788391f2245459d0bd90f1229280a1252744586b2ca22a108930823a454a1a103544109171a22454b1252ca9c97222a30255c24822a8a43c489723dc14e8a996254598a31392ec688615245944546ba9260845cc11173a44ea022421849c88b13a24c688cb09f334818b7202544d9)
(br 28
(k 8 29 0x1ca989d5276094a795d1d62ecb6a022ac9289299a28c3946d01b9ca50c6b93108a2cc51892049594210b91f40970844997228d4914918259486a722ca334908cb1ca28cfb02129c2e4b292216d43406e6194f0af49c6b95d17630451a023946681acbb0e619c938a314e272228b327635c10a4a2a2988299222e4b29420a1154ba92119a6c86d851966334b2866976364244c309e454108650da3081553b1ee194608e324a43c6695119e284272202608aa448a89ca364494613444541f455091364249b11014e42454524a2ba3289c9ca142448451345a48a8989251421cc4b8a70fe1b4438d70b95a47589136ca88cb182104668611463dc908d92744049289d28a574758b90cb0cb36c6b9f61662bca704d3643ec9307da2a4c4a780504a2243ecd91ca5249299e0bb04d4c5150d75744e94d24a202448194fb2cc6cb2e0210925c8aea0227cb58e545c2cc988251d6114329a21a2114c11011b4a9)
(k 9 29 0x10d10d3a44d19a2ec608f74c4839651c60741551528a3ac518e512a1721865089519a3a412a9209d4944a8f7146524a886a09a27c869031962bca88a312a3286d0328cf21e928971264542788702a1142ca669d2514368e21255a4d1036d1509d3ecb786ba3e56c278839d25c84ea0628c7b8cd0da4885ca72484308618b92922dc2750f20635ca78a13641f4a492f24e53c5d9390926045186d2da4c4329150a11763649c92a274308eb0e248468a0228a1763043186b1f441c911a2594498b71b209a24c5b8c121a53c689724944e9520cf5241280a99a4842ac8922e43c124c3125091054b91234541720aa1a0cd2e42100a9729c828415344484d90a10c3055011311564546c9012542e40a8d91ca4e8618d1116202248b9042608ae8ab08a344418a71ca2620a80a8da084a9059952574688bb1b2082448ab14619a6586894e1123886890d2e42e5390eb1ae3345c88b3049305509a5146889522a544b48491392e46c821202202608a10a94c41046688913f404e90a113a30866939394b704906d4c4b68bb1ca092a28212a25a42f9490aa116608a119a4e4334d10c11c424a8f94903050d47c5daa24ac29cfb26214e268e30414542497227224a6696d2d2084610819724882ca60a2e2dc678a124a29c4044d112184e936c09)))
(br 208
(br 40
(k 8 30 0x1d2584cf1723a55d5943ad511ae614b68310aa334a699d65ce485c8a903409a749151f42e5d90e933a908610ae88a97232c068c54c4575213644853304d2241166c8b92364cc449c90fa485810e943429a2e46d89d22a9890f20e6d4c293d21a6b4748890e2394309652666c4b092166415e46c598b719e3dc869d241c8789d2c26649086689d21a3ec9d93d605250ae922808749821161346c9451824044aa7229e4e436cb90a724c2e47d182126998678cb3ec3089291236463039a548db15e8aac23642e4a892118a365990b91c4608951121f4d8861272334bb)
(k 9 32 0x748bb1d61225c8fa3349e89d18a29a3a49c8cd2bc2ec5c8c5152ce886901304b289c8bb0c12e43e9860b90dc2c85d28a35c48848a721b4fb0858cf1663147d1f60c4a28912d21d26189d13417209f33c6b9862a4ae94f65c32a2e8cd0927d85489a266314e30cf194d90e92723086c8268bb4e44344b9d2172b486d1522723282aa422627289d29c1b65c84c4b9131244658f72425d87d0ba194248e50593a4268cb8c21ee9da4a1152e420613a8397222a5789514629c22a909521f42a44546d97242c8190f196124a2965584630c224aa88b49213341353918a22a6087483ea728086b440cc529e4044f8cd1ee35c4a99d3a5310720c30b93ec5790f1ee29c308c6254d916e1224e42a8931a52ba4f48a97213e2e4390c21b45445910d28c808116629d235d3105522a4ac970db2626684f4b948421a29ce91271155b47588b19a5c8e30c2b484856924a40c9893a32a48c2e8a30ca32c71806a9e24c9988184d22a194a70c26c85c8491d61ac6b9212d23642c8718ba1b4a91152726089541c2e86bb1e43c8595b12a674819651ee2749183e9b6152658610af54460853a722726689309d40419e5ca420cf2e457a620b94bc8790115e3dc2e9b2318d885c93a1f47d8950c2314609510b94e4305010a19864ec809422a2a78cd0714c4b308a81bad25c921202304a89312721840a64f8a926e63cad97b1ee184718773643a4cd12a5bb2e0b71ae2bc5394f10f48c62854a3e46c069153649998521a4949e8cea023b2a88bab9203a488b6ad21f4d8b02101262628551310654848a93d16622a6d9721222e4390c21866c4368e524a28c668f727a36ca10af2c24e8458a71865b4b19b10c2365690af19a4a88a88a9d65486c827d632e44a8e51ee2c254a8a304bb0841ee9d8819251652ec5cb2e35c2e56329e5b42750d0a1404335450b913489))
(k 7 26 0x44833c6988f99a5c85c98a3dc3f8a3059245250ba0db19a92a7224a6889511f484334d90a4a76664a78eb1ae244a290d36a274b295219a8589e89d2a242c9e90d2921a8b30aaba9b10eb1ee52c559210725246b8a34945945d0b913a5d8611a93442e4210d12543e8c50d4917364cd05794918ad489219a388e54c42e44c46c8b91ee28c225516a44e8e5302244908bb45435ca48c54044e4c1))))))))))
(br 160
(br 70
(br 128
(br 138
(k 7 22 0x1f62dc5985b8af1660cb3ed1f20e45c2152f0db34c5187184f9762bc698fa3dca90d70a92ec951331640d48b93a020ad22989136c979131ee28c598592fa4f4369992f24e8e21b2308a298521a634be95d1d636c4d8a316e1524e8ad27a54c4a91732a4c8938db2f65f4ae95328e2dc868930b312a6b87127a26c5d93133c2b46c98628a5a4c5)
(k 9 34 0x1c45493323e4e48b8d917619a14d5d07499a168ae8a9194568590691c4bc94906a114cd0bb184938d70821f49886b9522bc2e8850b2534b6b2a15a4489e8ea152488548956d42a4d10ae96e344568cb05a2bcb68912641a49d06695d614224b715e1d45502ac5b99d16630b2a164549b51321557d11f1ae3acb194f27633c3089905a2ec9895d0fa4e4a48890ea34448a1a30c50c26c3197913e244b88d11460ca4485d9b22bc246a691b524cd05b8cb176a69522621a88da7a1961a25b91f1d24286c90325e28ca894b13e3a46988920e1149e8cb0ea5686a55d1a22b4578c331a4c866a4e29a3444fc8b8d1214bc91f5b41f645c6899a3644c8a915a2bc9392a2ba2ba688a910a368578b7176574228950ea2247495118686aca18516417622c6186d1d638827c5999a26c6b91b2d23acb716d16426c758cd17648d3114609319a9c9220d21c82744ecb693e44c958d2184488a33655d33230abc88b88ba4642c164850ba49ca391f52415e30d1316645c5d8b7352664518cf12a4c4bc92f2923dd0d31426447c6cc9b93b44c32c6da6222e9789510e4ac8385b8979962b44389530612cbea4e42c67865a96548d30b7334a88b484a99a1865689922411f36cd305922c45d632069c8898d12d61a4449372a234c619331b633c9592f2728685589f17635c2e88b96e51c4d8392f26284c8932d62449f8db20641cb890d0bb3444b84c9127b80e65ba2e32c438759a226ca88014b7264698c318a33cd0897927152be85599a1525f49f14740c22d4b2d615a9585b9173dc2ec9536545))
(br 134
(br 98
(k 7 27 0x1070988d724c5c8a29560772bd474bc4e88b91608b35c57a2608ba2649a3e08f4bc6b89615641d6b057a8e5ac7289d1962446089b3dc22423eb49131a48109f12f5e523089a2e1027b9661ca22c5999e2627586b26246cb48d726e38c1286d0eb14c3fa260e4cc9791764cc2149287135a7b8999020da1263591208b44cfb125073304388cb0623945d88115e2285151330c06d304691ca3dc5d2dc48c5b48928c0c26b8af08a4c495)
(br 74
(k 4 8 0x6091308a2fa3e84543e9824c84c99e22c30875)
(br 96
(k 9 41 0x2c6cc9452f22a4988f7454088d1594de99d1315f409f36c6b8f74543f8eb1442a43529a574b68268fa204388d48da04a07b2764494b22e4c4224eb1ae4bc28a8a30c818af2922145505d9721c804a4f8bb13a154598a20e44505d8f723e2bcd696d29a1295d22e8986189222a44c990f70a95944e87d1022642295101466455d796542dc2bc2dc891766d8710a2204248b30722a435c6b13230c35c8b87d15e654618810721244ca263285e51513a0e40886d0e2664be8d135a1ad454a799d00a1b4b92c20721a8a28fa534b682dc54a8a124598af1326f44e999194ae82884906ada88a88a655c509d8c314544c7b8eb2244c8d75c42bc7b89b39421645c918db1c62ec38aca5742a9510921ae3ac5c8abb6a534be9bd2da1f45791225e7289932a27872898a2a5181651fcd71a25486b9496546d8e514b0d7515690ab0d2448a2a9a28c344f70cc952d8834ae233a2a4714051d62bcd88852d2664a18d11ca4c83dc5c4af1aeca94d1f43683eaa235222442afa00557915e4483ea3e5c4b08b308a6b41893100a6646883510a394beb5252455042889952a29690aa28cca9495b45d06b91347c9591b22e2bc51a7223e5142e52b0b946c8b85c93a04a5b5650251145151511528c72b0a08b2142a8e51867482f228d711861c4be9432c2152b294f0b718698a2a2ae898eb33a2cad8989032a62b494d131014a88e92da4e5c9)
(br 104
(k 7 27 0x24a3dc7195d1b60e4559892723acb697928a5442c8b309633c3a85f13630c5a4550f716e44c0823690a7141087129a6b44996d26630c988b29514ec2146d8b3176ab85ba721b67583a903072224a389329aca891aba07bb5219eb28ab13e2ec4129a23e4ec97a4a4e4a5a8a2d219ec2939484b90a916e6585b8eb0ba4c8619ca0853dc6d8e30fe10a5484f99628c9c8b318639491)
(k 9 31 0x2ad251162244184588135ccc8348929124bd690d733c0dd172da1023acb308a3ec19e928852dabc8a30cf2ec98827e28cb711644c46c51a3e3a4978f735c1f68992f2423dc4595e1f42bcf720e454b735c418652160b4b694512629829a661264588f0ab2cc4cceb06b9563e996024a62578a31373acbb07f1ee728578f70fb2cc5192128a679520690eb3a4678c09762983b9161147d8831664c4db0e90af224610749893327142f8750825b9251ca5b4518af0af1ae17ce299906a104b31f61845d9791123886b93321638cca8b313333c698e51134c4104390714545197917616e449362ca2ca578e50cf4545da920970a92aca29370a941c3dcd71b6658a30d72cc910cb29645cbc92f28e40c9d8851ca28cc30259864bcbe92309e3dc6d94507f206072578549662dc16e898d72164ecae98928a0742e8b30e23489b186658d68c333c394e9146096168758fa4c93904104acd7116a38931f64286b2c61269d8eb262514448514d345c47cb709590a5944cd1752c1aeb2a5e11e4cd230919332148b91f1322ac4f8911173dc49842a56236bc88936c3a47b89913e51c97a16112594bb09d8b29d642b5a0891ee2a45b9852566ba2625e52c679860d76ccbe8db246ca830c851129087b81b54f47c8986d99e4bc25e9d89d9ee5bc83a421a6918b2a8e246488a78bb3ac2b623e7b8cf5e46b9470825454506d9ee33d491371ee35c548eb12248428a6dad641c4b8752b681881986928a186b9f61ae8b889986224a790723e22647c3a94b152248699ee1f4215210970da2a44e89b35a13a6189f1660ee5d86d94716626ca799e15b47d210db28ea483ac429b641ca79131ee244af0db1a633c5ba4692836c9109b2144850724c55c99454b9)))))
(br 138
(br 125
(k 8 22 0x5f42fa548ad4fc5d97917d48432c618c51825746b96e12a16e9097921c2dc4a9321322dcb311f242d088992104f9263597209f2c648459a2660c5b95b28612a8ba460912a4e512128c12a918519ae19e5c8c5186a48728cf2922968ba8e1669e82e4d716e16e304af0af2b4524a335d2727c2f88315624c4891f2ba1cc569960af3044d93313e2dc728851223b85790e13a2245b92e0a935c5ca8e1725982dc578b947c990af1ae2e517065a7e4cc8f13b17269848ca90fe4cc4d94728a2cc35cb933cdb)
(k 9 32 0x9d18a514c289da4e1f46b8911825845c8839325ecb895d09392552ca292106b56cae84108f2542ad8b2e25eca995224aa794327a28c598db26218216e98812a3eaf24c45c98536c3098b2861226285c9862cabd93e2dc5184e9962acc49732ae2b43a88111224c36cc118a30c4a86135c2e42a4d72cc265690549aeae85990754c32c83a421526ca2624a51d8106da7a4c49299e1755e406daa257c5317253cada2611432d21494a98909a628a67895055c43af21c4409b514625c98a26608c5125172598448c25741962ae9f9233022b45baf25a4bd95d1723ac67932242cc83e9b24cd1f09095341c41c9f0c23148d92716648c498db262a486b8b2a6630c3152513638c599432ae49c2a53130247c918db2928b8578992764945b8ad18a5a459848a86154c08c32627282a4cf0b9264a4835a3e55c659310992442e49b1ae1ae4f84c891a92484b312628c5249095114655caf1020322cc5c84909136c2e49f1361c42a4991252bc2d94524234c408931463e833c6d8a3494a285d2265d81a62989d4fcc511f17638c9893d226a98a48db2540fe2bc2bccf09255ca9136314e50c528624cc49271a62dc7189510222447c991528b81b66ba3e4bc1f53107d2e4938348d729e5948d92f26244c7f0bc88727e4ec2dcb92ba5c440aae28c6b92330a49c1f5130dc1754527a6080fe5495e0db484484a48da51451c7d07e134578a7aae1b62bc5495735cb91261a68b8812260fa2bc5951712a1b66b824b6a24ec285ca8a1c4c1131226484388d7302658a498a228a4899184f7))
(br 146
(br 129
(k 8 21 0x10724e156204f712720e27cd70bb26cb288d8ba0af0bab59a611b3dc598ad15227c2ad2109d30db305c9eebd94308902a56912e659212b62ec32d5f27233d6b0ad096a18b91a68f8344f70fa26c518cd1d246c6b8b58ba2d64f8af0bb30c978cf5443dd1707b99e4bc8f8e9156334d08eb1964f4b283dcb908933c579391322c68d88154433c8389d1172bc658d11ae264d30bb2b523274cf2e44093112e2a4758d71324ec33c66a461ae3351b11f34c51819e3dc8f0fea78a31773ac4b97619623c4c897106a185c8a18bb33cd10af0f72ec4b8cd45c45c909360a89725d8eb1ae3a48b8971969b85d8b92b4db)
(k 9 27 0x1490b705787f12257cf71022ccc51492ec53d1f28a1ee47cdb2d28b8eb12f30c45cd72a24f465845cc511727e7b8659521962ed471b615e35caf8f74f4688cb544d984eab628c4b8eb25e61c6b84fd5b51ca185dabe17f4fd2715f3dcd08ad8d119a2e45491748c5c56b16922e62a3e0b713a2bc568a19762cc2bd470cd35c2ccc51d22f68ba3e30d5344c0af4fc36c4386d9968f847cb7344628f72561b68ba2631aa49431173ec44cc338c47ccf11f24e1733342dc2dcbb272514a19870bb54cbd8eb15b2f636d3f09f96e57c8147c47cc396316338ccb02a58132cf712730d130fb52467a4217247c4f95b1c622e7d87d8db2bc658518a88cd2ec1ae9f9431d252c9c8bb2a26585a53f1742ed7d11f1b49e8f7074a4662a261521727da9218a51cc307f18a3dc4d87b9a6132b88a315a13145cbb0ad32c2eca90cd524619160db47c7b8d311e28c6188b9492ecd12d61a232c448e30cb33246c4489d26238c6d0b63ec3b96917b4f4518eb1172365d836c8d8fe57ca199931a2a2bd86da7a3a46996f18d3dc518a795b45c2da3e5b8cf59411b2e25b85b9522bc568484b732c6b8c50c523e718a1a9e27e5987ba5689857d1336c35d2f1864dc938cf4ec6a430c910891d745c629a127628c2e92b0af39416e52cb798338a6d4c2b52174ca8452a4be9395a42bc6b8eb12233c9c8c326427c5daf20d234c5504492122e2a4758d724628c6193a4e58912752438cad0890f7244d12a20bb2a44c9391a25444291f1eea2835c899563ac4d8af1a65446189919e4e47d0f724219f48475a3e10e30c4f11f59447d2f27a2ca8985ba7624244c9f0b709134d232e507))
(br 114
(k 6 23 0x1ee1b98234c2a4bb45c718cf1031033a4b49163443e88b8c21767d87506115e2b45951f19aa484d98a484619451691d22b50b20e5e49c899)
(br 144
(k 8 22 0x348af19e3a43acb90ad061a7a524de96d1460641695d364c316e46c3451f16634c4b8169993dc6d96d13b33c578979f65c8cb5d44f4c333c68aea5c8af06a206228a30b72b47d8d908565448dbd05793a2e5a908545d270851d229a30a6791725e5c85caba28c568bb194104524b92a449c7d15d1b22bc950458b713d42c5d89f0fac295d0c21d4688b927230a27ca689d44c9f92f18545c4499a0d10aa4488592a2b42ec698b91d62140f9520652a44d0d133c3353908940c2e44298627263447cd345c47c9597926e30c8b0b918624c558499073ec4dccf23e18642c9b96e23e0d12f25ba7e26c938c3abe4dc32d6d186898618cf4acd90ad8d319e32c4d9b22ac5d9a916640c8b9c931242c26d393dc26c5692b1663dc8385518545)
(k 9 38 0xab8d91173dc1ee2cc13459a3e27e8b8591861b46348126e1b22f85491e23eafa263ecb711344c548ad2c23ec49859302214d10d232c4086d2666a4b49c127d4512a1844e9ad0ea3526287b8b485c8c325cbc8c50d917b1722c66c9a2314b713a0d1514f744cdb9ad594314e902a40b74fca9364598f7514918499b61d44e8c544ca59570c230c999ae46ccc87485a4ab8912c6276af8d92c25b4bea7e5eca1a2613f16947c518d944c4a957136584d72964cc4fc6d9f618a598ba96534413a2e48b8ab102684c68c144c598bb32a4cc718390b2ad26c95215a5ec8f87129a3046686c97234c6a4fb51427c7ba4623eccaba13f1b657d1324e51c9991f2463ec9da560bb3dc618d724e6543ed1b18a48cb59472f2a4848d492565aca98db2bc4ac7499e17b44c578349b633cbc9992a63a53d097a92165524b499528e938ba9721b24f4d314d5b449caea3e2ba748a48691b2344578a925433c459b30c245c4a8cd2da52c7ba8a1522e4598f71463343691b2da5244e8e912ac4849a86818ae86692a22eb28b929646ca7849b4249c628ba8749753dc8110330c5a45c9a12f253c938a9514af845d4547c314cf0cf5ac23eb59034dc33c4bd2b4f428ab28a313f1825d4b18f732e4dcb59432fe3451327652c4dc3451f1463349d8f72864cc6794b57445d1b1534f4b70978e95748d89fa6e4f4408a2a9e684af96b0b747c595270b73144b0b90a945c7494951d0b)))))))
(br 64
(br 134
(br 116
(k 8 31 0x13335c818cb25a71416e6ba4a2163084191629aa79ad0599ae9d93a0d42747d1135642ed8d1c5214be85d0b724a4486505a3947296d05e28c598bf24a3040a4b70724e92d0da1849585503a194389c907285b8ee20c6b88a23c898b32562da4d85b8535542548930a4943887f6545c49290a1763945b8850da6157d05a174cd0cd2b22cc559b52261743999d25a1544497d24a0b42cd4d1341ee2fc959071b62544f89b30422c8919e35c599250c24ed450a2af2134a38a308522e50c498b317626c1a89716e6549d3ac4b4428a308528626cbf1664c84e8ca8ca5f4b695511221472952099334c3)
(br 164
(k 8 26 0x8a94d0be1243a8e31965545d9891a628c1ee5f4b694b25e53c4b8a32aa2e98218ad68eb07b9172464bcc52862ed250bf1d60c535c7d9269d9211151f4214a684f98a4888b8eb56418a6b92a18a2544996a22e1745996b1a626c628bb26e24a3049f29a182be8519ae22a839861ad2d43e92128634c5d89326226c4a8655ad1ae5499e09b35cbe96d11638c9d8d323e32c678bb2b253c928eb36c2ec8911e4bc9b8d71ee57c2295928e25c58cab16636d9519e1821a49509f494488b50bb98a428aa87218a26832c951222acce85d18a3a85992550ccd)
(br 166
(k 6 16 0x25e44c35c6919e3121166293618a514f7169226b68399b618a758a30fa2aa494728850eb32c8b9860b32a4910819865a854836d3b2242c84d1ca514759130c21d5211a212f5e531)
(br 172
(k 7 16 0x9d3aca322cf717e899520e4228c30ea0618ea4e8cf07a2ec518b232c591866542a8a93125f41696a0d22a47d06793636c8984d0851d4a88920d23149511718628c6d8bb13a2fc910853341d4d102fcd12f2148a8a5a2265a8712aa0fe4a8bca8a17e30d150b516499)
(k 9 34 0x62b8abe99525a614909812aa394929772ba0988ba42c6798a5145144d22e39836a2a22a33c7d2a461855155334ec82992a18a488126494a9b124496a182a885a9a21840c31c475b122d46289504224c308d12745f422ae4865304268211ca0d4429310e41c47502dce524a19a5a95522a02aa28b6afa28a68b120c41d4850ba244990b2116454304fb12d5b4314328ba4ccbb89b2a41e85f8aa72475a8a116aa8328fa182c489687d073514518cf1d60b42a9514942aa838cf2062dc5f9860fa26cdb1952aa1363299a1840ca609210fa1c88a8c51646888a87d2aa4e88a8a91244fce5042d03224b505313135c8f839a2628c5f84596e0bab69210722745a8cf1d64282e85f8e6488928b51d43ec24cb519e1849519528a2a22dc750b72544b44289326c7184dada0cd5457d09b1f42d51519d244174a912d0cd1843a8c30ca1643887d1223ac549156b42d4554cd1ca51422aa298219ab6a164caf21790ea4292506e20c4787d32a0c41c82d1ae2cc5a9c912a184aa842ada454a285d0b250c1d47111460407b91247cb717e2ac598c31c60e4728cf05218410895654248850890b492b123485142a4ca9a93146db3a0840ba8f92f35a4cc2ed172626083509207da3644cc555c2a58906a4cd304e514540c308224fb1ca4c4819150c24a83151f494029314cd1d633c1c84928a4549288a11f2ae628a32423348184d0925443089507236c388cf2141823489591328e254c51b633ca883932c314ab8b88aa3357d08530c2142ed252441c475033c7117e254448d20d4658e524a24a1487510a2a4618912742741ae7d855916184c51866c43a9252fa28c488b23440296b4ab94f13635c2c871112654168150cac28ca92a1220e4e52361528a8214cd4940b43126569)))))
(br 138
(k 9 36 0x4f40fa6155911f11f1544893a24c3a97e48c9694b23628c13eab976184304b55e42fc4e9254c432a98aba16a34827ca931429e8fa8e04c96e6088f2e69389f98605d494d70bb17e0d224cb50627642a89515a30d2144c4c4cf04bd5944c44d2126234c2169f94730c9392518a18a1c62643093128e244bf47c348ad1ae2c825a2a44f97e2142a86924e1591a4b708767447d8144c17e3eae64844d8cf18635d99036cbf2a4698c51131322c89899e2b56909284f9822d4498c515a2542d48f95289889a5a4486b8c31532cc6995d19e6c89f8e329e55c93a920d91ae52449889aae47d3f05197e34c3b9530bf33cac9131761b2618ad48435c6191313f38c910771865a4a995715a33c8f9331ae2549e94b0a949c51a7627e042184b72a6164678bb186186a48951223185d8c53ad070bf1a630c9284f98a1ae5b8b30c3554a7883a861ae4d959143216718a489112a9888f9251c4938db45c2a4608ab1b62b4698bb17e47c49c99186728428aba2e2646c8910d752c52cc335a23c9e843a0e0fe35c35d332dc2cccf13d1572dd1b0cf0d72dcd30d313b2a52109f1592dca309d2ec2dc4ed3f44c33c524871768f8174d71766b43a9810b2244618892b4fb09b0bf38c67921146156574b31314ec2a4bb08a24a4e8950c21665a8349262dc2ecdb11224e6983f88903496a1f48730421c4f55912645c989570e66043a8e21222c88f9215142cc4d8b517e2446793212d2fcaf86124a49c304b316e1a427cc505f8594fc60a621364484c8a924c2fc950a9485130314a916a9f8a397e5749e9211a62544e8710b20ee448549b60fa6089335cf7)
(br 144
(k 9 30 0x25c22e6c89724a0733a426c85af62547b8cf2dc3a93a16e3349f0b736c3e8aa835cab16e23e929d21948399622e1cd4506599a7282aa4a85325a46c8188b0fa0d49d92b27a26c729d2698668b728c1d21b2a69252745196d0fa4488986c8cf2742488b236ae8e322e5e44488fa5a4f4aa99a0e23a85d29a0cf334e520e494bb00d84d8e62266584a93e0d26b8929124e9035a40d740c114cd16e24a839131952248593a1d43e9452fc35c29a5b889095554728e33349e86697e6646156920e1125142d24a1d417e668e25686c86c8e9494499332062ec3650b2ea224ae874a8a1943a9d60d911244c8187b10a2ec518ad2743a82906a394ae9451d26183889d85a2cc758c316e364328e50ba0d4a28490ea0e4baab20254a69d2364b72fa30cbc88314d1d259861ada394ac8750d71f42aa30cae8351caac8e92fc2cca30e90451a4bb15a4e830cb72240c9451643122b47d84d0725344493d30a36c6199a3dc92a920bb22638c498bca3e3dc679122dae49990a4a9a348334679126545b89f17e47c2293d2f20682106a1744281a52701a4ecbe8b72165b4a299508a0841a85d10a575a90f708933c5b91b2266b8a4a2e0721d55903516e45c5243ea4a0fe112a298624e9d95919a46c4943aa260ab30d0b1950842b2a49450aa2e83a98924e38aa291b19a114ca9592da42c2dc938932b242ca18ba0aa9eaf20b23347b8669ae21c3993d12a1a4853645346b8f71ca5749b95522e41ccc8312f21748f93d179654228a18b71d4428e25a80fcd71b640c658ab1260da2247302d2fc1f5271a60ca678678fb12c2ecb68d921c1949b0bf1342d5590cb0ca0ab32c7d0da34c678bc97e1265696d16a2282fc4d28a348558bb19e4e8678818693649991f1d644c22cb722e2fc2294d12646c7b89d214a9)
(br 150
(k 9 30 0x1c65fa7ea2a8a9f88d90a1542a477166254a185db0e152628910bb27c254a304f90e19c3147d122938629273ad1f0d913f2744885d1a227e4c89b15350c4fca192627e5484caba7b87b87487b96e9fa9a1ee49c5f91e1363449f94324a23c938a34bc53c56d3f4ac13e9389117e28c5d92f1b23aa26394a483a4b70c503696e5d8d117e56c6c92729a89845a963122267486295218a728951263446c94513236c1a25b8ab2ee1c45d9450e926cac931292246938db334f708f12716ea793109258cb686d46c55cac97b28a9981b53115252427c91266514b69631b249cd309b18a75a2e22e16e7d8e32866182dccd33c13e2b63b8b330e6683dcd345c5193314957ca888ba4a23e9e85da8e1ee8d8658698c127d2712733c2b5430598cb3dc448cf10e54866a761252fceb13330d03038d592baba85d47545cb58a9842ab64f42a5312865b849d752da4ed6f07d16e13e8b9332f2364c51172b2af82e9795142dc989792925bc9fa9a352564c49452f230c6894927a50d5709ea4e7285b85ba4e2eccf0cf09f2928fa5e0fb49c549632b650c988c31d624e47a8e18a30a938d11464ec478b727a2b6bc8baa622b2a48e517650cf70b59ee5e4b693d2de33c9791f13b21c3dd3116e51c44ca18b8af21749899a15aa48c315929244c5b9d65fa161362ac564698c32563dc8199913a18633c911b228ca4a4e25e8b8658c32b445ca497620642cbf09d18b55cc49992f23a46c86c8a92dc6188b95d17e4f44598228ca1a262f2514215851a22fc6149927a2ea818a8a4a28cae9490bf4ac244ad3ad07)
(br 146
(k 9 30 0x6c9ee1960d25b86b95624e688e30d133c568bb09b0ba7286ba2e2fc1aeaf92752413e9391730d070c3122544a312b16949d3d0f73a4988bb99a20e17e9f8b328a51c2fcb71764c4678a31d24f466a3e1b241c67a461ca45c1f6b194f3645f8eb2768d893a861f66d847ccd09926c448552c618c2c8710f736c23e6688932c3dcd10972465aca59532b61b28389122e7586696a2b62be8f95227a0e26699e19e9d856d7b0a93dd3113d16a5ec8b98620e22e5dafa13e5a447cdb19e2b4a48a913613d5acb31a21493dd070ab5f43644e98645d2706b8cf1b68fa868182ad2b09745caf95630c958bb11e0b25a87d0c3244bc85b99a28c4d88b8e622e5492f3644ad710afa2e314a898541c2dc7b9a24ec22c2c93b22e4c8afa8617615136493a7e51cafaa61525f8a782caa256c7b93e1531649d95113628c3652b0d934445cbf15a1964c8a95cc22e719b609d2dc518bb17e2b45a86d8b517435cb305936446d710b71666286d8c68891b2314938ba5484c9713ac1b65b8a90ba2eccb95f45c2f656c5f94f4fcf70591d43642ac568591224c9a22a63ad4347d13)
(k 9 28 0x2ae0fa7b97eaaab2899890b327e2ae2e8db3a444d7d1552267188f8ac98ab68ada5632ab4854a8e1d23dd271553ec36c09112a7baae8b92b0ca5f4b69696342b23a5572d25b4938cd394565230c552c998ab8958f744c2a4fb0b72143159911f6251b074aae49ca79332363ed4d05f49b04d1573146994726636c8f8bf634b48912da3ac6b8c315a8ba9201eeba9551464ad132661f4729275645915a3a9791132b29e85cc2f25498d22e2ccb4a3e3451317e3dc1a4611796242c889b424cd4519e23e2ba8d8b48eb11355432d454fc5254711f49c5ac95865a4ea693d14927619aaaaa60ea2268f89fa765b87b8b712a6889f91b1d6334938a39862dcb4854a8a8ba1608527419a27d550c30ba27cca9ca7483919e1245185906a344214ad08daaa35d7d0e553433c3949d2a4152aa8cd11424c6d8cf194488749950fa244cc9891a24a8c68cf12a47c48a8a23eb48858a5a8a4f579085a9a186aaa920c32fca183055529a24c67891286a48e51d503))))))
(br 128
(k 9 34 0xb28594818af12a5a85a8b725645c599b233c1660c9331d62fcaea2a075364c310317e30c3690b2a645459a7aac85919530a35c8a8752ca868db15d2a4ea92d10a12d31a49d8937a0b48993d2ba5d45d4590da1d649d151ae19649c8984a9ae2cc12c2e97e2ca0ca8a84a22ae484aaaa5d4a908525a7485988922e194d90ae92730a5487f0aeb2ac493d0d9454a78e92b223c3687533c06d2747530c2fc5486d1862ccba9651b2b682541d4e46909505a2a4618753441142cc578868899b68a8d132c6c99518628c32836d1533c25a34c8595929e4549399e4a8fa2b44b55f454a923e49c8191713eb299521a24c2bd233925649e842aea28c2765799e02a3e84296621a20e2fd1527a2e8329ae27e6985f0eb0fe2ea5987d1c62ac4ec71952688549161a22ac751751b21f42c8b322a28cc30cb1861a22593a2ca3441fc7197e56816881aca48c47c5d2a61964285fa2e1d430c9f1162bc6b50d2d41d43ad1518644cb69271b22b49e8d15f491029e5490e4347b96e27c754971662ac2549b0151cc758912725643a44a9b20d7364b502dc6524e42c8691533a4b5c51a626c4897504a0f4cb0d921a6187486596a2fc4893925a368164698bf1123dc6797722a36c2282a32c9c85a8b7364850bf0b747c9395d12745c819390731225447592734416e4289f17e23c9c8d112e574ab08faea5a8bc9861ae4b4be85b9b65ac618d93a432c818d325a45c9383912633c618b51b434430d272a2ac85b8d1435650951d230c4b8d91f404a27ccb16e34c5e47497e30c9695a23e1ae23e4bc8395f10e42cb5a7e659152a226c2dd272a61ae598939a60db32d031074ac34d170d93dc1950d0a91a63686b92a23e454bc85f2d64b48b89110a2dc2d654a262544d9511262d4bf0b54e46195917545)
(br 134
(br 133
(k 8 25 0x33c22c1c99a8f92f13644ca59575648a9172664b45ac759462763ac459521592fc4f8cf2cc6b4c10bf0bf3045d0ae97e5582fd592c652c599c625e334ab91f09627c998c116633c8389b08a92e2e99602cab24b93722e3ac609432964ccc313326e3dd1b03a9951169f94b2661a4b18f72ca304a78a299a28c2584b8f726628c318691865c86191350c41d5d25a25a27e558a32c256ca79432262d46dd371164548b8c33acab90351c2265f8559474ac51d2f0bf65c8a85fa2e38c3dd1b0bf40c4ed1f0ab55c2e5071d6498344192aa3045f8618d24dca18cf17253c2e4608bf12a3a51f0eb46c4dc4dc4911f25c47d1b03ba3e9d85b13b24c1d417959116968a88a7a3e728fb11f50c3444d94332c46d33334b7)
(br 91
(k 8 23 0x44cc327496a3e5799648c5193916645c5f93756444cd1097186a283a93635a274c101b95e6788d86795ea78654274e91a44988b166124428a31822a4d709d95913f5151f1862bc6b93719e494919330cf3a4b90a918222495089ab2be8bc8608c308a2246ba8a4dc388751a22e8494bf1ae53c9f93722622e749d622e11225c4f88b0ee0ea5184e9ca1264a8608922d41c46d47c5152516cbf94315e584a792513629e55d1703951455d1b07544c16c4912a2241c43a8da2a25a9ee11328c458491d62d4929ae2262a265c7d94f2863ac929124ed371330d110a2bc898772662ca4483a8e51a43444a97e0524e54f47c7f08f8a628cd49612ba3447d89b2369182286d11654c4a8af0ee24625c9d93314f46ca29ad1795f53f33ccd)
(k 9 26 0xcf1ae3ac998e3146574ce8ab1b6494368c33342bd7d0cd1cab28d10e52b22d48a9722cca288f8389633dc8b89124652c2bd5713b454454c120e4dc678b31a21ee1ee5f90726e55c9792323e0692d4cf2e419e579860633dc8ba260cd58d331153ad43023d1f25e074b694510a4fc9983926e45c6b89f1822ac5f99a3445d2ae9c8cca6616a7b94b28e41c2fd3f25e1ae6794f15739447c5595745c47d6509f97e8d89c97932a4fd2528a4542b28a860a3e8983e86b8cb0d65744b8890ea2fc2152b3342ad330cb394214579130320222747d20e35c518eb304394e31594541ca9f88f196678be8312d444c32c5f99a2d54554423e5f94510a3dc678a334428e9994522635c9784ac692f2674b293922645d590ba38cc304795e5bc838c11c61acae91512e244454bf22632ca58eb2ae4cc688c350c32c4f8cf0b299e618911ae3ac2e85f9a230491a6e3f80ba1c9962142d9372c60d24e8454bf3ac3ad950bf4cc30a579c61ee274d712b5f447d230899ee5981c9a928a6b4c109d24c1d29d9ca1ae13a7499e0bf2bc950eb2d4274d12a42fc8b8eb1c641c6191b26e26e1663b8d115241ccf0cf35c4541c5172264dc9292b0479b63b8ab966166968259962bcf70db12650c4ad5929e48c758c340c9b)))
(br 138
(k 9 37 0xf702dd13304679552a24ecb98d91c693832d0711f16e58c59a4e4bc309962b4a384b91f2a652c4d87f2fc2f68f86913655d5b0350c2d991b1594b51326616613e5b97220e44cd90a934c6785b90730c44c1528f86c95eac9b32a22e4619c119e34d3b1275cc38a5b91b53d3f15923ea184894519e30c4e97b1721645a8d92f22cc258898e650cd0a4a16e9e85145c95727662cc197329e38c9297549c978a312a196548d32f646c4884b28616634cf719e4f4999475f41452dc598d92a28989b18642c2cc9f2663ac9e87bafab882fd1324c152304618b911f33c568b34fcb8854afa46cd09250cf51c998a316e4f4fb0b727633c698d925a4cc5c8c32d2564a188fa7a3ad5d0af125092b0a2c972182598578772dc565633127044889b05f9723680e46d30c2e9452e225aae8b492a1c62fca90c336441c9308398675a2e2961593326b53f13b24a54a4e65cb998b28e38cad95d23e5548d97b2e250cba8a327a44c23e658a315e44cae93b17234c9e9ee27a679335ac4fc24e65a263dc44d1f09f5443057b1d62e447d5d1a656c5194327a91850cc10c141c9992523e07f49c20d1f11e26cb70f74b423e5cb021820b73dc838fb2e4929810fa9d8ad12215213e24e8392f2bcb19332f62e64d9810af4ec569712ba6587d8a32860af49cf72cc38c5686990e8b8838772f626c9f89396642ccf04ed593ecc339402b2ab8971f47f3044881f55132d131514f4bd8979362ea175251132dc12e389611a4a193303ea266b4cb97f28618c9293d2aa24412e2bccb4fc26c2d4cb2ca74425dbd05a23eca8a392267d7b49c2fcad1572ca26c4888f31648c499812e611349c5f95f2ba2b51f2664ed450591ca24c4d88f0da2bc38925113614b9017af627c3f94513669825d2733c47d1711f19e065a3e1495e0d64f897060a4e8b85795a7d8275473acdb)
(br 146
(k 9 34 0x53c49c658d73347496553cbf0d619a308d10cb2be4884e86b2e449cd347c174a1ab617212f2e4db0fa2cc2b5695441ac7ba2e1431ee8fb5a8182a4af51c27449d652dc172b297b1ae244518cb58c6181a2b58fe32c32ca93421ac598b517275817215a2d4eb0b28da93a3e58cad8c305d46d0315e0da5b85928e44847c7f6540ba17e5b9ee3ac519510fa2b46192f0af51c750ad2365a44d84e9ae23e488bd92e4dcb18c325e9e8174bc8c315a58c598630e226c5495b2a281a8a1ee9d8598cb16e2bcd09b21ee1b6365175f4334052668d71a613a1d4ad15146c548569b22cc5a8d140c5b9472869182cd1b117364fb11716e7186888f82bc5f89d2a41567babe3345c8c34fc2a52b2a61b247c5f86c8f757d1751c4ad7b342186be85faa222c3447316b27c13ea88d148c344399361a25c5430d12cc2a40da9f99a3dc758a309d22c2a48b9ae30c0e6549b222e22e46d1f54ca889391738c23e439630ea6882a51723ea193d1432ccb70cd06d17e2e64e8a399617e568b313f1ad1f2c64bc334970b73329e8a38872765c81dd1f10e57c5989724e8d8669a21451728f89389d3347599f16a58c978bf27c2be2295528a184b8893a7a58c978a935c23eb28972c25149695f2c61851736d13046c6d15216c5f8d716615f594b51461521c8d91225142d459a4624eca85c8bf1d503127344206578bf19a5147f0658b948d7d18651c4d8b733c3dc3ac2c8d71a65b8c30c31452dcd11131462fd5311f1d635c5a85f2fa2b461a061ae958c28b74f43442d45915a2e82065c87d12ccf0ad0b24ecb18e316e918d90c30bf3acc594f15e35c89875aa61d695a8e07d604a291f1b22b43652f1a2244518b517e654d69521b28b83a9530919ee52c548a340c2e87babe2fa9782e95f4ac8b93d5dc5ac2e52316a26c958559a22a4af8c30d12dc52d171cd07)
(k 9 23 0x5f8518f713a0e2a88438920d32fc568b31862d8238f71b42fc630cd26c759330bf45c4eca940c334b717513f48c49875266394fb0568bf3345b8a918230c2a4cf514574618d13642cc568eb08e2a5430d928a22e6093b32a32c938ae95228c9e86096540c6152b1033dc2a4cf0cf3942dcae91719e688b295a2565ac818631a258cac89b2763acbf09faca61a0e1171a2514b708b9b223e9fa4e26c1b26595b23628c6b8bf2a45445b9661a249d3d0a94ac1f451846c85116668910cb1d4344d910e10a578d70b748c254b31171a20e66ca8a7b82a43acb72744a94536d130bf2ac728cb1a64f41485197e575590668eb10e514bf51c2ac8f0c21566c8b293a50c1961c95225e47c9307512c116488952b459822c518d944c489450ab3349d84b28e34cf705198667889835b161a67d8cf11747c598590d90ca5484d9ca12a39467995302224429853445753d01d6358d94fd130cd1a68f91b27a3ec2c8b35e444d432dd0b)))))))
(br 166
(br 70
(br 134
(br 196
(k 8 26 0x25c578ee2a45089d30a395211015b451c570972e443c6704b99e3584d8fb55c13c358b941c1722a4bb1a622c4b8ab1962cc60a8a17675869a9e10f32c619011a2205130cf1521528995f2022e4a793127e41cb7027a36484bc9651212747594f22648d751451ca2262e5652ea34c4ea2e19e202549ae176305510891ca25c558d713a574598fb11b21e19e929720ee698cb0e33042250111b0a5404608bb4e4274d114327227480a2e6d82953b15241c2bc819494bc34cb711343c40454a620a52243aa725184accf0b199e9790720643cb69571d644ca78c122e7482e5572a22a29289293b17274868912404495491494fc1553917b24a2bc87a5e0af27468a421842f2108ab8ea3448086912632c308fa15e2ae5ca2e1ca2e4c113921e22490925514f7)
(k 9 33 0x1720e91caa8b4228a12b1a630da1266528a2a5e1d468450aea1427285cada3425d45787d11260a7249427228810972908144109b128a644b92f215e9c8b20b32e44e4a28721144592b0c23dc51849392494449232660a2a899931414248480b42c08d08ba84d87724a1eec8965266514a7b4210a95957242724b90516642446119916e508e318298872844af20fa10ac22721729592f2660e4928294c311619e929d224a5b8748c2225690b945c26262a920d324c908cb182186ba9171173dc484b70c340c244e516622e3dc878abad2898c8862ad25947b949332458404d722e41c5b8f72625845a4c12ea3ec90a960a28af4bcb5830c6b4cc30d210af186484aba26b49311f618a186608b31165ac91a92172574f7654484485492c216e3148bad24bc918b48c51125286ba26928248c11f429444c5994225c4e8c213a404ab8490a632c604274a54843e9752ca184729392923045c9d23483dc5b91744c3a53b1d614a6b9c930a0d2ba87d08951435c5910a0e51a4c50629ae1f5490a113a514274a5714524910f718298902172204cc9032d232c608a112268818a728f71ae6945d0a63ec4b8312ba244b68fb1861a46984130a35c7b91728a0c4c894a062629790c50d2184914e41a84bc99a8a694e4969304294450a122c19e9c89f3322bc8b8d71223e8628e51864bd490c50a1295250c528aba81a44cca14e4850910695148102089f2ba629252d22dc4487d28a2c8448528852ea484a1169314a89992963dd810c30d22841a46d8a308ac093a14a14a678ab28616e698eb0d32bca384ea2e5446187289d284205790f724449852a0242c2bc72ada1f4609753a42dcb48851d61643e981072912a28913457107591316e0ab4ccd7144678c11212e457819459065262574b0aca614ba9a128a654608d21252bce501099e528348c11ae0d2a4a2e1ca116489021ca448458690cf5150115d0815147d131344a9))
(br 128
(k 9 33 0xa2836485142d089caca242568c1049194484890365a1484a51393444c4a91213a4b48b2a9245c59507286524608a109233cc39793346b94f12b1f64bd1b0c21650c144cbb94f4e4a192b45cb4868b1a30c4e868844a264ec4594f1ae1248b9496940e4911d208a3e8529526042f655d1709298891abac480e4a913a4cc618cd0aa1d46c8e91a22242241c8979d26145495128a56c6b93726645ca52f25a5950d91495953d027c67b4230c4994f28a51c5b97920e3a55d2665a4229492164bc9f9173142446683a51714b36422e6290712223c6b8cf27e21c7498923652445c66aca9c947098a2e35c6194740d5d1492843a49d01898a42848cc528a214ca89d1643dca90aa25652845c4585b99e44c958ca899a0e44ca19862cca5045a8a42827c30d171b21844594a2142b88716e7d8529ee574a487548462424624c9ba2e56c45d2b12b14c4d90312b2b63ac6b96628444ca54e4574e932a6043656108b2a431549614292b2a7a3482dc678bb16626c568a195e27469a4246c328d2b122a4b48909ee53cda9372f252446d651d62066b852a2631571)
(br 146
(br 129
(k 7 25 0x659522ac3e8490721844d8710ea28c19e579120cd20e448cb1364c44899909d312549371d65d835ccf2840fa5494a34419e7b89f19a5accc8a5123274b30a92b456cc31230919227b96b21e628908a921e4fd331816844cc8d8b990728a87ad21ee49c1a46730a144a1866a421eec08eb13a9e82f649d3125e52c9f93b1464dcf7256224908eb1ae5a4508a91b618a6593d26630ce91450f749c8387d26235c3a52309d3ad51)
(k 9 30 0x165344a492b2d65bcb99812f25c4f70f746c594939f657418a8994207f4fc6d92b2c265895ab61eea582247b8b726e5dc988fea884fcf735c1d2629461ae75854a8a1aeb481a51325e9e89889122e15eb08a1a9254449cfb26e22e5c8b89172d65bcae95b25651ca193d2964dcccb3e5a449d2f0db28c3dd4538c9985999e14945c13a7494514a2e4f725e5a45093d19e4cd210cf1331272849791327c525210bb3ac1a49712128c5681d644ca497628c4388b22e5092736c2e4629d21427285d94f2743dcbd96922649ca78eb22e38c1664893e36c4e8a515a60c850c31d6274678a32625b8c481ee6d8f6a49690892862cc2c96917290833489394275991691a4334729d219e9e8349493142b674867a5e38c9e9992365e4b4862aa218475ae2246488b88719272c24c49e8b933431579292288938b72a251cc32bc09f2bccd22e184cc989116654988e912228c5284515a574176a48348b2684a1149215650a492733ca78eb0b919e5095251452418a74a624bc5d8549ee296e893d0b744c152989b626230c488bb2b40e94c58d3425a5211130e92bcb493a27e7589e89b26627c2cc6d9212b66247296e09727c409761d27b99a13f2ec678bc98aa29968789f8b725e1ee9094f2864cc6993724e33ca4a761ca1962e46885494228e72b1215eb2895ba21ca4082e4a91a4e491706699633c578a2b1e3dc3a93327a908449991640ec2bc891333ac9d8408ce0811a44495210248844afa13e5c8758962bab28549a245d690408a913a4ecc29651f62946908b2e48b8f71a2144bc90a0b98d2a38a3a9e2043dcd727615a9397d13348c2e45152507))
(br 144
(k 9 26 0x22c67867a663ec6898133cfb41c6d8619b240c9c95d31245c748891021b21024294212741c6508b19641cf714922e548d08fa0d92b4548b907268aea08515b3dd7515234cb69031752cca392b27e3ad1b1030811b28390b3342d242868b128987d8d917222c548eb226116b5a1e2d64cc9cae211b40c3dcd90c343c8b88d8d93ec3642b4f73a43dd070fb2242ec7d8ad99e49ca395e4fc40c678c316e3ec33c5c8c30d12dd0b15741c42ceb1075bc42d475d45a49c8f744c3a41a4958839162acd90e228441c891b62a4308d12d228ec48c890246c41d172060d1274b316944d9503ea0e2b434cb91766249c8b310b4ac7b82699e19a19a6c9f619e4484ea2631268b0a528286c497510a704d8991342839311a660cab9470fb56c9d8c4a0618924e724559b240c8b8bb3dc5987b98927e51c5c8b34ac45c83a7213e1ee9788f27e33c4492b38c4fd0f0fb22e30c6588b9c62e5135141844ac43c95ad260c93893b2251cad93a4cc15e32ccd41c6758d181664b08ad88ba26c4842cb71664ac898e315e2eccc9f6266988348ea28a44c2951b4e4294c0931266164b49b116e5681a4cd52430c27451344e5)
(br 133
(k 7 26 0x1225487b8cd19e28c3f8eb2f22a48109b6542a85ca8e0a9174970ea12c3dc659268191726e57ca392f12e724b192715a184a88b91765945085455d1c649c569b252c8d979294898348a91d2334a58cf27a3dd0f1170e9364b70b706945d450658813dc5b9c527a44cb299525e33cd1)
(k 9 33 0xd922ce49991521b22ec6292f29e2884599e1521446d8fa2dc24654b121eea484bc2dc728d30a922c3e87128a7b87b9c61844e8d76246c8c545c3dc5480728b9ee17b1171ee54aca52cca88bb6a89861236275890f70842c85999e4cca88190c4a72a493d1b2688ae85495d3dca3af216e12f28a689ee2ca9193b3925e42991b1ae3146247d3a213e458b2a9e28445caf27a6646c93329233cb906690a164498266c68db28e8b92b23635c67a066d4d089d2a251489851517624bc8e527a344811030d318224ca389d1472b6584d91d61ee0dc6c9472ec508e30c544d1719628eb59331ae116678898a60490b61d4659ee14a9986119e514718a13122a42e4d91f410227ca38eb1ae1ee69a2e60c575130a633cb58d6226a593d1a440c8b97d28e2dc688e32664f4e49991022741657902ccc55f4b5a923426c98628a236718cf2264aca39271ae4f4998958d1364409f624644c4e8c11361844b88f29e2dc5c97b2cc0fe8b9a62922888b92228c578591520d2729a11967b87b88129ea388bb122baa88029ae16e9988b98618a2dc1a85524e524228a93649e8fb19e74816e5983491619a5d8a315e15e309a13145686795d16e45ce50af15a0d4590eb0e6228678cd18245c979b61ca5485510315e1d2729571422b4718bb19a5289e9f61823a83a55d25e44c9e8450b228c5785519e3046d8511f63353907b97651c719b52a21d46d891146284578c11523e8a493315a1145b8a51f6428669395e4294669790594e49e8c17442947b9490e939467b122061242e88130c0ae8d230517314d08db3125c80d2cc98145ca48550b21524293d364286c493318633c658c52f2152819515150f))))))
(br 134
(br 129
(k 7 23 0x2ee27c5795728e628699764cc4b8e91593ac41c7d0f72564fcad91b24651c5792504a3a4909012666b86b84ad1910a394a314b4948d89725e20e579211073a459901216618449b620e5a81ecb3344af16a55c3297909f34cc186b0b54bc494d70b616a498970af5a41c55912128425c41d5930c042389250c222ca7959102314a30a31866888c81c49d1a4b30b316a5488c9b612f41c908f72eccf)
(br 157
(k 8 29 0x10f20e4bc2bc43d07314909860ee7288509f1f44192b29e16e3ac908e929e594958af22c43cfb16a2a2998b312f36c43d430ac9764b895874a6e8588392628a80830d1938c41ca907196e688d30bb1522d428cd109f34c2e4971132dc3146915e3a4f70c523648c908c32664044085cb123a4928408fa2a45987b96a464d71532ca51434887a5e236a796b2ba17261897b3e644465591f60ba2cc4b88b15928c6d8c34ac46c959a64cc216464a38852d4618bb1664043ecb715232a698e5266908628208d2174ea8312ca36c7b8a91945c45b8a949458c42d212d6574a795127228e72907266594ab90f3a413e39471112154549210b51a469853c929331a47d8db1465b8c548ccf)
(k 9 25 0x80a2e24c7190f18a4945d8d123648c52cb90eb36c6794f26248424c3dc8f25626d2f1463a4cf1253149b9131561765b9530f618a8b85a8bb1d24aca589730c2ed4f08797645ceb0a122e698498e318a52c558971ee1d6428a316e53d070cf1f634ca887d35c3445d8a38a116a46ccf0f71dc23d370eb45c33c4bcf735c24c678bb5443445d88d99e4b8b72e5730e358c8593345c679792da41c9b9451d628c33cd726240430cbb945202226348eb262394b71ee10a344618d713e33c91898a66144b90db1225d8678eb11634499851a464985b8689ee144a90932e24bcb497909e28c5b8f73142ec498489ca74aca24a0d746c7b90f18658c30d4333c7199d0909865d867a46272464428a89ca495310894bc2c6978a899e35c98aca12f2726195f1ee36c9109f34c35c22ccf2a409f6947b94f1f622e8c8a363cbc84bda52241a559089494b28a91166288c8cf1f62dc7594f0898b727cc51772cc459211173dc27cb50c523251ca79172a23dc22c912426b867a8625e29e8d91321e4948b9431223a4db0cf2a47285b9a612f44c7b907166124729232624641f4a91d613aac976b995e15135c999652020b736cfb216184878a28a11122bc1fc8c9ae13eae96326228aa78348ee3944d85a95214240885890966204fb090a725b897aca2629999e1ae24c5798a12f464b2862a7251c8590712e604b48e945c2567b89892b2148588996e14f44c771f610a9b92307f46c2e52f26616e4b8ab16f45c624a10cf41c514811135c445ceb34557)))
(br 140
(br 104
(k 8 31 0x44cb70b193728c8f1a62dcc3179564a294f22621c5496f07d2e4a58971c618625d570b74ec3f8a892613a5a84b9568385b89d25a52d0110b2cc8d854c61a0e45d2712116a25d0308f22e40c75ae208141ca1885986216818930c35643889b2622063b88596e0ce5c89715221659881a0229eb899e1452cc1364f898a162f26455715a4084b4290eaac8a19a638c6d85999e1b249cb511326220242b120e250c969260720ee2f86115713c2487f12641ca188f1c62b44b8d31b23d92f07710a36c49aca3a254c4f9012ca2d49795228a49c429592ae2b28b93109f44cb902f96653c568870a25fc4b8a924e34c6790b2a681827c27c292ccbf9435c4f7)
(br 144
(k 8 18 0xd71472862869d95d0bb4b41a44785993e8192f33c4945b9a60d32ec7d15744c51d170b716a45c838eb22624c5c92f2ae4ed0b10a16a2e99e16a4785c96e25a5d85d8fa16a858e909f34c9888392513b43c759832364589d92f1d628a50d075cc2d485a5620616a7b92f15a2ac5787d1a62ccd70f72de42c2dd0725e3ac579711024b4938a297635ca3a2e6c8514cf13b2ed01113274a39631a62ec4bc9741c27cad87f2da52c8d95e22ea193b097a0e67867a6213156d0312f4ac274a192f22e2045c8d316a21452c8d9032da4acc19b26b86b90b2cc9389d91319e26cc190720627c5991b43cc3)
(br 64
(k 8 20 0x6c99e8588786c9ee49c3b91312e30c97aa634c6b84d10a41c56c438b18aca5a979314c49592516a4bca19ee1ee698ab90f1ee748969c616a938ab907296b9849d2d176b7861a8e07b11e628b70fe49c7596916a51c4ba2611e1ac851ae8b89589ba1e49cb58971a623ca392525e35c83a7619e4b45a87b36c2ec2ec9f07f4dc4b89b9b245c2eca598622e93874a1e0cc1fc7b8eb22e274428a935c30c6794f25620c18cd7136518628cf24649c4c43e8d912549cb59ee1ee49c67afa1eeb1843cc529e8b84f98622e6b96613e5682440f5451b27b86b15a13e6191734c29e4eca38d92165d90e0d21b258cc30f72ecb50bb36d03)
(k 9 32 0x9f40cb892b10328c148ab15a2ec5b8b30922e44981a5172567b85c86956428c4f8e214641d2f0d916e2b41083d0aa194498bb0b71862ecb88eb1ac53c7ba5e31251861ab218a2482ec9796545c4787b2a641cb90dc45d131b615d0bb2de4ac9782ec3d12622d1710a5a44b8d73642e85da0e3482750f2764b4b28d725e41d890f718a2ec43a062ba898ad2022ba1441dc691c42e46c8420d20250fa25d5d10a1544e86115a6c88714644c2e46991718a9585d0e41f43f88b0ce20ca397712e25e4b5170a22b4a78b71033dc438a35c42e4db0052024b4b893b5644506946cae249cea8d719e34c69117564e49512d24e43152b0c28d235c458aa1241545118651430c498b2a2e206126594d9114ad94728a50c3991324a6292f10342c2ac911032ec9582ec2298a7b87592e1866b8478b734c54ccf1a440c228e20ce36451897176245570d907a5644388f19e2746b9512f26247d01fcd930c5b92f25644c8588713625c5190f0c53dc4986297633c56812ae88b9b62bc1b2618bb1b621c4e88f1265a9d22241a40d234d033dcba8871465748988905a87d35ca58e317623687ae20fa9788992f16a85881833d7d1ee44d4f1c6145a10b541c4ec95a022dc4945d88796a6d86792222641ca28bb10a2d46dab20c52c62ac9b8451a63a5031012dc5d8b9067a065a8478f638c1ec405532cc43d7b0d744c4052b0f719e44c5ba1621e40c5114f1035ac898db5644ac6daba0d256428a0e45869823c578489ee3482924616c3f86510e1222898a7144489d08a1661e8e90eb5c45bca39ae1a635cb714b4041c67b97618a4b44b8f72ae38c599691721dc428b744c5a8718d736c514758459762ae718b31572e45a90f16e36d5945ca9))))
(br 144
(br 108
(k 9 28 0xb7857c87a62514758cd27e51c938b50b745c54d250f72bc9786895325e25c7593328e8188797634c49c8b986a187723603dd435dcb187315e33d3127622e748ab10f26c2dd471253ac5d8d30b346c28687aaa2eeab8c309b22e97ab61333dc858b919a51caf93f25e2ac698af10b3a45691b1d6958668c315a34c978af16e2e4b091b0f7494d70598c345c9789b0d13dc5499503f98622e5b89b35c2066ba6622e8583b8f74ac45cbb40419e5550b25612eab84fabe2d445d5b20212e3b8ad0cf13e598aa89da86494ab90e2ac5188b95b2ae578b790f49c404ab92b1366b84049b46c6986ba667d96a3443a4cd26656c3448f27224cb68210e927cc58fb24a4bc2f6a192513e2e4498d11526787b0cd28c2dc3e9332b63ec66881564515010e91a627cad0b50858cf0d645a8655c8090325e0ee8b93931620699869ab63169289c9425d86989f1d2958548bb2b645c6995e34249c348af3325642287d1a22a555066a862ec9992522e62c2ecaf1a27585c8b51012a4978770692dc2144188a0ea5085a84216e1a4510770d24089b0cd2863d8348fa0be2dcd30b92b4d70e68612020d43eb420440e939082604928b6972644256b6850d6d22c2a8d313340c9384056d4e44ad571a40d245ab20825089f95513f654a29252de5648584b8ee4b4a39021d20d20d20f95322c3b86124e284519a558450cac8fb2ae284d107594650c9f8d31d225e3d89f96e27e928a1a4e40c28643d6151d8930d07)
(br 128
(k 8 29 0x9e22cb72562722be508fe274428d204442d030758d24d85a4690c43ec2ecb8ad242c410958d71f634b422cc27c5b82dcaf2168b872022916348b350c30c7d0174a12723485096e41c598f718415e34ba20841ec6b92f27e21c4289f073176508ad0fb2bc55cb730a2ae598f76242ea619b530a4e42e8ad1ee4cc8b8bb144186ca86b8a9b122066696b19e13e7d88b9662d2a18d21843e8e20a298626c9997513a4fc45838838b2a668d222e5984e8fa3dd591390cd6243e95936c2066193b1664b4d11331a2548819390cf26c40d0b15a1865b845a7e1f433d6b26616930d171ee15e6249989735c0d29cba22d21085b9b61b1225710a225e4ec9993f1d62ec678a32863dc458db564624a91a20c87b8679f61ae8b8bb13126656cb09452724ac9d98910b40c678b313e08ab88349361162e9861164ec4ec4526640c568b350c11e1c4451123dc5d9a114445ca90311763dc4d9071f4e9)
(k 9 27 0x43c42ccf22e41ccc90315e4b412e85861a1e2cc1c87d12f2ec1349c95f3ec43cb71a210342d270bb44c56d1710335c272678cd16e3444f8e52b22e485a0e21e12683ae63024ed33067ab296b1a10f1a48389593b2e42895910e1761c8a91b6344668b316e35c918cf16a27c11159216494838c68d2664749131ae2b41a44c5592e41853316e2d4f705d94219a34c7d8b522650c95ab2684278d70cd24c14213c5b8611a4cf0b53dc1ee5a8a32e432a388b93941722ec5793e51c2e4e506199e9c8f70fa184491331766d844c858fb4ec8b1b50b52e4d11023a82ec678ac8c6214c484f1d41c8e516611e18c56c9f1ae2cc166c68729c87d92b20e3341c8e51666850b1ee344548c688b9523449c8fb16a2144d1d2128ad9472665b428eb19335bd63584b68772ae4cc7293933c3d8a93320fa4f8d114724d0717249c334a3a562569d8548fb26634cc29550fa6b87da362668b85b82dd450f65d8af2aa1d2939991ae2e49c9ee13b3346b8d1186898c491b1ee45c3e88d94622c41ca110f3941a4b510a2ac584d1256256548839a61a6498ab8c34b45c99912b40d0b22416e7d92722e2767b8d711712b3ed6910f51c565030819ee57c898c327651cab91b25e1a68b90f1763947d8d74c41862ed8925a92856454a5a3ec6b9730d740c688931ee2d45ccb941c0d22dc5cab255c9d8d71123ed330fb18543c898d720e45c2ed7307d51c1f48b88f2e2999252062d4e90618b5564759251f6344938d71d244cb48b96643ec30cac99e3dc21cb70c22a4479692bc9d)))
(br 146
(k 9 30 0x1270af0db544678cd0b75bcad9472660af36d2f08f1ec44cc328a16636d810579523656543c9693b11b1b67d838c5b94f10e61c6796f2f249d3f1f64dcad93328a4b49d93e35c4b46c8a93dc56c6b93b26e33c7ba5613349caf8b71a65d8d32b638c53cb919e724c8b121ec6189f98917630d7b306186898979465942cac491361434c5c8a227e668d68cd186bc86caa20d927dd10b968427cbc90207d27c549121522e4ad97919a5bcc191311225e678e354d070969691722859930a7446440ab314a90939ee5c8c301c8d28785d2462ec4bcd72d2b08fb30a144509b221c6d8cd2262242a4628d7186334a38a15c427e629d22d240a2e02cc3d9ee244698349d22ecd915e35c618a10d744c669471f68b8d09b628ec48969021b6bca621ee18916e312619b231aaa8850a22b4558b941ccc92d3a25c45c5172d24cc8d9a2098a1ea78bb1ee0a95946186b0b32ed1711726e9188b8c321e25c5a8989761a66c8d715b2d22d46db3260cc493629e998ad0ad102a88599693444bc49c815e44bd2b0e90a2345851ad332614579792241d28b98918917f34cf716533c3dd1b2d24cc225515c435cb192d28a49cc28d141d03)
(br 150
(k 9 28 0x1166287d25e53cc493316e134838629ad0cf274811d6244228b725e41c89aba2fe4dd1731489869a4e22e34d0b11336c4fc9799e14f22d070d32dca90c519eb883148b2841132dc41c8f19e408af30c30ce556413327438c4cd0b314ae9892a46d8e52e246c898a1186b08678a10fa40c750b718a4cd651892261f41890315a4cc5b8691023346191210330c610838d72865845b8b326e46cb2893a16548989ca334308c32e2081224b5a2657446cdb5e42cc41c0e50b5e48b92f19a2b4248b8b32204d10c4971224988491ae46cfb1232b646cb8861a2635c95aa21890db28d4f1d642c389331421847d8c31222cc688510d24ad0108916e2bc394d32a24ac9388b1b6246818b3113124628d70691ca7b8cf15d46cc681c9593445e47d8d71a64ac8d8af19e14681ae20d22ec6288a15e3941768b8d70fa30d571170c427c731136344590314f34c6891b28428e8391325646c9385d86275834a022453915d0c334452cac8459522dc668839022c2af92b24e3dd170f72ccc487da361f6a981226284fab230c5d8d31ae2bd174c43ed790c354448d43048861092224a89916941c8f70689862cc3108a55412b26e6897528aac90261433ca91562b4334bb0b0a2e438ad8e314655ca88aca6e5b87bb1250cbc91b42c42c11454a368084acad8cd1c623c5697b16e8b8a9202344919435c4d9)
(k 9 44 0x46c450d14ac27d330d12b6918c299e4bc51cc31762364cc3292b1ee33cb29532266286186940cd082753310b10b55c8590312626cb189713e2ec1e95517d34cf7045127124e945c5188ba6612742c3495733c6b90127626655c3b8812dc1d2939160d745d450c552c3dc679b60458e936497a2e36d0f09f12349c6b90f1b640434ad62a65ecc7af218a8988190b624a90b730c0d33dc85861aae2b4d694745c1ee40916594a8901312e080d93dd2726635c6d92f1768b9751630ab24e61c9b8d914648c8795b53c998d70a333c6d92f15e4ac3a8ad40c22c81a96284619132a2cc93910306910242c718ad1527b91321e25c6d93310f1165c88999a2ca618b71ae1162e650c458511b255ce90d65149c9531032b6618ad2660d25d86192e1032cc5d95638c0d93dcc51d20f4ba94512e594a904d9ee244919371522ec859a61c625c4f8751862ecb90748d21ac388652ea25c548c31022ec698cd2dc334ad9421d26b8334f72066d87ba268baba0599b25496516e34c6796b1463348993910154cbc85c9b6152858ae91740c5e4813122f2624144d91a635c6d8a11026345b95717245c2a4912722ca8793319aa781a55d067a728790b3123643713922661a3608a1b24e47189b1a46d9a115e624610879b646c1a66c89caca2e4a38db1ae4051715d4ac579f622e1773dd5928622ca894726e1ec44d653121c693828a9e4cc44d1b25e16e6993b1422ac618ae8bba2e4cca591b0b74ecc0a1621648cc495d23c4cc9710b3ec1b28b8a92a24cc9592328e54c698ab25e30d0315d12b40ccf102688668c31172ec748b90e33ec9987d8cd2dc2a50f1a61a254c1c53933c17b43ce31f640c22cf713334c69395310d10d12662bc9586113668461a2e83971)))))))
(br 164
(k 0 0 0x0)
(br 82
(br 172
(br 134
(br 140
(k 9 31 0x4dcb29311d64ec3490b03945cbf07d2cc45c5397222c25a8587f2062bcc303930c9114e5748f945276276b884912a204388b315228c458b516e36c959c67649183a48f8a95e4488712ec1861c88b8c3594244bb1662543e8a909416e42c3589f62c25a5b92b25e2d4599ee38cec85c871624918a712d264d10204819575e417c7d15e19c4789a24c208510ba2542a4690e25c4688b513216a1c99e17642ca58989ee3ac6d8d31a22e449897a3e0bb4dca590f28e47d030b94ac4b45527612d264b088576440d7d14b48c4b5210429611322bcc08b75942fd4f2763acbe87d55c1029695d2626c45c8d12c21c4cf0d31ca4b49087d12a2ecae96109434c8f92124651c728d119e2bc5db0a0b9574619a12d47502a6b2a6e6146a5450994b4851a61940a41d499204514688ba17e4b4490854c46752318513234c7119e0ea5d85a9d2a88c480825c9a21ec3286915e34c458a70e330c1caca5744882fd0b25a43c598a71c64ac9d8f73b24c8b295d2a2678b293b3a43a5230e92ec4ec98b622dab89210bf15e33a9d92f2464846796a22e4ecb68e92464aca19472c62d4879bd3624856104c9372fc4f98910b3ac698712c23a4b88bb15e48c67b0a4e854854a5a5a4819512ae7640a2b0b62094a787538a27453869052114ae881172124c5)
(br 156
(k 8 25 0x18d26c9b861a8656c81aaa6749093125a134ae8cf17317b4b4ce97d2ba4c49096e5142d4aab361576349f93125a4dd5313b28ac48a18e325a728bbada22e47d850ae8ea53c898e515d31ac48a7b6a3ec8b9612a65b49892d51c54c8996b29e43c3891f0e54ec53d8554428a8092d2b6394aa91f1722ec719471ee978aa89ba2e3ec5390325a3ac988c319e19e728aaa76514d30450fb2546183888219445c3ac35b0a5b4cd9c511730c3354518529c898b913b2a6458d20ee18638a5a10634c498bb0e43dc8f913244c5)
(k 9 30 0x57d1f14338c38d4711f1c68585a8a94fc22c22ca92ec2164dd650712ed170bf126b085951712f47cc51d90912ecb088b2d630c5b8d31a25953b2e219e3ec558d114e34c228bb2f21f629d2f18a19e4f826cdb2e4624a38b957d230d32ba21e5d88f97e2dc598cd11614eb585fa7e1169d8bc8bf2d46186da267483a454b1a1243148b1023445c9a110a624918bda963ac698668d31d238891a7e9589d8d309b917634bc95f1a629c5b92319e654b495b04d0ea1ee5c9a11ad714b081a27b8e329ec69696c50f3945a53f2161172fc618b4a7e0e32a4d11a642c818cf10f48c66aca11324630d8d0b738c699c92166c54b18d10acc87d91727e2e57d117152ae89186c5571c4c54c429cb292b0f64bc6193206955c6682745b264488a70992cc2a47284912636c6687528c2fc348fb14e42c7317122c0e5550f719aa284c85f8d24d85fac60b755c4e8b297e5542654504a48d3f0a909142d030514991468598609f0812fd0b13624ca794510b3442fd4704d124124a73ac2a45096d2be1ee285571221c65f8eb14e30caf02747d584bb0759651a4275951f647c5789314e1225d8cf0a95142a4491ca28cd317908b2f245d610af0a41c9b13152d0711f612e28a23ccf07210a2d43d97e48c3ecbb15e2dc22cd308b124a914730c538a10931a225c8512c319070f627c7d88f1562dc2288b12f48c248bb14e3626183118d28433c390fa1a4714bf18134cb90348d11343a8ba9085b88f91704b9321549d90b16a5f875986485452620e26288f976122689231428082ae5c85ca565ac9f8bb5140925c9ca27444c7530a43cb882e54548c4aca10ca1744092d03449747c6196b31244c109a90394b43a8a315e28a2dce50d114517e6694f15ece8c3b0a43c9f83da460ca5a842a0229e4e93231551)))
(br 150
(br 133
(k 9 26 0x268bf10233c498bb18a102998409f611e1487db561f6bb83e89f18a45c5d85fb2224d3128e03eaea268d30721247d8c50b745c5d8933224cd5d07d16644cd493b1f64282dcd117e51ca289310a2748b93f38c2dd894ac9394b1262147d85b10638c3d84f11e44c839171565944f8d31613145b91623e28cab8870390ea44c4789d2dc5149d9272a42fc3a9ee22c4a89f9ca23e67847d3740c10a266c597e21c2d91f28a55c678fb4ac69433cd118662cb308ba5641ca3851a26514458fb1ca2a4538eb24c990cf16e1cca108f19145c718b713e1cc6782519a13a618aa9d622eab82692228410aaa9950bacc899932242538fb0a907117e4849892f12229c1088f0296946791f2741283909a5d424aba1225149d88b14266455d131d649c668bb59428e54824aba4a8ce9ca33a31aaa8b292a314728ea3486753b07d52c5b93113154c1d5951315943269bb1610e4ec8f083b8a6249da8e16e28e52cbf2ac34a68965544a282dc9f13b33ce515328a8f89b8a58cf544a2917276598a5845a263ac5393327630c229473626281c5172ed190ae98616e0ba30c9f11e688d312a102628959171242cc4c96518a508598b721c1a6ba99e256c48ab8c310e2a45585496e06a62a7e2da13a68873262335210b72ec41c908909762cc5488399e2ac4849383315662cb711756c71867a560928989b95b19e2ac6692f28a34cf7584d9)
(k 9 32 0xa91a611e409ee1ee5385d15e1ee5da6212a43834c871eea28e50bb4841f6629450a959472a4e15e49cdb1d61366188f8aa9864dc998eb23297825e4cd1f2563ed5d2725c4728952424dccd0c319a4c82dcf70f727c8f92f0b734c999372322ac759a213f09153c692be29e8c9471762bc38d1f0495dc2687527226427c2dc6933490862a8a5fa2e1761ee3642487d24e22c4d8e5256519192de4fcaf8689562bc3d8690a889d1b248c578693dc9d96623cc492f0599162dc27c7d0d92bc4e46c8a9114c50d924e31423ce32a215e9793b12728cc30a31324844a89b0d24ac3b93722e23c5787d1f66243d92f0d92ec730c53ac544938e336c0a33dc5d91f0c50b628c21c7138c7d1362dc45c9da425443156527213a6882dca3264a286892218a618eb2fd1319e19a5d96510e28c7b8e319e978af1ca5b4a58eb2ba53c4c95116e4e44bd1327609f48cd112f0b74ec61a4e1a2484bf0cf26695818690af2a384fd1333251cc514527e5949599b24e27c91a3e1863acab8c517618951d2128a47c5493b46430ca388f15e2fc6759513e24230d5b12a25e68861ba22a451c57b5a1864bce305d8ee2f6d68bf152998758c514734c204bb1162bc4b14547c46475842b2ab28a38e339447d7706c99a26c719451a215e549f68ba0e26e15262989272176a395f12628a9f88b95e07145ca793933a3dcb696541c45c9d0f74ec41d2f0d15e441d2713919f4c5231790f72429899e0c3242388a94cc34c919320d328a334c51465c4489210492a41165489a2ba4e8392f219a3a8990a949c68a3e15234c48cc50c351c6893324e9584ad2304947d51098a6647c6990712649c458a795e262629452e218a9d89993b30c2fc8715333c4cd7910723e31467aa222e5d84eb120af2654746503))
(br 140
(br 162
(k 8 29 0x10326e618bb16e186ab867a461b68f84c8ca206938715943947493e0729d8729022fc5982a8b29226888b165724344a90bb2541520e565684345850819a24ec898e321e1a4558c32162444f88b16a2cc5f9a11026148b90a13706939445854976b285f90f47c679132ba20440d9b3121335e55311f17e8584dc5fa0661867537614226688451022ae61a4e0d22be3da4626638c678551ee2045d9857242fc678b29b645da1134958174e5163204458b503d88209a4090a1a2498276a9b3a3881088b16a204d48e51145d830c598b510a4ec8f88b17e074990221345d9d2a8834c38cbf19e44ca91d25e445c2a5035ac22d5d0999233a45c83d29c4dc999862ea175a92766282ec9d90b19e2687115290855cb193312b26649cbe89717e7b93b0b5186a88673442fcdb0972dc3448b09133c2641d072144b086888a1a41c52118a2ed01)
(k 9 27 0x1474cca584c497b4a5450f1761725ec53caf41c50cc30989a22d49194f25e49ca889944c41d3b12f42c34c4c49d8a70ce21cc497e33c858bb40c20658cdeaa614750d7b29663cc0af22265458518b0c345c938b922642cd6861b465e44f8c58ee2d4498c790724e51c4dcf740c694db1a62066789bb0a226438bb1ac4c49984297b62c3d95126e17e81871b5a0d249899b0a29c25e6190316e52d0b24e36c4385f9a61a69186199e47897881a6e48c98867a1e41c45cf72262ecc29d20878db47c2e493256244712a242ca384cc9b92f55c67887a3e34c99137126bc8858674f716e42c489951b644c2684519e5e4a88e29889792b62445c490bf1a60d42651f2425d4a7979176124678b726e83829e47c4888b2e627c6d93722642d3109a8b8b52f2748a88aba1624c5b9d617f14b3a5571265445c84931452c999860bf2ae27c5d8f729e1c420e99aa22f68faa6266479751662963acb294f2663dd0b2461226984c99e21645d43075204bf21e5944884512a0711f4a884d3a45dcd112622c538db0e52ec679231662e5310204f723e2ccb490753cce94307491642cb48752ae5e4998bf1ee9b8a32a233c91834972628618e951c1a633c61aea908bb8c32a233a91a56286c4a06ae901))
(br 168
(k 7 30 0xe927233c629b52ea394268fa29c6c88187230c4bc6550343c1c57d0e910423e48d5d5b40e2818d9664688ba88191318a36d390d9344618688d621e2298919a174a111f22630c8788514444d2b12349c80a621d28590730a5c44c881)
(br 178
(k 9 32 0x328990e2364d10cf50cb68c50b91b20650b915653c618db1f647c628d206e3886c92a286ba881839172698718c5245171a221e9daba21e2862545f83898a2745757b2da344699610ba2151711412a34829c1c8cf18a3655d12230ce91a22e50b0d11b217e7b85d1221b2628850e209d4fc4515d3ec4e4a315e1a2878ae9b6898898b695d2ae50c1497d0ab2ae628d91168b85d9f61f66988f99e11f5548b957344a907b86ca2e29c6790f574578d31162548f90b08a124574488d23342e8852842acab87709a19cf745c4a96b1362e46d8a11764e49d85fa2621e45c509393442ecc30b93ec4e4a70f719a2ed030fb34c679ca23e50c1c4cd1b22e4be8a31422a65b8ab1032ec678878cd1b22ec6293938c4dd4715758440cc31a64ec574be97b2c65dd0b1f653d330d31861ca9c8b923e334628d949c80a6213745c229af1322d4a396114e50c20698a3e146a78af13944c4c4fb2de0a74c52f0cd43c9fa461a233d0733211734585)
(br 98
(k 8 31 0x3640e252cb493313a5488b8770baa269f93311630c52d0b1261028182488aae86cb3229c23e50ca9a06a793f28633c538b70e228c40c4d42ca5881a662065d8364f72a450c9327622eaa89fa2607717e4ed5d226b69d234a9385dd172569181a57516e55c2287714e0d49983491f11e1fc518af19e2443b97d2da664549d249c9192a09515e29db128411645c69266154228cd1863a45d09799b2a61160b3364690aa3345d8711427b87ba66ae88b9869c885ac2405311f61b283945)
(br 144
(br 114
(k 2 2 0xa1554b9)
(br 78
(k 8 26 0xe4878711ee1f4459720b618ca913e05f214512e20e25c5611765741726c95d0621c45d8ea1b2328698a92040b30852e48b8b75d45daaa52cca98115e1c49993b38ac6856cb097255c9db6212b5549992f0854dc8f8aa8aa8fa26c1f8c3072114e288114e22cbb16e1eeab84ad5511629cba8e65c4690d948c20458438aaa2dc8596a10b072aa90f03890aa9881b62194408cd08508a5481045cd5508521e33cc36c45388b16a5d4b88d20e2918baa765856d0aa97224cb085d95e55c214d92262045aafa1171a50104293327eaa96126e5c48b8bb2ae48cb6b0a2da41d89)
(k 9 30 0x3dd610a59132064dd6310b20e9f8859ee2dc668268ba0f62148b12a07212867902bc8618d21169c84798b24e2ec3dac2108d11662543e8859521444091f0821520f640af240c20e4593723e27e7d92b1242a46687d1ee2d4898619130f66886925608b18647c2287d256248410725c90a0691762d44a8b35845d1070fb615390ad9f64dca18f723e5f466a2e6c85e5272c66a4ad92f26e22e9c92b6840389f6216458d2b08db08b30c4286c8820e2288a71634e45f8f72f22d410a694558bf1862543e871144b092f34501029d371f625e8b93913640c688ab0b72e2619b22fc958712766987b9851364ac42c61885892204246899031374c43653b0a33ec2fd075e40d49b861a0ea386c8a134c42d8505c9b234aea3121312a62e4f71425c4c49b29c87b89599727650d3963442c51cc4979614ca9b52623883dcba8a720e0946197d19a2dcc488b266285791a51723a8d3272d88389313120e2bc8aaae830c838a913b33c668bb364128ba9a63444e45c869284d88550e2b68af1030a10e23a85d95e2c27b97912647c0a742da93020e2a196d2ea26c5b59316e5f830cbc8db0923a8b92da26c93ae61b12bc5a93f2f222ccd03dc754dc579312563ec8386d892254459a60e2284d104920422e5f9522c21421a45da728082e45d8310aa1a84103e8af116154a14e4668698bb116348284d110e44c4596e07b4e4b30508faa38584a116e2ccc0b8a2722885d8630a2548144548fa5182dd5305994222c8097128a40c89b8a4cc344a70b714e43c509720b530d470f716e5492f0a13343442109f98634897a72428858851ee51cbc8d32661865b8a723e256818ba87d152838921662ec950a71a5166ba84294244c878b51ee2ec8136555)))
(k 9 29 0x5c8ea10b47c5b89f92f43c579b2174248e90e21a447c958db2ea2bc748511b22cca910f7644ad8b06ca3e5d89f89fa167d87da2629e4ece50694a92c29f8e526649cc583891f2bcb98a1272255170bb26643c2a8fb14e3dc8591f1b20d92ec7d0ba1c43a8cd1422683944ad172fc698490d88e20e47283533a5d8878bb3a42eca124e11645ccd1f613a898751a24083dcbaa2e50c5489d1a61ee9f8c309ca26c185d51f3ec6790b0f752c50c9da1e22e9582489b2568184ad0b19a47c9d84d116276698599b22ae4e48796e09b40cbb0bb44c34cfb13f30c2dc8799e22e729d20d33dca189ba164ed3303717323ea99b52ee38c4cd0f10f4ec2be8f8e34bc45ccd1a61144bc959863620bf2ec9d42c715741553452713b28a4bca98e92ea8f8939221221c9852f658c8f95527e22cd68db1762fc388af0c32dd39142186244388b52640e49b1d2665171275b48597140413b344a991f1754fc97a2639453933206bc84c4f72264fc5cd0f32e0f6a18cf11321e978819ca13a548689a649c2748b90f5b4c48b515e41d23))))))))
(br 140
(br 114
(k 9 24 0x16a4cc30d03264538e30ee2dd0f1392bc5448f13b53c4ecb913729e4bcdb12f44c53cf7061a8e8b897a1646c33d231391869384eccf25e41c8b92712269842897a4e2869d89315116a898678ee2768689391e53cd105da264dca795757441c8797114e36cc798521a34c8d8f72b655c42cbb10b53c49d032ba45d1f0e319e14e33cc314344c30d0b0bf3dc30d2710d2dc0d69da6612f12257a3e9684586984a8c2288d105ca4e4b8b09522d4094308d11160e2c48420ad1443387b1a26446787116a4884107217e2e461917152ba8488b517448ce90478d61fc8f8a91a23dc558890f72e45a8309264c85d56912225ca390b27633c2ecc334222e1c591137604248450b52666449d9d20e41a693b121a651c8595324e4ec9689522c3dc2d4cf2261c4b1a4607f094748db2463dc5c8b52641392fcbb19e25c5b8990cf30c611a5450818ea104ba85d1b64ec4a8108e24bc3450f1032444ec5f95d44c744144429728b8899d23425489d96b15624c8d90d2ba2e4818498e319e2ad3313653c8f88b10d34c06e2e5170ea53c4f8af19e6d8b712a1c62ac6d83925e7b8ba8f719e308d216e9182e46118926c45c9707a2a45388b13a2541c8e92ed31)
(br 134
(k 9 33 0xa2a2ecea622ecb0b061142e4db21651c389d505f9222a4f72f27245849d94f342c086997699817ecea625e4d6a6e28eb7822e3159133e4dd45176b48c59a51453dcb785f92647c5d93b35a1c4510489eeab80d4bf28e61c5b8a92c24ec6d8892641229893b2545e4c793752c1c64295e10a2a51b0db172315231a128ccc9710a993b2e242842842124a3923262042388d15440844dc4c92212eb88af2462dc8b8cf15274806b1d49917228d5111233a3888b09a104228229d227c548b88a23dc489c50d24e81062c23593b1dc0d49f2fc5586190b0c634ca30751325b84c9521863ac8b0a91324a80724897e584db0af38a27c5388b1b630cb888933c5c44c9a208a5c4c51611c43dcbb4b435c628a939234cb18d12962642369d896a9e58ca197b2fc5d8bda1e216ce96917229ecc8e94bc186a2937262744514248911524bc9925aae82dca28a1aae17ed290f2d24c8a70c30944b8d317228a9886948790a094ab839132688a1a462ec19e2dd3b28625c758c31a62eccc98124651c8794558425e3a8e21914b461981332224389a92d222c9190f1a24e8618995c44b44caba3a589)
(br 104
(k 9 28 0x2fd2d13e1ee3b8eb25e12f5e4c318b49c5159d03096e9290b07b91349475957085514ae896a0e16e808e32462ba8588987ea1830c5ba5a4785c52d4ec4045b95a21e45c9996d1d634c9194f2762b4a89b22264988785f91726e43c928a924651c5693221c4a8db1a63dc93a0617911e618d912644c264b72ac4947154524642cba92729e574cf0488eb1265f93914633c938ad13e4bc859232768f821eb89012143a8190922e21c9450ca1c42145f92f14450d9d0991714b57917123c51d5d0329c92f24e084ce94f28a4942e82515322e428ab13a0e44a8913644985f8f740c1ac5b99e1a5156244458eb5151f1131d61450b17148dd1050c9d1324ec42969494568212ea092a284c95d33245ca2a7218485972186061a8645aa63ac4986ca7648c8f8430c319c48cd31431263ac8791f14548c9da060d644c911271724e844c9da8e5f88390f17e97901216c48574a28a97443a245c5121454c611b62544889d2ea98833cd92062067b84289a45ca98a191655c3dc309710e22448b9331ac3ac5c8722064e881a762724995121647cb5)
(k 9 27 0x8b1eeae8971a643c4993310a47c579612ae2261dd2d27c3388b14e2ec428af2464ccab92d13242c8f9d6185495951630eb25a22b0212d216ae8f7286bb96d0a58bf17647cb4aba43caba9e21e4b52709c8771a41c9694c43dc56a8a684684448578bf1a619c19cbb1a45144516e29eb887107725a4c8629d24a8348a19a62ec49cb926e26e8596926612d1a53104555c7582fc6943c52c4dd9508a585450b9175314ce91f2867147490f68422c290451d6b886993217e5a8578bf05d27c979ae17e8095230a18c129ad332174308b50e22e2748bf18a42ca39311432a655cb89890ee6cca885ad174e41c57d139186296a89ad51c3a4a99d628e5183487b48c1ac494e913233c2653310e2b44cc7123647c45cf73120eb21e33c5c89954d390eb28c1c5510a794652d2309c9ae3a461a8e228a18a89d658d0b0b90bf0c3074a1899ad61dc5d9c519e2e49c89ca465a4691461853157421618c991a6514628bb4b42fc96a761221d2698d911649c9d81a4bb146174ba9270a72461fc309a62fc1e92d1124ece898a14e6786995e1c43dd330af2649513713745c998ab2ae28a8f92328e49c8789295e23e678679161125a8bb12d28c5d4950bb25a7b8cea62176498b88bb1ee47ca39313a42157d2a5030c29321321a61d65d8991222b454cbf26617e34d510992d4c4aba49c9d8624952662652d1368185691211722ca886715e8784c85d99e3dc8b92f28e214718af1124ed250b516e2fc5d834a1e6642e8720b7224978cf68425a5d90f24e4ec578d744c33c3889110a8086b92529e4ec898892a2b888188d8e340433cf72ba43c4993117234c4c4bb15d09444c892a4db))))
(br 146
(br 134
(k 9 22 0x27e53ce09070d715d53c61a5e2be9b9970cd50c4bd130a2286314508f745c35ca7b0218a5e4eb0998a90a92fc899811a4968cd1ee2d25eca18a145cbca622622dc838d71562a68f8f70d730cc09792263ac5fb1218b4c5471a92f26253b0cf0a94ccae93727e4bc688ab22650c7491f0cd38c62a461696244688b2620845497604e87252c518c51048b8a71173a47b8bb2765e4a392335a5c8669433122c67491327e4c435c5f8fe2ac308490a24c46888a0f666874aa615635cb907f30c6285c91aa387488d2ec6a4c49812ee4c44f8391311d4898e948c13229e44d471eca99630a761c4f891a06234890850ba2ec248d318a234818511d61843a471085510a79121d69b9171ee51c8d84ba665e444d2d1ae18a4dd3b2ba07f3ac4895f0eb334578f70f745c9783493630c27496a2610a56c8d95d2064b4919532f244c6b91f1c633d632764c83189b0bf29c898cd11a1145085395e19e4f91711b22c488458912ec29cc30c315e2dc9d8a1176244773a571)
(br 104
(k 8 28 0x24e41c50c2652719e60449d172b61535449c95b58cc30979865083f90e2d2a784c9ee4ec29d1f2460a130c5393b5c440cab1c15a4a88611466c87111a1ec488491562249789f08947c2dce313a3ac6da260f75c4a913920630254c4fd172a257c698a72768f8cf13b41c47c3906108a6fcf71551473ad992fc0b7364cd0e230c2895a2e20394e49f142644c087b2a24ecb5107089aa254d1f2466c42659911f5a4aa98108245c1c97219a16e838ab17e2a42892d0e09471ac758db17e898b51724ed611bf13f2dca99272862e41ca6228e2fca79692be27c9189d25e29c53ccf1862267586792f17e48c4fd470d944d0710314344c97a7660444c978c6aa6b085c8c316e51c508db19a19e3dd3f4c40fe50c4d8d319a1ac479552fc4e92316a31e5b8e319eb88898a3a8658c33c668e34bc51d273021b2b08a79ee2a29189f9231165c4818b54e462c898a3116234918a915a2d46d9d61032a53143d89)
(br 84
(k 8 27 0x2fc9894f43c9b93311234c43cbb28618aa389b5c44495f1b229eb08229ae226459370c54bc3152326615e5d8d319e2d2214b90c549c51c97a629f86b9714b4246899ee10a5a88990f18a60c3d8991a62dcfb0d912e2dc20caf1311221dca593728653cbf11335c35c990bb5a45a85f90a1ee224d30ae89d1d6349692e43146c9d217b5c4988eb18a54c50d4f17257ca393725e34c5a8991f68fa2e09f97e8f8d925e3dc488c50f634c9b8cf26649d3b0d701fd1f114678bb1ee224bf24e2d25d4b90f72d458c4e93710649c44a762d24bc8785d1122ac5a9b222e352b891b26649c9b95f1123a4b48a32960e2a993b3142c65f82298a4ec6c8a22f647ca78a311a2e46790f26652cc4822a3607a4ed696043dc9694b2864bc4b5315e44c46d92f21e4dc7b93f2665ecbc94b48c10a4e8772461c44d8b526503)
(br 174
(k 9 30 0x1531a657c1a6176899b2286988989eeb49311221c4468eb1c625c5a89b186314af8bf1a62ec7d8f74fc4c43899129e244cca5a27e26253c5fad2c084fce95c51705d862916349a115a1d41dc9908b26cc49422963a47ba36226a8844d3f1174e4a895319e4cc8d88fa1e6d8b186d8f74e4a884e5171995451311753c43d7710f1d6c0889af2a38af9434ec2e22443a4d92f6262b48eb1862866295b13f27d1708bb2e3b83152f1b230d0f05f8c316a3343896945c6c8bb26c969330b1a2e1d69f8f726656cd4a6e0d70c68b8eb1437044f8cf21e6649992d30e58d5312f62419a8b8d911f35c5cabe5e42e45f89b2be2645a8db2e218a3dcd710e3ac3dd7714633c9995b4e42d28b8f746c4e52312f22ea583a49c9d119a52ccca2e0b94c47594f50caf874a5e6042363491714633c1a4d95a4bc87b8e919a2d4568512649183a4bf17630cbb8eb2d24e42084d2465e5710c42645c92f1862467584c51f1d67490f1b25c5510bb17e34d3b40c53c264978910d2604bb85c93948d0318b45c615471034ed07)
(k 9 26 0x992c2a99170749726a4bc90a1042742bd611a445d472720b944c748a31ee1164c90f19e0d2669b213454444cd91441766d8cd284296348db2062065c9131d234cbc9510e91949f0db2063348b91a13245c7110f28626c2745aa062463347b8d7236458c32763ec4ed1325ecf8eb16930c3ad390af46c56874a8e4b49d88f93b3ec4ec8fa264482f90310629c1c8470cf7044690a16a3145d15f58420616e2fc619692741783a3dc4d840c89214a88ad06a44c1c93227227d7904e87b13611c2786313e20c2bc4294725a47c8d93b22430c2d88b44c1d62d43b0223385d1a44ec6511a544410c528407b40c7d8a70ee2dc4693b18644c890ba2684581dc40c5f9d64e95b1a4a19532d25444191b334618d72760c6899d258450d7912d3ec335390cd28421413a1fc42a7e45ce92665449f09f234451170c540c7d8f711744c27d3313a13e30c89af213eb098111711b40c7b8c61140c41cc891161392764bc7b91323658431862578410222142689d16a3498914440c5f95111a2ec5b8c52c24e461122b8931)))))
(br 184
(k 8 28 0xbcaae5b9531421a4a38a3a863dc68852cd7664a889112f34c5da1a4fc6293910d45c548628a916e394688fb47c16e7b89ca6e4bc3dd571ae36c9f87ba2e1a418d4312227228cc51173ad130a989ba2e284a19832ae5b8af14e5544f8fb19e34c629cf2666ca5a53c87843426e47cd31162dc8990a2ec5a9120841a8ad05d48c6297502eca74bc0a52327644ce912325a3ac53886a3e21a9789110f30c728ad1a62d4990992a45e4548c511f3a5010f73644b4548c52f6112a194f2028b9395144e44b48f8a717e36c7b9012644896916a2267d8e91b24bc404a90fb45c3f88d10d1b669896aba21a4e55121e23e4350329e4fd1b)
(br 150
(k 9 32 0x11306686e16e45891434728ad1892540e5b10729f69c8db2060921ca9ca2e11b3ed33089604ae85482bc549390dc511224cc5f8291c416e458bb12a4e48b9330f6334568c517e9894513e6b4a598f27e54c9b95733235d6124e24e2dc4e8c544c1894722e40c9895d30c3ec9c90322e538272449ca53c999ad22e139394858a20a2868db2ba4c4610850e2228272728721ca8b90b186434489812624cc4589528414414e8f9392c264498b12654c294f062114ae8db10d24e3893354433c5f8a70851449c82a50d0e4228c340435c678c512a1d44887294273cd48511896041748b0ca312248bf0c24cc569510842ec8b8e50714e4262144a922c62581186184568a71d64cca88a174405692a9885d072584b6889322665171a12c254889b1246ca89b21ca45c4584910a664d886119a29c7586985d19e18a578b71f619e728490e2214394cd1570dc336628af16e45814283a2e2ae7d8b71ee33c8d90130e5ac2eca72062282287daba22c6796b2c2664c68a71d618a7215e2ec628492ba3ad811311574e49d90d226404759890c2224bf1170e555cc31612263dc308a719a3145f8c35141752547d93112761466a2e22e548335391366445b8c30a912a3357544c44dc50cf16e2e999202624d91171b2998d215219e6c89d25e3ac4e48990d10a619813441ad4ec9f8eb1ae2ac48a1a0cf1a68395e51cae9532ea21a9783956149c624ad0d746c10b49d614dc33cfb0d71a289828c3ba1a2445791b2fc2bd1f11b28e3dc699270f64bc569130538cf15aa893f2bcdb1370c62bd0308dac2c0844d2745c2fc6049d2a41d64ec50953584548db29e50cae94715a3ecc090323e45c91a6611e33c9f8af2aa624bc857952574d90f71b22bc728db11f3ec41cd314e33c44ca3236226759031221a21a28b8e530d3915705b2bc518bf19b54c17e518c6146c094508b28649c858d13ac2bd031222b41226250d30c44cd940499)
(br 170
(k 9 36 0x9e1a65f89b11e35c4a85eca91143dce928e8b88b0c229c628c30e90a92ecb90ca9d24cd911391d2428d2139394a115a9880e91034cc878e323e49c538a9394309c1392d8a621c82e440c9d8e32a65cc692fa705392027140483932a2b446c103394691748590721e0bb1ee51c808c505242c54a6238834b5a1ca898a13a45a80e9395b11ae314618a70e9254718ad352988a231ec88316843ec2dc55ca9216144628cd38a8b8a718638c568a1172c081e9122626c80d75ec094d325e404404819132a5310c23646294337a49c4e58d07a2264e88ba1e51c13a38a1612ae28548923343944fcb7214695a4072988b93445ec5a48590121e5ac5389f8819726888593b5ec3ed394c45a94b2861a28384fc6da6289867c8da7ec084a8c58d29524e48988d9762067489ca02285311b23aca190716a52c87aa6c497901a44591b2a47d9ad19a0a472b5249c509892721d4538c31722244e4611b25e45a81a45f8d94c4450723456111b08a4c88191766408a8b8345172546db0a1890e27298520e53c8790b3324cc8d9a1132a890d)
(br 141
(k 7 28 0x6d93929c692161c55d0c221a2288697e18c2e4c30e94fc4e4393a272444c868a10c2bc90110d116b485190f19ac48869520d2624669393ec17e748cd1762bce494f1a60d25482fd692e49c88545c5a4c48712660d27d9791d24a8348c321a08b3a5171f61849c8a223e3dc498a926638c4593b0b743c8985b9f62be3a457d690f75b46992745c2dc9da4672a622246c899)
(br 162
(k 8 27 0x318db139045a264bc344a70a992f246688bb1d27b895624ae8689b24cc38829c9992f574548e328e3946914730c31e919130ce23e33c97a7e3947ba4e1b27d84cd1f25ed08ae8459d21a2548c4a464e50f029c6940c30979172226548c31b249d0b0c509114e4a83915a2fc618514053115341c1c46c8c32da12a124574b90c51b22346d8b92a4b48628b497e1f67288b0db34c254f7071114618719729c9812d660cc89231b60341084911630c329691b226d5d04e4712fc4594f40c3942a4bf186ba8d217e5d4d11c91a25683490a988689128b84589116a114990c329e10a9b8f71012640bb4bc69ad21325a53f47c625810a3a3ea8849ac22864c447ca9176544a9a1e35247d3b08f8d32be42ca3ad2998c4913179176b086da62574a5a46099334679610d24bc488bf0b74045d95d1867488f809abfad225d331863144bd011764dc2894738a48c5a5311ee2c2ab98145d0d)
(k 9 33 0x11307ba2622ca90921465c9512464cc668a9844d3f1f629ca791f2f634ca19332462a46915aae8548693644bc4e46927654ca19c928e5e4c4a0623e25e819d21528085488788b10347c719611a4a89891722ba688869424cd0b10d23e544a99431a22a480834a266d80ba5f8db1a630c5c8bb1ee33450b3a6c424c9c8d90c507c9c9bf2862dcc58612a634cbf10f2aeb58a10712ec54d4f01b9d25c8999392b642d6915730c63cab9b2352918d212e53c6687f13a1d4308a11225d4549690e41c4e315aae961069ad2e49471a28b8c085395304f92f1c64cc8f8a716e2fcaf89d54c5084bd4323e53cf70d929e5c87b95b29eab8a7a1e8b82e69ca2e1eea195114253c878ad0c445cfb0d90db54d1310f2069d81723ec3745c459520ca0372dc5d89327644c46952244308ad206544391035e486aba625a124e2060e27490f2da5444683a45c903116134468129528b9132a20fb3a50f1a1274228a20462081ec7d88b2265c8c219e30c898d32442e5271332842e579052272334748d097244c228c321e344390b948c43c2e839434b482f6898931a638c679a229c5094f0bb3ec48d0d122226748898e2272618668d143d890bf1a657c468a914217e5b89b1f66242ec8b27638c5ad1311330c38d0d0bb28e4bc868fb3123a52313949c4e4cf05f9523a4a78b727657c9391325e2844d92331222c61a1e349ca98899)))))))))
(br 138
(br 97
(k 7 20 0x25624e7d90112b4cc8389784fa56a888b92b2a2a185c8b30c441c809432dc2fc27cfb22641cd69791463a459a5a2563054707d22e1d6598851d21648104f9d2ae84d9222562cc595175142cd19095a1626c26c50a1e4b4a587f13f5442e8af09d1663a42ea322dc28e9687f28a50ceb4344ad3d2564bcaf14610a53897aaa10a9988f0ee4f40a9651220ba3488697221e5b85c8af45cc0857a5a33ce5)
(k 9 28 0x23225a7b9534ec3f89b0fb50c33d0727a25e7294716e21a9198516b16f53c7d955296958a39a619e6c84b90f0fe244698d920e48c56d2f1824f4a3a7e25e8b95e2a67b95529e5993d3323644a90b1f641c4fc614549965784f8fe43c2a4679a61825188594e1f62a49e8b32ac25a5150b20e07f54cc10c14ec5acaf3465f454d4705399935626ccf654998fb4ac27655c4e89f1b232cb312a34cb70a919733c2f8770b31f4318c1102254cc8b595e29c999550cb26c32c539f634cdb10f16626c548839560da1fc879432ae27cb715e1433048c92d54c42d2b1792564b4609b61b6998578c13ec699ca15634c718912ae3645b94545d2709da5e1528f90127a2d4438db122036c974ecaf0c63dd191812029589f12b29c8390b2ba4cca29172fc17e4f89394527a5cc9d919256a987ba4623e3dc93a5a13f0b448aca0af16a2c20fab993d55c434912fc8f8871464ac7294f24e9789692725e8584bcdb21a4aca792324e21a7b8e50d23ed470ae94f4fca39650d224cb487724e28ca989d9ca838a88b328410a608a12ca2bc1686921a5b8978a92fe65c575472d653c4f51f16e2bab4887a322e6968fb13f28e93855d0f0af49ce516615e95897a0e1527b8a395d2323dc9689f96e3ed0b32c43c4acaf365130af2a232c5992d048a5e51c2fd2b12b2d49d12629c9193321612f2fd070db34c32d4512f2ac34ca10b33645b92722e7582f93b1ee66450d651262bc6d84dae653c27d2b2461b69782dcfb51c2dc8caba1c655c99a0e2265945b94512f46455d2b13341c4bd7312b24c5183b9ee16a3dcaf15d4f436d812fc3dc60838a7e5549e89fa561b6a18389d62bc27ce30b22cc93a3e1425143986d2ca6044792b086067284f710b1dc1b48513f24436d3313f1b65784f91925ccf10b155304a1a2e16e2fc5792712f15e7288fa7e614759330fb4ac9188fa8a45c47d550479b6554678af1dc45d0b34cb9))
(br 140
(br 162
(k 8 26 0x692a624cc28a992d2ca6091725612a1965aaba21e5c8858cb1c66145c93e0fe698ae97e16f44c8390321ea891f0b5186545810bd92b1d62e45991723e6084a24e2e44d87d0da5f44a99e3d8932a22cc29ca8aa61c4114051130b41e88b0d31fc544c300538c40c129220b93dc7186a1133049519e13662cbc8c3394014128ca27c25c7d04f9822ca1943e8971144d9130592446193d16538c6787f0e4d1042af21a2a8a1a10b06d394b90912d48b86512a1a42e91e1d61366095223e49c9d87d18611447c9b8cf27623c61aca24e30cc28ca1a449c6d2fa17501)
(br 114
(k 8 22 0x4bcc335ebda4e0c351d0329e24c33d230b54ec30c42aa616a2bcdb1272dc2bd170af0a330cd30c32464d88385398650c5188512648c9d8a916e688a19821463dc51c859a636c7197218b28668853a06544b59230b72869982e4d10cb30c898af23c23ca1893a8ea782bcc08f719e2048386524648af21362bc1d4b90392142c8189666084e8913a53d2561f41161dd0f22e1864cc6d8b31968184dccb44c9589799e0cb0d21943e9862dca787742c44c69a4625e44c2e4f721e49aba28e1d242cc315e25414e878a91562d485a5e2a27b8e324686830ccf1ee2dc3487b9072261d52715e2a52d)
(k 9 30 0x2264b45c80b50f36c54c6936a25a1a216a369722bc75a0662440c5c8d125c618969021a26156d1035d440c9f081a662dc55c27aa993716e8f8931c66bc1d4718b727aa192f2e419e36c69a0638c5b8cb286918169434041ee8193608f2e50f05ca06618344bf1862dd0b05c9a26549688f1d25d5130d12a651c978b711f36c9e8a32555d05c8c340c6d88125a13340c3b91f0b21b447d2f0d22063289330a48c6d823e4cc7518667449a06144878b28ca5c885aea16a8992d5745792227a27627a9b8db2d4be8d12cc5c9752ae38c498db1a63a49797329e3dc30ceb22648c60897923186a189793326e42c9698547c4cd010eb2555d24e05a688af45c09d4dc979752a245c7b90119e32a5796ab880f740c939232f23a45b90123e41c89b0a43c979714f41669e8ba0b96157d17122c4089f2ea2548b90a10a04a36c5991f13604496aba174be9952a412a19e4bcb512f30c748eb57424681a3e2152b07510330c6588f89d1861864bd4b2f226cbe8e35d42d4390eb0b4548d10c321e47c328b71261745588b1d236c5192f05a48c7186195e26c54aca1062748792d14e5b4bc881aca2a42e97d1360e46890a15e26c6899e17e7b8a38595474dc1ee818cf2ae8591714748c28e7bae610b4ac9315e19e2dd1f0c34bc4bd3b07526e8797209d9729b9792d626c9194f18633c26e3a9a25f4da9471d20bf2e45789f33a958450ba19496aa2040d370f755c4797e24c8395b14750cb997238c6791f2462bc328cb6144aa1a1820c144c818db13649c8f8af21a33c5c97109d13e68aea186808256ba8eac28451522ccb685d50d2147d)))
(br 135
(k 4 10 0x1caa29650e43a8af1861c6978951395545489d)
(br 134
(k 8 24 0x689eea897b2da1a4499772aa45caf937145286272544b72c61c44f99b15154cb68b30cb2aaaf8514b74ed1f03914e2d4a1a4625647c12a3a8e230ccf02e4395950b0428b52a218c9b8c30e45faf21864e450a5e0f74bc6781ca16204bc92326c196899522742dcb2813e428a93dc898af1860af5e4cf0e43351f10b3ac2165b8bf1662a5451c529c5446d05d6542bc728b2aa23286690b5544a85190b2dc2987319648c26caf0c623c1eec4a7e216818298b722ccd31a1964886d13717e2446d8af196758a72261562fca88e50ce45c578a71161b4c31d42dc32c5f9d6196368aaabe0bf14e51c6796eab85b946196b68659220ea3e8538899ee31874aa216e2ac711552cc2dcaf05f90a5493a9685a8679422444bcc30a14dc47cb732a0ea348eb0c342c50d6513a48d01)
(k 9 31 0x97aca2545a85d0cb22640c7b8cca0e2e6a9a7a0a10f74f52b5742d42d5274ec20e9e90348c514688fa20e758af92715d4ec3ad2322e4bd1f12325630c53d072bc11442c8f96a5948bada1a224647cc120632c678bf1862ccca8af2664bc8592728a28a42aa224e05b8fe6086b1962cc5f92f31a28c998939b236c45d1f14f3ac3453b4e43045f96a11f3454512742cb8aaa0853dc66acaab891166634518a7a0623ea8881a8a3ac1d49b0d123e938c30c32764bc5794f19a0b75149788f29e6889f364574688c116630ca2a5623e2dc698cd1a226c618e915eaa82bd130c35153d0c315324e4bc6c91728a89a6e11749ca7032ca747c9b8c31a628a8ba8e0b340c6c86c95e2a4951232067286c85799a1a2619f623e9985799e28e2aa3642fd1f2668b8a31ee33c9e866a0622eaf881b2a5b445d2334a26c9d86ca262aa95832aa222e548498f717e4ac6793d23e5454512b2062ac608b749c246bd90325651c9f8574b74f4488ab12645c899ca83827e5b9d630c598a920619a998a994e1d6ca866a5616e5188fa5e26e30d4b0c31652143523aaea5844a83352b4cc3ac650eb5e4a597e182a888f88f92a41d3d0eb186a28359ca09d152254a291f45c3acbf23c47ccf09f22e7b86186696e7d89590313e52c2453f1b21374ac6590733c4f4f70e51b25b89b8f716ea984a89eaca51c6c866aaa8f94502e96e26ca912b45d270b712b41c488732b64cc658d317e40c7b8eb4ec28c28cc117e17e7b92b1661d6aa9450b723e3dcd91ca27e2dc5f99689a16968b9)))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000081001004400000000000000000000000001, 0xd4018000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000010003004000000000000000000000000001, 0xd4418c00000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000000003004000000000000000000000000001, 0x4100d4418400000000000000000000000000) := closedAll.2.2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, true), (132, true), (139, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, false), (118, false), (121, true), (136, true), (107, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, false), (118, false), (121, true), (136, false), (142, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1.result
