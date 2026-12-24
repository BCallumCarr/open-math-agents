import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for 9 partial colourings with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2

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
    ClosedState 0 238 (0x200000000000000000000000010005014000000000000000000000000001, 0xc0008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000805014000000000000000000000000001, 0x100c0008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000205014000000000000000000000000001, 0x108c0008000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000010005004400000000000000000000000001, 0xc0018000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000003001004400000000000000000000000001, 0x800d4018000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000001001404400000000000000000000000001, 0x820d4018000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000011001004400000000000000000000000001, 0x820d4418000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000002001001004400000000000000000000000001, 0x920d4418000000000000000000000000000) ∧
    ClosedState 0 238 (0x200000000000000000000000000001006000000000000000000000000001, 0x100d6418400000000000000000000000000) :=
  ⟨(br 92
(k 9 35 0x2fc6084851f22e0fe0c3275211324743595111e594cf067a0e9e86797644c22e7198207545cbf22c9782564c99e8798656cab91f2c64ec939532662fc5287515a26c578931562ec1b4439c644c908b71824f867827ce31362ac999850ee2ec6984399e44c9ea568584ace31a627a909462160fe47c8a8af41c30ce3176468698e30af304ae91b0732dc7d8c322e484519132cc534aa92527227c3392122e2dc30d0f0458ea454538c313e2dc8b92529a7187191a1461fd5d053216a48524851a423e45c46942b2850a7a19e47851861a5e42c898bf41c484368ca0cf2148996a03d574a50a51c69a88a8690ea1b45189f304c71150752644f8692a24f410a4c8a3304918b511e07538ca706b42c22ca123e2742749b09919413a7192129e4f4498b506b2fd490c291626ca489323e4d4ae89f22e23c4c99e17e558528cf2cc214608ad29223c268279165448f89ea1633c5989e8ca284638b219e226718b323a25c1d4c722e3689e97d2ba28ca684506d2564c8b31420a32145910f27e8e84c8a14d40d24ea420b238cae8992b42fa4298e618214c309f23c4b8af15614c8b94f15a2648991a08f07f2ac469862fc528cf2ecef0578a126a5747d93d132aa96521625e31d2b0a120c4f8650852161a45085123e4f42a95d18e5a87d85096e2646d0ef22e20cc312b18658c8d12b10a15e4f93a12b33c638bf13e49d3312118e47c2c8b315627c614a126a8e857a3616a2744994621619c5186796e21653895a9213547caf2425748d83a97e14e22caaa4e2569182647f17e42d1310b236419a622e0ef284c329e29c45c9d0fe15c45ccf0c722c5f83d2322ac998b52ec29c3a88b95e15e8f8932661a64e9271552ba2152116a1865195a6d88589594e3ec568579a61b63f8e30c74cc14c7d8c328c3ecb714a2162b43688d27a0da509161c6285170ad11e454970b7194bd)
(br 140
(k 9 37 0xa593312a35c4c8b29591228f8a6a7e33cdb0cf2662549c8ab49c9a861a5616a4f85fa8e28c24cc714a08b96a2444a99e878518c30d246cd508f23e5e84099623e6986991744c43c6193a196ad88f947176608524b1a665d44fd290ad52c8e85aa9a31a5e89fa5619630432d3f1168782ed3f55c2eca48ad31a4ac5f89fa66304b305da562cc8986b2a652cb293a2e25b487a3e17a4dc9f91f46d0b0ab16631c618670a751c4b96318208ea46bc93b13e24495937146524d098d42c57895a1e0914e45f8cf1b64dc8596122e5249285fa1e564528692ec166918db22e8f8858b69aa4ac678bb23e2549393a25636d350610ad53493a5225208b4a49b96325e8597515d2d48f93946cef1590753bc5f9824ec929270c6c68b712a54cb291726636c43ccb19e16e29cd311725c1f4c30b731c2ba409652ac595a123e132578bb03e9176349992227c0ea27c8112252869075184684850359de184458c322e0724d4870d222ea191312a4e84e8779465981d53928e50c998c318e22c308bb1b629a4887793a18eb291d13ebc8408bd4a4e3)
(br 148
(br 80
(k 9 33 0x2b2cc85d1074ccd29372ce53c8b8c7164532be35c9bb32124c7664ef15e4cc8d8d728e618679f629c2b2cc902102149175b4125910ea1543e8b50d210631cbc96d0b20da8b83d32235c1c8c685bb3207a4cca5b22226338410d621c6a5cd2da6246906d2b46a81b4c722e468a505918e3aaca0ca90a2ca4098d176cc8550522cc24b6a1995b4272d69955959d1ad11a5948389f0d235c678b72f26743a8d6b2a52cc6851a2a1f5690b69790aacc9655f415658c5793f14a1f428cb51662dc18e838ef24c215390850721f4e315a16a6bb3234c5da9a09f0fb4fc2055128e678751652ec35d1714e55cd291549413316d31c3a8b72145e46d27e1545ab32204c88bca960b29789cad22d28a840afa3548b94775431c69aaa09396e1265d8d70d346cdb1aa21663915139102598114b50da31c8d9154ac23d1708b24a45c5397d29a0d25a9a50fa2153f0c712b2864fca991b14c2cd670921b63f95b0d2358698e313f15e678d523616a598ad0811aa5b90e16636cab0b718ea3b0a0a3454b293a1a61b44b85198e114678a514e1863e8d50a30ea4e85b8c741c2cc5d15e2363ec8b86713e1a4bb4d411623cd09591b4698a715e2741fd5715620c4bd1b10e724a5845166234c68c69021d46aa7a06d23c256719462665d8fb12e08a4186396a11e2ec6da2e07a4f84095a3543ecb704b8bb1461fcc68523ece49a9332644be93908ba2aac93d0fa544750d32661245d85d1860ba518518fa3545688f0e422c2045518e0fa5a88d29cbd)
(br 82
(k 5 22 0x1211f43288516e1d4478670124e4492a2764929651025e41299926a0644e851)
(br 48
(k 9 31 0x39209328c41c5193a2f23395118d664578410d6902568450ba1d4638cc8752f433c478d32ca31c6b8da15a5b8368bd15e6945a8368778c64e91531a4845b8c7744594bc88117a32856a7208a0fa6d8a318eb484847793a5346398508a4e456b421c8594b56a417c3a8838fa0fa5f8499a617a459350ca31c6783696e2162d43bc9309329c5b8369a614e6385a92e4548103ea92658618bd1042916e2b4810da41c578970ba21c128930393bc0e4750ad2fc2d58503a15a22851a6a10224c2287f30a4bc3a8bf15a90824a2e0926388b07515a5e84acb517a2fc4585197632c7d0ad0ba1943e9aec889f86715e25c208750b52fc698ef13a22c850bb16a2cc9c8d7106174638bf0da1045b87509d2146907d11516a1b4b69a1332544a393907a0645b97a0da568221210e43e8bd0d211436836ada4cc8b88b032214a89252ca31c249aa1070ce2bc228b725e17e4788b242154ad0452141264298633c638428971aa23c338cf18e2dca307535c2f4cb106194598498fa4f42b88716414641ca38932f44289717623c2cccb19129c47cc716535441d791ae1748d)
(k 9 33 0x5386b1de44ca38ab214594cb0ba2cc32d3509d2dcc28450d31b4214bf11e31c0a32b4c335249c8d88b12e2fc2fc41cfb0539466785d0ca2dcb505549d0e4d306731c24aa482ccad5e4cb0358650fa3bc292c62dc5391512e644bd1491542b46391e1f627c274ef1c603d2b44e9a625d470aaa923488a8690395541e95129a6a46381d0ca17485204658cf1a647c4790206933cb50b52fca882b4bf46c5b88b12e2bc6385a97a1740e8408ca6a43f8410cf214830b18ad0fa23c2297912e29c4f85510a4089d15e2dc208ea4e42424e97615a28c28c930d246c8a8650a229c5d8348fa3bc9a8410ea6b825c5e85a8cf12b42c8a9460a735c8f15534c1465a96610b20e46cb5242c886988f51c8108219e5b8cb0972149c8af17624828c9308a1a45388f136544524d326a15a0e81497a4542d4650bd1d41a4c704796a2b4550b51245d8af04f9024b85a8c713e2ec678bd09232c2b4d70bd1d48f86b16e23c3299122c2d41a8bd2a22bc830b51441285186904a44c9d09a104191911de6a80344123435caa82231a08f34cad34a25c8b8b304a4549288b0fa1b4678bb15e35459))))
(br 82
(k 6 30 0x166bca9a51cb69d93925a4aa89323e094ac9a92720a4b082b9a90c29a83293a42c4d5652646a8bb18e2f45085109a54490841)
(br 76
(k 9 31 0xa31161868a89e99923622c839392ca565712ca43c36c9f22e23c4f58d08fab28a99e5a86d8ef2ac7186791520e6982494e2c216a214a12bc4f44f4b513f34c2483915e194468850fa29c16a50a2a0888f842ca114e9e9992cc2dc1b4d31d44882bc2d69c99e34ca11666b81f4599176649d0ae96a4f49ab02155584bf09f2aa5748799611f4cc8588792733c418a5a56214b198d06d0ea5c45799922e6144a96521eac89eaaa29a6b8bf0cf0ea9291d6441350fa6d9171352cc4393a35c1469a9472665c4c30ef2c247c8589111633d4b31a0a427ca5aca5d42855912a1de8e9132725345fad212a5945947513a5c425559166454ec98209e9564d485b521865b8cf10a27a4b89c95e35c658110369668a87797e1351b4578a58ef27a4746b98242c23d8d1962fc8d88a8b333cab9395c45648a87208aa7a1b45b8cb33a61467933564a6bb218227aac97d2ca27ca692522e4d42495d6d445459539216555a11226045901886d11e45c598d711634c4895b28624c8f8a116acc8b2a3a51c8588d1021744a9550914e4ad13314e47467955021b222d4aab1a274408951554e48a93d3b24d46100fe6d97e4e4b50b21b44a95d1462ac579471f60c227a6d8a384f8a136c8e8ab3ec9399e19e8786b92723a4e4b192f28e2bc878fb54c494ad20e19e2fc9f91320e43ca38c30ca27cb7067a7e42c8389334c13e5b8ea12f23e49c569b671812220d3d0c243c6b927061a464bc939471ae3396a19e2fc6b93924c3a91b15e2dc4949192f27a244e304f1228f9de19e07f12343c938339427793b26636c2187795e10630877a3e1de8d8878ca19e4a877a0e5a8d34544749c93332c1d41062ac2dc7512e19c52cc314743cef38c4f8fb27e1c627c87a162a6499072ca32c698d70d74ccc10850db10b3bc7511a24a508b30ca254488610229428e93d29c06d86a3083a9de234d68650da9e87d27579)
(br 176
(k 8 37 0x4896630c6d8be9761d4578c717e17451a92196354498cf17646c518514d4275b5107284292ae97126a244c28550ca254cc9890ba28c0d0a393ae484eaca0b2a92174698bb0fa624690a4254450fb68411e9e8912864eca99890d68d2ae97130a6646a9272ca11414b1a0a4aba2ec6a8b71424e8321762682ec9d0da44c9e8910ba2fc5b8af14631c048290a21143916d2148e88d127554a692509d27a31c598db17628c4796a5445551517a2b4bc959)
(br 156
(k 9 31 0x15117e5e8fa0dabc84525e23c4394715e33c3285690a17a53824230a8653c89a3a2f255856aca2dc26a5e8ea16a9e856849af22ac9e84d2ca1943e9c615a6a89f0220e3214698cf1f64cc2f55d0fa5d42e89308f2ec36d3d16610a6389e92236a2e2a8a6a2e25a87daca50829c3e88a2f4998910bd35456865036c90af22290a0c41846d26a8f811e368428fa5346a8310eabc93d2ca27c1a8bd09a5449a8112b2288614a108e96d186508d52142685d0ca1f49a86d1560da498b318e48428882167214c111f11d30443cc31962fc29a6093524236c8f8d34cc186bc98e0854cc4a8220ea5e48b03a9420c7285792921941c93f116b287d89a16e30c610e326631c911331424686986ba3e6a8998d510a2bc6193f1de16648821cd517e2ac4f8c322c2699e23e2666a86b90711e36ca105d34c38cbf0b35742282e98619422cb70af1d42548d133184305492429e831c5b9424d49091f072114268610ea15a998569f62566085b93e11a6a9761662ac4f88d0953bc488fa0519de6194f26631c698b715e13e838765331b68f97a2c8b28b291f1f619e8385b94e16a8d85ab1a1544ac8b11a18e2e9421d499823ca11f6488d50fa11e154d30db12a0f44d88d1161f4478bf27aec8cb10a1845943ea9210a6084d1a41ad4f4a10ca0e411a5097a0c328c348b520e4bc6d8ab19e1949b05097a4d4a705b53d2844105091a2c85a8bd31230c1c92123c38ccb189354575b50ae8b72da34c7d88714e354a130a5249aaca15d2f42e8691340da5a90a1d449)
(br 180
(k 7 28 0x14925cb332c6991f15623e83843d3514f47cb70a4a4247cb292733c4d4d50209962dc8f92a0828a93a17414825434d4b1b62ecb716623c2e9420871c6a493323e2ccc1030d952fa4f891182ba8bf15d44c2ca9aa3a09d524779210da36c5b8c73422448a90a348658bb24e34c838d71462ac578c70ea1148d14716d234bd0ba90e2355108d10a24450a9a2b4bc959)
(k 9 28 0x764156638c31de43c4ccbb15e2cc3ecb7284658ae8951c64ac8a8b6bb225625420d7915e9e8a88da25e778bb304bfa7a38c5789539a664c099d30a30a31d6529e764da8810aa142baa6e18228c958fa0af33c5b8bf2140d6508931962fc5b8b315e5945d93723e53c3a8d48fa615550a890a3054d0608a130ca790f1f64cd230e30b33051709e97511aa895d29a45c8b04ad33574d5242033a5643c811c62cc5784acc12ac3055304530c33c390ca1d42cc6092f1b64d5511aa0a8a1e8593327a45c6394716a2cc578c88e33a2724a386526a1029e97529cbd0c10ea41ca18b310b33c56c610a33ec6d8d318e32c2d4c31aa2bc3f9060978c333c6095309a3529e96a2ac3f8d515e6b817a308fa5d8538ab15e2ec328d514636d6514d2ea468216c68c71848505d8bf2b48b8fb10a1a66187d0d32346582a8ae933244bd08131c28d5109125c0db2447195ab287513e1462a60ba6195a4cc2f4d31512545f8d726a45c6384a8d72cc42d6516521e2b46b94710e25c4a85d0c75e4a897520420c7194716635d3d10b25e4f83e8ef2ecc10bf12e0ae8fa858812f46b88f2ca10a23c8b8970931f4c30ae11e9782b57b25e4683bd0b51cba8b6a4212e2b4429171164a85684597e30c4a84992e7181f4a329e51c719171f643883a7a31c6105684554c9793d1b630c2148d17a27c488d52bc5e4cf1644e814e6085a92623d3d0720441286119e3543549e92b2462cc6d93322e46c3590f2543e8750db2142549f11a2ec14c5583d1364ac554fb11e10e6089516a4f46a8658d52aa23c2d4c31823386592212aa184f92b18246caa8ef2cc3a89088da7a56c959352661044f4d51825d93a0fb2746d8ab1022cc638bf122254e31a54904087504d17d2565bc3594725e2426a92705a5949d09d1d429c8d06593a46c8b8b317e35c6392a16d304b29c634842c752f40fa2085d54456a92474929151425e589))))))))),
(br 138
(k 9 30 0x2aa594ae9d90a14f42664f4aea1649cb393f584978411855e4248715692e434c89897a165a44991b1914ad890d7126ca8ae9950ba595ad05549597942d3d28a624cc85d132be8590538699329592f0cb27cca98713d30c4ec7790623c27d790a943ca7867a2e1f4266658d318e4ac578a716e5942e8c314f1862162cb321868b87530aaa863a3eac8429652aa448508b513a244bc8890da4f45e91b35a2548fb02172564558aeb125d49e91348422e16e638ef2361d4d097d5842c93d35a0eaae8890ba9285645c97a1a6448bf12133c6584f93a1de27c65a7e1126b8608b931c31cb510b18e35d170892440eaacaaa0a30a330c5896b16e6149b89124e4fcef15e2167b89322e2d62bccf15634c99504304b697930a59460952264b69452422f4ae9850c15946baaa256148779211a64ac5596517a1a817aac8b22845d09910a2a4490bd51c4857533a2aac0850a2e182265991596244ec50b224943488923640897897986614b4867a164fc8785c97e46c9d95519635c69aa21862b25145a9254ac478b736215e12628cb559c16e928932b2a9861ac61de4953f28e2b28b8638c316e27cd71472fc5f46999d24a1245b81505a35ca9165152468468896242a4b113f04296a898d3484256484a935a5943a85d32c4ac5549994116a514a38af174ac89f2f41524f88127529)
(br 144
(br 148
(k 8 25 0x810d230c468618fb4ac4b8c71621842a45696a1f68b85b96b27ebf8bca8e10a2b45b93e17a2b430c9d162322778c714a28a524390a208b18441af2099af2148a50721a44290210e45c3e8fb1a65484e8a914a2c4890ad2ae58c578f71f62dc9f5545e4072bc854a92355555644cc15a4f98644c698bf17a5145e4d518e2941c8b50d25a4c4a82014902568a50ca23e448cf0890cf3bcb10d227c15a659520b12b44491e0a52b4d70491522957d0692d42c49d0ad1122745490a24623ace504899372a615a3582344b50c8f8fb17d09233ca985d35c2a69590615a52856b3a2a6b494f19d56431c898fb196086af8f71a614aa9aaa2f8c494516a2ac4989d10a1b45488119e10a2e8548d20eada089102568151ae20c6384932a1f45f8408ea3dc2fc4506a1528f8498ad2d42d45d0bf33c214d51645546aa6a2f21645e8b54e41a4469791621745186d352164408891f62d53d)
(k 9 31 0xaf0b2524525853a2724ce8bd0526c54118416e1645697d11a30b32654c48950d2684208a713a634c887d8c72264cc4686d10a4d4298d30c21f46581c93a5744a9450b15245387795a1792ea554a28ba5243e8590da27c428d313a31c53986448812b20852b66744d8ab13e2dc699a92fe44c51cad0419a65bc56a4a28c7d856a6619e2c4cca560c21d4ae9b12b21fc9aa72a09721792b4524d51724d49c8c699e29228e5ca4a14e525890d318ea28a18d75d42d45912b28e19e818ab13e4949985921e16e568d70fa2d41a45897a7b8559392964949a92b2aa8fa5e172196588ad2b615a9987517510abe98d163674d098909d5746a95914e12a9c9555a41ee3ec5b9030d332c2fc69a661568f9354bc4995211224a5889525635c408b513a2a46aa7a0b711e4d4af25628c3e8519ae1de998951022f415e35d751022553d0390fa5a8d50751a435c999522562666b843a8e4d42a4352741026784a9aa2c8578a31aa2c50f1491ae56820c95834a72a08a91413542bcbd1435ac34cad0cf43c538578b73ec99820d792d428c6993935c3e9ee918ad8d718e47c5a8b92462dc5f8ef296172294588b511e31cb793316e678819360a533ca48b916a7d8a90a39628d85c8b144d17))
(br 148
(k 9 28 0xa4a4e4cc698ba07a6a8852a22745442f53316e1de9385d2fa31c354639535145156527a1f68f90624e54c89a9a48c2dd1b0c749451420d3345c9f818644c55902104494a531c7d8529463bc5882a4852fc5785348134244caa99615ec685097a14a6a82948514230c558af13a2f4588d556442c7b91322e498898fb2dc9f01f92e28ca789b0a332c9d85ea5e196438ab15e2c422cef0ef2dc1847788950446c3bd3328a32cc307f0c34cc7b93e2c630c34d3f4945a854cd312f32cfb11b45c22ca191710e46c418ab11e30c5b8d31968995a09f3dc678ef22e2a45f95718e50c9984f99634c9191b4d42d64ccbd1621969286593e2d42365e986196ac854a5e2925f84f92f47c25d1719e27e778a98ef44d470c30851452aca191f28230c9f899a26638fb292858c712629c8f93f24627e978979861029e8679462ae8989195e5a86395710230ca29492348b8538a515e4f4ef0538ab185514c72a2524579a60699ee47c9d9692c624caf91725e1de4bd1313d5145793f31ca912f1452667b93d0c74fc578a72265e8a493a0559ee27e4cd0b13344c279171864bcc713f2bc2bd5113a6a8458998cf26a5193f28a3544e8a91f65884ccef0bd34cad0d346c10b2753325e31ca28a915e1a69f92323665a5616e14646ccb18619645825cc32042745199e1625f85f9ee26a2ac32c6a93e50d2713324a698458ba12b3dc9398e24c2dc2acc747c16e5485594732d2335c2b41648d19e23c4d8a70fa1742f42dcc3153186ac8fb05e9469193f0c324a579421993bc2dcc75e42f4638d212b31c6b89199e29c2296a1de4fd471790c711a5094a1562ca61955246564528fb13e1a43dcd315e2fcb68cb4d539)
(br 133
(k 0 0 0x0)
(br 137
(k 5 17 0x5f8b11aa31ca392b112664a88cb1a654c998811864bc9f917)
(br 154
(k 9 31 0x2fc4387b8b289fa6617e7ba1e56c8b9451171eebfab20d317eac9bd3426951f07a132594490af352172b28b22da9796528652cc297d2da534a285907a6f4c8a1e605c90879325049591f6642686104ac1d4b908a4c85d18253424855564cc83d2c413a3dc2cb32348b092209d584369ae00d699a5e21c9d0ba284992ae52c9384d0c22b2588f7092aa8ac84e9ee5485c85c8c147ca691b24a5846ba7a17240c8f8f71225ec2e8cb21e46d470d493e33a2caa20aea82cc91f30259c7b8a8b921245893d1aa554b69a128a174c894d2242826795310e3045e94b2862dcc184fd3d2666b8bf2aa19e35c5cccb17e2dc4f9552c44acc313d24c1a6939720c31032c52b1f6266938b743c27e57d3d26e27c2755559446c6086b99e27a2a4b70d730c5c89356c0cb2c4b584c9864cc584bf46caa8a719ea384eab219e28e818589f61866a8ef067a06a58c72b25845fa2e0c346ca584924e5bc5b8d312a1552c48b2823ec538cf1420845f9852b26a4b08d55441b421e588c7304264b70cf2fc264ab1428fad20bf186588c71a61f67b93d14e0b2678b0a4649c34c5192b2ca31c6aa4a12648c8d92b0fb604cb07d8cb4948b8bd1aa31cab9271824f8ad8928549f61641d49d604939975fc30c30d2323651c2fd1704f9827b92509133c10e54ac228e48c48cf717e4f4c0926162269ae12b4cc654c31a63ecc09a50ba24ca3858a2eaa858a9aa483ec558bd3dc31c4f99e5643047ba5e33e40c930f730a9583a8fb14e53ca094933219eb494d30a1b52703a8c633ccc94d30a91893a7e27e2951f0d30cf1a62e4458cb17e3a809499172608491220b9124a50a318e2bc5f8cb1821b43901297230b6a069a3e508a555424c578d3116594c285113e2ac5b85912a1b45f84f9822e465aa20cf5947b8d08c6a282f49113539)
(k 8 29 0x48c4bd4717e2d447a764bc61995096594c49aea48b90a934c6785d16e2944cc9eb0214acc8a58a4a6627c5b8bf2764acef1496143683bcb516433c4ad4927e594a2a822464ac5f8b11121a632c7d94e4c80b2b5a9222c4ccb954412b5ad4931c2bc2967d99e8b863a3e2463bca493f17e4cc9e94727625663a720b3a56284b08d72a226c879832c615e9c99e34c48cc12661464f84f9f60c759cbd95d29253c5195f2664ecb190f15a47c478c125e27cb917e1de8d84bcd31322c46a89f14a4ec5f8c72a42469c8b91a62a4a88fb21e27cb70489a64cc9da7e7b8548548ef29c48ccf31231c15297a562f2c091723e26481))))))),
(br 140
(br 133
(k 8 26 0x2f463851a1e5d4b58ab10a14623ce327e1ee6989f0c21824585e8d32b431ca1a661a64c8a68c71165d4ad8b314745c3b96b30c22e28d4336c4dc9894f2c65149692328651c9f97510e36c5899621e55c7b9171fc23c988ae88116751d5928a4744992d0bb48c6d94e28623c919312764fc4a9611862d49984592d27648c4793f2648b8b933c28c9694713e53c4b8b513212d2b212c2e8ab12e5185198e2eca384f9621767b89b92b21c9198213a5989312a33cef0cf0ea2246d89f28e2542e9631762e45e88f13a264428d32944b47188b15653c5e8cf1a636ca293f47c26e5196b23a5e49194f2764cc4a8a51564aca18bb0519664fca194b18623c4ac8733c21ccb0499826391f12d45c47c5152b25a1fc4992326651c9b8c117a3bcb10cf34cd506d92d4dcbc96b0fe2ac2ed311664ec9f91f132354698e319630d1b)
(br 139
(k 7 22 0x8b5651323e24ca18950a7126718b325a6089104b962114db0fe2865787b8b127c584d70c11862e86090a186ba86b8999864c8a191331c6789d0fa474478993225942bc9530659ccf0cf514ba84795b4b433c4b2c231c50c4e90e2f46184fa2626cd5)
(k 9 41 0x30469a8e2ec56c5d9461824b8c715925a9985d9332262544ccb31a631c2f2a68fa6a85a8bb12726e244598db16a28cb10c130c8f0b51de718a18990a34cc1764f92b2861ae52d472b622c34d3b07d2acc10a194627c5c84c962678304d729c2643049f2cc182778611726bc598b129a59462d5b26e2bc6399d13343c6798621e55c9f96512a164274b315e22c9c94d10e2aca1835cb151c33ce312b28ead93717a31ccb04089507260a621822c4538abab236d1f0c70ba1624e8d20cf4cc5194b26e43ca385d87d35c5e8c715e23e698cb14722c304459872ae4dc4387728eb285889d23e51c318931a64c88f9562ca0fa519866aa6a17d354850bb26625c6a9131821ad4ccef0d556c51d3709f49ca18ab1a656810e5d8af51c57c599ee38c8fa360c32eea39271aa54c58867aae5ac584af26a5d451c264d517a30c5a9392a6a689d92746c2c5371de27e26a584cf4cc4e49a89947c3bc9391f30429c304d724e5d4458af11e5186d94d2b23bcb59212ea5149a88fa7232c51ccf11f2bc5cd271464385d82ed53304598db0c22a65386bac24cc4fd3910a264274b90bd1a4294cf1a67ba4611f304b11a62bc439870ea9a8693326c4228611466f4ca98d33a594b698130a22c355710d52f4305611222c2a19891354b4ba89890a1aa1623dd5731250c6d5612ce634898852ea4c80f430b1a0fa2545537a2444c97510a4b4a70969825c83556b2b453c2c5471c611628cf718633d4d0c115a5a85694d162355790a715709551ca5b2e28c2d46314730c2f54f1a14d4244319b614365c61860a66b282bcc11a63dc264d71b63bc5a8b30c25e46a85399630c14e8789f1de99ad621e31c3dd3344c3546586796a3dc5e8b91829f8568d50d52f4998b9182104bb4e51d)))
(br 142
(br 156
(k 9 29 0x96b98952fe614b193f2961962ec15c5d87f0ea2593353cb6855ace10e9e81f4ab17438c8b0c22d6ad8b512f3ec284cf16b17247ca713d13d2ac7d8bb19ea986794b1ee38cb29674ec21d131861320942087b9f61f43eca78b929c21cd7142063a3e3dd1327c5457526a4bc3553d16a2542bc9a9891766945d1861729088f91b22632c4aaf2a385a86919e164608954c45e43ec5d8c11963bc1463385129d3d13d134354618bd08d17a98ab606733c60a3e1ee9984584aa7a32c9d96104a196989569186089919e15a658a31664ec4d93350c3dc2f4a718618e6b8bb13e4fc8f85c8699ee0c25d8d71865685e99616a678338d244cdb11317618e6082ca7a1866a87b8cf0ad47cb316715a5fcb0b261615acd710f3ec4f44889998e2d45d86911f27e44cc117227ab090f17f3ec530c7132282609130c215a5c8a097a28e61843d13172b08a726a3ec6710f23e4cc598fb1a6166678c727644c6da86182254cc8cf14e2ec6d8510bd184d69210d29884ccf70d743c4c8879c6132678718d75fc43ca71435dca30e346c93)
(br 92
(k 6 24 0x608f72ea182a38651425a4428429323ec918ef14334c664c32a22c466454989186978cf12f26a5e8c28cf2c22f45092615abc8978ad36c50c4bcad4845448d0e30a32bc6d8d31863bd1b)
(k 9 33 0xd54f40aa9a8b48da48c6d8d727a5543e91f5a4c088d12217632cad5ac5084ab3209515eb48ef15a45d1b06584b26ab495514246da914150c31c8103e982c69124b42b428861122204a18a125a1126a90a033ccb18e36c8905898256ca18b315a9d9651424a92303a6a4969550722057507d8cb0ef23e43c8b15629c678c706d25a1548b90221661860a36234488c29424496505555422b124c428e6a97a0911a4c888125a5e54d0cf0c15c4369ad24651c9aa5e1962bc5c4c31645d43bcbd1822156116a21647c498f71462ac538859862aa50842c3e91f21e4cd992d2644b09553043dc812ca1825a82ccd51465a45099e2ca20436b5219e112b89614b42f2a69620cb236b88b11827553d0af1261462e811c89304428b52ca204950b8b4a2963693d35233258a6a4c81b44d48f8af0ba608bd29ab483546d0c451d8d0991141b43d07d5d42f49a9b635a2658125a21429647ca7967226214ba961162b4b0a16b1b65d4a68691622f4a8ad2132b0a825f4225231ad4c4408b50b22482ed551ae31c698cf1ee4ec99856a864b48d93d26a4c45a8bd1aa9081284ca7ab086d12f3049595533232ad088b34a1f48b8b515ad481119922442842a5a5345944105789f5847790f0fe24c859171aa4ac2c8893022d4a79436345086087d33a36caa97527a2542d4ab11a534429a113e2b5310429a513453d4d36a654ce9852fa6a44c51b25649cba98125a5c4b688908955450b1212d27eb88951b62649e860b324bd1f026a1e2243913d30221447c3f99d2da2647792f1b6214a18d53025358d34a4b444a661125549ea421ee2ecaa921262214214811260fa32cc70d547c585330ad2d57914d0922645357912a2d45e96228e1ae36cb10a72f410e6b9761766985398e19685853cd721631c8b8fe13d304638db4cc254908b129a45c9a887216878568c73bc31d1f5a4a9)))
(br 144
(k 9 31 0xa4a8e50c71b121b43e881262564bc89516a1649c8a51522e41723a99e2741522e43485d31a12458861112978d75d419e2a4f714e20c458951262746190a1724e45a8bd1562cc4988b10643c5da3e4795b2660a94bc5d4b115e2d49c8bd08514e3bc878ab2b627c5a8311624cc3692d2e43dc6b9161393dc5ea462743dd1b1860b94e47d8c314e3bc8793319e4b44e9765182242e4b10d7504aa8a92ec538698a92e2624bd13e2cc5a85c98619b30c1d424c578c2214b91ae27c0c8310824cc2357131214424a7222e2c4a78b514e2ac4f88126648c978b923610261a921172ec3f92721e2f4698a72663bc6189f5f4ad0af0a72b44bd0f2b22f451c919521626b8590d72ec5ad5b08915b0aa1a44933c185391414cc639961961a45489d892236919392aa4ac5d87517d6c4ca9ad15554c4e4c34f42e53514924647c9984125e2144a9a115a294ec9792b216432c1a4bb0bb4cc8f92f2a4a09390598cb4e45d4ad2e26b4ca97d12e1244088517a274528c200e91e20c4d8af13e32d490ca2a41491f1661541c85d15a0d24a89314a1f4cc824ab2092ec92f0c22f4b11914d4d5)
(br 150
(k 9 25 0x2753515e2c9769c8b31392944e828c9d32c3dd890615343dd4907b9aa8f8659629189aa861332645791f29255432cad0b29785d8459750fa29c4c8c32c42ecb310a3489d32c618a32aa2766b8ef13e0b2578a114a0b148cad056a924cc9e8a326a27c508a52765fcbb0cb6a4a19512241ae6a8cb26e4bc4f8ef2865488f836a724aca182d2764d4b098d15e4cc519721aa6383528f9ae4bc4589f1621a6584a69432ce52c9d8b31567d8cb18638c9b88f97b2fe50ca693b26a174ef1464fc3bd3315e608525232822729e88728e4ec32d2f12330432cdb1232e44f95528a31ca8a4e12327a2ad4f0f72bc3dd352fe132af9370af4bc7186a92647c4bcef0a330d1b0ef12656cb589f27e4cc9b92725e47c7183e98e20447c990c72cc658db1868983548989326a36c63ac24dc5c9713525643dd2f0c738c31d7528e4c41ee2458d46c3548dab61b617152c7d9aa4c51f45c256244cf14a36c568d31162ba6a9371ee1aa5d867a6630c354959de1a65c82cc959de6084ad4931c12f305371aa56c98a2e11731c6984f99e8f859ccf18e1f54316b46d0b)
(br 137
(k 0 0 0x0)
(br 154
(k 9 27 0x91830ccf2461b47788b28c4f4a39511de2847194924e4e8579ee2726d8a913946c9888d96619e5d81865194746cd706d946a1897a2e34c2751f18e14f3dc448a316148ca58cca661aea1871a5e34a4cc6d1232aead94727a21e958ab8ab1266f4b88891168f814e4e8450fa255490b2224550891271655108baae8d8ac93318eae88f857a3629ca584f51f51c61847cb145c498c1ac250cacad22361324391725e114538558aa2a429c619171a64e9722aa50c8d91f2922ac4cd511769c9822b62bab49392b2554939612622a49e9495344e5450a71566a4ac8a92b62366b92313a25e5fc9392b2a225ca18b31569982bc9f51c48c4397604e9324c5992d2679390a717648cbd13331c5ac6794338ccb045d5718e5ec5198316348c61891ab622c2c5450cf52c45cb6a6628234a14aca2369da922aa4c8a12c4cf3ec4f8af1424dc5e8ab1a632c6193318e4ac7792714624caaad22662855904cad25044e9594f4224ac93d47c595390d72924e55109e8d2595610c1ad252cac89d2c24e45855143cd5)
(k 9 35 0x5797a33c5594738a564a688513e08f2ac408ad05ea46499410b542c5648522e1825786655927c28c8b12f25c5905795a23ca68856b4164510812722498909799e0814bc8d8bb30c14e409960725589f0ad17631c878a324cc4849a7256422e24cad23628c1d42c9021743285acad1b40b2a68af2ea45d230852d450d3930430c408752a23e8174b50a549060a72b4860852d691f45a8d202492f22e0b26b8f752461022504d096917a6243a93d1390ea349590da46818e499390d22c82c8c26244ecbd10b56436d692542ae609551262caa19d905b5d44a8db27424ca501d52321e2ac9e82f55d4bc4f8a50ba256aa88d28a9c89caea7442f5c512349c4bd1f05d8ea5684a95951c30c5295512627c6991f18e5d42eb5a0baca89ca9a0c30e48515d42cbe8493121a4b491713a50832c5194e1fc3e94d16a2945ea5e4cc4989d27652d0f27a21e31d2b1a62cc304ef15e35c5d953053a4e9195710b50c5586ba361c68b86b85e94e2eca68d313e2d4639b628e27c31c569b630449a3e18e51c5593d29a2ec9585da3e46c918518a736c48cd70bb2d42ecad11f34cf7085254a9))))))),
(br 132
(k 9 37 0x5121619e13e5f8b30b35e402561176102a193a0442ec48a6642cbc8d7524da9c128e156938ad95e10e6798d0b23a8d316e085aba4085d082568aea3e0b32555108123419e598b756420436cbb19e6342a96d0b20e58502bc9d166a49510ba1f4469132ca114188bb5f42a25842caba564bd14913442c2749594b2ca36ca723e5e4b086daa2aa84a94710634c458c317e2ccb695511a1344904088d0cf5842e9c915e489652aa694c69ad2e21b65b57918409436c7d93a33c9587d1a62346384d1862cc690a492a1342f5512aa1a5750bb0914acd6a4a1665299125209f2aa5b49d09d45c2b55124a2443ed5d14a34c36c4ea560932545286d31c0944e830aa889d1965b489923564a18bf0fe23e4acdb2aa45c488d313656c6391b574254a515d1361f4189ad10e6146395108a9298d12b2b46152911a5d82ecdb0ad31d0b09113a678899515d4710a385dabaa490b1495f42042909d47c3ad6d09d1045253307213a928a490b5943ac69b22608638390bd16e26c938d31b63a98d0911a45e4612aa2f25688d14a6446784d2a24a539)
(br 140
(k 9 32 0xa8816648b8c32e22d22c8313821444a8cca4a1d4a48a72fa0b24e8a50811a41c4a8ab21f442892b0a04a8855441284d14a1a4291515a46181931a16492a3a042d2b2c62dcbc92723e4e8952046b9175d435a4e8b30fa684e48410ba0941844e92a2ca148d71b64a53511d0ea26a1497a0ef21e29c6b84510e24c291491d4408eb2da594128a312a2944cc3e8939164a4204b2b1a1fc328af0aa5244d5d50f4544ac93a08b9766d88b9ae07a778b296e43c274cb0bb3ac3bd591a547469057a3a0329596315135c758cb5d4b1085a5658d490ca2bc53d515d48e8bb2c24a49996507d30a0a4be96d2ca2acd28814d42e8451352c25244785d34a5f41296d2f4204ad07d1b42ecbaa2e104102588a893a1749d96122e4a42c8c213a3a83e82c4ef274368ad1561743a8eb1a6165250ba97e2884e8698fa26c8e8d7176114498831b61942e86d0ea348b298e214392720eb29ca781ca722bc47cd309d1643ad3317e11f474d70ef162a483681cad29a87788725e619650ef494156a4a2e44c5240c82926e0524a88b1862f46b97618634c8989321e1de85a8e26a2545e57531cc10cf1821fc3a96522e5a4a48611760c24a8a89851c4184619690fa5f43685931a524850c14d4349252724a449)
(br 148
(k 9 33 0x4dc0da32a56aaa664da9c1199494116b48ea2c84fb2a45c958db2663ecd693a6d5a13226245958105915e4fccc8232ae47cc8ab232c66443ada35ac284988a15517e2c8fa0cb1653518e2b25e81a61ea42664b68498bd16e31c6d19942c1885524a4d4c48570ea694ac8522341645b90a0526784844eaaa528b295908a31cb68294f40949a85d07a084aa8cb1361d43e88554420c4901f6428b2598ad14a1f42345187d30c4b81e8d210a0e842b4a0ba9a8498c319e2a8558cf2bc2ac578ea0148ea1a431c61114a709a8fb12e41c538b30af36cc315a166678752740fb2c645c9f9272365551f1644b836cad1663aca393a0a4858c30a318e3ec3a92629cb703fa6a1f42cccf0ba0b24289216e0830334ad5533e2b46b92311a13a9b98627c3a8aa85531c2bc9993607ac285393313d34c7f06193a29e8f84182929d351231de67a420aa45c0f48b11e2344b84918d0aa1c48b92f19c155a50e6034538c68fa1d4564cca7a5e94252431a0c4539853325b4ea8b326a5442e865524088a508a31a908ad05d242508c6af201eb125b58d1421481893e2ae635a501eb1a5e84b8af14927a3a89d0fa2a84e96513e194568830ba1543096d14a0b31a53517a12848429064b1)
(br 156
(k 9 30 0x17117a2dc618a7276234308bc8592b42662c8db2ca184468ad1d413524c578ef0c22b4558b711a1a459254458578bd1f626c5399e2942488749c7529e304eb2761644cc631564d44d831829cc734c1d4c128626cfb0aa13331cad0b346c21caf0b31f431c4783acdb29cbd0171f651c7590f0b22bc21cc72dc2da9e91605ea7a5398611f16e304bc88f8720725e893a56538308930c64ec2eab650c9b85929e30cef08f98e1f431c7512a48c9983924235c8787f0ab244244bd15e04329c458c327653c9993d28c9a863aca6783ec9f89f9b61f51f11630c578ef44ca109997a19ebc89108a31c5285b8ea44c2e96d26a5549312a21c484614cf2146843a8d214e5783491610a1f449284608908820d31d4488c110a19429c550a122c284d71962fc2dc950cf26c165d91de9e85b8cf1a63ec9a92b13d0d333d3f0d31f64d51f122142568a5226da85085ba7e305650a4244998b327627c6180526094e50c938d330a554850fa1d43f88d0912f42c8cf52436c34c2b47f31a30c3e86d0ea4d45b88d16436c6914a124bb0591342ba2545e8630c20bd28c598af10a1c89d8bd36c1865ea7a1662f53304f8ea609421445d94954419e2267d8db075634ad89f1562bc5984918612f31cb8a7a16e4a8ae93f11a1742a8d315e304619992e2bc88f88f98e43c43ccf226908678fa0d31de6791614e11a3e83d0a731c6088b22618e3a97a2aa9a942024a484d1762b591)
(br 164
(k 9 26 0x29c418c12ea1fca38bf0cf35caa85d0aa0446184d15e2ac328598bf0db35c7d91728e1f645ccf1960ea55835c752bc14e6b8b31f6519620a73046d09509518d2f4751f44f42044a9822888510b186122558b313331c518638ad1d47d8489ae45c2fc638c31666786d8eb15a3ec6993e13a2cc5f89595627c8b8d718e51c569de13a578518499822b4578912f45908da7a2742544897e1342e89e8aa2365189b0bf5443046d13d6444ad592420953ec22e4a9ae12c1dcbf20e21c2550b0be1342a88b9b62bc42cab09b554519351665880ea1dc950be2cc5389f5742689301a0942e85526a34c3e86d1222b4292ec13a4f84e96613c779250ba31c2445d8cf28c4d8d715e11e5584f88530c1484095a54422827417cef1f63ac20917097a166d9252422c85d95e1fc2f47509a35c279c90ba214a88fa29c5887212219e5d84896712a5f845aaa11423c8514e143254d70bb12b26a31d3d2ca7d85d9231f429cb287d1766184e8bf204304858952cc0882c87213a2684ea4220e2f609b4acbb3ecc695f0fb2ac4ad4b10749c574810bb24e859350bb36c1b6a18a19f649c8589314e8d84b8d73ac12a36cd717e33ccb08f3bc49c5f8d71264d49998224e45c4ad5b2164ecb310b24e24c9988116646c42ccb2ca2666d8c11d60bb2444d9ae22e4ac498ab1964bc8d9331b635cfb26a1762287a11629c9b8db2764bc658ef10e0bf46d0b24e52cb2aaa588d20bb2746b84d22e3bc618c72a22f429c4912a1d48d)
(k 9 32 0x12a116254558b71f6764c892b10e22e678ef27459867942165284a70cf21e49c9b86d14e28499965166c686d86194213a908b31842fc4d13319e17e13c43a4a1b69588d1261b463873196214538911d445c8994b2763bc598db2caaa8269351228e8679252c4684388c31f65849394f26613a959750721341f4509626343a91342c1169e9b5484b699d2ce5549792b0824cc8f87d07d2ac9d0ab2142acfb1660fa2bc2ba5daf290a0e47ccf2e242c2ec59851a1e9e859a660fa4a8af34a0eacc8574712da2cc958d24e844c711b652c998b32ae694bcb1a2262ec8f90f2aab28559f62c84acc1a7a5048f8ab1761049996533214cb08191211f44d0678bb2da0844983d15e3897934a5d4b286d0a41a51d0711241544097a04093a9e92117a4685589d1022cd9109d1792cc7590716e51c4789f08a3ec8e90b13631c248293221c8a70b3087a7a28cc30b31cc4854729e29e7d8598fe13d2cca78db1de0aa6385d1a429c7514f12f4f47d96e27c63499985296484da9c92d25d4d287d0222ac5385b8ea8e87790f2bc0fe9e97a0c75741e8851865545e9c92d2694ba8af30a484490c7594a1040a425284b89eb222ba4593324258ab21332744cc6190721e42c50885116254ba96d2aa2ecc88ef2ca5e430cb79572ba1d45e89d12a0c7164958bf26e25d331d95041d59113f2565e41889517a644c69162da5da7a12a2487d0a129d5915d2c40882939213ac492538260951)))))),
(br 123
(br 149
(k 9 27 0x10311d25265822c919525dac220c4b85d94a0c769cab0c726c10e2f94e4cc2761f99625232c4f0cb266bd89d8cb28e64c4c8ad2664548e8a917a748b54fc26e15c3ecab2a29f8a52de26d571590cb4748194714f2ec89953286bf88a84c9965182f93b1466985a8ab5d4126438975ac50c9f98f1a261c918950e616c3b8a525a34c4e8a49820fc518ca9762f4db0c504ea92be85db261d4c58a4aa228c0bd1514e2e2a183459522a988cd9374a44c4c588aa866d8b785d8a268cc793b3ec32c5e8fb14a40c32cc72526985e828cbb524a282b98e0ad5158f1451c432ea2aea2866d85753b32a9885c4cb4a44a48a8ad34c1f1952525f4ba8910995146d95717c5243e93b3b52f145097286294ac88718e22c419531469d92325228ab58aa9b6252ab8ed43c564b88ba8d16242ce2393212a2c98b0a32ac28cc5030a7628ca3a862c2bf896945654205150a51156244ecab4c420450d031967489d87d155565490a8a8e1022b97a18922a5d4969491755648e9711d29d88e97a14a558555431062f43f15915644ca398b2de3b8185431a44d848b2a4982f54328e53c5c4caa8a3143e9550a25442f5495ac24cc3856ad6294c7a525f852826561564a88bea62152749892521368e83ba5e1a2ab8a896a0ee25e4099611655d450a91462464d97a17e1511455d0514b49989715d6f4c49531a6b5859c62ab24bcb5862a8a2045288740ccf)
(k 9 32 0x17b4fcbaa2a5fd3110e13cac89da5e1fc9388b09134c898b72ae4cc51c51cbfa7e9689b9da12d196a4a9a22a2a65d95d25a678a289ba924fc2fd7f16151c2c27da5e53ca993314749c5248992758c2cab09b1332644da8c519e2fcd0981312574e912f22aa897a076a5a5753f1491f644ca39532da0fe4dd6113f5645b8bf30a3a4a7945454a8ae21a6226658b75542625353f2463043695714f2dc9987f196418658bd1312ecab91319e34c5f8752aa20d290bf0a9262584ad8831162fd3f43c2ec4b49d96b12655cbc8832aa3a5534744c426c518b74a421d471a624cb093324627e11e918a2a8e2ac5c47f2fa4c45758704da5a5f80eaae90e5ac5f9312ce51d370ab0fea9a262624a44c53f286b189b98516b2ae9489ba7e56c538bf28e50ca9aaa28e0fc4a88b112584af87d10e1ec9da3a1362c24899e2668788a9471610bb48c44d7126e4ec65a7e58caa89f9154c42ed531234cc50d2905ea7ec285e92328e55498957276af84791313c4c47f13133c54d1d094aa64fcae96526250c51a1e7d834d372a650cb299127e5647d8b0a4624c56d630ed4cc4597d2765554910f28a4a49f91525a9798e27e4dca595b2a655c2dc52a8610222d511296345aca1ae22baac93315748c5acac97d5242ec9d98951c25a51c5e971454b09592d62dc529332fc32c26d3753432cb1a4e2524c45faaa26e8783b8a68472864c53f1712fc94894a9e2524c47f13b51d1312d1266349d95709d32c2ed471295fc63ca314a57c146a68c117c61c870a52dc2dd4f1291fc2eccf1132b22dc6592919eb88639134cc146949494bc50d550b749c879f6688979290b551cc289f8772c25d4b5893286aa8c703ba8e91891aae0ea5e88aae22865d898a1e21e8e82aa4b96a21c5185f11634c6090f2d654c5289796e23c4a48314e106a19812ae2ed4f36c29a2ec6392d4dd03))
(br 103
(br 116
(k 7 20 0x13b2b29595f24652cc091b2da49c4654d25e266464a288b0a95353f0cb47458d650912e217c3d8872b24645195323a8f81ccb327e2243e88f11a1fc4e88320224461aae15228aa98b298d2d6ae91d0994046297a115264528bd5445451105d887274102454bb11a548a70fa5e42a4912a2136244c50bd20c2ed4d0bd40549)
(k 9 30 0x574959a30fe52c8d92704f2ca56d3f0b3976a48b199b29a6397f2e24ec13c256489a22f45a89d30c1365e82e98e3a868827a46878a28d140431cd314914d2ed330a78b894915217d2b17a23e47a8a156ae8990ab5444e9110fe535030959f6116a79272a216ca690f2522f453d1d30646c5645e8b70aeab2a48638bd55d3708f1372025988312d4ac62a322ae4dca496b14552c8da3e13a2d448a22176658a592b40c3ec5e96323e40c8089b0d35bd2f11d2522062e8a2b2632c6cc958bb1964dca490210616a9b90f12e16c20d630e647c47c9da06ac85292923a26c6592d29228881a5e1762cc5a9862524749688f26e8880baa61765144d87f1222a4459532ae1366392729625c879015ac20c5996e11a294639632021dc4048f14e2dc6189710669ace43829c1d44d0d130c558b725e23c5da5a2cca7883454958c511652c9d94f14e5f4c496516b4a43a94d0c529a46cc393b0b24885992b11e988a490629659c9992d276b18a792b49c53cb72320fa8e97a26e2caaea1e00ea46474bd15d5acac85d14a13444a0211e16359c8797b10e24e8091d23212220d2b2f426c9d2b20bd2926894e1025a85a91221e4dc4788929e70cbb16b3145584393218a1cca90408fa21c1cc99152599962ba48c9793324e81862895a92888c78969a24ec5b9a129e5444bc345312a25b52912d56443c4ec891062bacbaca292246aea0625223c8094f1065298518544425d1d2328f94604c48125e5ad2b21e5e85ed2d22a514b318a22246cba96a2565147109693a46c8a85296a4bcbb10f5942c6a494514e2ac2f8bb14a43c910bd4045d488a3a22412d2752b2021fc87951262624b28b28bd4a48d9191594742751516a1465b9a21794bca89892da5fc999492c227eb58b59752c25fc2f88b2764ad2d11961c8d852a3a25a8884fd2d2924cd2740cbf))
(br 99
(br 109
(k 8 24 0xbf2a62923f85394918b464b585ba26226a695d2aa55c29d2d099abe66cb48890b661cac95d2aabf85fa4e2922f4fb206a39110bf474948498a38a32664a4be89317a444b58cb2aeafa5615f5fca697d0bd126a19032ae444969291630bb4648094d0931528989b59c404751311365b8dd84ca02658a28b399655ca394914a1f43aa56979261cc4587f3062565a8870ed464a689588a94e4644597a14e4788c96e5e42d51325212a8085a8e223214e24d2b24e22c4551326448c29c4896a51c808bd10e4a49588f3ec4acc106594e2468991d09b4ac0d23f8873ec94889126548808bf04d29c7d94a9f84c8c994e4ac8e852b2a2340fe2fae21cc254bb30623a24895a5217e2a48705f1323d81ec5f05f21d431671525e829c7b10e5a85392614729c5d8771d45aca186d2b22aa61d471814b4889672524bc8c9460e621c7d8772dd1f1451521968c9012a651c2f4fb0932fc2fd1f14a4450f)
(br 117
(k 8 23 0xa1ae208212a5d8a4945174174474bc23e9789566c2fa5d8a61762f88aab626e2d46996616d47d1d15309b50c5988fa3a55c4f11f12d2ba97b2212621cb094d266aa8a488fa5a454a695532248897a62029a6e3ba8e22253843a5e34c7726e66c4693b2d2584a989b22a22aa1911096ae28c88ca9a29a9889d931286aa89b93b28626d1d03fa3a59aea1031668f84da5ec182ecd11374644649491150c4656130a10e4543a9292b64d814d1f4744a48faaa26e59ab212d5fccd92308b63c2f94d25213f4b4a68ea0eab78cd8fe27ec0894aa625ab2854cbb24c2865d91e15aab8a69592a65bc9487f2caaa82ec871568f855cb39530bea2a8e1554b4a192344513)
(br 125
(k 9 31 0x10147c5d95505da5a888ad2c214536aac8c517d222524af8b514a17c873429588f943167202514309a14ac2f0b3a865251515713c8e8aca1e2869494d2624fc8717a4ec5b98f2b65bcaf90100a0c42394d2ae5ec8f83d96a224539234dc0fc22247cbe8812cc2f90e57c0be224ab87321d431a630c998ab96e5344ec88a1e1115656f07b63dbb0a1a5a4a49193108747c18d3b08734cb7b3e0d12541788b16e34ca185312347ca690f51c224524aba3ec1814c2cc950c9a76b19311a68f863186534a1915246ba84b4952521d4448a723c0b72aa968a51a1574ad8731674acc9828a624ec55caeb124451f1365a4b093312b43c43c8ea864a45254d22a2025648f863176479462ca54cab80bd584bb15a9f91f0bb3452d0a19372ed23133246a38a1852ac2988aba021450ea9f90128e4c44384f16ea692944c314449652be44c8a889a7e12c624ad0c225653851a6240451c5b9232264cc9b93f25459d291674742f50f49c474949231a254cb289ba664c4a18b09234fc59d4708752421d7d1162aa585111132924d89b94d262174af9491dc7f)
(br 129
(k 8 22 0x32e96abe4ecb49572ba5344ecad9a149d371674aca194523a29a2ce5652d2ca4ccad9632ae4acbe91d1968c8b332260c25459d591450ab28cbf9894b4b289696751c4ad192a660c2ec554a34dc2beba93749c524c9a868f89d9192ca60cb196b24632ca987f2024cca2847a8ec78a488f21c9d98f2fe57c2d4a54dc5e89dab6574b2859a3e15c1fd1d2d610ea193313718c558932fc40464cbf2fa13b3148f9474ac68543055a3e5fc9d97d5e44ecd68a914670c318d113623d7116359447d2d13744428c96a9a49d2f)
(br 105
(k 8 20 0x1130898b75fc4a88990e276af92923a9b92b1464494aa38439222aa80865ad62f45987695a58c8e92907b4ccbf1129b9232be2269d901126232a49292c656c6591d266a68b3896a8e28e8c9292664758f1330bda6e9696523a58c9495d226888a489492b5549896529a58c4ac8716744c8e90112b51d270a354c2ca5153b13b58c4ec5f0a549c06d591456fc9892d0ad2aa3a83996e14622223caf8ce2545b97f0fe17c3e8732b2b39291472da5fc9495523a5158914544d1f1610ad29c4b49b97e15a9d94d0ad32c1fc584949122c23a8a6a8e898ad844c5f8cea3a322d214a9d8a717a57cbf9192b651c888aea922d2248754ad2f)
(k 9 24 0x256b391f17b143232878ab28c59c5189e0958e640a225341c4b48772fe23c2d55f15618c2aca321c15a4b8aa11f28c4b14927e514a68690ba254279232664ed5709f87b2544790f26618c918439469b88f95912648c998fe08910e4653f2021fc519362ce28c988ab26648c5490f17c15747455d375544d88fa5a1462f91512b4643422dca2a3e2544d95a4045953111f48c2b23a8c3a765ac918438be5dc5b9672d2a184dc955bca68438feba82ccb696525a2551f2d64a43f93726643ca693108718c9193f087405271261ed1f11f21c8891d2c25a4ab91528a53456c55a4e24e3196f11f11f28c3196f2ce4c54305590e9f93310123e918498fe146534255312564fc5a8990f65150f2442c64c89396a0cc4a8b8a6615c22287926122224348bb4ec2ec4990e2225585a8a706728d1f1431562f85195a5f816e3f8a32221762dc8f4dc9d89ba4e48c23d632ae26e4889fa0227e2f83f92361c2d45188e15948c930b087e9585d8a316a49cbf14520227e958ad2220fe598c52ac224568a1946344939312228f88f8ae8984dc535675c44ec2b44998b30ea693f2665d81d2c62e258c9d95911551494a86146ad89d87547c4b5492fa2c62c23a91517e4ed3113f2fa8c85e8ad095344491310ea5242d2c8a8a2fe949872226852b09515a2f45a8a90e65b89885aaca5c4be8ad26e34493911232878535491a228a9f92b404222568a30ad2ec6289507f2fc12ca70590ea4cc570bb122318d6a020e2404b73b52f))))))
(br 135
(k 9 26 0x2369f96b24e6147694714f5149992f1315340d25e92f10e25c4e9552ae748a291223e49c979231dc2cd1d2c22ca2628f94d46430c5e8619664984989797e49c99a5613f4ac998aea5288895825a5e12e309591861d25985ac9791b25c5491f36c6ac3b8db23c2cd6912f10136c9fa9a29abf86da4e16626247cb7176314568bd24e4dd290db0db14d204971325184c94d14d36c515592ca2b44e8a313f4bd191512562566da220db2a4568991468e84e8409462b48e8a93443444c4b52ca1542f86928a26226412d452f424c689760bd1a4b70c32b4bf32c2ae16c5e9114fcc38a32c2534b387726658c4994724e17c95aa616126e978989b62ec36cc313b4ac25cb316e25eab95506daae4ad1f12925e438a6a4e2522dc25d5514a2f44893312923d110c7ae24a51d0bb1292dd5312f10e474619a27d85e825a5e47d45256144aa831ab228c565511452cc94996294938c310e2ba4ac3d8511122ec4e8912aa564bf1162fa1d43d8bd2e22dcd11514444fd190b31a23a4938c328e21d1d2a63b4a70bb1430a72f42324396618c2cc932769f9290ba16e5192f16130c1468f9b612f1b623cc2957574a291f186224b08ed2aa4748c92e02dcb34dd3b25248d531310db47c8c9a209fa3e598bd444eb)
(br 95
(br 109
(k 8 30 0x9d07f09925c33996102889470f624c1f43ea564c44985129c3d88f1364044a97a0972f43d8a39322491315121c405bf09708e92e12e5ea7e24c4787b10e44d9307f13f25c5f095a22608aa91322c9681a48125a53c168910b521c4b43f226226a387b2525d8498ee14e4a4809110ee4cca3a96122122968972942ecd312b17a474a493325a598a389690e2f4b71431d28189889788b29c3f8e92664444ada70f60ce5ac9696521c8998317a2dc528b30ed474bd9292069384bc1fc48a9e698c113a0fe2dd3f05b49c13257ca540c4983b838a2249c5b96a32649d130a796a1229392f46d1f)
(k 9 29 0x2385298a14c3f8b512b1649788f0913a4b2897a022d64bd4509d5444dd19095a924445e95d2324b8aaa3627e5551d08109324428ca70d1404348710912240cc8093a12228d5d0332a24c85589d25410e25d672f618c2b87725a2ac830a30972f449080893244948632b410e24d3f0ae2a23b86311d10e9b87b2ec2ecac88724e2ac8884fc9722647ca293309e254931da19d3b0911275ac5f15f276409712522642f85728c4c4ab10e3a44dd6717647ca288312650c292b7a5e24e4a49709517a1c4af94f0be20c55a661512545a49d0a257c948c30d124425cbd1321265a8ab2669fa560a487f1228895d0a35d53716a5944dd2f14946c4fd1d12740425a4bc5549135a584ba9a12b29b94f2664758313f2644acab065c81524e908725e1fc519372664b42045750c5a48e87f30657c55a8a12e475190ad0990ad21c769270d2258ab47c514bd40ccb101256474b596612f40c3b82b52f1fc5185689110e5e898a4e24e8083f8a322419c3f83694624c4a86925221c4b95d22c14a4898a30410321c2da5613cb887f10623c2c87723e5243d92926622cbb06111623c4189b92e1dc9386d14612a8087f18a2b45e96610e49c448b0a9e539a617a0914ac8123e24c9789514e1541f88e8ae1ec3488717610e52a8e1a6344b7))
(k 9 34 0x59852976152628b52ae29e758559a24fc4c89b8bb21c176958ea1765e80eaa18aba924bc769462c65d88ea220a355c7f0a934c2cd932361569f99616628c808912c63eca987552c2d4c9847ace1b44681988728c2d85d8ce10e25816d85274204610bd2a40f4548be2524bcd30bb1a69585994a1712ec9112d0be1d44893212f48c438531462f4599a20bd28ccb36c53c314d310614c8c9231f62622ac699d64dc1765e95a474a89d213630cb094f2b61f63a4cb9966146286d97a3044a8d315623e5988ea6e1664fd010d32b42626591d25e47c5489515a304558b3202688688a91663ec9f8ca85f13253cdb11f2f461a56938554db16645848c889294bcb891b322614b09570e92a4bd1161c4a596323e2755d23a15224613a548549d258c2f83b9370aa2b44d91e12643843a3e11c558a52ec4b854a3a196aa84dccb2cc1d48b4fc464830b34044dc54a8e26e5185685197a1cc9788f92f0be2945685d0e2254769523a4d31371373ac4d96309b4748f9820439021ec368751062745688b28e58caaaba52c9985f05e90e6987114a1fcfb0832242ec16c2d4fb26c2a88d15a1b4ab83f0fe2cca985f1523044594723e294399a20974745697b26654c458a328e3ec52a4e097946689860a71f632cbd0548e62342969493a28a4a9510a32f48ca3e196b191522228a96847ca70be55c518ee1762a496ac25342d4c307517a274a69792ae404aa96129e25d470299767584494a25e2ecd10bd26c0d26146889b1d52711f0a54a51d0a724e2cc4191529a514b18bb0bb2f420d6f11f4443b8418be23e748cb13623e8989fa0213c478d312e439b65b903)))))),
(br 129
(br 131
(k 8 23 0x3dcad2da104ac86090e09257847956618af0e61ec498ab28620c5d89b2d418e7b95216a2b4b693323e758888f724e1526388b1564a94b05491e678889432762bc5687f1565648f97e0ad48c658c317e16ab28ab225490c31521529195717e25e3f93f29a25e898479364dcaa91b11f12326c7d0a6a5ea18aa889a9a47c3a8cf4cc4bd3b0b689540432d551555346096309f33c7b8b195f19e9584d95293a8231426caf8c5296564958a93261768987b95659c16a8f90e2469d85751330c26cbf286a284f88894a116448990ab654488af93a18a258af29218e54862a3e07b445431431842a4cf09d14a2a45587549d2d0cb15511e33d1115a30c3685da920fa918389161d655838a9a314a291b15e26551)
(br 128
(k 8 35 0x36d1f27e55cbf9792da54cad97d594a5893ace22c6784509550cb093326e24e9792b1655c4286a08baa4e6b4ca93719e136e88692b24bc4597d5243a89c88d2a651ca192b17618c4b93f18626c6793710eae84a8245652929c95e3aa286b293228e4ccc194b2864fc4c8db2e2aa8524bf4ec4bc678952da8d83f86144aa8254c3e9672764fd2728620c2fc9b28e58426d2f1432cd1d12f1324e467aa225ea6847cbf05921c97a8a26e186938d309546c348c11324ac9d95329a4bd13)
(k 9 29 0x60c31d550ae34c7595b0f62eca389786d1024eca39491529695d12f48c4e496951534a584ec9391e4fca795315e4bc9988725a32c5f9ee18ea285243e94118e9383e9a617e5598b09f2964bd370714fc468a911131429863897a3a4d8bf89f25e2345485f18a7b87ba462764fc8314f13ea3a5612e20c11c9d1672646388e9762d45499e0bf4ac4dc658991362a451a5a534ad9330fe11c9393f2a624c6d8f750c2ae5f97718234c5488d2462542fd3715e534a19662d66049689116a2bc554a4860836c890db2acc708325ca189199618e958af8cb32a7b92f17c1b632ca31942f2a795e0558be6395a15636d450a918e49c2a92f15e5149c96a14623cad8970ba52c4192319621ccf6fc49c558a30aa1fc9ca3a2fc4ac658933121b65f88f15a554a982f8db51c33c8e895952418a3a92256bf867aae28254d5b09311e2bc56a460bf31424caf16a2b4658c89329cace11a132918ab2cc2d457825e4497317ca90aa25e698548d32b434cbf05f9b69383d98a1ee3ad5b07b17e6782d89d15a254518b514714717cc70ea3dc75a5614633c418f70f636c9194318a658548872cd9347c5042f28f99e5551b2be7b89b29a26e9793f0875a4468a30f63145a87f26655c8d86996949c17ea08ab29a658518bf2b652c8d8830f68f9670f751c4995309f23e51c3f97d11659c9d8bb29a514db1661964b4248a30bb3dc629910d2152a68b31822fc4c9792bc5945b49397e24eaa95d2ae51d1109695e75888823d2750460875176244b395328e4bca694530d13)))
(br 109
(br 117
(k 7 20 0x21e09723259a5621e5149893316a8992d1365244acc712f50c4aca192f51c4aca70899262a2888ab1221522d4af16e12a2dd2d0b52642bd1b35c24cc709628ca91321842d4750aa27431ca51192bc2bc7f0af1f42a49505116a3764c95f2521fca789d1465382d89f1ae55c4791115e14c3f8608ea5585a8d72325982a4c70a726451c9f05f0fc51ca50fe1323a85495e18223857a76166559a611a11e5491943d1f)
(br 123
(k 8 31 0xb52a2474308952be6589798e1fc5488d12f54c698bb065a569688f29a256a3898a9623a4c447a661792ed2330212ab284ad235241965aa4e29e23c93a761311a4499821ae878448c107d1fc538950e207b28c4988f2be43c3a87d0a92342d8550fe0b65398e1524f8638a513e1d49c8a734c4ecab07f32c14e2f8cb49c16c4c84684d30438853a4e32a3e25e6548e9832be534a793b26643d610254914c4af033a764c48e99728e4fc1a56b29a55c1884114e2eac288fa5e23a658574c2a3e1d46593f29a58ca392f176a189b22a13b1c52708f43c21c5b15e584b7)
(k 9 27 0x5b84f8a51261f47f1472bc2a49b11f1cc5988f89f23c47cc28950da808a3aba09f93a9992715e2d4ae97e27e514a692d09f97e30d33232b885b92758c17e4f94722c22c8313f4ac2345489510611c408872ec099abe4e9232523f92d12f25a5d81a95254c30c8d1320cb1fd2705a8fe5781b52d22c16a57a8e0e2889ae4c4cb29e154388ab25e49c3388928e1b4408a51522d4418570d730c9588d1364885b95525a16c3a8bb12227c5a4af24e21c9591134c0ab254cb04ea5e4646196329c0fe8f87311619c8c8fa17929c6511f16e64cb193f0e630c6997321c0e632c348811522ec4888b17d3b14125212a3e8c32622ec8ca2609547c3ea2222213a658e22025988fa5616e146438712325b48a84513a4ac488cb22241832d2725cb732c890c62ac2748703e0c42dc47ccb28c47c990519962f85192227e61851a5e23428d110a313c0fe5a91613a2cc4fcb525c224519511661148889a16a1fc5b95e2565d82825b92925e1a4578b347ca796d2fa59c4591d29a2ec959192a4d7059a3e32c4b91324d1b18e0af1264ad290b71265485b0af6242bd8512b5445457d11a49c4ac1f4af5b40fa578b330a4ac5fa3223259c2a4d72b24fc9998529e49cae9232ae555650b3abe624a88bf29e2dd4511929a405810b32728e84e88116a164c88c72be28c6089127249d110b7182244c28710a54741c56d15d18e234919332a44e5270b759424465256272a28a789f1261f4528811324cca292b0ca4e4b688d2cc22431c4e8af35c4196a13a5f8594b52b28ca3e87949)))
(br 99
(k 9 37 0x9185623c2b83f2c255c2fa7656c298cb065a562b4ab9664cc3f8d313604b47cb4a324c4a984c49535ca686b81c4934ac8f86990e23c9da5e2b2454a28ad2be4bd430acaba3d89892f2561342892953c25643a6e2324dc498278ea3182b51f2ac618b70af1522862ec4f93b18a2a43f85723e3ac2ec930932542ed3313b32d2f14d2524b48a98526e13b13d5d2aa47c4196e2323d82a418ccb4bc4993b1165d43d8af9861ae58cad0954ac4bd0148c1ae7593715a2442d9012565b4a09450ba2fe8a88b0f620c9195523ea980595912b504ab41c2ce50c3389713e29c6987f47c6195309f48c9993726212a3d8b725ea38a309915253c17649a0e2549b91d23225e9d8af23e2cd0f043857a4630c5b90743c9787b2ea5244789b15609b0fa9797634ccf0534c327650ca9a0e1fc9588b19e1ec5591f10e28d2709da0e276998629561fc4ec55a32126318949331ec8e90129e4c49b865a3e20e9384ccab35c518b328e21cbf0348549262548e9652925d8c517b47c57c2a455a3e5844eca1a560a350d310ab1541568f98a1523484799e9184687b0e2176548ab10e33ca3ada1462a46089923a2ac630a1a769b8838bf16a2b4448c123e3144d0fe256246498bf2b22be1a55b2fe554a182ed494bca791523a4dc9b0499569984788a9525b848d3b2865cc438b70ad52451d1513e4ac5585594e54c23c1d49b24c26d330cf20cc08b1aca16e6144ed4f31e48cb197f25e14c5389f2e616324c9da5662c294a785756caf8ab47c2944989f2fc4ec2fd1f474d30d714e2564d93313157c5f97d29e41ca193b16e4dc34aae12b4bc59cb70694ec2d430a861565189798a65854d312bcf7)
(br 149
(k 9 28 0x14e3144a429d5f2462b49993b09d33c244990c52accb11a17627caba1e276554b526250c32d1f09d2325983155d28c608599521665b4a199d2324c48a91d2aa51c558bb226254b3a36888b313e5bc2351329e16a67859aae2821a4af91318a2645a97e2a49685d92a226a5830d11226a3883951286574a792d12ac8889aa647421e59c9313691888a9212eba844c87953252454a297633cab8b514e25c618cb13e9786795311144c5389923a93843d2925e544408b323a49c6589f12f504a394f292518878b320e8d852d0f47cd709f04751128a9795922620e659732ec24ca913213eb884996a4b45551f0a94a44bc9192d2e2629470cb246458c108721e618a996612f12a32d0723248d3b3ac49c5d8a325e244a48ab1262a49189723633c27d1f166698878498258e25f89912226c5494f12e14f2ec878a315a26c17d6b21c1469d9272fe658a705f54c2acd305197e1525d86919667824ca91965a849949196978548cb55c12a558bf47c1a631493a5a4bc948ad1522468f85496a2649f0932760fa8f8bf304f7)
(k 9 32 0x97a5e91915112a48a71230cc248752a222ceb15652c9691116e2ae89889a1e10e5785d8b34ec35cc511f16643cc119e49c33cf708fa268d889986041cbb2a43e89d12e978c50a92bc5588323e1262b4ab9112961522eceb18a1ee2d88896a1d68f827c912bc3085d8d21f5130bb11f20e3ac8e92d24e43ca90fa1d48889711f244308468d24a83ac9507596e8991216e2d43aca91764a4b596622635cb89320eb41c5985d8a935c9391f1324089794914951c4092d2225dc4995f0899d64f92721c13135d1326e49c24cf72ee5aca19492462465d91610725e674b095248c2351329215257859a3257ca890126249c4ba7616d2ac498469761d64bc54859a3e8983ad0f0ea4b4889073144b88b0fa23e5387b8af48c2a48124e60824d131d652c44d0f15e5649d9860b347c91841a764446189312e4bc9390746c26e8791f17667a7e1662a633c5b8c51262bcd725e254449271ee4c4488c328c30c4585dcb589715e3053f2ccbf0c1856857a5e4444489112f31449cc344c30cafa6624e5589394e1d691893a3e13a2245996e2965f81f92e2d413a2bc4c95916a898eb2724c4948a717e6b4bb91d2b625491916246a1a7e4ec518cf1ee46ccb0b71ee44cd3))))),
(br 96
(k 9 27 0x23e4d88d14e134234b30db1f42e86504e93e29c6292d07a368312ea11f36d6518940cac93918e03a98a26d2d23e4cc9507561421d1d1041485b44125a5e85110215d4e41c969115504aa99d31a5b44549d15b10235cec8b74b44552709509d5b4be9694cc555470c71ae644558d322a1f4c506292ab285c45b93a314b48d3494590554751048e97d2ea2f4ac863136274a088125251c8a96a0871a652c4aaba16548c698fe2ca928c68c61544d9332da2564e85f8d30aa18c5d88d1366d86d87d9ae26ca58af17e07535d1b4544ac69a4e1ae4cc6393724e81825cfb0bf35cc552406413eaa8d725a13a5d84a96e30c0fe63a8e2922a8b20a447c491031ae21cc291b21e54c839250fa524c513634c0e49291a1592351501d13a5a831d2d2661f68a83d22622a9288a97e2ba47c469692da1fc3908a9b64e892aaa2bead889aea28e4584e92d25455413a28a3e35c8788707259851cbb10e495032042ba2489d4a579)
(br 72
(k 9 30 0x13e9f8d711a5b4fb28622c18a32a5e9852ca62455a7e2bc32d5f2ba54c6b8999d65b42ec75a86838d30c528c3aca39572ce30c9991f26e3ec698d744c1134fc69a0e93841cbd2fc2bd1b09317a34cae92723617a4d99e0cf2aa574ac8a317e3acb691d24e4fa1e12a1d44bcfb08b0d73ec21cc327624e41cd319e294c50628ea18c558cf0e434c2597a0d751c67aba20e19e4f93a1f634d1f23a15e19e5d8d745433c62889a664e4a495523e47449d151d250ccb0a709797a5791f1332546b88b3ac3147d86292a33c9991546c4ccad95543d2b14722a314bb14a2d4478bf0fe30c9f11326c3153b0d2226698630c31ec0c52ec5a9f61f63f85f9a650d1f0d32bc35c3f99629c5b4699560bb22a28c4691318a7d8d348c25a69a5e49c4743ed2543c1562d4a49ae2956512617a6783a47127630c4ed150b52ac318bd0bb1d41c45d09f2ba4b49505da764bd371252768987499e838998872ea5547d8389251068f96d14344c4983a93615a50c4a9d22861c843aca126698a73acc709d14346cb58eb2265b49c91d2aa14e4a88a91f13a5d8ae8aa0fe5e8638a49ae5b4b29550b61c44a91313a3186391313e35c8d09d2aa4cc3fa4e23e878d336c554a1812a9693e49436863a76294c517e2463ecbe8bb292ad8a397a246318db15625a1c49306398a36d6306297e156928b60e228e6baba0c2438628bf2742564f9252460ea274758b551c31d3b1862863189695612e43a0e0d2812a49ad2d21743184e8fe58c3897b1a6574ac9412da17e4ad0710e256a39391f667867a3a25a33c1ec3a8a53146d8c712563c3156909b1c44ec9517a614a1883ada27651c2956756411327cc52ce184c29232d21fca489d4dc33d1d12d18a2f4a492623aa09394cd03)
(br 56
(k 9 28 0x47c2667591d16626ca592319e1573ac4b9651d241c468d747c3ac8b12d4dc47d1b24e246a1a7e12d4cc459470eb47c35d2944c27c1d4948ad306294bb16a13a6195f0b533c2ed6d2862dc6b9f60b31964f8eb0ab33d150969471864942a88393a4548d90f30a2945fa7e13a6798a34c2d44bc7f17e3a4898a50752549696311a14a4fc838eb24a28256875a5225a9989b15d2344a4b512f0812d5152ec3ac2550724c03f28e9693b2542953312e2a68f8d3252454929851252342a98a18a24c8395543c1d4cf31c3a441caa99635c4d82fc6ba0e5d883a862869188a98e15a4684ea2619e35cc50c718a528a88ae9ae4b43695718e4cc3151323a4a835d511512ac564a5aaa674c891523a8f8558cf1766983150f2cc1ae87a3615d25a16cbb28626c2698d10230c6986292e2949486995a4cc2b515133274274cf16a7d88a8b30545591d4a09532da494468a531a4b45686109a12a4e8c722a2765997630c999290bb44ceb4ac2745a87f5545a8b729e1d44d8af1ae15ea188fb0a089550ea2ac4d8af2ae49c4582513a4a8aa8b563421e48c8a9762fd611155f4ba84aadaa8843d1f2aa49d6507f21e35cfb0d6a3e3ec2d59930a34c4589b4742828aa6613a9685a84e9760c42288709d204998ab35a615250951552749684cc952ec698831364acb7a2611f27c1fd0f15e4b46989b12e4bc8a8878ea3329389317621c638d7062114c2a521025748a91a6d81ae4a86715e18a2d8eb10e60c5584e95a12435c578c726c938d31169688d16a1fc36c5faa233227462a4a2aa2d4ba8ab0aac285d895a5e4951d0951b44944e99e2b251c2f2255074bc41d2504913a1d43699e55448cd72ae28e6392d57503)
(k 9 31 0x554b288d14a254b09592ea5b44982dcbb1a62bc4586d10655462a5a14eae88710f14a678a4a3e1a64b5470959b62dc67a2a0aa92a6298e16a6b8a089516e134678e08ea5a42756d09d564468392ca33a2a89b86da3e51c9593307f1664ed150aa13a554a996512e4cc6d88b26c2548d0db20e618659072f441c4d97e20e9385e9a60ad21c5192725e5544a98e136274cf05da5634c9184d23628c6184a9f62cc9b88d18e2d4938cf40d4906d07a107454b51490e42b8a71511341fccf0aa2dc4689d49452aba4ea5a4ec28d152be47c5b83f8bf27c3a82cdad22a2dc8718e292146455ad2b42b43689e07347cdb09b44c1b4529651b61f467a4a0db6b49698509e44cb68c724a2a82dd1f09d2b61d4a3a5a23e8a8c730a55559092aa22b48d0c71744944189213e2cc6d83907f1232ecad8c60fe499470390125b9030af89350ca893b4cc528979ad29c22a3f99e0095549d15116eac8552d4ba87d8c721e36c31c5ba3e16e8988d2542fc4bcc722636c679a6bc83f89311634cbe97531a49c4552d2b247ca095514e2342485524a33cb282545996e1544587d25626c5388317e13e8384ccbf40c3acad1475544948d274288ae8b70921548390317e49c568c31a6614ba959147554a517a749024e4949764cc5694ea89752da49c2c9410b296e9694712533c2b5150815540d2234e94ac1b65b92720e2b4678ab0ea2345787208a9b64cc469711562b49d0b22a8254b31fc698a50574ad494a08e931c35a1d2928c7282164998af2ec968cf05d94a6992711a8181102ecd30ea35d2d14625ca895507243c5791f0812dc63856a4a18e8a8cf24e1542906d21e20833c9d25634c3f9852fa6348a9752da234aab2212a6287497a19eb09292723081f60a72d4db0fa30c5f8eb0bf96a9f8b30fb2944d8d31512b436d2d12325a4fd15236bc92b0b223e3a4bd05f9768190233d1d)))),
(br 123
(br 109
(k 9 29 0x5dcbb4b4af96308d26c4f87f14d1762a44d9472bc55857982182689510a8a563b92709593650c9396a40c2bc515033164fca984d91a2aeb68a2ae650c44857a024aca885797626251cb98234bb4044f8a390250495a9249c2644d92b4b4d712d13e4bc819a615e2ec95a7612f50c59ca1a562a2a684521e5e84789514e2024d8731125b84c8a919557c9d9890a31124e43ea861065b4af8a60ea2ad2b05d91a3b8a1aa21822ecd307718e5281cc532dc2ec2a4d729c35c3b87f14e2dcb504191227c2eca30ee4e43f88d08129c224b70bb0ea9589917c4c45b8a92bc1c4295291821f44698316a57c2dc978be11a3b9a217363cbd47c1dd4723a20cb196a2921dcab3122545b48f1492a4b78818b527c28c5f0776140ee4d9a211e9d8a50774ac1a51f2862721a29d96e13a9683f93f22c3449d8b623e4b43b94e27e22ca39010c25e82f49b13e2a4958819ae17a689452a2294458e61ae57c2d53f1a24ec4f91f11a2a42d92d11e28c9113f0ab286a493b2be0a757c7715f40c26c9f077152c285397a2be8f82a51f47450d2b31cfb)
(br 99
(br 129
(k 7 23 0x23c26c3d9761124697616c3987d12526c9f09f4042d426c9f1d431e4ec8f12c2244d0c21f613e838ae20c41c9309b2ac3ec58ca933c5b52b0afa0e4049ba5e2be35c54a3e14727c2ecab14a304548a315912b4ed2d1a1494c516724a26c3087547424c4d8ab11a578494a511e2a423d6d2ce17c5796b07524c7f08f15a27c2f49b15654c2ac7712b33cd3)
(br 105
(k 7 22 0x31e3e97a2bace84d1265eccd85ea9a272a486914926c4895314512619e9d94924a9589c8acababc8575372622a42694160452451539139575651454cc4bc8f8714541493045588f91244c2f8b718a2f55d0aa23e5689c9224c499a02256574a49790e296847830a862c28992b51c29d1d)
(br 125
(k 8 23 0x524ab624bb20263c41a7e286bd84f08f26c1394705f15c2585285d9522569699e1563f85f4ab11ab680fe3b93b1632a49292d2ac1fd130cf13c2f8d111e134a18a355c2ae55913101294c50c514e2d841d5f2c22b4948d1332624969852a663c2ac7f1ec16c349532be5b833cc527c57c5690123a2ec3149d93e0e689854b1223c28cb71071fc1ec558965ec28c4d05296e2d85b90613e6148392b1322d45715f3264a56d47c58c2ec838a926c5750115a292958b1abe51c41cab18a18a5195715f1ec8e8628ab47c26cb708f50cbd)
(k 9 24 0x5e8179362bc224c50bd4aca309b24c315470a313618d890af33c314a503d89111211ca32b40ae4690615424c7116a09322cb70b714a3045e8b515a57c838774ec06459d1315e41c2453714e26c6b826c9f26e29d2b13b3146795227e2345b88b27620c23e5b92629d3b14a51cb7907302534518631823b88399e13e4d84f83698a9784f8a716b47c83abe23e22662897a7e11ac48af95a26c2784d93e112b68cf0712955d14912a5788f89b15e4ec748931164c8468952f41a45284d97a488494d726233c8e89315347c9d907256314a92ac2be408a304d9222be4099e6245684d94a136388951070ee28c9309b17a4f84a8bd15245492848b1235c8d0a50bd2a51f092a3e524459561523442ac8315a27c5ec8f0fa9d8ae95b2f62be468831ec2345e88f12a2944d96e16e16e8f88314e23c5488f88f1ec4d82d93e2b23a83497a2449298a0c51264ac329ae58c28c832ee17c35d6b09f44c17cb7149405532ecafa9216c3d93f23e1566288d11e20c41c931395b426cad15217c5b88b05b51c47d1d2ce4dccd8d71fc1ae5d88791f15a9d8468f60d22f8c50fe0a623cb732e0c2838519362765785b95326e1fc5795b44c2ec24d5315e3885b8478d71ec499772de2bc4db0a27647c615130e241c3f8af15c0fca98a51225344d89ca924bc28caf2526883185793623c469490bb24c20d3b2ae22626d6f0feb389d8bd14e5dc3989b25a5245155f1392bc3f91625a06144c9329215d3f13b4ad43))))
(br 107
(k 7 19 0x1524fc8988d302548ee134234930b6254b51262acd0989252264879130b63184994e156314498d21522d4cf0ab2b412962493136314af92529a152534498b552416d51272112a28a48ea5d84ac9f976968628b513643c3f88f2ce30427ca329a2b44184885b2ecaf0f610624a608318c128c498750a3234678b19892ec2ed390a92bc2d4518af2d693867a5a54433cb58bb314a2833ca313223c4daba16a57c468932b503)
(br 105
(k 8 27 0x5e99d1364c8c109b2ec348a90bb58c519452f2ae8a515d1cc92931096a566281cc7747c5456524e18a2ac3a8368a39225e8890bd20423cc109b28c3f83988a11529a5e90124a5e4a888918a3e85192b47c2f4ad52423426c770bd1cc1cd1f07711c3097709b12c2452709b26e29852a560c523c5d99e8188192b09f584448ad08f33c5d8dd92b29a5acb090319e398a54ec1fc49c7725628c5daa60c527c2eccf0ce4cc368730fe28c314a917c29247a8623e2ac4f84d0ae2a44485f14a24411e5e97617a62a260ea18a5588b0fe23c5695f29c254b7)
(k 9 32 0x14626c5e8a51161a457424c9b3ec568af13a0c623c3d87d0ee56c4fc53895a922f42a93b0be1ec9f23e17a3485b9262f49b08e1ec3381e95a20c5389513b2242545f08912a3e85b8c211a4ec4991f1123484a94aa285e8b71d21849f94357c13e5e91613611e2d8458a29364fa060710ea9695e14325441c4bc9b344204bd14a0d41c4ad09f1ec4aca711e4882243d8ee4dca68af13e0e2564d114e22ca90930a908d23c9f10629c2382f9361369694316e51847d3f1522ba2dc488389451dc12d3f3442a5530d120c1c45ea5629c4acaf23a879760b1a9227c1dcd11071a49591d11e2f43e9450aa5445b827c49a623129f9362c60c61ec8f8ee5dca2a065d84d8a528c938af2d41a440ca50a75bcaf85ba5e1f44789f15e12a489572661b42dcad0b71225a85b97a17a1f4c124e26cab0388b192d14a8189b13f0ee564228c11564f8a29160e65e8a704a88b206558d23366d4a9048a5a57857a1e27e5b9766284a855a7e3f89912b047a6e404ae92b344a88a51320774dc4c8e92565e8398e21363f9271560772a4c50bb40c1365e8af14c4ac5189595e23c5f0749364985d89598a418958ab54c4acb508b0af2341d8531562645a8a298a1fca8953141252494a28af4ac544274bb20c2ce5d97a49c4ac9b0b562c1fc4d9d28383a44d97623d3f05e8489a26344488b0d24d8a90e2514ab9330a91b426cc5106264514a505b1243f82a4c52ac156b196a0d12ec548b517c31454a7615226d89061544fb0a92dccf)))))
(br 109
(br 135
(k 7 19 0x5d8ae8a6a268095325e4fca3ae62626885185f08a27463a3e13f44cabb0a2bab082ec808af18e2a48f95728e65cc4a6254d4f0cb1571125b474a3e58545101176958a791f4cc7d15e20c28cd72c2106548990bb15e6885951f304618948bb2f65992b09d32c14a4f88f9532dc890a916e638b2857a52196548448cb2dc3b97d29aab86185b0d22ec59a6692822d2517a8e927)
(br 107
(k 9 22 0xc316614d145332642691311f0da8083050118c2dc608812ec2648092a08947c40d0114e4f9150770b713f5451f1961968d85d84a93a578912ac13a30525102102a88d192a49c6544ea5a2864888919516550c9911523e8c91d1991024cc2089693ea68928c2aa24b48c8a23a825451112176c284ea0632c4c95d05129c808aea3e25a34847d9514d2bc939332fa32c7d889a021764050300c1d68f83a92d40c2bd1520249c7d87592d29d8957c15e4c8c71862ac959511361b45d86591f2dc2ec7d09962453c9f85d24e26cab96a25a60a522826549389b2fa5347d8559962ce0fe18c812825a8a69412bc206518a70ea618b310322a494808fb23e6085a8c125a08a144be88a93323e4b4c100cae88111f1962bc9516634a920b72744548311e40c0fc891762544888112947c2bc978c60c64684f8bb06d624ab0cb0fe4c84e8630fb16c5d8af2c62cca706324a2924cd5f28a4b48e829a9a29a5b4a292b1129484e9322895218e3f9525191d12a5145a8c724e1568a99651c2d89391b18153c770cb44c3ec32c7f2a251c5187327c1828089514e5784c4cb152264575132569489987da2a4a4af8af4b44a4bd857a365d850cc72be2bd1f0952ba2a49689b13e12a5b854a2a0ee4089926607713a5da922922545384d0ee16c6094d31c6255108faae0f65796a7583f91f19631ca884d96a2bc245010af1062d48c8a90a9534bb24e2664046340c1d)
(k 9 37 0xeb23cc693924a514bd95329e57423d6313a1a63e89f32e4b42555744c2dcd11462269582bd1326c2655124e46ca493b0772241492bd0132c418b314f3ec4e52909f8eb4548e95d28a4949594e1192dc6593b292999030a78fe16ecb9752da182ae9850eb3445e92d0b99d68a8911962cc4b44f89f85baf634e9c8d12de8993311361c2dd9b1735dc5185a9062ccbb0af1472ed0304895e1a240c9f4744c4ab9392062bc8ea020a32dc819f60953aca18a911a34c5b8b317a538a28c115250cba93b13223c29cb522a32c5e8b316e8c82ec539752ae7587115e304a18d317a2ac658b34ad1f03ba2a0a92ba28a5e9572da899792522ce958665133a44a54f262525471132540bd2644494953427d5d25628c52a0213b0532ac54aba0faa289f32e206a782ed4566c574711434b48a85b8af4048c92b47c4549493624a8e88fa661031844a9290961524499622a938a70a725a514928af91345451d431152dc50d2914749c8e8538892021dd2b10153c1734947f112524c28a0a3a29cb685ba024ad1f1010eea69f62860ee5746952b0fe59c8a92d1434948ea3e23e38823d1f53c20c264a70995b43893b14f2ac9989ca521221fc3d92f2665488f896af2af8b751c44d4d3acc7)))
(br 116
(br 129
(k 7 28 0x5707d9762450730e59c4c94d16a4cc5e8a32ae28a7593b5148f9752ae0fe9c88391f4cc958d311a28c47d2d1361524b4b28511735acd098a11a269670c62764998e08ca6634c62a0e3eca887f30c32617cc732c598254549762f4ad95118a28e58ca8a7626431c6314922c2d5751962cc51a6e13e4e8c2a024fc27c31d95312534a8863a6e9281eca686357c4e5190a34cc24c9b11a5442ecb318613a809ae18e40527)
(k 9 37 0x3ac26e08d27d1f28653ceb18a1d63d95b11626c678538bb58c8098e2cc3ad8515632c29c98a5aa0ac6494a285ea3a50c9b8b3a7213680855a8e28a3e86784d55c2dd3b31c4cd2f0a92d44e89d92217a4bc4896730c5347f14f32c57c8f89ba9e27c4989d31a4bceb05da6e5988f3eca5856cfb28c10118ca894d2d623c67ace938759152022746787592647cd70772a647c9d8bb1966982ac912021f45a85e88d09a22c810813ac204558d22743acad24e18e518418bd30c4045d9960a941cd30bb1522b44e8bd254204a38c712a404a892718a2d4698511862f45693e0bb64c2aceb11a24c658c315f59c1f6c997a1d6458839a6544be8514bd33c2043193e538a684990227c6789d2a26b831c8393b3625f4c29472ea594a950433cb30b318e92a922a628e9294329e17aa28cb13e55c9d9071d6878a50b70968fb54c65846a3e494268611a615c9d8c30c624c3f875a9a638b315343c8389d0a698e80a262822cd1b0514fb2fa2b44595226ca18c5232404a89392922024e4a3abe60c2d54d1512cc938408cb16531ca49832be2cd150692dc33e19e4e4ab15a7d89f0fb26c2cd9b2d62c6658b755c19e2cccb18e878628639522d45d8b72262b48c9274ec454539512663145d88b1965245998628e1967d92a0c714e544629f644c618b70fe2d4bd14d19e14e624898c32924bc6251f58c315b715a18a9c8cba8e57ca18b724e22d2d14708d1252ad1f1162f496892a6628e494c513318c51cc33ac2a47d92746c1d647ca3915202638b317a28254a3a9f812663a8a30c31c9b0cf34c398abab6624d0844a3a0d341c8b0ab19e3086793a40419ca1a2a20ea88a2aea2929294b0c728c31d1316f09d22a4f86326e26ceb061a7e5988f93719e6588a8bb15633c2ed1335c514a898943d2b))
(br 137
(k 9 33 0x4fadea28d324a64ca089ca7615c3f8bb2865ac8aa3e11f0ee2dc4d9372c25aca1abac38a0a5a1569789b94529a50c3493b5ec26e698c60c21dc9b9432b62344f93b41c41c969861564bc4f91528eab85b93b24c4b447d5754cc72960b70fe1a659434d01296315075744bca685b2867d84894655c50c2acd30a92dc3089314720e4dc7f055a3e9c8731394bc54c7d98a6388084d8bb34c50cfb16657c628cb30cbd0fb202454af8b313a16e8f85b99613931c5e89d11632cc329668827213e6287f59c8a98e51d270658468a947c8a99b31c4e97b0c618a458571364049b94318649caf94d1264bd3f13b2be1fcad8950ee52ca392f286314a996724a8784544e91f12652c4590f17654d6727e2726595e0d331c518bb22a2743195f31e30c4988a95e5ccab93f0c543c968b34ac2da28e34c9f17a344af8af2868f95305596b17650cb392f23253cc73141764fa1e1473145e96e2ba24a2bd474a418e4954715d47d1503b96e16e8a8634dc4dc8a90f2524789485ba2a19c1dd1f11515c4489d18a23d8d0afa8e4dc9690f4aceb16524e60ca38eb21e2ec454c18c52a4a68c2a5226443d5b14618a4a8608af1862ec5757324a1529685d8ee32c8ca560c2a7e598b2a2a1744a9072e622498929146808454932044fc3d8579568f86282251f2acc483ba561fc598811262823a84faf649c8c9430c1a2a1d49f8c611559da715d40422480a9a28e24cbb05592647c5987f176404318fb54c4b4c331cd7)
(br 81
(k 9 37 0x1ae2a46395d122232a396d1122da46845abe17a3e86333c9b87705d98e3d85d8c74042cc1b4d71162545e9370c62b435c8f0eea88458c72bc4ac5da5e1ae2a45e87b11e878468d729c31c479311524988c88317a4bc5d88f2a21dc57956112067896409ae24c3a87d32c33c33d1f11a22c4892b12a1f44acab15a15a579511a218e5e8819761824dcb310319e6586b8ee4f8b292d09a2945494b26e206145252a2464998aea920911394b445a06224b193314f4945391926e062a8ba225a584a8925232a384fa5219e9894122a6283981ec678c540c40c89126624598992526b83195e26e528c10cb2f4538fe0c654d430a7a0259c35d1928e6f440cd108f31c40589139594a98772523145391525a50c98a4e1ae2749692525657c4bcbb1663143f9360a8a9e464cf16749cbd973054a062cd2b2621dc8f94326e9d853d0324a49cb39491264c45d4b32864649b8bb2764551b15d2822829584f95f4dc9392d14917692893b22564978245492bc878b391629c4644d92914e27c8d85913749cd10c710333cbd0c71a298881a7650cc30d72dc49c4b417c5113e16c3150305ba8e564bb14e20253c1f54723c1762f49f25226ca19252aecf816d470eec4849d4f05f27ccb31c13e9ba5624c40c1fcbb0ee206c084d10225427ca907b55c1523f89f524454a691e11e2d84f9260c527d2d143292c884fa562564b4ae9bd4bc32d2935c31c31c9f2521cc8089d12620663cc34ec18a1d457d3924a474c496d2026389d09f2ec27c8f25e176499510fe29c4045d88125e1fcb747cfb1a623e15135c96854a8e81854a562f28a88f91e4ec6995325230c628629291ae1fcaf11615630c5d9a22ba2564fa1e0228ee2bd8f2f42066ba6e18924c2ed1f29c35d4d0a72dceb)
(br 74
(k 9 31 0x62939336264a78ad30651c958b327e336314658599767d865b1a18a30417c9dab22cc999a60bb314585473ac13eac8a914e4c53713b13b315790fe15a23e5396b22423cb59ae15f15a34c318be2646387d97a32d2f060cbb2244913f2922f4819161363ac40c5e9a632c6baa214e35c29c6298e3084591f52c54c7d8d71964ec598bd2dc2be23e758629562b4538b3952638bb14a23cc0a3e2b4b188b2765d41a5393ec59847d6532c25e605652ce684319ae26c0a9206a49456949bab611f4e5890811ae4e5510bd976a088f8639f6a184d8bd1562cc4695106396740cbb28652d0113b0ab2944d9672560ab31ceb2d618c5d9a623e1fca792f1ae5445e8eb13a584699012dc3ed1b027cc713a184a994b28e4ed7b1f62763ecc51ae17a2026389d1f629d4318f26e184b78aca02274b2abe18e5b85d9962ca13e80b121035045ec81132a8a0e1f62568f84898a1d69c963202504a58d34c55d11f28e1444d8b317a264758ab15917c17a634ac939132aeaa246c458838c51d6698315a11592ac4c979112638af24e4ccb2ada13611f40c3150708f13e264448a70eb2acd319618c6b9310c525e4d8ee15640c610614cc41c628d72dc2dd430ba98e4bc4acd754c4bc5b9390c71566288b11e4fc4aceb0b755c2a44daea2cc6585b8ab35c51d430b7624fb0a39f693a5a05449f2ec5b8c71324044590716532d5d16754c8d9272da2cd0f11f2725149d85baea26c549412da5845145da6e23e6b9430a998e40d5b17525e958638b712d5e48c8d751c13e514bb1662dc129750daa889794316655c9b875a5a2dc638a72bc0611571dceb47c57cd726e4b53f0fb46c93850cba89f2a246cfb25e2066ba022062ecd30a943d1d)
(k 9 32 0x9b1a2678a914e1d449889156504388c515a47c41c8f09b2dcbb13332c4c9f60cf2ecd31451a230c398ab4ac2f4af2ae2c6a58658bd8c50ae2b4a984714e23c5b8cb1867d87da562ac33d632ae52c698af27c5292705a8a924e2644787f32d0f09584d97667901182464a188f24e2dc57a7e1562ec4092b16e30c879ae1360679368391f0c21dd7b0c62bc26c930fe50c6590123220e938a495d3146994715663817c9f2a62ac7d94718626c9b8771ae2dc1568f87d93e51ca893716e5d85489b15e6282ecb718e3144c93f2f432d0f3ac2f634ccd87d23e1843a94b25632c62a0e122578929d655c34d370fe2fa3444f85d8d3196478c331c0ee639972ce4dca88bb1a632c838ae18e318315072a27d880a4e1261a25589f15e544938d333d0312d0e61762ca5e8c31a24049c9f64ac4ad250bb58c2ec9599655ca583f95e49c32c68a1e20e4ac4688911e348a492d15e32c9391916e404a1a7e1492ec49991232584939392ea2bc8f92d35c515a113f20ea08d30a2a9243c618931565d4938a4a5a464a08d327251c8098e0ee33c5489b15e31c6ba3a4542326392b26e4c4a4857aa20ee8782b55f16a2945498317a4dd1f1492ac1fc2b56110f23c9888a1761765589326634c8aa8e17a1565498a75833d1f15f4ccab8c716558c4948d10766c9c86196123a31d4717b26c5245e98a23e9586785da0ea889689b18a578a3a6e40493a062e86787daba34cb38eb24e43c578a72b635c8c9150d74751b))))))),
(br 142
(br 116
(br 125
(br 103
(k 9 27 0x5890f0534545085c5010ba29cc708513d174af12e54826ca934c5c45503719432c5124a202a288091212d174248cb2624a85ba1622a15e22cb889aac83ea8214b0dc9794d2762f6969571065c43692512e5888a9254241265485496651c418b743d9703b8672542c8210da4846905954b04d15626c42a2a494a29210c22c5970da4ccb905488b14226c134af06525c4045509b2144a8b310648d972665e82b24b4b128614c4b5012664a834ca1a02a28a2a160bd5153d0910b11944d0438bd2a4808ab1222842e86912a4284393349440426a1213e245150650d22c4896042343d89197a254299732f62c49992f21234c25c670a943c558509661a631c8a8650ee19c458bd0a12a4b70b324c12287996318b188793324a6385995e0fa588a29a61c48aa5221e2863e8892422844d8a70932142bc8b05d21e58897aa65141cd0b0af424318499220fa558318af2dc418b924615e1625496612925c19c3f8852a458a6617126a2685ba162c44d884a5e4a4a192134ca5)
(br 99
(k 8 22 0x15613649c47ca91294548911f1145491a25c94895090952558a11fc49d0f10118c234610c115615e9a86d2aa454234851221944a8d215647d331172024b41f93329a25c9489f0d23d8c314610e116449010892542846d0af4a421c318a31dc9983693611a618652dc2a48f89f2522aca705395222447c5d25a4ec6186125240451080a3e49ca390f0c6554179330af4ec9484525a0aa5086510a29cad03ea2a26c428a12861363f8690692dc2a4871862444a86111f2b48109f1132349693b2820848484521e4cca68370c65c8c092929e44c9089b0a713c9994521218c4090f11a49cbd)
(k 9 30 0x934044851715a2ccb488d21e1cc7784393516e8f85792116e9e94705790f26a908a39624b8ab8b728ca2849a120b12bc599571524241cc771464dc8793d23e51d4b09b49c2dc87a6613321243c9716e1de35a1616e9188b8a117a1ac4f88a96e1364488792616e8084528e4dc8f88b8fa2725ec255012da4f40e68ba2a226b48a311f1974549496343c2cd272bc08d2244547d17a2b49395e20c2bcb307d42c3b89a0b71548aa120892dc8087f1662ac499370fa28c3b91718cc103fa2a18c5e8a32665e4528b12165c88f91715e23eb284ba5e27a42d270ee5389110108912f242808e528a4244094a4b4a385392e28c2dd1508d3042dc77897174234b911715e5e89a96d0fe63cb791517221c4d8a113e51c4a4ef24c2aa2f4928a52525787f0da204a38e51de2529388a92e4e48992d2c422a5193722e2144b96542cc304f93b16287857a5e49c2bd4d0af1469485792925c284848a92dc1025b98612a234a70c623e5585390f2f44cc8f897a6a398938af0af47c8a90e658578a70af22e15ea5a0227c4b8589de14e5c9452120fe9989da4e2029e82dc3fa2e5dc468ad28e27c2c49da4e8a81fd6542c3f8a314e4b48496e14c5689f22a5dc938730fa2449993d28a4ac3b9832a61449d89d94b2a629caf20224c77a3e18624c24c9f304d3)))
(br 128
(br 117
(k 7 27 0x15731c458932ce20c3b9790b751cb592f18625c30c9f054a565543ba122944fca713342c5993b09faca0d2958ab12b294bf1431a628c4389327627c6088912242c2fcad14425e5f96225e4689783498e2269b95e27e5b48593728612e69a360fe14148d3f25a2bc9d89f11646c3050917e6b85885497a2842f4a0a861c494856a164ec42c9997e14e468289a617e11a4b509304514564bf22d1f)
(br 133
(k 8 28 0xad20cab94d31a5b97645cb18c1143142a288f8ee4849984192e14a2549593314e4d94b2360fe1dcb30c1214518910bd13325c21d1f0fe2cc5d97e17e2dc8f913146184a68b11221f5470bf16e47c555090fa25cd305fafe47c9306997e0874fcbb0bf4dc5994d16e26c9f16516e6185f8b70c226c619212f61cc5191b26658ccb0a709092e6548d89f94e424bd0bd1fc5988492212a6985394629e5d85e97e1574fc8d9372562fc1f4b1504244548651626585e8bb0732c4228a91962965f86b47ccf)
(k 9 31 0x2f45e4a7142554528528449ae5884fd430ee454bb08d20c4552b0a7a56698ad18227e59852ad60bd5050909fa1235c4997e17a504b68d71224546108d0bf454698a532a9983f986276284aa9a52ce35c45a6e19e4549988915a2c41cc4988312a1fc4b8a718223653d312665ec638a0a3e0f69b88aa56256a695226647c31d630c14ac4393b13b2423869f8aba9669caf0a725c52c8b14f2e63da6a1ae47c4b88b10e184538cf29e31c1ccaf2dc2963f89a87a4cc2bcc11ae31c8d9862364cc4597f27e21ca783b8874ec548c317e24c8f85f9820d6638248249625389d8b12dc2bcad34c34ca0850a662dcb29360bd33c1fcaf1a61a51543689b23429d211752b49985892211a4284ad352cc236152598bd15e29ccf2665285685899e8a85eaaa09b2f45687b26e29c4398e15e6184d88330424252caf12630c8f94f18e4ecd713f2124ccc69992425f49488910a58448850ada2b4a69151854345c4f88d89b29a4fc6393631c2c96712a2f461aca152aa854b2a236228611674d435d3713526e3b8bb13e2e65b8a5a3e5e435c8d91f4cc6589a8b726627c4d91f2fc9685314313552c9f9671674cc6b8bf19626c6391f1762dc9694e22e34aa1a1254c29d234bca289b8c30459762f43f8a29864848a89fa6611652860ac625e4b96e266b684a9431f42dc9b23616e30c4388512e6989f89b23e4bc4f9870610852f41a48925a5954f0b72ec1a4c39312bc2f4558a2065174ad0b75e40ba5098617a5d4a292d504174910532a4c708da822dc2dd3308b11ab68459862c2a18bdb0a184d70b298e1365e8d728653c184af16523411a4a9330c253c3b8452dc2dc438b115e244498b313f304aaaae10a9085e94a0fe4ccc345d13)))
(br 133
(br 94
(k 9 31 0x28c568b71de29c9094322626ab08b49424c4a6826c55ca1152678ab8fe0442dd170cf2544984ab0e4dcd29912325c5451460c4918a906a2148d9de2c21dea092116e22ca505150d2da5a46114a50ca708daea33c90a62c682843499e2a44a85190a4c49a94704d5fc8999610914aa09452628f8a09456049f8624b892163498a1e10a254528528a095259cb489b29a72834a6a5c46084a161294bf2aa27e4dc2ce8d842a7e998518a628a8f8b3a6217ec98b493122e26c8b09ba8a4cc8d9552621ca9f86113453c8b91a2c25c5231331168781a49710e29c134a917267825cbf30c43c6253f425651270a733c7785c8d21cc3bc9a9454cc1fd6b0cf594498bb0a732c4dc9397e12121c998bb604236779573ac17e438729524644b8690cf14e4d84da661145a4611af1cc988511729f85148b17e0d24645c56b26253a3e0fe87850872927204778b4a8a2350918f2ae51c508931093bcc34f40d24b8bd94e2dc45861b9212e59825c8118432e528b323e218438b20d6116539d61865d839485044294450a51c412e078431d6508284cf0e232c59cbf0972dc938671861cc2fd0f176b18658a717e4984d95a1ca1de29c8128c2dca298223e3bd134a42043ac3f8bb2ea2aa348c11541288d0a12829a89aa3e2a43e8778a097e47c5d8b904a1cc3e9351822a5450249de3284d8ef4644fc8f8731d60fc5392a27a12ea78bf43c1f44a8b933cb1)
(k 9 35 0x2ec65d3728626e9489f0ef4ac228e527a14a0fa7289117642421c8533c3bd0f10d05f9611428b93507e21c4f986654b894d19e53c8788d0972dc2dca30c314e5d88ba26195652fc4d8831461eca689719e10e4582526a3943289f072224848730fa2ec5b85b91a294a0851162548950439de091214a790f30a2a43991313628c4b86116e2ec4aaca5684693d0ca2fc564692622b49a8e514627c5d97210625c5089f30421e5f89510f1de44c9595a2a4588b916625630cbb1a627c9324e14a2dc438204529de0fcb58831362cc5b85314e3ac438a32842ed4128e2828b85ba12234122679721764fcb393329648c9a94326e4f44385196e4a48d8e511725cc31450772ec4389527e5683f91b2c61a44a8ad49c4a47288112e14a5388907e27c4397107f27e508ad12a428428a71765490f12922e2ec5887d21e608958509861ac2ed1321250c4d8b314e2a45c8870ef45ca58c124d57029a7e4a4ca8770a903eaa6298a514520cc98932fc4dd7b2962b2938a305b94e6984f89314620cc10c214b2b2634c99672de2b4b745c4a53109f1a62a645860a4e52ca18a30bb3ac30a822622c45d9720d32dc5387b256654b59a313e64ca28a5b0654c5d92712628d69045ad687850cbf146284154c124e4f448ca71a6848c48a53bc27c50ca716e5ac5192729643cc1843a122e48baae08b2ec938710a61848b8d30da2445387b0b72844289f11725455c3d8bb2e4152cb8452343bca30a084894ecf8cb94a1f43b8ef21e5899e8f84985894e14e5191312726c4f8690e61028484908d39433ca10b14a41f4c112925c3054d04d9623085090e146618534a92dccb))
(br 132
(br 117
(k 7 19 0x598a394d2f2254ca89292b514d292f12b4ccb28a1a4628e4652d2ec50ca71471553bd1b0554ef4cc9594d27e8b8ac88959492a860aaab8ac92a1c4529671262fc15251492aca185892d22761849c93d46410e5e9473bcb68ac9a617aa5a3e10221c3d8a32ca45cac92314547c4ed3d11a2dd15)
(k 9 29 0x2c2939ca4944fc93a865c42a5891434cc59433d3d1062fca19a61ca9789394350447c3948fa8224447d5918d4cc599a532a61447ca596323623e9f88ca66b282088928429c679951421a8ac88a23e308a08912d2624b90e515453d4d25a8b8539170baaa829c8d8c22249528a19645c4092d23e254249452461a5150bb02eaaa0ba235174549298211f23250c50c651668b8508aa72423e50d3b13e1fc4b8a10ee26c59855146528d0a56236534be8630ca2958d2aa066539451472ec22e4ed552b247ca2a2a22e4597912f4f49306b8b28c747c928872a41f4450aa23e3f87716e08c97e5d87d2f6634a69172941024492a0a91762e8488da1543b8950fa294510bf16e58c438c71ae4f43e8d207f1892eca92845c85b8439062fc4a97a12e2ecb317b2325545b99612a5556d1252ca4f48d0c10a131c9b0c4a8a53417eb293315e5344d8b3294494469124e44e57b0b989a5e8448a958424a5b97b1364e4598772b2584a10bd12e0e4288712322442e88d24a0a254a7a11f2f56d13d2e4cf13d189514928650a22044a8b92323088f93d22e614295332d66544a95527618d2743c10208a5f8b751412b24c53a6611267829c891028f88f95e528591451b431a5293b2d24b49c98528251c710bb0316346910d08247c5e48928429a928acb4a1b4bcb42176ca8538cf5d45d45352523411228a8694a488a29332ea194bd11f0a90caa2a7a18d2f46109997923e529a130a29c3093d2e45e4508b955443cbd0fa35cbb0da26c3987f0e228c4589110e2bc54d1f2e25d4c093f152294598d32f2564aa92a23e2e42a52b2aa50c3188705d2444497112a1dc34849454ef))
(br 135
(k 9 24 0x898af2da5a4919592c228c9889497623e9d96323607a2149497635ca52f2129224e5077a9e252a9a8a0b744c632361ca2a6a2a7a252519630bb48c2ca9c92a458a98830e644c5185d94a16eb284510aaa8898891762c5471452aa244439592c2534778cb0c658cc189b8b71362a45c93144c8d87f1ac8a8cf05199e0a933cb70fa2e4948a50a312e588588536642dc4b97e47c2dc4d844a52146588b31726083b91f2ec4c48c94f18e2fc2291314a49c2947d23e2ec609552f41765e91f12228c5f9de2623bcaaa369984cc514cf58ccc9550b13944293d0b13042ed1530e15a578a9a3e55d950bf0bf2a44a43acb711f2a49e92326628c8d8284ef12e28c632ec27cb311f32c4d85b8429026085b91a2462cc998b3a9654ccf0cf4645e4468c22d29389494d166184288cb11a30422cb724e33c51ca90af46422ce52c45e452843a725ca4a11918e2a63943e9ae29426cbf236998a38c71ae2e45d97b44cc48b187d3bc2b29994b47c0fe9986714a2c4bc8bd19e58c9089f1de2bcb389728e21ca92ae276c39261ae0af52cb196d2de9b8929665fc4989ca7616f33c9d8ad172305610d72764e44586125e4fc579374c44cd67060a9a5649b8af43452d5701ba66aa859a9e26e555150973bc304eb0af17a31cb394f1261d677a8e14b33c948c146d17)
(k 9 27 0x2969395550c389373426aca292129e26ec79531434acbc9650c748c9789aa361625b87791b2ec53c8b8af16e31c55d4344c5148d9170c6554a69651429282dcb132c5d4a791718e2fcaa9652c21f490a760a58fe25cab9ae12e13c55a362365d85c98e25e5092527622e5b8598a71764ecd311916e26c2acc11a6114908b91a5594638cb17a2ecbc97e4dc45c498589ae50c9b93b3ac2f5272461ae276698bd13b26e12e898d73325d86994e51c5b9de0bd25c8b9651564ec5c8779220b11743d86717a5f8e509717e698a30c697a4ed270bf23660849a5632c176978b31564dd130ef48c44cc758c4ec2fc2945516e5d8a31a63949b92b18231c6b927246a7a661793bcca86d306634b28b29563ac608851ca4f851c9d9532ae2ed1b0b116716231a666041621f53513445c4d96122435ce519753c1ca589a51124d42a94a13b3bc8b0b122e538ca98d2de9783e89aa6691872a9a5642f4614a51ca908c092f514266ab91b15745c9d88b1969389c94d15e624c09412c61deb88b8aae928928a093924a5294d2b251446c950ef48c65af21352868d9472f2464b095928a5356533c3acab822d390ab49469a261de2fc5b87150c16e89ad24ac53d3314f4ec51553075a8ab2851ca752c3aca59571062fc4887f26a296638a591629e6989aab2159205650d34cd170ef14e2252713922e1165d9331ca53cb28af33d1f))))))
(br 101
(br 52
(br 94
(k 9 29 0x3f9561133942443dd094e44e4b51061392d4b70873ec1090b155404a10ca2c24e49509c9425a48d09c92a3384a8ee0a785322c468fb08e42c3a933106508b728219c398848fe67843c9a85912220c3f8e52ea1143a9424b88c8424cf0ee9c96627233c8f97e07f1165a84b0da2348082492e5383092916a3e81ee9e96a0558aa2fd3924419c8d0e51f49490b14e25c8093522a0681f45a93723e3ec878630a648c8997523222c490e60947288d12220ca902d4911ac1486108e14c4690f19e2cc2088792a1942449b08a4a45b88b14e28e3e90a0296a44a4a1122424425750ca1f418e7293d13430859262409361349d92b2364642993723e4bc9483aa0208b1fd0f2164544693310f1422348d91f2021fc5496e1dc09a15c948652a4bf0bf44c1224548084d2724a431873102284468773dcab0a11142fc33cb51422347d03e9425985649c96a4a84385499e2dcfb1c41365a80d236454859a9282184209011023ec538a91421f4899620ab1f440c8a831c9b38c21a7ba12262859392d442c370c694222872a860fa8085591a0fe3944295216a298558a91067d88790d2263eca1901216598849430f619c408850e22a43e9412663ec878b347c434809162c4c1)
(br 96
(k 9 28 0x12e0a13dc50956d3a0640469c8d0a21c64588493e10e5ac9b035a0654871a861568d89316224e268579f628646d550a90974d4a08fb09a4ccaaa2a2024e50d21e16d1f6404ab21e898848928fa2d47d88b0af1ec2347516224c5f9371ae43c6316942c22c5a87d0d74cc26cb110f16a4986253547c43c5a8fe0a65482cd0f454868999770872d4f70319527d85a9154244f48f858a024345490950c2fc44c971ee3344f89b15929e4248742d7104b84b90e9a9152664347d83aa864244085a9260af21c7f13527c598b109f1445483a8a10fc21c5f93623e2727b87ba124cc7d84d23626a5f8b50f726cab0a112627c668a921287844cb50a121c4f8b316226c54a1615628426cf717e10a26ca905322a46844a1e27e46c9318d831ad1ee43c8a9011ca5c414cbd9412124949393f29e4ac5f8b12a44247da864345a47ba6a17e44c9a9434e53b09394326235cb519d28643c2088b24ea282a96212621c599011f48a84093613e35d850452bc5c48d95628442c428358fa3dc9884f9f628458952156668938ea1522cc5a8fb0af2245f8ab13e0f6459ca22635c5f88713e1fc8d90949529)
(br 102
(k 8 20 0x5a8aca522544d4f712942c468a1a0216a49891094a8642c9792713e31c4994e33a589124a44683b2024bc8690f22627c588632dc1225aa32232224588931441c4488b11d49c843c890c724435d4312e27a2c4af13d2844249f1021ee4387b93d1434e56511321e46842a024a42042cd611122845a45d1628583ec4a85d24a4496eb88284145252c2174485390e225c21d1b4d44d4b322640427c18cb118e2544b8750b51c5190b32321c509038a06468a1a520a7244144b523613e2485d0e22c50b60c1125a94310f2c48987b9c6232868b31434045ba7616a43425cfb2d21224a92513e20458838826ab25087da721f64bc930810e625c5aa122b24691b08d2dc49d29226404ab)
(br 90
(br 148
(k 7 25 0x1ee21224c989672aa38d2f194a953c58884a7a2fc5784ba322964d8e31af224b396d11924ca3a1e3123ed2712547c5c53913f0f72aa92a360fa4287193d4845b52b0b71524648f8b1272898214fb1264942cca71364c48ca8609b2a4428752e23ec448b145426c4c4a18fb1364858910a1d4448a716224c17487109152564d889214f2ae389ca44d0b)
(k 9 35 0x7b8318b193f0e35acc095723e21cb983096624c2cd332367b8c0a4655939167159244a78952ca7b96710e1228f8c726629c409561562887d0c22c4908890af4e41fca91ae50d0313723e4bcfb11915647c8d9391c62c44986e1f63dd5511b2fc8786b84f5732b2588f733e25c4e51b10f6243ec931021ee21e9c96e1ae50d190fb2ac5649ca1a26e1566b8af47c1529e96627a58c9593714246cab8449ee2dcaa8932b2584870429528a8594892724fc8f8b1a862a4599154240cc5b8a12aa38c8d90f1f64245d5c4232558a19f6898a387188ca3e484c48c71ee5ec499330d72c53f08fa06aa8aaa1a4549b94309b48c4d51b11944c47c9c8ab2127d86253512a24d0f0870aa2323a87b93623ea184d8558e2718388a22b28a842156454a909fa0621e588b290f3dc3dd3713546c4dcbf11944c44d152861ae24cfb18d8309e97b0fa2848f8a91266243a94303f4550935216e8c838a2601924c8a8ab29e1dc4586723e488448f735c35d21038a124e4af087a725887b8894dc5987d8f721d3b10f1f607140d3d09f88749ca78b29222ac498fb4e443ca1b024cc0af4f5036a44cc9c96e1268a82453d22a4acd49ee045952388b1a862cc9b9210a12c43985090e21e5b8388a92663ec49564624494a913f2dc8f9610da4ecb8a120fb1d44e4b11264cca290943432e6c54324638c499312564bc9b93b1664348793313f495190e52723dc9591b1391393941886d40c594b8a124840e2b091b10a6a4909890fa164a90959524dc8d9433124c5151092866248a90f2325053f21a1842133c102438b5887214678890a2306232438810872dc711621350b2388a11265c47509110e2e898a3608715733c714250b))
(k 9 37 0x9cb6222430ad8a3221e92881aea17504a4a8c221ad485ba8224a148579362041fc7d24224a948d8ab21048090b021d3521e554679451122cc9107ba124cc6792a07f11a9c98e4a44245d01a0e22287b889095424c69291361fc0f07a2b2728728c218e49822a020e23947d1270e24d49711f1093dc67a4a0955643e91627e4048991f2364cc86838caf4254310942c0da0da84aae10d4245d0750dc1740d0720ba30885ad619e9287d91a1ee4a884a660ba0ba27a020ea1186793912a4a4ac8f65b89393507614c86848a060da3d8b71261f48590129c4e4929625080e3234af13e20c3f87b0fa1563690b11615e21ca70b725c2bd3b1454045894216e1f52922a1948c8bf0111d44910a21e28e7b82dc631554944542887f29c1685d5c45c4930b34c44b81246310a6382dc651ca4091f1712fc1c41ec950fc4f83196207d1ac3f9252461348a90316244c53c51c533ec3dce50fb24c0ba4b87d1422544988a5587b8ab12513e2dc4949b2323f87b9022268f8a18f722c2ac63926126508328498e28084cc4929c2dc15e3f93e20426c932141f6929629482bc5b8d64dc8f92b23219c5988113e1564983589331c5f846a9e08b104b124a9d8a3a865fcbb9672ae4bd031ee1cc9d87d09518c269451ca454939372562068f8a1a7e4cc1cc1f4ab46c24e1f50349427d1913624a1ed0f13f12227d0907d91a28443d2529e424a18a72cc4250b10f0fa42ca191b2fc25c7d8a724a2844594317e27c59a521092ac298a724c4948491f0da14c5087f11a2546b850a462cc35d3310929c8596e11626cb133ca9)))))
(br 94
(br 132
(k 8 21 0xf71fd2b27a25e4882115224e27a408932fc09a488a747c2049e96102131c1ad9d2765083dd7517ed6b2e4645486b2a44d8c603aa787da76154328590631448f86133cc08ac88112e28c124cf1f64ec5b91b3449493f21e10208139428cd122a4044925a142638b29450844a4b528214448880ada2a42162fc6332e5443f9650211caa79812d616e6885aa1a4056111f1ee24c678912764fc8082492a8cb1213642c42d1910e4a442ca11194fc42c7f0612325444d981252434cf0c31940fe868fa1425b88c90d1266880695250c5950153427a438d11272445b89193612a8c8624910ee28c4d8b72a2194f718639539051a161fc4ec49ca110d26c49c7d07312c1fca30a10fc4652f3dc42d4304f1dc1f4fb2360aa8788a95230cc1)
(k 9 33 0x1a21d49984d072344a18ab039184a79030c72d4912a211a26d131ca1225188996e122a08488e21363dc494e42dc4b8f70ea408818b5142344870f745434501016a5086b2a24c53915a8188110a19c7b93308212c868c712e454a703dc7121c1c49b1424590b15119e11a4b8c724e29c5b9f61f621a5ad3920222c4d90b5a43ec1650f10e272819012161c4c304389511a124cf15630c38c910ee3946388117e25c538fa0878b526e4cc249ee2546388d2863ed591a215a8989b11630cc109114233cb104193613f16e3954d18225d0f12d2b497863a0247c4048b08150431cfb0c74e4328879a20fa2b4a708121429cc3030d0b2048f8932fc2dc878e20a342cb892f13743c7d93933c49c959371c647c6786715629c458a32021c442ce51413049c880a36438cd96b21e182b694727649c97842c9b1164bc50a6e47c8087d96e4e48d9ee10a1fc4b88794618e608b59ee2ac538fb45428c6096294833c234a725213c488811f4358678e614e6393d15a20c20cbf09117e5585a92614e7d83f8670a220c388ad14e2fc1f47b07d204404731262c48b0a1126898108652261fc1acab0b22265688107d3049709313f24e538819150e242c9b9ee0476a52f0f733c9889893743c31d1301119e3dc539014cc3dca126c1acb72a426ca182fc6396a85854a3e1dc43ca308a16a26c4b8933441345915a3dc5582d47543422c548772162d4149620752d42d4cf18e438b594340450c869010b22a48f96e0a31ca2142ca862d4639232624e4978f721a404548b12c253853898a1e50cc308720621e63a261561164cc688972442a4ad27630c244b10592dc40d1308729c6b11f058922879132cd19))
(br 88
(br 84
(k 8 21 0x3ec67435c952564f45a4ba9f6094948ba2668c88194e1eea68731ae0690323e1fc5f8fb0da25422c5d14e24cb507b96a2fc538cf2ea4d87d94d26a1342482507e51c4988114e1ac4188d0842664f8f70af0ce20c5b91228ca383ea3608d112b4a1e1f643d29081ae24a4a706d4642243d9132d44589490f26d2509b0532063ec9525227ca29353042267d8c10aa9f67b92f1a92d4a191b14e8a81f68792b1f48f8b719e29c89a1633a0663e883042234578c125222c53899a9a808464cf17e5549a91313e2bc44c951753ec808cea2a29c91)
(k 9 37 0x27d0321e4f4368cf1ae1dc0e912204899a90a1034558a71265a8a888b5a4c28cda6a0cd0ca1d443d3516a594c294725244892a363dc1c95e16a858b2b3216a90892b6219a124aa90b28a3dccc8b50b520575032929224a39032421f6ba84d50f46c4d830d7542ca30fb16a4a8910aaa52112669752060955d4898311025c579057912a683eb6215615e94a4a23627cba90b19e3dc8192128c24cb896a2e81025a85210835c9b19e2fc0c88314e27c3a8a30d41dc3388b0cd4a45b8bf122254ad040a1e42c418ab20628c7d8449260d4458858ea07d11235c311065a8705291244943eb221021d420b0a1564686b8da206a086b92a60889856a5242c8d9433226c45a83a9828a90d01b55116b4d50f2c64849b96d28626c938e31453dc44d1b08d4340a28992a21e21e2fc7b9124d4b696311346c9394321a3182246333c2dc16a87aa22449a96d24e50d3f1560c62341f6449634d4508c30a313e254c1aa21123ecd708b1229385695611a50d130511124da061516b45444da1a146bd98519a12aa1850a6a0cf4d4938b72862d8679434dc12a5795612a614fb145484490909124354d1212862b451861032664b298516a94a72116304578910ea4543696521a4d50102adb14d4c285a89129aa28c2aca5548a89a92a504609752022043e97956451427c0c8cf0622dc30cd713653c59a9a2542bc27c291ae26c6189127e4dc0ea5aa160522685102e8622045504096a24c650b54bc2440d202ba830c408ab146ba8124cc064ad30a1161d44a89b15e144c104891628c4f93312635c668c309a155390ad21a53818c910a22046d05a85222d250668da1265a89119e1c80647518621e489031ae3dc539250da9a851d6b18549c898771865342d4d725e24ea1814a0212968cf717529c1ad2522519))
(br 46
(br 132
(k 9 31 0x45941125084688952a4a18578f65442690b2aa12a42c3d8c638c25461112152112578550e69d8454b190f1165489f1c62026791909a5444d87285b2dc858550951857105b842254a106d12a0e2224b190b19e494d127a3a85484895e1c89289114250c809550712dc9e8e507242c1ec3098e24ea08f70aaa68c4831d151561569289509a548351ca1d42a8a215235c639552a250c3b90b0fe27c6890f24c0e32544886522a4f4b991b1ee5794512e35c639251ca504870514a91f4579551361cc418548f65c41a9150c2344328870aa1d5290931521543b84f9ae1fc284970c21525185592a22c438911a23948110f1ae142579862ae49c638972524ec2a429a1e1dc3d9430c61544184a8e61568d8af16e30c7189310e5f8cd0639260fe1524992e24e2051f09330c2546311b1f64389f92b23e8a8ab06718e2448f8ea07f2044a91f2dc0bf46c7f2bc1c4d70c31462ac5789740c2dc9583e8ea508548a127e27a4092b09124c26d250811dc244fb16e2e26684997f21c21c6b851a568f8929271f647c3b8fa1d51fc4cca92c640cb88250721d54f1032bcf707f1361c4204c70fa1021f8a12861568f8c309b2dc43c770812fc46c5f8f72aa43c8f8a12bc2dcd138c2a4a887b1222842a4932322525b8390591a22841c8ea6796a0d72a45f87712e4ec254a30a11d44f8cd0a112a57844a9a07f1128a9562868d84f94312e1f49d94d2525c4a286d12626c858a31561145090e11228c3f86d1261d4251152aa514c305792a504cc83921a5c4949451561a83a93d2da5044d9331120c6b29291a22ac549452162fc2290210e112558a115425c6b843ada12e9391f15e2e24a89e89546430c408876743dcab17126c4a4a12d4c1)
(br 134
(k 3 3 0x10a25461891)
(br 140
(k 8 21 0x808d10a5aca2d6a889fa4a2969e96d1a225e678a8ae22ca44c99a9e27624a718f75345345344da52a28a893124ab0a1e2d221ed093f10f514a593d2ea4bc929714d430d4311f4ac4cd23137544d598f13e4dccea7e152a79232564b44a4b8a6621e6885aa6216ea18a3887a9a6389999e266b082dcb547d0b43c4d8a315e21c5b8d71524b4a793b2962e24fc928c71c628c6684996a2b52910f47c47d3516b3dc2bc6891f24a6792724650c8b05aad631ca190b0b52fc2fca90bf4045789f18313d1caa59a728a5451f0b515e3083a8c116a9983095616a38cd10f71529289a9452d254499925171584534a913e224cf10b30d03)
(br 148
(k 8 26 0x26233c5b936204228591ca2fc598a315e112b68d70a31125b45987f0e61164984cc7b1264f4cf0f7126684b69ae2dc22c4f8cf22a16e9295e5485b99a879410aa8a94cc46c7d1168085686150c2f64943e8e328e28c2a54b2ce5b466a1e5049794327e4051f02c8b89421ca26cc115a2dd0f22a504a188719aa882bc5b8b291216e5f8c4ada2cc568c12ce5444089f146878cd10e6884bad62bc9e9414dc9d8bf1ae62ca787f31264cd19672ae38c9791f27e50c8da4e0d70fa548b7306504b68978fe1aea688795e29aa8844a4e28e8a83e8d710e50c9995119e929f61ee5552b04f8fa2dc308811211a2508ad22633426c988bf0f72ae95859a6e2dc6791f2261266696a152152609ca16e31ca295509b43ccf84fa26182988878bf13ea78aba4e33c80a6618e1466791f50c1fc5f87d20250d1b12721e4dc8f9133ed0b)
(br 84
(k 9 27 0x5799e25e494f724e4ac33d2310346c4f8810cf42c4989b93119e61ca78d113335c4688a95e2624f87d1312043dd2508119e8f92743c18c4f54d2168981983e9ee24aa095609299eb88ab2823dcb70d126605b5c48b40416a1262dd0f25e55c3dc679871267d92535c3dc599132bc2ac9b0d12821a28a89b16a5d56d08091f25631c9a89da661f6559ae22a5785cd1525653c2cd013dc55ca787f1124ac9b9552ea5c47b90f5b435cb50ab26da10318b099e4c495a2a4041684d11f2ac7d11f1ee9381f64f89b1268a8d091513435c579121ee9387d9562882bc9ea1e22680a36087a7a7b887a3e4088d88dae25ac8985142da92aa2acc0b42404318b1a0653410a80a9e2f69f83e88a7444ed4107d46c4053113522c3ecb725629e938818fb47c40d6b0809555b48a97114f5ed13087a3e408a68988fa5050b08199e92ad22da266498f72462248787ba7a4c49b8510f74545ec811a249460cfb0fb47c44cb712122a5052710350c22c24cb524a344a08ab17e2f6808fb0f749ca18b708922657a7609fa9a6391f12625c5b8bf05ba9a5a87d42c0d73eca790b28629e9085aa060424887d1360fa998b4b02d087da0259c928d127e678498a125e1ee8184d99e1fc39848a362bc3ed1313734444cb710b1f445867a3e2869d83e90b2ca6748a85353d1ae5a8a29f61f65786b96e28a45899a262ae8f8d143c3ec5ed1f2869283987f1614cc459551a22fc4d8ad405715e444c8a88d13e3ec50c9794f1122fc9f94d136b892b1163064acb1a4a2160fe7b8fa16e234688fb40412231c9307e2045b89f24a9d8289150ae2dca39232ca50c8992b0c60fcaf13b05b40c8590122a24e6887d47c47c1f43dc730f72bc6b8533ec8d889a4a24c4bcb52ac1944496d2ae454298d128a1f45a51f1222625a8bf13124a3dd4f0fb50c9583e8d74043449b14f13e50d0b33d89)
(k 8 21 0xa315e29e2987f12226c458cf13e24c4551b0fb2843ed250fb44c3ec5b8cf2362344089b13e42c499a21f640c7288504a53c3f91b0d1144ab0a11f42dcc31032fc66c569510852843e8bf1653450f08995e28c305011222dcaa83897128224cad0bf202c090b08108096e1f6558755c4928af28416e508ad1ca254928c62aa8a8b88af33d690569021466185ba6a1f4558bf15e0ab4d4c113533c30456a021422b5210859862fc578511f6534850ad5042b45787d4542b4509221941f44f97924a728338931824ac678bf13622c9505450347c8990b1260933ec9f25650c44c5597e0cf3ec772421228085199a15e5b92534589))))))
(br 58
(br 132
(k 9 38 0x950af565750820c44989731a1b45b8551595d42451f2bca88d719e3dcc298d2164040a4550210f42453321e2c236857a5a24ca106d0642841089525a24c610af2ca2481e8721755957112d4a447c510254af122509712521442c90b0923e8509020a24481fc5b8e227c1b4ab1ee42cd09710e616e4089311266850853a4e2dcc305b92729a4ec4f8811264049489719e6891607e1268d89713630c8f8390921f44088928c1ac3dc488520641c8592525342a89720224c4a4a70a2184284890b742c2498e23e1467b8c721e0e435d1917125449c8f863072464af0bda32498278af2ac40c9f0369423d8579271ee5d55710f18e3dc4aa166086890b1365446249114e2dc51a2a14250c538618c12045b83904a5c4288d14941567296110f25e31caa84ba523346b8250973dc3e87bb462323587b95627e8a83e87126c25c8a9a218840a3e062344cf17521c26c224311442364fca18621949192723e26c8b0810313049317515e9c88a9222c25384e5a52c26248d9571ca2bc9197525621a3889ca7e47c9282bd1f50c2dd2f159125344cf12935c9d8439823124a46887f0323e94213d286409232ce1fc578cf2565d44491923e3444f44fc85a9a0fa9d8ab94b4ac695332863891509b0a24643e94349443d6160419e9e91f33227e1245094d2dc564e513d24e9c85855553c47ca799768c47d7111b24c35c9b15554425e358d74644e58907da7a26c3f93f12248c8c9030b738c8a89323e42d4305390e30c578d115626c128a149419c8c9432f63dd3b594b5)
(br 140
(k 8 28 0x15a214b88344a75d4858811861369993522617e3450f04599ac282ac57aca204448852ea4888197129a44c949ae3944a52510310f2b4408932b242cf712230c668770fe26d0f10e12ea188796e0d67b8a714621e5792b10b33c9c94b24e2168f9231560a1b2e164cf1595c4c593114b60c8f86788a2864d8a31562627b868a9a17e56a0612952c9f95135c24c534974ecb51651595d4229350b235cb48a340447c5a84f97e23e578499ae2ac2d4879ee3621ec950931ae44851a4a216a192b0ab165345013043dc918e52764dca18cf30a51c2451f26a29ab290b266144244810712550d)
(br 148
(k 8 22 0x2fc298b23889b14e1860fa5a8979f62bca115611f1c450a260b546c5792f1ee4f4729b1226b8828c38c971c4539710720c8b88590d442c878fb25e2487d833a1e4ac858bf0fa5c4ce98522428427c4d8a343d390893340e28790b34443c4d9431ee29d25053334618bf25e2185a8aa22c5789798543c958a717146c43cf711302943cd70b749416a859a2216228ab2b40931650f2363dc7d8c7071114188e54541f6345854045ec142bda164c426287aa22f642cfb0f64ac3ed15050b3ab88859156144ad1b09ba169688a95621689885a8649413e508850e23f868985404c1)
(br 156
(k 8 28 0x3f8b52a220c4589317e254568ab9822a26688712221e4d94327a4dc43d270e348c47cab057a1a5449e8b71568d84988716e31cfb08b24a304869ee0fb2446192323e2544d8ad10e2ac49cd129c0e4688771062fce18510e62444d8688e2254cf0688a233c868c32b22145a8ab11a29c490a88579822d45f8ad43c7b89aa3629c5088792626ca191209b5ec3dd5124646c6193524e50c53a7e0a72d41125aae231c398a307f2ac898a193627c4684495a30c4d49fb0611299868aa20a338c4698224e33d4d0929827b849ccf2a25f4a385711a5ac2a95922660c3889b13e2b2608a198e2b43054d0a74b4618ab284304544a124e344a694308733c47d1316503)
(k 9 33 0x23e1c45a85aa8626c144f716e21e8d83ed4328423e5ba262342fc8988f91a50cc108fa064fc7192b26e3dc2d50f29a23489846881304a18fa1f626a5aa2a0a11f44d8cd0fb2d42894319e5849ea161822b50108125410a4393521a1049591321614f2bc639f65087d86a1f6398bf5641425a88d06a21d6b0a7204459330710578a65088d30c28c491ae0065547d0a225425c4a85a95627c6c48d04b89f205c920229ccd04b8af0fb2ac509130e322ca188713330d5927616a154d093f1694d4b29513921eeaa9135c45a50130431e2345088715e51c918b724e4acd3885a3e44c2850d1134bc4349b9135c42551512f2267d85099eac91b6a415e3889703fa6a50c5789f24e21c858d70b530cc10af2545b8a711acc92515a2c82bc859423120fb20481aaa284678ab0815d4a6836881494b29853421ae0a330c66a1643c3e8fb24ab89121592148d9892e258449d2518635c669ca0b52147f02fd252d49b0859ca144369c1332614b89892c23344d92544c0d44493d2620641286d2c2624288cd0424948d0890624a82b45a912254509852c2194988e210220638c60d0b21e33c4696519a684892624ecc289210215a938cd5a45843ec9eae2394b4a2a1275d50d185405790c216a2849118320247c2d48712615e4f85a95619a468a70c10841b43519e0cf2d4c48c1126a6842cc119e614498a71361f4b09892842bc9502d471142304858a71641493d2024548d895092625d10608fe4d4c488d21626c538b70525844aae2286928b09222b4d1)))))
(br 64
(br 148
(k 8 21 0xa13dc24a7b96a3442d4a90b51f4b687b96e46c24c5497e27c428ad1367b8c112523e6b85498e2fc35cad14627c2d4508b315a4bc519861362842911f15a5b854a8e16e304cd12f49d0f0439ee4943dca90a924c5b9f60ca07116e878a305f8fa548548b724e15206a123222dc491273044996a1f65683293633643ccd224334938999273ed43024a4387d2d50929c1862245b92e27c558d11462a4c789b09b61443d7124e47c5394325621d190b70c716e19c29a3987125c8991f2d46884995a0894fc958d10fa2b46088730c2b49b10f28c19c5693e15a0fe878b719425c898c723e16a608cd39410e5a94e16a1865687d2fc11f5147d1ca0e25a87315a214898b72a50b)
(br 132
(k 8 25 0x1124b83194e2ea5096a27c598b703e96a548928ca29a6b868aca0d6048a69361125d4284e330c1f4ab0a10e3494288a9216614a08712da2ac1a96925a514b28da14d2d4618bf0fe27c5389b0921c418ca123e2ad590b296a2a4910711ae4a84b8a31ae47c4d89f07225447cb316e2accd08585a8aa4484d1362a459851156608538a33dc28d1f16e448c318e14e5f8519a21ac45825cc124c5448d8fb2762dcb313627c4ec2fc7113e4a87b8a72ac304e30550fa5086b8ee4b44882289a43847c979a75d42284a9ca2fc3289393f1ee2ac15628a3e03a17e288ae38c4996a1252aca906323e2ca439820c117b09aba90e2a45faaa16a24c4587714e35c3f8bf09a194618c11ac878638498a93dc618fb21e9d8910488ca27e3dc938c3122194d18ab2764bc6b8548a25a8d109aa6a7a09229c61)
(k 9 26 0x7b8c62cc5b8bf14e18629c870fa29a688490851c428c5a9822342265a8cd13e28840ce52ac4a81f47b9430c35c50b2821940f72b4870fa26ca88d718612e5fb064bc5592510b3068d8c10ad11f2ac338bf1712d42b443a8681838c6343c2aa5a8ab03a1444f8e50f728c468d11822b54d0a72163dc4384921e535210510c644c5585a8a71ee3941e8651c6134871271f44d8389a2cc824ccd0553dc5f8a70c126c2847d156156484730f735c9591f157126484a09711c623e7b87b9565343292513f2b447cd710329c44d1b21d8922453412e7b87f24a51d0f0d740c2288b0b50fc3dc730d62f28f84d92610318ca70858c67d8ab10b13647d130b894e2f21268787d31c4f8970fe4895204488f9265495143c438470aa18c9287ba362f22c87b96e49ca18e34ec0e466a1a2fca19032d40e8332fa2dc4f8b8861112458a910b24442c9b0bf0434fd251854cc7185f8b512e244d10bf1ee206288e60d64c45acd12ac40cc311f18286842cc724a2ac6ba260633dd0f11f12543d2f04521e2dc5688916627c9790d12658ca192b18648c8984dcf718e2a44f94f25a858d153428e8791f4ed19)))
(k 9 27 0x4384b847c71a4a578a735218c14e66986242249120a630c850448a72845c5252ac134b303190a1a829d45171494248a304a5687186b12645430c891c42bc388420c31945688521a4d472a820a70c6448c70552b40c84916622c428a20555c4c4b3203b99a428551164d41a850a025043e86522a488155712761c42686d2662ac7b90122a5047d9820871848785785914c7d8568c60d46082106e6c42288b0fa2849508914e43ca684496e6881128195605147cad1662dc40cc129a30c9d89291f43c2262823dcd74cc930f70c344ccd0af21e3188f9a246c27a47c9089f266b88fb2b21445c4d112a334a706114e3450d13f15650466866a26112288388c64cc8690f1253910110a094a08610fa1143291528a4944a8731363946b88911613922c7d8450721f4224612bc2bcb712e679255c44194325648c338b318e1ee4dcfb08a98ec18458fb24a87853a6614e49818c4595e80887a1615e8987ba4e27c2bd1f12e2dc4f4929411121cc51c7d2560aea78579ee29e8d9332f22c2595010da32e8a86b05ba1e3ecb32166784f8338852bc1f45999e1011f56906b12c498638af116489254ec0b6578b308220253c8991f0fe4ac448fa20c4283e9221b4ab0a693d26244c22a1e0fa8086331220244c8b0a59ee5852514e27a18c114cf07d534449130af405030630ad0d64c4a3857a762894f2022962dccf3ec15e808929f64ac4f91b2acd70b712a304928ad344a9)))))))
(br 91
(br 123
(br 125
(k 9 26 0x9893b08525c174371062cc4d85797a21e5ccb184f11f54c918ef12314228caf07b3043047f0a50a528cb3085b02294b191721e358439172de53cb18ef0fe2944c43720c4cc4ccef21e4d808a528c489a5088507b2cc2a4bd12a16a1b8b11332e44d8af33d5709e90915645c9888faf24ec29cb91361729684a9232bd573344c45c87f2763192911a5289b1461544385d0c2204388971de10a6685c92d33c234b30c72b45a8968a54a4588ab91210114c4ece314645caf1551462d42e4a50f6234a884da1a4f42ce4d91728a2ac84a5216428cb312e40426cc113d33cbd5340fe5c84f13e2545386923e284549a614218c518a72e626c7789f10e2b4a78698e54a45950f0a794226ccf0ad0c666831a623864a88d17318e2e66995313658cb08c4b4a4cc91886a4e4c4a51274f53914f2c221414c9514b18c448672e627c254d31721530ec7f15a29cc589993d49c27d0f0529a65182f5332ae334a58670a34b45fd6f26c54c358ad12e26caf08d0b9304e3069a9e4ed1710906e91a5e054aee2c6a38a523e878e30a94cc97843a4624633825a1a2ca938335094ec0ce8693621a698868a32bc4d431d390fe55458d0f28a4bc938b317b55c718af45d25)
(k 9 32 0x45c1012e6998a90b61fc8c9310e645d2f0cc9352e2464a8931595250bd2c69c84bd6534c5848329a2329681cd3321eab96b53c4bd531331ac554538d321a4c49689f42c21c528cd46c495230a94cc949752ce294aa90b0bd115091624545390124649cc088690a21aa683fa36172424a78cf15a2c4528cd18453c939291522b49fa2e14a9886698926a34c9386721a45d250cf29e9685e8409828c8a693e5993b05cc56a6665c8c8d31463997b1330e62b55316a22c654bc94e179212a999f26a65c4591922e43859b12266266504cd14b34c608532d664ca9a9e177182b98b990f2248a8ab95a2e28c93127a918848b52ee674bf97111674ce191723268c5199726a624b599318f34c91b1605c54155ca5a1229c4046506b304568a5a9e27a5a88b232434555171a6ba8358809170e69992308e07c1794b4bc93853cb28a32d654487a724545e9754ec69c334a8a9634c5ac69a122ae59d7124e2e6868a31094cc2ac6b041a2e21c84a7692a3e0c64ec8d92306793654d732bc424294c72aa53442444a3225e3885294617a2ed61063a1245d4f040a1a4d88ba624f447d250b52b453c8f9270e24f48712f2bc18e978a3266808a58af46c28245ca698e5c8978b945445cb104f25c1148f88522e166278c6942454284285092d448ca391b10a58c978891ec284bd0b504f2628b81f2464cc9b304e30811462c613b425532165d89992e1428d8ad16214aa685390a0bb4249189f12e4cc5688511229ca9044aa64cc859232364c44a91927a678849171172148fa4a1429c85e8892e429e45c5097a4649692523e4548712313b2ec8b15321245cb189514648c718b5172578418971c62bc9193622e43c45c458832129d887b0a48c11a3986317226caf1334a445d5912346420c2da5a21a4f50b334ef))
(br 125
(br 156
(k 8 28 0x2a258c4288795133d6514622e33ca098f2a65792310f0a322e51ca8a52504ab92f28648d730c71464a53b13115e968124a319a33d1f0cf0c72945092f2e62c4e30a88f699844861ab219c9198f2bc5c53b08a0f61092d1d42844d0751b4ab84a489494a28cd0ab9a26949294329429450c449a24a46b8ef0aa335850452e438ce50c628aa0831cab94a23e6892a8484284d04a88524e58c969650d62bd1714f22c328a315a5289f1a230c4393334c1628b8852421dc5a8892ae4cc22e699421725194e2661331fc6388b21e27ca52a22a24cc9d8c60a533caf0af18e718418e326a22ca89a28682c5470b121e34ccf1462ac608af0cf15622c518cd0e22c456884912304344b914e2bd1f05a19e3a88fa7a5448d0b1077aae162458ab47c4a53d2ea2aea8857ac6162484d31472a23bd331174ec1623fa864b513)
(br 146
(k 8 20 0xb4830d4b26e3bca08d71a651d290cd0af3042cd171a62c4bb8ab47c2bc8990f2e42262e43a8af2c55111749c1dc1d51f4cc2c53b0af43443cab88b8a5136a593b0d70ee2ac4d9162bca9857a1a5e49e92310f54434d3333c1a68b86999e1dcb89312f24f4a89331175fc778a313e5389d94b15e29ca296326e4a48f89999e71af68790628c598d314e4ccb18ef13335c35d231862aa938508cf4bc34caba7630a7189d95750c4d8939511c62e41a53d2865785391f0a72d43888d1a6334318a11dd09)
(br 151
(k 8 22 0x2e6a896928a448b9a2e51c9092d17a30c1a68b91f29c2126989514e1dc4489b0a654ccf09d9a68688faae13133c9ea462ae4348f93b2de4d49094629622e698a31522b4bc93d28e47cb114d19e4349e91f15a2146092d10d394589354cc22450c69a2eaa84ed1f0a934c34d290ee26c2c49722e61c5ea260d12bc284c327a4a49991f2a24b45c9c61211212b24dc9eade186968b2aa2578c4aaa276cb85792e18c545131c654c4eca8a662124cc90a862e24ccc486925a2a4948a6a12d28528a94d4a2a020a32265496f2a21d451cc30b15644a46707f45c4a5331332f50f)
(br 161
(k 8 25 0x9088916255c9e8b91632ae5bc5e9892b28a9452a252c4dd0d37e42415a554554bd115212688a90e31fc5e4a526e578b125267d2717f4cc5fd0b14e2fe4045c8a71c651c8596317a4ec0af594b08fe8a9af2968b812942463aca51c9694b38c6988ba022c4ab973216a783a880a122e49d88b24e24e94857a2a44c8b853a966bab29092e2249e9790974a4a98a2aee18e858bbade2525853b13b53c5954d2962964a48a979242604bd88a94b2f226c85aae66cbb96f62452c8a8af67c54c90857a2e9895106b3122e52d07f5cc4dd2314f4cc34c25d1522ea38459ae678588871ae30c30d5722e266678cd2e62465784ba7622cef)
(br 171
(k 9 23 0xd22343342546942c1d430469404604a314d4cc4d8859012944046115a2c44ccd710f30c565150c329c12a3f93b1421865189b15621c218a523e19c218c12f630c5514613c5e46722a4ec9996330e638a889aad24544d58927629430d172bc0d68a8a5137404a393314e6b9120c343c968671592d48a91f15629c998973bc29c2850122a3042268095514a28c5695e5e8a28a291216a8794b2a20dcb9834a664b426caf08a90f2bc418c72664b4530578d25883f9666785088f83a95e2946250b22e26c584a129a448aca7a4b443ccf0894cc225010a125cd12f63f8cf2a652c878971464cc5988315a0ce05344caf344408998af35c2bc214cf24e968679621566086b9ca19e2bcbd14e548578bd08d31c728c10fe19e1128a8e52d2554a909b28e2a4999412b44342694219e5286094f21e47c6795125a858aa8a517a5184d92729c2765196224e21e6785298e30c899331314541fca30a329c294b1564b90a7a7614f42ca3a662e6879270ef24e2c687897554578aa8ef15e8a833d891465148a90b28e49c729532f6918cb891ae652c2bd3d31627aa78b92aa28abc8a9a1e6746ecc109614659896a4e18299a3e202142999274341fc2ad2729d09)
(k 9 31 0x508e329e142b88ab07f34c4f9411372f654cb89632a235c8990f22e5785c909454968202578f62c614a578e5284394c10a10b41ec771296648795e544678ef26248c999d128e0af4a498a2e3a8448b52f25142525790a252c08490c2484388e5684228434c095e544a38e5266588a291a2d22a25146ba5216c3b9330ce40851d4f2aa59ca58a5a62c489391326ea0854c4f2ce5849190d15e674a29331de8489b88129e26c668d12aa2d4a299d24e4cc528b10334a55909e95e62491931129262a59212b2394a39452661dc408ca2122945887719a3045694526651c2048534c162b290b2825c8a78b119e35cbc9532661c6555092462c24cca98e34dc42d3122626e808859de96843ccf2125e41954727a28c999690b934c809510bc9624252710f3bd3b53414b28a484514a38cf4a50f2464041ec77a66246a08224cf1629d8878e52e425a8b9a626671a9ab9820c4d8428a533c2626797203da2e639c62bc918b2859434898a79334042944089b26652c87a1228a424909512a644c9990b2523588b90b21e93a9a16a348519de454bd0579121fc508bd2a45391f))))))
(br 128
(br 141
(k 8 28 0x242458678698a52fc5983194e2429e9991433acb58a7aa611629c8d0a728ca908b3041b8979861652946108d4cc1dc8515e20c3f8c319e2fc248590e23048b06e10a2282c91a2cc5693304a94a3088b8c32842fc4597a0892345294e16128e434979670a55551726e32e6b9131d60e657835ca929c4488b82a9426084ba66141276439a6142308d2b48538509862b49688b2865882e8a55e414a1c657849624bc92d34425c38c6116522c599131654c49e89ea822caca84585297eaa85798617e9786686917a2c45594e30a554d14a42ca5397327a1422a4d717e0892fd3b0a533c2f5150a12667181d471ae65785091750d09)
(br 133
(k 8 24 0x14333c8496326644c919532a24b48913d430d32cc50ccd1434b4688539761526381f98226eb3883021a86344a085b166678e31671fc15a5353728238c1196310634d6b4fc2269fa8e28e3b810696a9a29a4293e1370a62324d8e32122aa13cb392145c3b87f186226a3a9a20c53b5663c09bb3e9faca1a4699610ee5ec585452424cd4f08729e3349494126e51c5692d14e634898b7a8a8f83f8972822f4504bb14609b99a9fa665444ccc104d8c26385e8cf424688771292b461814d3f27c42433d2913e96853a8e11210644cbb2ea344968c112314c3b8b31b128c9b83b98e26e35a3eab8bf)
(k 9 26 0xe3145294439c630cbb0d19769985395229e428279330ee4bc6b8e617610a5eac22764fcbf2ea14d4cd6b0bf34c2cccf0bd1fc12ec495955c2fc8b0419421fc5495731c5789da3e624a093319a30c8d1ae26c388b10692841f88f91227e5150925213f25c424d31364cc6b8c309b22d7f17f2ca8c93b07b13f1fc4b93b1369788f8e33022f4618c11526383089b2bc282ac84fd654a48a8a71524649d91f2e62cc6999ea1a2e54c4642bd591ae18e35d0929e1aea08bd9a226e458a90979c635ca70e30c72bc45885152304539571ae28c9f14133c30c8316647d2312d12d2bc27e1068f8b31894851725a22e624d12461a29b8b108d5e427ec48d1564a884fd374cc4ccd755c15e469291232a40a6689614dc3455318e17a584688c20c24d8b09ae1ae9ea862865ac4fd172668c89092925a544a29331ae6189d89db1215e948a108d1a4a89191a6276a08851164f8a08c313328a2d25492d4dc2a5791a22664fd592a26248c8a095715913c1fd29286112c489f95e34c8ca2e2822ec9989f1866ba9a08555c7592d15a2a4458c31c62c45e97e0a630c4b8bf1362b4388b117628a948a50c210a4a88c97a0b222899a1a0e635ca91512bc4541fd3f1294cca28a93442aa9997513e2342846686e2244d9150c24b49b8af1a414ceb4bd13)))
(br 132
(br 143
(k 9 28 0x21652c5f8ab2e2088b314148c20cc492d28a67b621845788585610f48d9d07f45c998ef12326645ca98a322413f45c7193d0a311694b6220446851a8232e55d710d891755c4088d24e22c71b9624e9da861524cc46875146cc83d88593f10b4f42cc9fb12ca8bf14a5047f25a50c5591726611a7789f55c7188b97622ecc93b1141fc1ccb310b1ac5d8ef19e0ac5497a2666983494b29c33c24651a1638c938d35d40b6718a1a2e27c5093b08e4ccb58d315643c3b98e2862545494714e624a596b18216550cac8771c62cc3988d1565ad1713e8a8a98779ae50c6387f17e254bb94f2de2bc69857a9615e9d92313e9785a8af0bb8a5a2eb98fe4a45d83f8cf67c4cd2304551c4cc59ad61ac9d85944550c5d44a9de14a5c8518872244ccc711727e2949194329c2945189f27e4ec27d3329618e44843a822cce314f2ae28c69a5e9c8938a919e16a4cc7b0d221e458b894a21e508af06727c1ec5a95127e302a18a14a413d43d7b18e544a193355c2ae918e365c0aca705b4bc2e4ab27634d25)
(k 9 30 0x4bd7b5cc618eb0aa97646c61a4a4a44fcbdb122e2a89412666b84f4a12cc46d6704a53d46c6785b29c4bcbd1672fc1ae4a51b50c1666790f4ec2f44a5672d65049d97f28651c9f97b26648d2705089e1dc92892a7629c3d97313e2fc999c64f5272d2624a099130a674c08af2ca514ac9551564a4638e519e27cbd97113d4fc91a2a15749c50caba9e31c4f99d3022fcb8a162e609e4b987332454a08bf45c19c5d8a328e2fd2d14310b4ccbc95127a14a678e313e15142d3f1434bc29ceb0eb48c4490f0592bc2d4d74640a34ec3d8a0a4629e33c3f89b12a4e5271274cc48d9938c6988317a29e2f4a7040a66ab838d3b2fc4f845ca74bc38c9d98e15e6b85e95717e878eb4341462ecbaa5e176ce98f14354c27c9714f5445451915749455d3d3025bc2f53f09715127a5d9474ecaa84bd431464f42ecbd19e21d290a11454cce31431731425d9d61421465d8a916a2f4a08998ee5bc55d3d0b52aeca8528a12543aca185aaa2ba8284a755450c9d94138d1b15922e50c9f88b9766688b9161c62ecaf07b1394a45e851d53276a285da7e17a9e853cbb32e9983bb3217a1c8d6aae2ccb1a1e1522043489f1124fcc485d0e22c2578d72aa8a88b8a6a8615e9da5a2c2294aa8e312d3442f55713e26c44929142252a79330a12864b87597e17a878c09551dc3ad1942cef))
(br 134
(br 140
(k 7 23 0x11733c43d4717e2cc68885051573102a58a347c45cc302bd1f1869c9c615143cef15934c1a44e4c11a62053314f1de53849ca5933182b293928e61cb78af2a2a19c64bc5c8d7166254a197326e2ec6094514e47c688a31a653c9988b48c2bc999d61d629a30d4b2665444f8ef42c2769390f2a2304b59532964cc6987197a0b538c38c8926653c45a4627675877a1629d61)
(br 92
(k 7 21 0x2162c4370b122c22ea794e3bcbc9510a128cca85e8a62245cc42d6553422c2295e05390a6997e0bf1d48593e08b2c429a7621622ca89361462bc6311f24e45cab0d3142294ab88b98e2bc4d8ef0a543c31d3333c29429cac831234d1)
(br 156
(k 8 24 0x2c44d91b116254578b5052334689351332a23620ca5a94124a588d109b33c4289d89538c5382da3e19a59856142254699822a21d4bd0cf0cf2d4668bd18236268844aa2504590e208322645c758c315614a8f86d2842482c9c61c612471116254a2846a8211a608508a529c45047cb129a15e5a885312344224a51561a22c91b1a6e589d8af23e2d45282931225442b62504114715e472c4189510a2342bc8b91228e4594114e3485895e3ba7618c92912156268c11423443bd430cf26c27c529512ea255130b1276284a5a662cc35c5b0a516a394a18d122e33c598c10a445c8d90a1162bc14a6796a30469013d3b2244f89b38c44cd30d71de2c8a75f434c8b97517e3bc938a319e43c8d94b2a622eb789b1454cc45c8f9ca0b14ccc314e2de49ce31a54d45ea5e22643cc28c12c24c4224bb10630c4d8eb1c62f4c7)
(k 9 27 0xb097507252ad26246089519a3ac6b8af1368b8998a622c234c31a2b28136718a5a16ac90f24246c5648b0af30c5853307f494688ea28663d511575e42bc898eb21e514ab951534186508b51a25393b17613b2d48f8af1ae45c21e5098622c668712820bb4ec44c4090b22eab85a95e16a50c4957147c30ca12940e25a92a21647c9d86508538cab8951742bc5391f3442bcab91f3045a42854d14a1d69d91714e4688f8a71a41ec34461925282a3868a4e176515211210f6ba85bd3b26a2bc928d117e50c93aa20ca428690d110f1c51f08faa2458c794e29a2268b94342d892240af3449293322e5a4668532242587b02494a3482105a0e453822c45c7319a5cc5d9750f618c8915628c0ce45ca51ae18c3d95e2764b8952d4228294891744684d92516a1642d5591a610a1b8450a545c998a72842caac8d12f4cf0c10ab1ae2d43191712a1122d4cf2966044d8592bc2950b14e0ab3051f08b2f433c858bb186544a68a556422438ca52961b42d88d17a4cc209a2cc81654945389289acb90b2d67142485aa9a49c90892aea448225970444957d2862f2494a6a5e2eacc863082644d88c122e284b1))))
(br 135
(br 94
(k 7 19 0x1de1de20c564692ec2b5150812164d82489497623826d290694c4611132fc22c5f8fe2661de8597213144c3f8a12a41d4778b217e4cccf0bb464214c484a9822a4b48ad1728f841a9e5acbb12322c8c8a32622b420d2930e3bc2153322e0ee678b911316447cbf1369c860860a6644c7589707f45cb3)
(br 171
(k 9 26 0x5d91f11f4f4b095523625298844a9e2e2a5858ac648c4842fdad34e255130949ae47ca909511f2245d8a68ee26c214bf21c0fe8f8b10ee2bc42b2a45c54c9b95917947c25cbf2c652c5e4b114a45ccf2d42a235c871632a22245499e2e2a685d8ad14a3345a8d74a415e0a6189767585a5971362a4b18b330433c5897213e2244b8b31362e4bf0b912e28c4f88d3024c4569472a2534bc8a90d099e9c85490222894a2e9282ed371de674aa95128e2ca8989bad619e988a329e234918b34ec54c8991f0a335c9185a97616a35ccf0b5184598b94541648f8a8976284c295519e3ae9b9611722cd0b6148d97315a584a395526249477835a7a0eabc8c48cf2e431267887174898779712ec66c8119b654494a7a2e4ec20452a5210214a2a68f841ade9484a8ea2fc2253b1891dc624cf22e2488f889ae24c456925102c085d88925c5c414644b1215e948b927a8a9a21de2de544a128e4c48a85088944c4a45087115a114468a52b23944090a07b2ec4d8e535c1acb91661fc2844dcef42c4544d8b12fcc3)
(k 9 25 0x2e60892849d89b86333c5f96a16a2289da322cc1fcc32623bc898284d72262344f8870a11a49b8611463048d8c32ec2765d84d99e6883ba2ed782a21252252912533c33c696bc33c450571842b45b1af45c4f028c4d89e2b5af1dc224898ef1721dc308e50d12ecaf07513e8f821d25142214a693b12533c8b9452341871362ccb287713c8bb5e2147296b15e19e6891f2942325a844b324948f9621122142eca130c390224af24a33c408a50d21dc397145c5330bb0b50d72a42a46394a56433cb908b25456a3e16658845a9a24a3b96125e0eec3867ac638a1dc448a316251d1b1610b6664b5b020ba47c35ca515a2e24a89711f2341fcb907711267817644a263448f9592c630c6b05308747c690cf26c2248f9de1ae254619172c4af1170ac99e5a8ad1162046190a328329122b45c88d0b126caf19e53c4a85b0b119e2e4d705199e1a45908962c44c470cf4c44185a8bb116654b79171a233c771294cc30cbf1662e2534548948a908a928928ea3bc2ec949862cc2bd951721514a4aca9e0ea2bcd10bb236998c993345c2c56310e22e35c998b31064c4cf0b11512eca59631364cc3f8b315133c1f0bb1291d4c106917235ce52845e4a88c133a2d2d882b5535ccc99892fe49cca96b2b25bc54d37054af6394b88d152c5ec5c45794b2469299353c2cc2999e17299a3e3d88d89b88d8f626e609420d6329190c32fc5991f332858579130aa96a35c468a319e4c43b8b913b4f42bcd14bc4bd1709712f44cc310626e44c9b13762cc08b31de47d15)))
(br 171
(k 8 33 0x44ca08ad2522a45c8bb13e4b42d94b2c263c178b30ee5bc6894f025c3f4cc136bcaa65a8a92b25e4c58971825099b2365ecb585b1762c24b49f09b53c4b56f06b11426d2309b3442044f8ee28c5642d52950c4cc27c6b2cd3718916667883067a6e0eb2153f24e48cc48ad13e2ec4194e03590a1cc4b8b34dc19d133122044685b0ee49cb784fab220c1d4871554b4278ac9432e4c314f19e3f9470bb19a112a085aaa25646085053f182545290a74b44fcd10c733c184b90d12cc29ca30a71661cc728ad52c19ea999318e16ccda4e8f86691f17a2944f9330674dc9689b10a14a2f4a312956428c590891462ec5e96a14a54830c30a6e2d4448a722627ceb11f12911f2249b97632a5a895075214b48bd11c4fc8d8472e42d45e92e7783bca191f2b25bcbf94f19e418898fe26c938eb18e4cc226a7877a864b889933286b088fb3623e2d88f97252d17)
(k 9 34 0x4d88b91938c4dc4cc3faca26e9389b1272cc50985322294bc94531646443a5210a448b29061fc59850a2617a548b93122c4a085b4fc262b2b8e0a105a9410fc4588328a1fd294fca389b8d114a5bca93124c4b0b022324dc428a933c30230c8b9422e48c8972ea22cef13f2a2484a28d32664a4688a556426e3bd170e530c2268b9d6484b08d119e28c52cb59632ee5bc609474cc59d411174c52d5341fc68b1e04298e2847783b8ef0fe25d330a13440f65096a28a2a54f08923448d27282a686931e29c9f0852fc8f822cbd0751d60869b821a2e17a638458b620c598e316229d3f05ea2ea78608c74cc0bd3aca5afe45c638a937e5bc468e519c4cc5e87b18e1ac599411d61142248b1864b85f85e1065d8a30bb1727783bca30c13ac20cbb1725e43bc7b09731ca10bb252e3826c5c97a07e358338a5624508bb13721c4b8a799a10a7799e0bb3bc9f82e9521a44fceb0eb4644fc6198e08b3acbf28248d2d04585ea2e2c4298a118e39253a7e584599c70b933c898fe17a1424b4ef29e31d4704396a28e458594bd2aa5e4a516644c969511422b421cc713f18e5c8638f63165ace39372ee19ca394529c52d4117f2b2514aaa2e18e114a347d430b0a6e5e44fc9e8538bf29658c359535c454ccf16f5842254d14f27a2d2b88ee2e210a5486950c9a9890e31a62852916920ca8aca17e4a4909412a2c78689de1722a4588ad2421dca38c112a38c99a5a1424fc6794f4c42c29b9310b926e5f8528b93bc53c7787794e2ca6785397e14ec085f916b48c083f29e3bc5959d50c10a5c898952c4854a5a0a31a2234b938c4fc529ab33a344398539de4cc759410615bc53d5522e2ce9398f25a4c5292f51b))))))))
(br 96
(br 123
(br 125
(k 8 21 0x28c9782bc890b255c43ca93524242d486931256254698a94bc2a2aba3e0ab425256b451cd70692a4134812a61ec135091511d458b5a514a3857a4e5946b8fe0fe18c6b8c72e4a78424bda5e4c45494107f1ecc98d381b8970371fd2f56424caf06915235d57057a5e8f884a4a15e5041c91510634cab8b311226c639725fc312ab8229314bcb085c8ea42c1d5510aa2eea28ac8ab21634c408ad12e2a45903eaa24dcd294128a2e4859122c21d4a892772427aa2a122ae2ad151094944d65c1d45493e16149cd283489355cb88abaf6212a688a8b56642ca4046956425e4d897a4e5e8549a60a234c1454d27c2a5251252c442434d591623a88a9095b42a4b90b92aea8aaa09311f1fc5790f6b426cd72da27d390a88a8a4a8793b1a619c614a12624e4555270d30d35ed171171cc34cc71512a66b8a6ada2f64cca922a1334bd010bd42d29)
(br 90
(k 8 25 0x1150af1061172069a8b32564bcc683ea2a3488529aac85197217a2e4a793123650492aa23126b85c8a226a868ac9032ca5449894d12b1d50b22aac90f2ae5cc868819332824356d06942c564492ca0a49b8869724945693129a144a8936174544ac9272042a25e89baca1aed084d4af174164ad159342d6871a062542f4729350da2553d1031ae408319120d74f497a7e2069291f46423218d2b20627a5096529e1423a8d713d2cc2f42113d55c9f871a9a25e35c811194944ad7113d42c1a50d23e8484d8d723e25424971282554b11192ce4c49e8870af49426c5eaa255c29645d0f232598a8a3e2966b88caa64ac9d898a2a23eb689794d12e1c50914d49c5451b09993d0fe53d5742d29)
(k 9 29 0x10f10f26a53d392564647191f16b23e284b31564a42cd1b17a2daab8a798e2ae49cbb94729624cbf8c71c653d0327eb29a93425c48d93915625c568a111228225d2713126c4e55109b4a46988185346419c29022a062e2114a911a544811512728688c962928ab88c9528098908793640c939190e62e55903aa6e8591510111f50443c9892f4a44dd0b1152624a52b1312162165496113c1ca2ad412e41564493723e4d49785917a2c48093143443c4d8a127649c699354943328f86395e13d031372025444bcab0b24acd392929a2ae8594522aac840d6129a43d190598fe4bc988c724a166ab92b26e4ec28d1f1a62ac6b88ca1a25e8183a92e42d331f42663f91925615c2cc3949b10e16ca38ad5ac26c8f8f61592cd570b946c4643f15709b5ec9395e1c61f459a1e0fa136ab90623e25e958572765ac5c93f1660fc8d8af21e5d8468598ae24c1fc5992f24e5bc9d8af4ac52d1f162102448bb2a42cc95a160870fc3d9a624e34c858af23225e4647715210e4d8718f620c970950b31571c64d8fe07ca388115a2a4418179762244b83e89e0fc4650f0e321e65c9f90e338202a793647c718ad15e42cc745c2f4102aa9450ee4ec699274acb2850a7a5044ac3e9590721a42883e8a313e2542506a2cc8794f142b08858ea09e4180a4a947c1f4e31454345151907d202a684aa721121f4468814945542f5610ea24e9294d1155b41f52921a404554959a60ee4954508d22a4a4b5869126204e305992a2a51915742c4509f2662664d8d324e15e8192306ba7a3a93b0952769589c89392a5551f1612a45945488d102465250ab95234c93a2a2562850b14d09)))
(br 107
(br 128
(k 8 23 0x6908bb123a90d09b6645a42515227ca92762843d99906950c8c8752a24281d5352c409f4d4890da4342787f30c544510c323408d45c9e90a4b42a4fb262544128b11864d48caca0ea4cc3e91918645c9895121ad48350bf13e2bcd487b0ee284c88752a24c4cc88a11f2664b4ab96727e2a48ba869484a5830f62aed48510b24348c95126aa288f9570a21f43d92a2864c48d88bb1221c288b10ea4d42c9511868a83e88fa2a514a68968ea28a4684aa7a284b48b8a521542248aada46509)
(k 9 30 0x9295716a1ac44a3e5849c894a662da1f8998ea23e8c88fa5e18ca693b26e16a2a45093b0ea26c94a2e48c47c424af15a28c4b9532e648c3b8a10d21d49d9572ec2d48ba6a0a92da5d93510a8d82351b5443ac4a96223e23e58a4e25647d150151571124dc978692345891744c29a9492516a4d45358914b1dc13c7f15a55c4689503a8979028c93527225446856972a88ab89e9264d8c493524a548948d22524d4a11bb14f1621664986b22659ccb97b2e6c18508fe22ed789b26e9982e5892522a5150579621363483da5228461a4e2a22b430c9da2a272694c68452a2614b29422667283d95e22c4a84aa1210e284b55b411324c24cc322e1d48c96529e4349293716a2853321422c1fca110a4cc4948d0d62b44a9710bb22449843a7216a54445a764542d4b10b14651f43c49c8fa5a21e5b4a1851c51ca324cbb854a5e4ad3322e2866393724e55c45c3b9510ea62494844a7650c24d0945425e49a5a53c142448ab92648c4a51327625e55ca912727c44c8d089534af0a909b1292bc54933224b68e5a4e0b62088b9391dc49c548d21361cc9c86b2f65b4a39334dc4a52d2c4fb0224870871165f8a315e1ac4f92547c31854a762d21629caa227612e51c6187593e05316cbf28647c0e5176ec4da660590412a4b08b916c388870872c28c8a23124641090e24f8236ec5a9254cc319271572c47507d1513948f831a8e0d6b28351392548488b10a2d43888da2e1140bc8c989172424969312c21c47510e5558f05892710a284549ca1d4a191924a2d4a79552126254d11911a5949e93517e11a464b38692122a5250eb12e578368bf22c1f8aba6609e618465250618b64cd351511c4c2836ada0e2aa8a912a8788788345c55c4e5432a21123a845b1215284821d395b42a51915163d1f2ed03))
(br 99
(br 113
(k 8 29 0x1f850a7e45c4645e8a79724285e95a17a9c9252067d92928a60c9c87f17a4cca592330e5dc458952ce5bc9fa861dc0f64b8c30ee2545aa8e09b1fcb093921a4ac8990328e4985ca5a07e9d843a6e11a5185548717a4ec9a9030ee20c4dd27232454998fb1372d45c8ad2264951f04114207e8589526a5843b840a324942588d2261542f4690a60f6848214a121c16a3d85340c144349612062049293511a3384d9461423e88588d2e48a91f43c4a440c9317243c4dc7b1020fa5191f0a32343985ea6a2324a89c95a16a3f92b22a13689a5e21212e3e8872fc0fa1cd4f21249440d4122a1fc9592308d43448d0108d44c2fca596f0ee22c949152564fc93898a1e47c919370fe4345096a24e234fb1270894d443c9330c21c43cc3464af)
(k 9 33 0x14223e4f8874fc3e88b0f62344dd430661862d89482849b5949f07d51c4b8d309e1165f84cc9f49c2fc4fa2a10e2064fac235a1620c235170ee53c2163594f09e2568483a91f44c3b8bf06b5840fa4b8870ee0fa4d8a355c164c322e8082163a86927c8f86310255c5589511a13e5489b2867d87d8a18a923253c8b935404af0a9854a9a63c918a317a30c5c87d22a8590343c1131ac1ad094049b8bf21a53c5a91710223487a5e4949c8a1887a164048a82390a0ea5c9410f61dc42d0309f3122e4b694110a19c979430f62b51f17e22c4a88f87728c8c8a9136169154a38a9232534809292825788488d2ac24e2984b89b8664d93514226a394a090e22c4a44da72142a184b91a3481ac3f1f6504348759351524f8ab0854545f92909aa2a5782991506c284578ab2021d43b90926a254a09160c69d88c91726a22c85a3e1ca30c278a117e3e85789f23e46885835a3e4a4418618a61a45090e21230c4d897a064ec8fa662e88f89f09740c47d2514645447c771194bc54854a1e5344d9024487d95724e5ac9f93325e464a1894a560b65e826a4614c18c770832567584598f2fc2049b10123e4388083eaae4e4a093324a2d41d4a18a13ec8aa261574041dc7508d2bc868815342261021cc9b55c4585093e52cb0835a8e5947d894a4e11627d1f09fa26c784d97e858fe18713e5849da5614245c3989f11621ca38fe2127590d31e26a978af21e21645c9d8950e64049688c95e27c5597e25e2fc2fd0b40c43c7711707f2844f90b13d2029f8b915e2ae8a8978671034642988b33a2bc8aa1e2a5130870d33ac61d0b0ab14ca594322e1d6418bf1172bc2d45fa26066a08a1a7622e44c8b12f4cc2350f47c93))
(br 95
(k 9 29 0x4d871a0613643c9317613e9a8d31522ca25c3e92d23e2a49a84d42c2245509f11680822ca90ab24c4f85516a1dc5c84d11424ca184b0e619c938bb2021a4298d329e16727c8091b2864587f08196a2b49710f16a68824c25d030ee1fcb507b45c808d12bc2ec3f8e349421e464a191f2d4968d321655c7d10123255cab07f0fa2ac4ba661122b42987f15e46ca187d24a758ea362114318410fa1fcab9330e65c455d5913e4e49509320227c4584d16a21626c4b86713e44a1a0928da448b51261642687117640422a120da0fa1fcb50ea07d50cab9651a64986b1762325688d8932ac4647307d2a41a4ab87d07324c55cab1522b48903a90e4548493e07d43c818a915a2124f9374bc2ae3e885434344459091660fe558a910a13e858b53ac24c4b5292164d9020932b49d9370f643c254bb08a1f43484d5032ac4f4b308b27c4b84a83fa3e25c4094510a2063e9170e651ca91361191762248b22e1a44987d1362cc4f8a18ea8584989f0fa13e4d88b92715255a6612609228640a32624b505795728646c2493127645c9687315654a2a2322b42bc3e96a224868691567188796d1a649c8c88b22e5cc438731c62168d9391d61d6a192d2560fa42d1f12f2ae5547292b44d290b487515ac4854ac21524284391222e998a893628a94868a5e2ce8ca020af2545d88107124c8686b13e5a43b818c9512627c8592923222c890b522a2a44f92d09a9389384b112134b48fa16a348224a90941fc5a86d04a0e4949011761ac35081912454550b51262bc9b07d2ad091749da3e5449383727a6a4cc8e325e1cc759172362d440d8f26e1d68c857a7226e34d1316350c1f4b3043d7118c559172664d8aba0226640c5315945424ea8826cb54e480a1a07d2a44d9132325b46994325a9483e91f42cb1)
(br 87
(br 135
(k 8 27 0x3a9512b29e91905d04f9123ed7b1315442887515a1148c8d10fb49d29049a263ec5ed3724e4c45304d9261a46897a4d42248c8ee2aa59c8c8bd2624344687751c44c568895b42e24345e96d32a89955152334b29352ec1a4254bb22e10a5e88d26e49cb313d2b24a49893f3322ae1f698b122a25c89b91a2a661854a2e26e9a8a887f4bd150685572727249ea6a2f4a592914c4988b13e0711ac7b17319ca79711534d4a5838a0648c518a9966116468771132f5512122ca4a4689521121dd270a90ea8a81d55724e2f4499f61668c88ca760b61dc28cfb2c51f0e51694d493893a721129292f16b24c22c509351261f43f9710a26184ab1a1f62e5150392daa688693d2623ec4b8770921f446aa22ca5452905126c254428754641f44e48c92a22c3ec4915a26c24d291391a44697a14d0ea449192c421c49849a3249c3e8b10d22848a88d47ce3)
(k 9 27 0x5a4849192521122ed39127434b182a275a3e9d855ad61031ac94a7e1d63ec932c253425293a864ac4b89b2360ce0c62ac50c6b1869388189311a1287d87e1f6c783701f9464381c9431fc2ad3f0871864b8a891f4ac4345aa3623216a84a462324345b38c38c7d91f27e4a49587f0b63ac8d893a1a5888190d44c28c558358388470ab2d4e32d24fc92a3e4a48d88692e09538d230930dc4245b05b2ec1763b9433ac1ac7f1091269588f88ca1a4a45487f1d6588c393f24a89a8e15117a898a90a20fe8483f1131d45892931e58c4394d2764fc4b89b236ab8b549c918a90fe16cb199931e4f455c9d89f2265852b0fb54c554972625c49f96b0a346c2467190e1f6c692928e4d51501d484aae214589d644c468fb40449cac93913f44c8692b23618c4d9352322ed370818809191dd1f12e0972e62ac0ea808ee1a446aea554548e524a8989b0c32065892916a2862524da12286868898b526a8d9270a78fa2065a84f11a2969392b2d24946191338c3ac8da6e15140494858a4e27a49c468e210d49c949c64ac114a908d1c652c948bd1522d89384ba0652d430a925a9b89e93b29e40ca593747cfb0a92128aa5e14340424c5e85d32e2ac26cb111a49c9b9632de7d8c31191dc1fc7509b18c4051328e23226d0d1092ec1dd1f1010732a48c85d26e3ec9396616a2d27d89b2d646d0311f3ad17))
(k 9 28 0x9b04190e278b509b0754fce31022341d4bd1522ac59842d3f2c413c859261132ec770a1a5240cfb15745426a8089b1a650c49cfb4bc42c8c94324e234958774cc3945d90d0694045f45490616620c5e9421427d85d8ab166718598bb9063ec93050afe55c938fb26a3b84ac4da023ed2f1fc14221ce30fe44c5491510a204214224a115a1dc4692f22a4d889a762265e89311525222e5d90924e4645454d0813344d84f55742c234348d6126719252cc224214e31572048193b25e24c5e9f60fa146719090aa12c3585199a284898691d40a4948a90d22d48d9621424d48c83a9f60fe40850a261124ec8ca6e1f65e8d113610218c2e9662ec26ca30b3234464499252c426d0330d0f0818a10932ec24c234bb2e4344ab8552e22044b9251dc344949d60ee668690b922a5488a9332c64da265942ae8989b2324d451a6e26e858b10a109b24c468a328e4ec544752122e41a50b22a7d844c9322a21c9d8bb2c22e48c90924a42cb310d16a1834e4229752061a47710f14c0e25a90616259868ae21a239851d133ec8a866a0219a46445a521a63ec1ad671d651cb68a922a8481dd012061727d9092524ec8a8d326e97a964ecaa9752a65ac3d853109124898ad2da2a442887a2a0b343d4f10607f43cb50b31128c884a06394a088b21c112439133621cc548569513623a8438fe112868d09722728493b1662a27d8a88a2176948899a60ea58a4a1262d444cd12da434728b142d1f0b321620c5a8fb22a504559334ac9f))))))
(br 81
(br 141
(k 9 30 0x21a1c655c9d9152824a49e89499a4b4558b149c41858a4a4c413538cbd30e55c6688d43c4ac25cbd156438a897613543d371152a42cc5393134614c4992d2fe38c51d0d42c2bc49d232ae1a24192510e24c558971761dcb9a0619a8084c55122a42c869250b94dc49d290559729597912924e5a88d26a25e44821ca72a4419ee10e40c868b12825e49b88919a534b79a70af38c4b92d2764a5431010af2124049a90b246539860a7aca539a617313543cb324a12429c85a8626e9c892a562164490d2062ae4bd0912910a2bc869651124b48090353c2a450893a524e44488e0fa2a4d114b10921c4b893a525cc1fd0f12721e4250b14f2cc4e4a7049a1246844a6e11a589c66784e4bb05c97626a928ad1d65088926e26a5892b12f1514ed0d14e49c49d290c32142e45da2a11a80884a8622a9682e28493b0b22c44489d9723dc93a9e8184488d2522c48a87f2bc2ec5090f24e4544692d2a45042844d4b32a4808a71562725890d25625e4492d0be91243c9e8530fa1943987b16629c928a1302578468b228694858a2a2a211a50a1214a2847533cd72a4878d10e21625a92726e3dc4a8ab0bd244bc8a116604997a3f97222429c689a71623dc559790b89a25a8ee07743c558bd1524a49b8a712e5d83b84694e6688589ba9e4ac9e98f16a604458ab11243c870bd4bc27a8788728222c538a92521ee429ae34c42c50885a52678508bd26a9c8624bb49421e5e8d10e333443d291a65782152f27229c4b8d72c2050a5e5d8851264481653333463d0b15e112718589a604ec08588a517a67a1a0ee4ac4f55710e33c2841d0bb2ac26849b020733440e8a126630aa693910e22a489291612948697a0b55dc50aaa09317a5a8bb2a449cd30751a649c454bd1ae5c8508a8a2a4a4aa84d14a598a1a4a24e454238ab1a657a121a23dc4393524e4bc9593729e2a4999414b4ef)
(br 146
(k 9 34 0x2e647c30c63877b06186b9916116ca9610c36241d64583e14a22c771361169384288b5941ec9cb5e116b185ab3219e2ecf70d118e5488f8ca1232a658c544cf19a3443155c31c6b8b316230c47cef19c2a433d51394112335350893bc728c29a22a6948779361c6a8894b621a27595e296528a3a1e48c758fb1a614c978f72bc2c8831ae26c728c70da1f41128f95223e5389708d15e508668c72041a66395618e2cc7706d1d43061a24fa3e33c4d87d0719a25789707f2847b8679ae29c3a96a0e22d46b9230ee3ac469861de09796a4084094a5947b92b02323e68aa25a412868a72102b193b1ca5da1224e4d443850a122a44294113b162528d12e41748fa86a8912654558411472e4b10b91f42bcc30b91c4a695532225c989611391de1c67d923256a081f551604b282ecef23e25d710a50612e257887a720b54e53b624112879a20bb55c810b91641c42c4cf0fa26c598c70da6246891a0ef2245c90f03b3dc2c8b12846240c4a56641f4334a5172b485d92b24e2cc6b84914e75830ca10729025c44f9763345785794a55c6885a9c61ee34d3b0af0e26785a8b3186288728c31760942891a1425ca122863341066789f12e1646b96a234638c31662865c8812150d0758cd0b231c5d8811ae2b4688b9166879330a54ac939432462a49da3219e224468e515621c35c811721ae24ea7a66176a88abae616261829d0925c53c538971623b84590f2b453cc70ad27c544af0a71867d8a88fb2861c52f0a710e31c4cd0f15e4d84692f0814246386395a2e4234b11434645d9c61831141f5510a94bc2c5270a72b449d9501108a5447f13950c1ca5d92f0a933d711f626624e55893b2a33c5c98e8f85e51f2e66648483f2ce4ecc4863a664e420d272321fc678973dd03)
(br 151
(br 117
(k 5 11 0x619190b547c2f4ef1474dc27d0312e50c6992721e0672ecd7)
(br 125
(k 8 25 0x4a58717a3ab0e1c5550ba4a461cb126212761ca52bc1789712907e1365c9ee2968785c8894d42bc809431c64cc1d46194e3dda11010ab2f45890f1262786691a09b2f4588a8a1e4d4448ad1721fcd08c318c29ca90c326e9c8999510713dc8092925a50c335091526b8578b92f25c4538b115a4e4449372764a4468a947c5546193e1264d4a588126e49cbd95728e4cc335010c623454838a3e688d295525249c294e19292aa7b9de0f72e28493323e27c689292aa4d4d3)
(k 9 38 0x3e97a2e66b8cd34a31c558b12ce204bd92721e46471a662ea554bd1ca2aa69a1a5441ee869672a234cb1aca1ae1367ba7a17a578bb88c9aea587b93929c19e878d72a616a7b8a925298854c43d634645497b11a3bc69a6e16a23286a46172a187ba5609b8fa2e46b8b886a4a4f70b521e989332868a8a890f1194cc9b88d2f649cb38d32869d92d0454bc96a61c69929272464f72964cd1f0bd9472ec7b89b2ae284464c731234c654b91332f4b88ceace1de465391472bc28e9c9692ca4ad0d13350c3dc99a4e2668793b29627a4643bd7321a52c2f54313e4b4b28c725243c9dac625235cce8af1ee4b44b51917550ca593b1caa686b91f48d090e314e27a8488c98e2b4464b11522466b89b15e33ca18cd404212294ab9196949a93727652cb295515e404638d30ef1572a2584988b11769583ba6a35c2f4d30bd14e5c855d9353455cba97326a5a896aca5545545a90918e35c5ca661ae4cccf27626a719ee0b114e4cd532ca38c668c72a233ca194b27a9385545a93b19a2c5a52ca38d291ca48d4f15126a59c9e94715154c998a12ea2f43b9630fe4ac2184cc772964ec4d915424a188a94e34c4552d0d731c43d270a748c5790130c16a5d48a95732a19e9e965424718338772bc9d91f14e23e46838d0f4342f49b246404d114f0a754427ab3a4e4d453ccf2e61125e44d8cf50c50c9a89b4c45c45ea3e10f2e647d8f2e42f28f92119e49d950e213e5593b0d15342bc1fd271021223d838a3e15e878730af1dc4d8bb07f3dc3dc9f12731c5ac1fc8924e4847b91a7181ec4090926a24c4689132a0fa678b129c9394d1564ec8789f2a503)))
(br 156
(k 9 29 0x778ea4cc9489497a23452877ae629675857a7607e3bccf18e35c12a93aae1633bc295332761b4f70b512d14347d75276a385d88f95e31c5e9ca24e61a120b92ea5e89b15e2d4669430bd28e47caba4e28e9d94b0cf34c638d6a621de4cc4c49f3ec14a938631ee4c5c31332ec49c4f88d2ae29cd111f08329c3b94b27617a578579a21a24f9313ac49cc34340bb2b28f94318e15e4f4a39f64cc3dd7311a14e5e85e8bb3ac334d711f1a267a1230c588ad262b287792713e3ec47d6b1a22ec7593d1c64a4969654dc2328f8d316a344b09431733ac938638d326a49ca194e26c6b8c319e5bc588ad27a4c49b8ef48c36235d330fd731862ca534b0ad62969b8c395a16675861b12266e28b6aae0bd5954717153c5c4951654c42a2689f626677877852965136998eb63c33c2ce998954252705eaca7b8b883f88d47c77a461a22d4598fb4ec59c2ca8c9c653c3f88d136284464ad18616a6b93d1713bd530b11371f638c8f8af17a26c9394a0a242a1a0e31534f4b512630ea3a420891361f8a11621223a96110a2344648fa8e2b490899a1a2daa78689f617a77b0a0eb47cd889317221a718b329e31c4ecfb0c62ec7b88f85e9ee9988f99a11624c7d9212c45444f9869aa1e16b2463ec588938fb50c728a52bcab9331431fc1625c9ae17268851cbd2d449cc30c313b2e49f05c8bd0c23445883f12a224569511226145589f1c6a78f72ec70c5d927286504a787110911649c5390628e7184a9a22121c6688b10c62446394a1767b86b8b21ae1a2a18f7224cf0b51f653cb588313e31c6188d2661dc318588cf35c4d8bb43c1c451ca093316a08a5397a2d68793513e10e6b85e91a1722b4a50a397a2345385ea321dc932620bd2e4ac88d0af38d830f7176558224a511a17a4a9a212a35c5a8af0452945899e1432663085308a4d4bc9ad1722ec29d1931c5b4fb47d03)
(k 9 38 0x3dc0594b4545572426042aaaba52224ef2e22d43bc971425949387d98e40d0b0bb13c504af129302484329992d25948195114a1868c8890b92525a8bb16216a6685e8ce878688879765486388c90a295010c71ae1c629caf05684728e29c968c726267ca595e096b0e5cd471c65dcd788498e34461caf2d63ec1ae5da7652d4f12629eab89eae2818538d74ac162224174d12bd150c30088a598e3ed4f1a22a50316638c95a0222a9186b86389e24e2249e88729e404a395e4656f07f3ac21c5e4294d728e2e41065e8932b2224d390e8186c5a74245c4a905e10e3f89398e20631d4b0bb1a233456a461a264d150e217ac186ba522cc49c668d118e16ca595e20631d0d27615a31c2d8b30661ec9983f22a1fcb99c614e69a3e2b247c9a8e323248c5d91515249c5c875a1a4cc4ba6e1652aa8f97a60c869232da4acab97127a224ac831d2d2ae5649e8d16bc394912ce53c3ad2914b4242b5371832e253c689370c6ba96129c31ce322a4849996f2c63ec4d93118625d0b031d4f1a2564909571732a45354b0d762444a060e553d0b0c4a064849d8e32664b8ab91f4a46984b50b12e9b829e3451940c4b8891872a46993725293847d0b4ac53c9ba46454cf0849873065388910a25a7189316233a5d8849a60e221d811475cc6b834ca72b2334b78b91154a44490d0af24c564b13ec15e8a94725a918ab90d4dc2f42f50d1522242e93717321c6b852a52214568b12668f8968ba9f6a68b181f90d4ccba88715a2149a937246b884a85dc9726aab85c90e1512d4a126628e538252aaaa28f9370a8aae454a69375d4908850a723e45821d632ae5bc998bb12a4dc84a5a858868bd1224549b88b1a647c9697312635ccf3bd43)))))
(br 172
(k 0 0 0x0)
(br 86
(br 156
(k 9 27 0xef13307514f276459173bc5289eada879310b1464244d105099d694b50d0a1e8d8529455c40bb4a4718b10ee47cc1a1e9284950f0d28a22c8ab276464669292e225443cbd5441ee334b10bb1c6c4836af2072228590f754426d2911f5c49284a96a345650ef5d42f47593b23e5444ed2531248cb192d2ae584a793d236938b29a61264cc698bb1c65394328250c892fc44cc713634c988b52321d4951862262ed210e3114244f706d2825c81c6578f71264c40c8c31c4504b92f405796a30c488122945e90f11a24d89344184592a24cc9e850da13062fa8c8d329a5d459cf716b47c4f5270b55b45d4a288f912c485d48950447cd10489c650c1d4a718e30ce58930439c64d868a3216a5d85f9a61c69d94d1853dd792660eb5d55114468429e5e92227c9f9ad1760aa369750ca0c72f5451650b55d48794534450c538912a24cc5d89f30a34cbf0d150421c68a4a0c45285288a1c8115a117a508488498a7464528c32421765088f97a0b547cd114f26c35d3309b38c5452f09291a2da5e852a327b829c59117344d35c42544888c8772ec244bd0bf1cc50d1324a122618a107b35c22c9f2c5030528ab94221e4498e3bc3889097130c50c6308d24422cb111735a1eeb8951242668294879124a85796619a234459331ae31c69a2612915e618b919a5a84bc2bd1724c93903344fb)
(br 140
(k 9 32 0x8b97a59426d0f13e276638af2f229e818890f735c5e4cd10b13e3bcc30bd1264b430c710bd2a444cd3162335290d71de31ca793b12e2f4204a50d740c4fd7115e5d85ea022022cc859a2053a5a61c75a3e5fc5e9672c25349893b13631c6394547cbf93129a584b18932ce30ca781fa2e26c5996f0b1179186a29511531d42c5172fd0b13f25c27e8f9ae2a62fea789e11625c63a4e12e42c9388194f4fd3305fa7e35c42d1744c31caf021d035d42fd672c625cb79232e62eeb294d24e18e5793b1a735c42d3322630d3d0a71864cc638cd13628a8ba520a8a0649c5f94f2de17e99acaa38a28968c253ca38638b353410e8faa6584a893d40410321cc1a7e594b191726e44cb794726616520640a8a58413d4d043a3ea8881b121535952911f2bc4f53b24e5aa861ee1622041889f29a44ca78cd18e1625d8f70bf29e27cd70811140e42e8a50a21c45c84513e4cc7bb322bc2050f09f976548c49a21ae2ca0651c3dd170b2a1e9486ba762cd2517318e45c7b94b24e48c2bceb1014dcbc8592622fc6b8b505f92619c578cca5216a7b8b11a2254528bd22e878ef15147c52d4f0a5a2e5385d8f74952f)
(br 148
(k 9 32 0x18e2a49b8ef24e2992127a19c958bd1650c714c938b31ee9f89094a59c3bc970976cc4fd450bd53d0b0ef12b112a290145c31caf24a0a63bc9296b26e8989fa3e29c5f8d705098e30cb28cd12109f204b5185242ce87da8a0c7204a90c71a2214579b31532962f6638bf0ea2c51f1361ee6b842aa292820545057926428251524c45897a0578c32154d14a31c3bc8112e2c43bcbf1a235c67276878879873662a40a6c3a162265559d1255a47052d24245c5446750b22e49d4517e29c514d11174055702790b514b792d2764dcaa91308b08b31c338931661c469a3e22e21cef0a290e31c4b94137e4ccb18c322e5f8a79f60a6579270ef51c31cd724aa1842d4525a4dc2fe8b8d32ae30c998a55947d96f2aa19a77877a260a5404af0a547c6154124a0b542c8f8c722e3bc998d31621cc578a52ae5f8a79ae63c4f8f75c41428b9131122fc938ef2ac3bc9688ba9e4c4698b5087594a894324e1de2fc688d317a4b4718c314a63c8093142c21e57a4a18721c4b97128634d1318721ea38809568d85a8c727e5ac3bd0b1432fc588879861cc6b8a1aae5c45589f1ee8a808524d5143c50c57a02286718a707145431c114bd2a41ecb110f13e408908a91023ec890a727a9387d89b4b43ed1f03daa28d82f4a918e19aa885ea4e7b88b8fb28647c898d10e230c8d8bf15e27cd30bd19a30c899153bd2f)
(br 92
(k 8 24 0xd31150cca062954f50c144ef17e51410a81aa217e40d0b19b47c4f8aaa1e07510acc8a54bc48445d2f1212f48f9336a426c5288d49458421642b32a68ce8aa96a5e59917d1841d4651122896d15224422a2891a25e5d5a910a152928bcaca0a25282130a64490ba2216126778ab1ae2fc918a511227c8f95711f14a2fc57af22eca28b524aa089287d8bd14543c40c8d0d329411a1ca3e2245d925282d0897a2ab484d88b15627c1a636a5e24cba96925a2342d2819522ae29cfb08d454494549ee11685885a9a06d594b49451123dc8ab0a2f61c6a189123e136b4857aa20c6d092b1de1eea688fa262c24c50b0fb4542bd0f2f440c858ab3625d4b69650d14c45492d28a3dc878d6985494a6af214d2f492a8205e98e81863a165e48781d1122ec16cd1295890a18cd25e5143294e43c7b8311865041d4ef0ce35c8a89297e2ec4982ec8b2944683b97a244b1)
(k 9 34 0x50cbf29a29e6b96f1f629a14e928a095e214508d72ca9389094113e2fc92a8e14e35c858fb55c14e2bc7daa235ce094530a60c4a93b47c9b85f9512424dc6ba362164689e91f29e5cc5793b15635c928bf11b484ef0bf18e5949e93723e23477a5e15e8a81c503087454859ee12f35a38ca7aa23bc2c52534242cb694530a594a691f43c5045046d5842fcd692110230c3354d08131c49c7111a12a5d8a8a2a21e17640a3621e53446ada40569024c24c63a3e1dc5088d2c23dc4fa165347798f0c65cc5793b5e4978fb10b6a4529250cd44c14e5f90b2362868f89f352584a695719a2f26392f1ee2bd0322e23e80ae222618644c3883ad512e240a4a35a7d94f25645c8a863a161f642c8fb821251b59920222e22a7792a0ef2548d11f17e1b4abb0a27e4bc538c717e5d4a092b1ae4ecb99a12f2455210b510ab6831d3f22e49c418af1f61c44689f92730c18d2f0af1864981c92e12a0c229dc1096484bb0812d4334409de20629cbf0fb35d436240e422ca721c2149d9221c45094d24a3bc398489ee408508f60944a840c8126c4b88fa1e44c3dcd715e1ee598878359ee25c5793b454b484ec8714e49417e195032d20440a9161221c8310b64b429d1515e1032d4879690a61cc9792a284bb0b517e4bc7791321e134298c70a21cc1029292f47c5088b12225c5789505d1ec4291202ea4a639153ec47c27a0202697e5d9011ee0943688513d24235ca718e2cc4049512e34c5788a14535c29cc72161767b91523614e978538a63ec29cef14214e22a5d95e1766985796621e4b91a0724945391320214e978a68fb224494af1a64f84588716620c2989b2663ec4b89f14e4982ecaf13e29cd108baca4c49e88134214cb884d14243c14e4285fa0247c7b89121e45832a9e1165d8d4a8a28614e1cd2f0a68a85f91750425c498bb14e9989782bd2f24c2ce9794e31cfb2f4a9)))))
(br 141
(br 66
(br 92
(k 8 22 0x33cab92127a2cc558b494e4bc498819a61a6998ef1213dc40ca9187206858434d30cd94e4ec908d740c21caf09094a5a8cd0a71de42c9117912224c40d5119a7b8819521129187b9421c81c93927a1d50f12513315333c9f8e325a59539216216b093d0bf1562bc928d719e5494e5a4579210fa4bc968a510b24c29d3916550c8b89ca4a216698539568184990b43c6910b0bd24d151232da34cbc8ef28666499892939434266d089342c49517161454684a50ab4fc3355118646885834da92d28689111a21aa8885a064f44947b95221a42c7789127a21a99af227a8aa8207b96933d250b52ae55469891aa22a29d9430452fc3dd41434434bd12210329ce313b21a87886a5e21a45caa8a724c49c77a161ee19ea096125a38d2b1434558910d06738d13)
(k 9 26 0x858d70fc24ccf09e4bc5592717e5a449caf0fe50426e1563890b242186a685fa8286893b0a19e50d711ca528950a721633450d212264dcd48d71564f46922459833ca09225e85e4d086312a24c288ab224224af2822cc3888597a2c8448225272bc294b512a24e5e8591240929c61dca09172bccf0bd16a5f8b31d62066185799a0fe9985092716624444883186318529ae2a2156579ee14e9b886a2617a87a7214a2c26185780914f4b314eb6a725e94322a544858972f23348d0890b543c3e8830912fc1c48722625c6b84499e2ae3dcab14e0913345e96914a555170d71662acb49424542250b3bc1f42bca3a725e49e91322a14a858cd34c45429d3d2042844047297a33433cb522a2029582ccb54f4928508aba4a654a393d12633d0f0a79ee93814a7797e2cd131512ac24e8591330c2fcd34a42d43bc42d372aa294b9893256194a19012ce4ecb324a22c092809ae16a818811062aa22c359372560cc698cf2861c4c993b0a724cbd13d29e3bc85a1e14a44829c8708308742c21d0322c3e8a51de4ac21d2513d24a8782f2358b32c61943487142c810814541741fc5388b21c9502894a4497e1ae2765988b27a21c1fcbf2660d66988313d3bc819252ac2d46b90344ca9))
(br 129
(k 7 19 0xb983f94310925cd703e53ca188735c4895752c42ca390145c2bd2312314325d2704b94b33c358672ae2ed631233dc19e5a9c60bb38cb994308b1765c85d9ca334225571a22445e89e12e4989198719e244358bb2e64d4498974bc2a5130b920c698c3)
(br 94
(k 8 22 0x4a47784894a2fc9b89495e2164b895284458e32ca394b88951262fd6109497e548595172ae4842492d25e49ca3b122c22e45493729c42c9496125e2a50108d16a2a434d0b17e254538b222e25c508b51262165045a91733c4f4a90912bc978ef5d442c1ded4a6e2bcb98b30a9664718b52a24a44c5894543bc5f97714e5d4b08910ef27a2e4cc9152a4918eb28e30c5793724ea18c394d3125c4ba9610b94bd1304c5750754d4a8ad2172cc85cb125542281292a15e1e8bb12e1942a8b4b4a2d50d0869de52c1deba8e54f4a3853a2e43c80840a5e10d5846912f5c44bd8924629a405294244549498921a2cc809ee10d5d45a95110d694434e321e2a651d35049aea779290bf19e2949492710e2bd431ca594212488a14f489853a624b539)
(k 9 26 0x1762fc2fc6189ea1249850c971641dcb30398bf24cb90b905c97e499270b930c458d30c621c6b8cf5a41fc3bccf2a42e4a71264f49b93528622c4897634c618bf0fe33c4a8971171a4538a92c41625f9011ee29d2d07712e2545a9651621a83b84bcb50c633c5888d29c2786118625ca68d30e61fc4588a9522944908ba1e424858d319e334548b329e49c7b8891ae21c53a5221249c618cf10e2344ba4a08599e4b937097434809131d61cc598929ee1722cca90b919e7785c8fe19a3945a96218133c770b90feb486791219e2ccd115728e4dc4dc5ca6a266212a89630e6344b287f4949e85bcd750c50c9e9630a61cc678b342c25c67a1a1663bc930e516a35c3a87322424c77a262528084494f3dc4a52d0ef0e620c899522421de858f72024bcb192d2464dca72ec42c42cb31333bc978eb24e4b48091334c26a6b986508154348b90bb1c424cef1a606329c5291a3dd0d10e25c3dc910893ac5a48ba422f22e4591524a49e8949a512e2342a8d728e284618cf2da6344a4a50252e44a4cd16a126294948d112ea8853cb32c6334f743c2445283495217e44848b0a1124690d2a28087b83545450c9e86311a2e46184397629ca594713d33c699271274344552325e4044a49390145d091014b4af0d70d7544488690b32669a8930912fc9489b91734c4a52714721aa185f90610f33ce30af1534d4ba9de12963cb2a261091fc778a595e4dc5894e11743cf70914b539))))
(k 9 34 0x599d612928e5c4bc86b27a548a993949c25d570a516a7185f9d64cc2944a4a15450f14712f54523127136618ab91f1525c891a864ac2a230c8918e2e4668a89c6234a1a260cf17e30d0d0a54a42bca93bc284d30a11de5382e561071a1a9c8b2ad247cb88b29362ca5483d8a94a447c949de11a33cd314544d171711528c85a88fa522845490202294a5488b0c634c4d9192a20ea394509172762ac579190c62a44d9412e46685496a2e6b1834ca515e3345a86b9520a1156b888319a1fc309272a22942a48917429c2fc2294a2845a835952395891575042a42a43f144cf06253f0c65c86111643c7591314a1dc668d713e26c6391a14a1ca5c8c716a9984385fa3e2346b8a189e8d329ccf052152528891194cc2ac438e513e668d223e2fc550cf0d22949702fca72a421d1920419e5f8b90b91d4b095127a2846689711a2044d9191c4a68538a52865c41f5190d631c4f95113618e2a8558a7234224971027189989e97261a0621a27250c9b977282a58a1ace64c4a57b2a64ac91869a5e22e9d97912e28ea295726654433cd713349c51c999de1124f93d097a2e24e579c61123bd1f1290372e4e50cf1a628a66867a7a1727194304d4e41f5511432d431c6326630d030d32f621c3d8971de55c978b319a50c6b8c344c47c948af2a65349b93327a38c4d88fa721aea8829af63bcaba1e18e409f631c1f86b2ae51c9e93316329e8791f2564dc288b310349c538832a4308c49ca2f62c82a452b125ec6b89714e1443088a1523884da1a18e1fc388ea252a884b9de3364a44f9850e2394438ab0b26685391a1de2cd390959522cd1911f2ca40c538510e25443087521a334d30af0ef4a49c857a3234c468d208b28e4fca2a2e35a555032ae116a08a106d0d29c8b294a5e4878699414342ace50538d31a4bc95228e46834c72b360e44cca394a33457aa25c8bc81ca062842a4fb11a4343885924e3bca8869204f7)))))))))
(br 148
(br 123
(br 132
(br 101
(k 9 26 0x10b08143ca096ab28e30fa2ca0fa5a9f627ad6835d4d5542058907d2f4595310a296a95866a4a0669024ac6b96a264448410c2be82d50f1062aaa08a2189059514b52e24b4aa9250204872d4548bd594494594a935c5d05aa3e0815ecc18e32d60a4aea1e2f4939331ec2d435c20458ca91752535a2e6a68b186ba862bc3f88f16e1ec498a335a3453d13d5ec96840aba2565ea5e0b22f44955d0ce4acc492d0525149895509442c624204aba164ed0f23e136a18a194221e25d2b087a16b5887a4a29c6b8ab02cac649c6b9430e24cc2592d0d71452f1542cca2821c9e9ae1ec978cd2d459caf14538c20c478870aa284ae87f0fa514ab0b534435c4c9822f4514a197f25e274548aaa7a574328af1564952b11428621d2b454514a188723e4cc959851662ac668611a2284ce89d1121c45b9890a25550112b12b57442d452761364995512b4cc4ac832ca04b4ad430ab8967184ad7f47c514610d749c554fb05d1b11820841e82911235c2ca3892f2d635c449025aa7a25e808404bd15e4ac598265452d450d151942c64c45a97b52c52cb31314cca291f1c650c4193b0e35544f52b494690c11651a4a18af16e08c53aca1644d955284668310933445742bc9d1ecb884ea2a2aa3e85b90222423e3055513b27a28d0f16549c4f49894b66c1fc8106959c558229ae1ae1a48789b16e544b89254fcb516514349450d3d1a224ab891523e9784d97a16e26c5954311227501092a5e4f52b03357b13d4fd4d22a106a198115526623ca68b73565956b15555c5392d42c7500ea9e94226c9393328ab29711a25542a8cd1124ac9784c8ca50539)
(br 91
(k 9 26 0x508c4a724f48f971554988399a23a8491650d44484eb3a272a289c95e6c418e9e90126466805257455554d28d11f62bc26c7d9124bc4c8aa86a1a2a298208147c5153d2f427caa9232824cca28896142bd4d15208f96730a448614e45792d15215547c51aae2aa598a085493e404e31573bc55d310af5345e87d9391394cc8b9411414ecb587da3e2ca3490b0bb20297a9e0a32669693126c59480880a9a4c847d3930a20c4d8972d6404aa84e4255746894d26255d452941a2a69571c62aa8f850a8a23e9d87d97a13eb58a72d48a81d41c4a55549e83a98225a548554a12d42aa2945d5142948097a0a5404990a91012f44ea9a2aa55ca9a8e0d20fe528bd27a9c8aa99a2722244d93d1422742c8bb1552d4968bd2bc2bc2bcbb28e8a8a88bb25a17aa28b3272504282aa96a65c979712022751f50c19c23e5d8d2224344548b329a25c6693e13ec2854a8e3028787b1360ae16a548bb13227c2d43b14a508ab95e0f60f67da8615250c33a6621e14e5d93b23e978638cf15e304668d10f60f6a198514525)
(br 96
(k 9 27 0xb526c9f1a25e4514b52841d54d0ca49c2caaba3e2bc9d84bd4534cb88349521027785a9452643bc8f9575ac1959d033a7a2ccab8ef23e5c4ae89e9765e851d0f2464cc7d8bb13e27aca9315b428a9798908a34cae94d4042bc404bd6143bc8f8af1122d4b68ab93649c698a955442c54c858a2a7a1c4328af146ab83d1a65745494130a1d52b16d0ef2da5058904b554d29972f657cb58d321648c938fb454312348ac96516a3d8652da54c85857a5e09d1d4aaa9a45c5e824c570bb2f5451a551c1c42b96515212c3d8bd28e58c2f517216534918a321c1ac548811de5c4ce9472645345a9315044c4ce9572f228c448598b51464086897a5b42bd7f1328a828457aca47c598bd13227eb194749d4309f0fb2861de5195f16a8f87783da86508408c613e5582cc3e8d22849e9850a2574b897929a548b28973362844d0a115228c4b87d2bc1fc614b89de2a4990a91952842849926c2844488f93269a4a142494bc96d1ae5342a89f1125545d8509665146b45d07549c578176a29425e855c6d10e2f49b08915eb885e8ca0ea3882bc8934539)
(k 9 28 0x12f5ed2528697957624448930e66389795e4e4b68ef2a242c4f88b12e32a6986119e0694942f5452ec1fc4bd450da4ccab9560a92ecd105da4a4e8928b28751a4cd0af17a15e4e88128a224b39852aa4b49ca9a0d21765496621627a205452ba4949d9272da3bc31c53a86156a692d0b512b2725e8ef2bc31d951432ba4f4858ef20225c9692b17ac28528b511224a6791612b404579851062d4495572a4152638aea728f89d05097a14a538929526989284e5252bc4b8a70ca274d70af0af4e4b309295e25e2bcb52ba5b4cd0fb1662f5152641de5d85d95223c4d8d72ae29c2a43f89b09a9282ed252842844bca531c23e929562ca21c494b524e1fc4d9b113a294750c72bc624bd09316a31c174c897a8a84bc9315e27c938bd5344bc5e8968ef294508b533c2bc528404a52f44e8ab16a4c84390110617c539a60af1d4698cf2e2264ae85097a3453915711f13e9293925a30a5e9951434546b8a12cca3))))
(br 107
(br 135
(k 9 24 0xad2d4cb0fe21c2d8bb2723044bd1b30e5e42998b09713524d3b26222c24cfb1231514bd3317f2725983e83496b3044993b0b50fa7249e99616a2943685722a4f4b69462da298b68c216a568a68c119b46d330a6a66988308b551452c9d91614a51434a720ad2d4204c13ec2564c4b999d3264f4cf99731262ca493b6bc5184d9f69785226a21c4587f1de1512624d4778a57245691915e148a923e515252a60af24a4ccb19464d42ed1b0a52b44d4c727a2928c84d93d2324c85687b334494ef13527624d450a30af2642d88115a26a638bb12f5154d0a88ad26450ada15a23e408b11264ec7d8ef11f126a283490e1de4c89299a0d2b6982ca8438534659f61468d8b303f4ac66d330a40a53b2a6a7829e3ecc10a92d4810a931c5782a469264304570992a6284aa9455b42845a8f61d42da5494a2a6304cd0871652643a93309954c2847b071224264499522722b86594618e5289e99e9a82a4a32ec136af93523e24c9c866a8a2ec608c79324dc32cfb0a92be16c9b97928a1553b2c44942a4cb23c4bc658cd28a1544488714a2c43d95a0991a43a8b10cb23c518a5059a965782bd1b54c4384c9332f24989992512697865a3e8c89987b2ae2662cd251163ec334993bc5d)
(k 8 32 0x5a9965b4c12760f62cd431ca49cb592f06e4848d8610da349450b316c498ab25a0fe24c558ef25a2bc368a32422049d1351de4c4a285d16a5d828c8133c3048f0b52da638a70a4aae1c49392b2764849786d0ca2d44f92d15e224518932a42045389316a3ec9696d2b41951f4c12823bc58d2509346432c35119126a285a8923941f46107d29c3bcad0cb0b62b47786d2421fcfb09711950ca293b13e4b4978a715a9382e8658692769299e58a2a044962658ab0cb3945993d2724bc4d99511b1525d9230e5464194a30b133cc28c711907d1d48d88ca6626c9e98225ea2853aca8080ab47c9ca6a266af89f25e2a44d99530a4f50113951447d6524e202918ad16a494409420b117651867a3222c5388d99a2cc248b524a2b4a50658d20fe578ae8fa1d49f9371264ac50896a3e2b42ca80933256284408ad2ba6388c8a1a3e9a8ab8a1a3e39456a4611f2664d5014ec598464c1514938b524a33499))
(br 102
(br 135
(k 9 30 0xcb1024e49285a9622765b85a81b1624b89292f2742d4428d210a162578cf17621c4f8fa12527c5b8af2f25ac508931626085a8b2a4a2c46093b16e4bc1f4cb18e998779192624bc5b9652ce4ac85a2e18228a4095d27a3949a834a2e302958609620ba0ba34a4a112328b28a16741535bcd106545c514b533a3369285a8a213e1025889293a28414cc11a42311c328a116a1545d8429de42c4e85b0d62bc4b8830e624a4387b0b52248c95a19619e2e99511e3942a6aa982214ae8fa08132c5acb29824f49aab214226660ada22e9cb522ae4d423c5d91b15a118778fe29e5b82c42332c3bc5ba6215eb68688ea4ed471322e2304a685ba4a26c514589ca23e2dc6d05d3443024da920ba514a691f4642dc265651d4394465256f44944c94d3bc2656d0b524a274568b106a5b42a9711caaa85792513e2dc6889d1829a89b88724a514a68c716e2b5390f44d44f8cf18e1d4304b725616e3d84990a4bc658bd96a16e2d50b0578ea4d8494c122e2d49795913532c5b96213e32d6d15c32c4c8979361969e9250b355ca489f02dd3132c919530963f865ace21654d371375b4196858859829585b90e29657ca9a3e0ea2c4a292f14252ce314524a5349896d236264ef09b2c65b4af8ef2bc1ac1f4ef4ec24a779452761fc65a8e16332c52d1b2920d66095929a2c45147d1594bc5991f2628cb1e2ca55cb19190a14c44ad2f11b2668085b91f256a285099b2ba59453d1f09f2bc67a4a08e15a3588f4ec4649a92616e3bcb6935166ac89a8b116a2bd4d12b05547c929374e4a5)
(k 9 26 0x2d56528a5545d84d9022244e8a51624d4cea862844f98f1434dc4b4979de2865989b9821552143e95d26a4b44f5452da264b189f25e25e49aae25e1caa791916a8d846ca14c455c4f8c114e6943e9591ca4bc9a9552629585684b9434bc4bcc710a16a25c9395f0e627820c8517c7284b8fe2742045a9660e52ccc10b32c425cb732c494978a08c72da4b49926a62433d652161ec93826c63881215551410f6a388d9622aa1629c91e2cc13947c753020eaa79271664c4b707511e194929451362cc498a13044bc28a309265945fd1f0754c45943da9e1621ec350731661ac588811a6508a28ef49c49cb292f2bc1eca494f4b44b4b2a1656829cad0f615a4b88c96323c2b4b506124c638bf96e12355caf08f16e679762862aa578b19265644bd2b15a2ae3589b0ae082a08ab8f642c38d6516549c204558a715e9892d3951707f1230b147c9893b2dc2dc631330b357cb689b3042dccb02dd43554ca85b9ca5949886d2da8d89699534c214caa3215a6389594925e55c29458a3e4e49d852b42162659315141828f8a528501))
(br 87
(k 9 29 0xb70e20d27d88b10124cbc8a72321528b8b513e26e274d10fb08da2e6892b27a5085d8d15341a25b88f2941a4464cb2924ac9a8d129a678879252ae454a992b31c29458d0f28c1fc5086887f1d44d855c6923254c8d8a316324c7d30416e68868a1e55c4e89b19631c228e51521c46095a1f63441f525125454288cf54445c2cd35063b1292859a5651ca183488624a678a18b33ec4ac8b8cf2a2b683ed0f5342cc530588ba5193727a117494a1aca1669687d8524fb534a392d27a312a1a4206129a598a30a32c4c2851aca0d2b18cf28e2ca9e9af25a2aca1a3606339446d2b0821ec198bb1624844494723e14c4e4958e64f49b8a35044ac52d2523e544bf93d0a628c729214bc1664f4bfa1e1cc6394d15651c3f92d25e10c2989a946544bd96f2868c8a487d336348fb26e4e498a1e51cac887ada544a68a327a0a90a14d4a49852625650f5944d92d2862dcc794125e7189e95511b11b484879372d652c5951923e3988d9460c672851af61f621828d1b2961f49b90f26218c218e52f651c531374d445c8792115a46ca39854ac52d830aaa5e5c43096d302594be89713653410d1719e4649891b2fe4f4b388fa6a26a958fb50c48451d5531e1c49b88514a28c5694316e4bc8d92d27a504b29c680846d8123e4bca196f25a4643ed7b272a9a9e2564bcb282f4688b693238a2a21e5486751565450d790d1524345311375042b52d07123c45865a9e16a28c9693514a2c44f94b3ec55c87849a6a3ec528aa1961ca97a4222a286aa96e1c623c5689f262918ca94146c2aa8d92147c126879594e446c97a7a12b26a878a7a5e28e48cb996715a214c697931e9c94316d48412d1b11b29e968a19211a29e85ba82808ab8ab92f50d25046d535549194324a77a7608aa86aa94129e4b49a94d22e48c0f6bd9ca17a9083a9965ac304ef1314dc9e872a320fa5188aa8e33c3ed3913e47d27)
(br 157
(k 7 25 0x8d8389a2256559451651f667a021a4b72ae274b69371261f65192b43c28caa8a11c62f447a7213922cbb08d90f28c3308f1462282295a16e3ec7192b24233c5693e23e1765b8fb2c433c879322565a8d30fb31ca518245465925)
(k 9 33 0x31c56a0221620c6989328e2429797f2e647cfb1562c4598b296a3bc718569574ac2dc4b50b2ec2e68fa7249455c9282ad1f17a18c991de20c4bcd325a24a408698b2a02508418a115a4b8a092f2d40f66996624a2b8969621651c64bcb72ec264448a12564b50b45c494a18832a626c6789c9f638c5a8e52f227ca39631de2169597348c2b48099528e20c2dd3919e48c5997325a55c55d25101484c495313e22cd109c8ba0ba9796523e55c55d9528e4942dc8f8b3052688e512533d0f0a512f23e23eab96e34c5d8929821a6858a293550c1162ba5094a568274a194a8094d0299822d4778b312e42c458a71a234cc091f19e2ec930a510f47ca311f0693047d02cc54a1e50c509012160d451982394a68ad524125284a196e1744e8499761365694d0a3524608ea9882165e95a4b4418ef13e2ec2f52328e40495880a3e2024485b9a25cd450e524c87971056a8aae96d14556497849946528c12924951904984b1f627c9298233c6887525e604538ad1462dd1505a84d9822da5e85e95931e4b49e96e1f43493142c678a128e50c9c8b1842d6553c2f56d14259c294728cc9672b426cc113f29eb18429065b4a3a86286b58a1a722ca10a2f54f6ac598a29192be274b6a5a1a64bc609470fe778608fa1a60ad50c9b5243bccf0a54c51714321657c6798f0a52be9787d13e5ac9b9390d29084d94715a2c4728c125e4c51523e9388593327e55ca591515221e4ccb725650c9383a9260b51d467040a622dd190c721e2dc830b70b53046388b14e53c5189d23223ce50812b422ccf12b2ac464bd1155b44cc992421ca5345594729638c8c90e21649c689471122149e8e513343c43d2518e26445921232a28599f62c48093923e658568cf1a214a5b88527a264a488b9821de5e92d2321de8a8859961cc8f856a022c51b))))))
(br 125
(br 116
(k 9 31 0x49c3e87f13e2ac4c97309729c1271a4c12742685b11224c5092d19647c5188b8e643c9599e4e45694726e494918e529e45c29d2723e27c498ab0fe274598891465282dca5272494969a616a23c778731561f4448a71962b45b8cf45424a53893a2a6383949f97a3050103bc690fa294538b726c1a46097a588878a54ec31c4c8c117a33c43c5ba0221e8f859a2e24c45c5893b34c45559023d1716654c6926e3bc56a7222e29e6794a08945cc092b15a2f445d2114a3bc5193714e24d43034c56a2ea7a5e31a28c34d210b343c568a517a47d270678d22d46083e97a29c9e8ad4c413a9892b112284a893914a31d252bc4ac448d4a4e0af4ac2dd4b28618ea396d0e528e19c1fcb14fc96896a4e8b845d6528e32cbc94d33a5249696d2b29b8578b518e5685252324ea285a9014c42b45a8a117a294778931629d8a58ad27e2c49389f28e29c4493b28a4952f0524d345c5b8ef42c3bd3d30c2e24f85a92f11e0f62aa9389b0af27c890e52ac59855527274968d206095e449861273042bc9d28a4e44192d0a2175630c320431c31c4f912508af8a113a808808892b44b4aa91f2f445d0b11724c116728bd19620c5686d0fa1ccb105a8fa0694e49d95e2625e88085b9129b89309f51c26c7309b21c2d45785a9422648f8ad2da2f4c743c4ec5e94a0b31fc274b72423044052d0e51b48a9472760b73054524e07f2dca89171de2bc729472428f8608ad202639a604b97a4b4499361cc4794724e1fc698ab07d31c2f4a54cd13)
(br 146
(k 9 26 0x51a6e9d8a914e1f4a494527e1fc524b72ca27457d8116260c16a5792b1a4bf987156304718a2a9263d6345c4eccf0af32c45c9d85b8a126c569450fe1426393d35c4fc1a51719e4d45b9471462d26997b142514a88a3a9632c918a54c42bc6ba5e1ae32d33098a2e778b11423bc2849b15a6198b1731fc9589909b4545484c5491962c44c9824cc284b1860a9230a6598b35c0fa1c4508d644830cb10e22a4a5947147224568a125615d8114731c30ce30831364bca985325638cb98b31121f44f88728e6784c4a1196a284c4af19e2a4a294a1c632aa290a8788798713a4ec9f8af47c31c9990f2a650c5952f09d2d42a443d1f30447cb10b316e0fa5494318e21ccb0a10694ccd70c11962949893d28a214bf96528248ca98d358c3048f94316e30cef10f1534bcaf0c728a64d3b11f45c16287833a3e21ea396314745ca19514e40a943d47455130cf16a4cc638349824f4518a385ec4e90f224b714629c5987d15331c54c7307f19e2dc8707b16e9ea3e2561ca1f467a3e9785584f95238c4e89c90f2dc4b8a72a213f47c5a93333ca189da5eb289b0c730c304638b706934c1d48707d26c2e8a508a16e408699661de6193b13f0a731d4304e96e5494213a624d705390f30c5b91f0fa6144d8a114a454a884bcc314e47c52a7e34c548d710f16e4fc6989b07b2a4cf11f21e638a885a8ea174528e54e4af0594538fe13e6b87b25eaf89e94b18e27c298af10e5b89f9232765ec1fd2f14661863b120fa30c439631ae2968faa20d74bd4332d09)
(br 151
(br 114
(k 8 28 0x27a4049f93b296065952878ab5cc2255309313a4783f962226a886ba6611ea1893a2e5042c4bd11753c5186b93b29e1fc4f86587b2a624c3f8b52bc5187d28e8484f431a1223cb70c114f2252b13138c2125794e2b235d2109ea264251f0b723e858408b12b4214958e31462c44e8b50fe224a50b71132b45888914e6982b57b27a27a2195d1092dcca89f2aa4dcac8939c62ced5818a5633a62caf9a9272554a293135eb988ba4251c5152d27607b2644b88b91e4ec4f92d12654cae94528e42d1312735c256579465244f4a192d22635ca290b40442c51d2716e126568a3a8a24e3d9530934ec5451310b2925bd5f0a8b2a35d2b43cc3)
(k 9 29 0x98a7e5c4518a527229a499512864cc2dc4b8a71465c4b49332ba84857ca197116e5a9331a4d48aeb3a16a29a1425b857a7ab99331262e6698899de5459504dd0f1a659c9e8d2a12aea7627a674bd0ae8b743ca5a2e2128089d94322642869a5a53c2f44ecb549c53c96a4218257c9e93b242544a7a9212125acaa3e1956acc791f27a6749690142c4fc4fd732f659c54537292634528a329653c53d330252d4304b11a628657c675732964fca99870855e4574849ae31acc843d0959c6658b1313449b899a9e2124c5011272ce4fd911275254d0a8a1e424a7949564b88b39372ba9c844c498bd424b48a917b404409952626a44e8850e625cae8a30c322635c38d2716e2f64ec6b9095740cecc8935350f10150c43cad09fa1e858caae234d3d0cea72634bf90147c1ae4050910142c9f851a7a21693842ab215e349174b56504d96e19c618bd2864f4568898ad42c718cf14e4c414a84a3e226398b290b49ca4856a422129f8b39392e22d4a792d23e4c46094945c1025a8849422a430cad132276528d109b2f427ce310933d0f04ba1e42c698b999e27e539470c147c9094b4ac5e4779432424b45b92714e45c529ae1522b4214b714a30ca491f2424b5015141ae61d1315e5448094524222e34d4b069a264f838d1729c5244b9de2ce45ca1a4e3425a53b0cb4c414a2bcd347c304b887316a4cc5e8d118617aae8e31262269d94928654c958a7242c986198928c1865b8b3a4e146c585ba9e1868985e9172965fc4e94f63c2f4b10d12d498893a9212e7789314f47c8092b196858b98989ae59c579510af52c595271511829995306ba6225d2b0972162bd5909395e5949896e0ba344448ad2ba25c9b9672164cc5e9961825bc4cd5124e8986197314aa386b9512964cd3b43d55))
(br 161
(k 9 27 0x17a2c4304d72bc5386b9de15e4785e87e21c2a69b9592dc564a29320ad4c442b022923bc918c71325657319e8a863a8e1824994f0b72844fc3f2be53c9f98e27e118d11de27e69853cb714e33a6195e17f4fc5b8a116258c2f8ef49c15eb28e51fc20ccf28e14b1fc33d635cc30c9302184d9425b9ae524564988a593f24e578a29ae24e6fd4909b126718cf94f5cc30d6311551cc145c514a78b6a4e9682845ec6b95e51c5552719e142a2834c9914222c678b528a498b29821aea7a2e4f496a720c74fc3597f044a4e3f8d12f623c9b96f16e24c6793112751cc194b2be22a9993d0d753ccb016e4b959454af95e48c278b114223ca288312622c5294f1de33d3b1632f661c65857aa2604605211ae15c57d332de24c2dcef0c74ec3bd3d13351c23c638af32e24c3f8d11de8a86b89b98e968aa83f97b2aa28a9c99f0be58c1fd331830ae59d6f5945e8c125a13c7794749d130b68a493b544b497b2ce4cca58a8a6258caf87115f594ac82f98e15e2b80f4c323c224a3a8215e4d8b70b72b232c63b028a89694a53ca300fd450ea5549587d33a5fca484f26e56445d312266389b94f2dc7787f0ef28c294cf12632d0b072843939165132bd95e33677a4e23c61cc0a464cc5e8aa92751c4cca3ae616719b65cac89716e2f62a4639ca938a694f12eb79632965c410d3314e23c5e9961652a256435d2732cbf9712c62942b843a724cc77a7e0a74fc69889a9ea989f9a728e2f52b0ef1ca53caa8b742c4fc959332161ae658aa9de2dc89abe22651c9992616357c939654ed09)
(br 138
(k 0 0 0x0)
(br 156
(br 132
(k 8 29 0x17b54cbe8d714e22d730f65c4b694113e624a892733a23c698e505b95f28e4fc6194aae81acc2ae61867288f33a2948f95e1ca127534a5833a7e142478d34f43295d08923e52aca21e1ca638cf1429d86889d8c2a3e394998c2a1e5284492731c3449b14e15d1464ec53a3e478d75542945a8cf24c2946186d2da554a39711ae3452d03487b27a24cb50aa30c5557301d574b894f1a26584c8349120da9e8369425b44054d089174969712ba09f5545509924ca382a9ae1a62d4653042d40c4ae8590da5b8a718614aa38369825b432c6509917457cd709326c34cd1514514ef)
(k 9 31 0x1865796d0b14b46884494215e26a58a9e13f2fea78d32ca30d731261668f833a561cb32ca398916623c618d31a25c49695d1890b89a658c4294a2bc9e95913d49c0fe68a9a4b4b70c7065aaa4b45594d28e565271062cc4f8429367284caa22aa7782c4995b430a1b55511f5749d8ae9422ba169bd29a4b42c55930445c9344c06194a32c428b519e194af2dc6899d1ca4d47192b2ba15e6247792b27e52caf8ab26a8f89b14e11f2dcae9424f4b6893276909213943d27e54ca096d2ba2849693b0e50cc4d8710ea27c44cd7156114a50c338c498b31a232c22cb11822d4ad045dab2e644889a42554af8ef27624c958a719e08996ea79592ca5cc4994710e4d4778a72464acaf93b19e32c60a3e166a5a8a0a547c2bc959861ca344a994744c44c578ad1626985299e4fc9988985295e6b857a761621732dcaa9332949fa4215e29c5696527e5549193b0da35c598c326626cae8d124213660ada226658b288995e28e4acc30a148425653ca398e47ca508514a688cf2664fc2dd3b11f32d594044dc5ec69a3e51824e30c691263455529651c9f87503498618624c8faf62c49097130a2da4f51328e3bd59057aaa284ce96722e47c9394753ca882c5851325944da9a4ec4fd5d0bd98633c4484198e51d3509b0c11a54513b26e26c89833c9931c730af0b71451366396a344870b11420991423496a514d71c90c30b4a315a13231c4ec44c8095e5b9331660ba404a316224e718930e308944c418930fe2cccd8b147c4dccf0a126c53d3f2950f))
(br 91
(k 8 23 0x9894553c28caf2a234c9387197a21ca0858d4515e5cd171812622bca09962b261830465a1e49c5ea8e87aba659533163bc429212b249c699652665045e8e328aa58b2ace24e294578d31c621c61959316404a99672be505370c30c31ae2d92128a51c4f9832a628c99a5a29e49ce08a33225eca99672f233c9993d13e3bc98a4613643ca59212a2654c393d2d26acc588705e8e55952708797aa285e8c318e52c5093727a4042a95119eb38c0860a6259caaac618665849ccb564304ef0aa8e32464cca990135e58c9f4b50b02aa4e564a892d12751498893a4643c5ec989812a29b9731de08618693abe2c621e63aa622e49d4715d10128496a6618e43ca38c12f51310f10e294224af0f61c6a09731554b48094516335c678ef16325a89842d4f57435c43d4f54c28ca0a461421de6b92d4cc2945552d51c182878cf1de14a809472f509)
(k 9 33 0x509c628cbd1734242d46b0e34b4598598fe2ac26c9f12d44c4b49d1553bc21489099071a1e3a92b24644c8b95f13e578579470af45c4b8d324c1328793f1ca226b693125a21e849454046549889b1de544b69452ba0ea728879026b83a8991020523e96d216126449652c409d2bd2716238c4994706b95e2c40f46b1268b88b8674fc0d66387513a224588d715e24ca391e15ea889999510a514ef0988bd4dc30d3f13d1424b52729e24c77a1614542c2151313a24c589472a23bd8112728c4c429440a8a5444c4af11718e9385292e2cc514ef09335cc7857b3a165204c116210114c5088711e26428c579263bc4b8751625ea1e56825cd711e17c999021ccc0a1e2aca284e8ea27a448a78fa4b4578872464fcac81ec710d70b549c1fcaf3124c9451822da509312ba15628ce49591662164b89f20453c9fae6345090d71ca524aa9312da23c598871a22d4578ba0fe4984f93154421e24cc310e48d4709e8ad43c578892b29b8858448b549c9b9492b25b4988af31c42c42d272b29083e89915e31d010af14730c5988928a21c558d12464853516d07f2da6b96221231c8997a6584c4a78fe42ca39370ab4d4cf))))))))
(br 128
(br 82
(br 166
(k 9 22 0x1361c8891562b446cc32562cc5884b4bb12d31c59a6a17631c31d2111425c919172361766b93133c2363e95216e4e85d8c7186b288591b28c4bc45c3096e2b44e8a32364282b4a125a2dccd08b90a12e6693713a28c458ab18633c848eb34431c618a9176334678b139455c4e4c3232484508cf1d21d24bc55a2e1065d85d96661433d1b0d72c4166618a34d431c6ba5a2322c4cd117232568679a249a7e6149a95719e29e9186b16659c9c92d1214ac988a78c29ae33c958eb46c50c59a121665189f88da127189fa6e22e4ac9b92f1464d4908359ae728908a926a2dd0f09c8d71d29083f9a2176728ad33a1692dca91855b4a19190e54b5132bc26451b4a394459391462dc9b0e538c394519862cc3945091e2362dc310821ca11e518e20725584bd0f0e2104718b70ca5489a83295215272a620a94c4cf11310f38c569351660f4af0c307145c194993a40e28d92127e4dc9a90b1d622c4bd2d31a33cd10a9a262466193f464bd)
(br 150
(k 7 23 0x619211365cc6888f296a18eb29e0b744d230eb27c31d3915e13e519470b72266b89b9c624635d3311f2fc58c849532e20c72a45d8c31422b45e89b085132a98d144c9f885a429788f96726623eab99931e1d64cd5313335c35d851554851b18e9786130a5c4bc95f0ae21c4584ca362266b9232824fc31d1f26a48425e89a16176a28a70292c4e512112128c2d91913631c9a90926e2da8584ca8a4e4cf)
(br 154
(k 7 20 0x5ba2e28a678d70b747c45c7b13148c9d8d2b1217e47ceb15218645c9918e25619c2a94723e54c9993b27e48d3914b24618445c9919e5fcaf14f0c31ae7487b1661d25f9312767288593a21651833d632624ec579c623e42d1908b13f31c128bb12e22e5496315e1544e8e50fa4cd0f)
(k 9 27 0x9784197e3a453d0b13126c718ad15f44c2653b09b4dc9c8918429c630c55d3b0bf57c20d532b24dc6b84295a29c1d4b113613653ce92725b82f517117264668cf10a4dc2b51f1d228c2f50b0a72ec2dcc31594e4174d727629e8986688923e35c618a746d430c309b57c1629d89c95f45c4851323e5b8429135c44244c86a136b68998992a44cd5309ca1e42ca310904287295e2f5172dc9d88b8b747c2157110b28d4309ba7243c44d172624847591f0c7242344859472622ec9d91f22c2287d08f96e285091744c97a5c42bd5713a1049087d0992142bc879622862d29c91265c2bcbf2da2865485b9a213250ce31130b74e4eb10f28c22e5b872a2616e878e216e85ad627230c999972824dc4cd4f1c628c53844d5f45c44c98a1647c21e42ca952c5a489a8621e47c85a42978614389120a3896579a21524983886a42c508991c6066a664ecb7214344bd0851862164c8d115e2ec1cc19c34909132228e5242224a915f4e45897e29e4ecb895328647c6b8b111628c2fc410d71f45085f91217e59844a4216e6688f8bd1262ccd11751b03f933282449571062cc498449420fe5f90b0a126c4281348b25e0dc5993717654c508c30af2fc22c5d1465e86185f95e2145d8e217a1366b88517e4c8999572e64ec5088b14f2ec453a5551211132dcce8671320c46884fd1f2a431c678bf2424c4b994723e1f445cb73949d88ba6618e958eb0e518e2ec5490b30a59c9892b2da30e45a1e4c8851c633ca792b1123ac2290b0c229c668c303f9262a45b9ca15258872a3e2ec2dcad06727e68842a421a29c84ad212852f12127658c9792b226504599330fa30c4c85d8893944d8bf0c325c429d20691124c8b88c225c9d86510b30c3e8b3176614688a1425450b70e516b46cbd93725e1ca538a5a2eb288795e51cc288ba7e34446d9511b5f4395592da4cd19))))
(br 94
(br 132
(k 7 31 0x25a548b3a7a4e42654316d534264c12622dc23e50d3914d17460869284ce81360e96eb293933a348c729a21c20c3511e1042686d12630c518bb1562cc538bf15e0fe0f48f9731062ac518930c229c3682e90e674a68c32562cc208bf164ae85493d25e1fc650ea728af8a91f468855)
(br 172
(k 8 21 0x50d530991a49f9570f64bc9994d2ba30c5883a8fa18e9a88787f26a34c8c9431d64849f92e23e538cf08c8c130c6987110e2cca789b1566145b8cf10a8b853a620c330432c4f4e91460d48f8c108a08b1547f14e0f45b98d1a6aa9351325082c50f1362cca793114e4fc5f8cf16e728215130b7232729852da4fc9893514e3ac518cf256085264588650e24c43e89ca6a29d4f13b28648c748b32624ac538c34f41654e5131d62ca9f8b30fa29c8f94b1551a25b5210eb4d58709925e30c698b708f3046896d12b12c389351661f46793145caf)
(k 9 29 0x15515538c6910f1551a49ba26428350ea26ed497d08faaa43ca69d610f18e44c5689915e5049bb0a34467a7a4ec978b11425746181905a214548e90c24e4aa8c1282458a7162574129171a22641c4a184d98b16747c87ada23c7492f22e328209170ea618a111323e23eb690f0c753c5d84c9d63022ec4388a27a558879812d24b84d8eb23e3a55d10b23e26c8c92f2c65b47194e5548b8c309b93245c9c8478ea50c6592f1d2554b10a70e2508d208522c6191728225a4c86a10a0d2214539320ca9687493d5040bcb115a10a29c410991141a8751a228461889aaa45c6a4c48a3182674b383522e344748ad1862855d0142a461d8153419e9694d0461045691f1815741949b0b20d4194eb1d230caa8349620caca0ad574348eb1a65b4a18e915219ea6854b1a034128af4c42264293b15e4c47d0bf15e0ca29ceb0c143c304a90af2dc2fd810a71d4304a109732d350499662843683d0ca1d4578a728222c46c610554a128245d6d27633c328490b2184989d214e5883e850a621948f0af22e29c988c319e4bc758d20a71a458b522625b850822c6187d31c9eaaa2aad293923632c328751662dc2158507d6a4678e222613638b020e2568aa15e2824c83e89b14629c5f9861329d8248ea15e428591a62dc30814f43c9b286578751762ac9a8d32760fe8c8aa96e348608a7aba988aaa422322644d8d329a226a1857a6248c2bcbb27232c2bcb71463883e889b524b4698b72ba28c53a3e2262ad1b03ea622ae4d88b17e5344bccb26629c4289911360443cb70cb4ec5188707d46ca90a316685857898a263526195a08b3a442c4d8e926ad48ab17620c1d4970af1323280508f06423c550ce33c9d89316629c1685d0da28c568a92c4e5)))
(br 88
(k 9 32 0xea7211329e4dccaaba4483a8d3304196ae88a60430ce901e9a64c84e4754b445c44a9a1362084495a182525430af2842e833465276286968da0d3264a1ab227ab684ec4c89d91f1d465aba534cc9431422b42e96e2ba1a85b99a3a89798635c9993b04a5740626698229aa79410312428b83352156430d6d07522e2bc27c891f4117175331166149e94f18657404989092508574492421a80c4c127443c4f8af25e47c4595919a5b4a682904a4841545d092092508350745382ba46cc8989334bc941332614552b29c82e9d211f1ae6696d2821f4878971b434c3693221630432c8d93b22635c750691f4564991a6228574990ba0456544586315e608cb2725faaa12d46ca192f29a8c84c8cb25e50c3984ca5a5044987f06a1748b96d29a224369520e330c1d26192e4fc4f93b25a28e758878aba265f88bada1d65383e8a74642a5430ad34c0faa38a72861166691747c1571950f22e4d81949091f224459852320d44c8399172a4b719e0fe2a49d92f09950c2245b0cd2844cd2d13f32c45d2114d1968c8224652dcd751424c658d3116604b69591422cc9b90b29e25c35cb713e2fc30d390c14ac45d4325a2468f83e99e1ae51828d0f2da47cc399529e57887825d4f32a579c60cf45ca79d20cb0ea6b89305d1545ad3326e5b42bd2b0c634c43d1924222c919431d29d8608449ae2fc264e90aa534598bb0579823e9330b730ceb4d444c35c26a3f986878a911b14ca79410c32fc6986b99a26e8589993e21e458cf11347c2264b8d717e21e4d85f8fe17eac94f0ea33d1709912e23cac88b11f3342a89b2dc3343a95929e22e6b94e28629a8b92b1a62b24d86997e2a42dc2992b1464845f93a47c4e5550c315430ce32821122fc7192121e458878bf4d4264a72bc1d48d8369324cc53853a3e42ca28ad4b4e5)
(br 52
(br 96
(k 9 24 0x6d2aa2a4ca96d30a25e21e3ad654f42a41d55d29ec482755510a2293313321e4f8508d312f2dc579430242ba458992264cd0b1651fc658bf57cca80e96e50c4d90b0ba2749796d1528488588d90a5252d00e89f1d4858d30fe2ec188af13a1145992b136618bf8ca8455742e8ae8ea0c457861a9215d2dca48bb15e4ac5989b45c328aa0a106522c55d1707c5a53309f2644d8cd0a92145a58510f5245a4c30188ca174428ab224284c29492d6424ae82ea569ea8a0ab93930ccaa1e17e8b91f2463ad350fa0625542c60c5552dc5252f0ba1b49587d2da08a5254509d1c42cc959a62be3ac578b761430c229d215e33e6690a2fa5244285d2ca4d84d89716e2bd430991943ac5550925a4f49188b15e28ab28aaa2e5742151b2fa6146b95213943c1f4eb1ae42c2bce911750cca8bf1c621e9ea6a258cd8aa89f31a27aca8e92ae2dd71085614424970b325a228aab5a12e554ababa2aaa485b98612442d330a123e55c6193b2921945510f1f40ba8794f05d51c57d2f10947c5955d12f21eca8d327216ea19855143ac4dcc34d5530458a28fa5486509a1543693310a0fabd94321631c2651726a1ae5b87504ccd7236548e34ec22cc310f22426cab09915953c6191725650c4d54b2726a45653d25a4c4af0b31125949e8d71865744f945334e5)
(k 9 32 0x5f88a08a5987d11226c3893b0a76543954310b4b4ae8ab07297e26c459a609921665afa2ec50cd710f16645c6b8d31362fc229862842aa8d8cb0bb11422eaa9a62a82ece51949d021e4faae22c5594714e21ca193a13e74a6a1862ecbe98518e33c268b309b32c5386d01150b1a6e29ad136224638cf05faaaca8c33a45f47d0e51941152d032c7f1a62fc9d2645591e26a1f48d89213e4d53909a8aa2e823c9e93f26e21c8b9310ca0e25f89b13b3a44edad2862bc4489d8329312866591f0c229c8b8eb4d45083a484825b3a27cb495355427a38b2e6243291f154554a193322e44c5f8e927647c908a7136284398890aa97874a5a1ca4293a1245545d2725b84c9350979d643c899d226c5ba8a59410f27eca91f12620c6388b28618e6593319e428a722e05d2fc5d94318e33c9e89b53c3e896b0235c9890905a57410446cae8aea1e52c84a7a6342dd2d11b34c4bcc71760d88ca2846ba7a4bc9898932c32a87aaa10916e214652da554251132128b84cb3a16e1749689a1b5652fa16b1ae658eb0eb50d3508488b0a66594925a2369d84522619447c7b15624c26647976196604af0992cc35c83065aaa2ac7d065aca2fc96a5e1ae17445d1312f42495935292ca81c48f0a1a121ec5593332c8b8388ca17e578b310619e4d47d4c413e6591b1ae1ae5b89912444c5b847a124385b8cb21455c9b3942d608a9791725a19ca188b2645b83990a26c4383e8993945385f9d64c43acb30979322dca199e23e698bb26aa29520428658f623c188592660e24d86526a2fc8b85f91755c9d09d34c298612dc30c9a90909f2843088b2bc5596514e1960b2aa85baba1b4418ca97e17e4586115617e42857aca4644d88d9a615e32d3526434c9a86d2129c89a8e51f40da69912085a122bc3d03e23cd2897057a723089a9a62a62dd4306d4bc1c49ea5a12e2a98e1247508594332a594699422dccd))
(br 76
(k 9 36 0x689350e21b5652aa1d606d4d4664a925a46ca695d5944d5810af1c4ce85109218435ca132a0bf3aca68cb15e3a857a260c34d55512d1742d10a15210a3acb71c61fc5388f9a626c214930152cc304cb18e33c8b827ca935c304450c212f1d635c6795224c4488310b1524e5350458c135c9a9960ca4d8ba10a508b28c130c28426c548bf55c9d8509864b42854315610b21422a5e33c304d11a625c3aca7016aae50cb30c70641fce91b5450cb0bf1ae2a45b98504a6041e8930a22bc228711121691300a2149d09b08b16e5049787b14e2ac6392d35c618af08f1d4c091b10a274e502285d394114af2fa5b4ae94d0c754c42c9d1a212c214eb19d30c3aca30ca14e3a86390f08742c8ba6a25a45c57a3621e2bc8d99522e28d811811366781b4450631466549789f1d48d885136508858c33a47d05b8a6b3a2244188f13e28c538871160b4e532cd28751176049d8bf274b886d01949d394c08731124991f2720b715633c698c70be4e44d9ca4f4eaaba654b6861a5a16e608358cf21634c8b89f14e47c229910c14b43f89318631c559ad2aa1463a8b759411472ab21525547d032ce52a45d0658229ae47ca9039952978d316650c1147d272674728c316e24d4504f4aa99516e27d5d0711149587d15e2242c80e9856947513633ca142417e30c31ccb1364fd451134b45089d0ea2bcad)
(k 8 30 0x1964bc11e9e92b30c4d82c8c620c4c45185b80e9a628c638c325e8486d10915e35cca90b33a4ac699851642625ba6a262425330cb04b82caaa3891b2120b29c96e4ac552842bc9a95d1ca3e8155390e44cc5d0638cb1c64aca12ac32c5090a19630c578d729c8c8428a12b424861830d093944d83d1564d4278451a6214248c71446545689ca12604b288b1ca104890ae8da66822eb295d2326a43895a1862c9350fa2ac8488934415a6591b25a34c4d87b2161444292f2aa4641c85d0924e4b28892fc6b8b713e4cc8990f22e57c2a90b1424498519619528c659590727348b93121261409109074334af06e11630d350392ba2282dcaf1d643c3190b1a624c9a9a22ca224ab1854b45f8ca9852148c82326694326a449ca22e47c0e9130e24642a95d2b418c5091908a4242a8710fe4b47d0a1274c1))))))
(br 135
(br 137
(br 88
(k 9 25 0x196358c108f22c2f5330971fc2843f13732c25d8926c32c270bd57c4bc2bc972d411c334cb51c51c9308f0971fc2d8af15a618ab96618232c458b31362b447845a6e4f86585784c99a19a6596527c9e8bd16525c2ccc314548418cad49c15c4f88915125c599760408b51061f42d8e927457d511ca3f91b04e69c494af0af15c978ad2766b84d91f09b1865783e89b16a2bccb26e19651c9988127a9393b12e338bc897822cc11324daf62f6c28d4b3a29432c41052912515390971ae49d9123613a63cb189f14a2ccbc86912e928ad2fc4f44c89788fa4abc8a529e4cc44852916182a685789e8d28d8b51260fa28a4c9270414549988b1121165a9963225e9522b22e25443386129e4c8aca9a25e9e88b30a16a2a865a8a17a1ae6093b1962bce90af17a11e658ea1362f46595a1535943ea3629a66824d4d2942a42a59514a514aea4a8c89986088f0e92852507d1ec284bd0a90fa5783e92626c4f4b30579825f8608ce1822f4509860c24b88fa4e0b60c24b86713a568a38c118f49c338bf22c45430d251ae25c4592717a5647493277830c9e81f1a4294610cd49432cb508b13a8f8ac8cb0ea1a89d89d29a454929de1160c4a29153324c92712f13a58c4b8eb1362fc56aa60d72d4ac8c113a2944c9520d219a4c91518625c4189b2c6368454312bc1362953926e4ec1a8610522b4ce84da7a55c4e94d22a908ac8c3284b7)
(br 52
(br 146
(k 7 26 0x153155077982a289d47cc085dafe65c2245f8c247cc10e21d4718b317e2148d89d2c655c66a9e2c69589b0a14bc1f5330a285d5a4cb0d71522fce52f628e8c899aca2bc142ab8ab8d4aba5c55f0af182a98ab9522ae4285bb022f6ca86592f58c6684ba8a2bea38a295d2ae778d59361de718718cd4653d15d1de9881b4890312948f85919a6c4228b506738d39)
(k 9 23 0x37e624b39312f62aab98b6aba336c783ab3a28eaf86255d47c24e7298f0ea24c3f9892322dcae99930ab2857d4556463c4fa5614728aaa97f23ea782749f2322dd3b0a10b551461165484b485baa61844c92e18247c490af6045147d2ce1524ece50e50934259d15928a212959672ca988394b498258cac9912ca604a396d2ce2a65953d61c554b28610fa5a4555272da9b9373049d86124251cb3872ae26042dd7d2b2644b69532cab58618bd2fe35cb29690c239426d372761ca47a2a0c253c7292713a5a4bd9151310ae1c66198f2b26b5370c357c13a54a762daa38604d0af668ca79214f4cb1891324241c59d1364545ec931de54cb68bb575570a51321362842a8710ba23c2d527196242574a519a4485097a055224c106396e304668a12b226c750893bc142aa8c730a0872f49b14a32c478528ae51c4f9c62a63bc9300bc892dc508b52ed3909e9362b259d5f28a4e4ce895967624a38d19952d2aa93308928a938af8a954c49c7297b1732a45f85aa7a2f42ce939c628a959372642a4668ac96a4cd190b515f0994649314213a5485aa2a11e9d8bd17617624aba2ba13a0bc7f26e5ac9d9533a6272a389e9536ac2d48497613ab194514515c9996e9784c85a4529522765ccb76242a4e50b730c4ed2f0549cacb8aaafa0c4ad29daca4ac5553305da76bf85b8c21ca51d190a5089624d685525666c3d98510a77865a622ae2329783da9e232a985b9863bcaa8a14f42dca996d2be27a778e53043125ba728d8b289328a1325b8b314a28a5e822d452ec35c184515532ec4f8c713632c59aba24e2651515d09b0fe4ac8c98928a21435c4b8b725e44857a3e6585b982312438ae94a1964989393e232455530e52ca0624989f29e47c9398e2ba12e5b976166264bd2d4e9))
(br 94
(k 8 25 0x25c9d91921cc331e12eaf8e914232c4787b1534541fca9a5e2a62327288ca2a4f424d5f142a384785f8fe53c9e95215a515270934cc4cc498af15c0a92fc3097f1422cccd96527a3f9391d22ae6596724e8f8658e925e15c579360a910a25c93182454ef0b54dc15226c848af4bc419392da22c1d4c3099184568509d247c9398e28e0a51ec3992106620c5989eaa6534978fe3ac4d9332dc23c2dca10a52b4619570712bc778d10fa1de3ac548b715e6085288f0b714ce903eaaa2b43bca516a1525ba361061d2778c210e2b4b32ec4bc458631061cc2b85752f23c4bd6504732c3d8bb04d8cb31c979512841366395a2328d845947072a8e478b50e631ca90c11362a44c8fe1522b45084f1762045f8cb25e09c3da6e15e15a549470fa30446d1924e1846bc298bf54c3047b1a24385486091e10e5691b3bce3)
(br 82
(k 9 26 0x26e2bc1c654a4a4242a49b29a4e4458bf15e9785713e17e8492b2da22c4853924a6386690213620c35925093214b50ef15e484a1097aa24dcaf96d2329d8a39570c62b4418ef0d64c4b289792e59c458a10ce8d82664495d26249cbf126152a294d1274e44f8a11163f84c8711ca25e5495f24e26cb695d0bf24ca687b27459818c388ef24e13c9916627c4488114222c394c708912656850a4a09895a7291b2bc25e4ad511de5153b0c717e2bd390ad484c309313a2a42d88b050a5ea687f15e272668b524a46cd709928a18625c5f8cd13a928b32622b4d115d0931fcd598f33a5142e8a92e25ec2b5192760f64086b9de16cbb0af0f62d49982908930c274990c2204988d128a2cc5095d2dc2e25085d827aba19c3184d0ae274929712241a85d90216c598851ca264e912517b16e2493b26e5749c8ad1261cf494bb0549215751b0d708a66866ace49c2d4668bf26e49c848b727cb6854cbb24e334338b75541a25f89311632e5b8ae0fe1522d51b1f413a448af15a7483390919a2748d8af2624dd9b1ca31d1f)
(br 58
(k 9 27 0x9717647c45b0226c8491b2320e247926204288b7132176674b892110e38c8f8935643e85b9d62ae1025697e16e6385b99a025199274568b255c565210c23344595e06696e604c318e1845689921446c658af0fa0aa56b0a1322dc614ad2245944e8ad3440aa508bb15a2fcc2a720490494c4448992121f4224af08928555232344c111f0ef2bc274b711e16e4d81c8bb3362dca10658ce568e30a113e18c388cb12e26c5f96510a2b4891b3142c083e8af26432d194940810e2978cb2b44c4c10cb4cc164608fa28e928a890a10a2bd590ac95e4c889151196c0a2a18627a59467559029274a89310b21844c48a8c727a2647117e5788113646ce50a10971fc938c103f2fc27c930bf4644d93b11f1764546696e15a1a24e8e31261128a84513d3044c83e9ca5785ec2fce50fa19c3989b274718729122baa8866a3224e4f58514724c49cc70ab9ca6b8bdb122aab391506ba5e95817c9713624c3e899184cb0af214b5)
(br 76
(k 9 27 0x13a2bcb6847d1f25e5b49393a4cd090bf5146386b89d5bc514d10ba28a56aca13a5b5470848bf594998731a230474b2a21223ea9b02182055150cb15e25c398251a216c9789f2fa274310c315e3446094d1caac8168af0651cd9d03d93a674a686b0af30c608b323226c688c728a3e832c3913a26c5b8ef1d6114cd0ad16a2dca10c79711ca448b316a2a41e84497e22ca290a1520b63e87311e30c5b8b506098647c8d85f8c3494748b70e52d49c8d12bc4b8394af35c1cc5c4bd95e12e5f84e9ae28a16a8496e2ca3083e89395e429960e5554928832ca26ca28972de3ac424b5334182228730c61c44247b0da508fe0af30c749391061c46b8514a932c32cc10712cc508b508b1061f49c8a11826388c8ad2fc2bc0e65a98e4d8ef24c33a8c865952344418ad1422a64bc9b0c318247819a4998eb2822caf2a26048f95715a116b68a94dc2a65492e2ce106a9a4e19a454ef0ef24e3d84bcaf23647c4589311e28a338fe0af344a287b13649431cad152438508b515a2143f86727c25c5784795a1865a89f2fce3)
(k 9 27 0x16e5444246187f19a4e87d0d6508d106693a429a253c849331d21ac2693d24a2dc4598529a26c3f9453041ec4288f16e33460a3628a214ad060a7619cae98524a61cb191b29a2dc45965136134668ca10a7285b85b9761f45f8ad11b2a4c082ed1b3625ad3b24e3948c8c122a5a8428c21154bc1694d2364945a82d9d216a5b83f8f6194890c115a7184e8848568b330cc10e52a4394610ad22c3951b02b9763287d0c12d42d42751b19a3bc4d8bf0c12a49d8620ce46d811452842ae60a2a029304548ad2364283e88b3a4930b70b72a40624f982182594e316d28a568568c116e4e854d3d2ae16e9d96728e8d835c7f24c59d270ad16e74a3e2b25143399b09293a5a89313e24e12661966112328274b31424944d8d116e428bf05524e4f4624b523219430b5a28a2d45d06093e8f8509c612e2dc4fb0a12e0c35742e94519a5b8c71c62125f8651265c5650630e24242e9590d631c1687d13623c6688539424c4e8650675b419c9f10a3344d8c72b40fa978bf0609262284996a2cc5b86b8fe2741f49b10a21249c9f2a4cb)))))))
(br 189
(br 116
(k 8 24 0x19672a761cc418b30fe3bc93851d4f29205abcaaa10e85849d4f5342dd5d0a54c44bc9b24610a49d3313129e574998a12da308939336144ec4c4bb16231c4298515e304938fa17a47c6094927a24e58c918b30fe4387d12617a26d3113b1534f4aa8b71365345995e2762fcbb16321624c4b9332622f4cb09b29e49cc72d42d62047793b1329389326e8a85f931266295250c189d96e398b31320bb1ccb117a1fc4b85988b42c3bd470c124c26c5f8732fe27c3f89732e23cdd98323eb5859a4e166318599832e6418aba467585f8af10a2844395724a2624d8779d653d17)
(br 146
(k 8 26 0x2921f5532b4c727c579472be21c9789d16e29ea991558c1f58f26c752bc3484f9966044e95f1de2dc3f8bb25e51d571335943bc4cc9b1865085255316351cc096525ec5854d730b19c6ab98f2ca5285a5536142dd1f0af13739455d8352c0c32bc408cb274638e309d2b41d4409821828a8bb0c12853102b93e1ec66c9d2ca4bc4b8598fe4cc638891632c44c4d127a264438bb16954ca916345c11e8f8a93022b4608b11322cc4293d2a6918b286685f96e3051f28e13d47c892d614b2bce325e16e2fcc31762ae18222860a3e182a385b9864bd5309ca3e6396309f2ca59c598c74cc2a45b8612661cab9872ac617eb49968486187f3062d64b8a123e4bc55d231bf15747c8714f45c2fc6b17323e2fc9896b29e4bd470299533bc5f92f2ec296618c5aa66ec3186b36668c4d91f4dc4dcb3085454eb)
(br 151
(k 7 19 0x16e25ccb0e64dc2944f97e6196317a5fc7296f19e9d8b992615932d4d13715d4c4a497d24e62d4b09eafe4c46097d29a2d4c59d62c615a65865a322141f59514b5ccac89324e8a832e8a9654c452d3734a4f49b07597e14a9d8cd14249c8494d54c26258cc31b34dc8aace64c32d33)
(br 156
(k 7 23 0x16ab9aa630c428ad1620a5932848cd6a4aca7a2a627c8b94713247caf9d629454ce30e353453d271555ac53d331335b438d2327618627a53caaa12ae84dceb2b233ca994f5443acb98cd24e53c91a6a0e313e132588c32a64f5552ba194ef)
(br 171
(k 9 28 0x2cc4b9962bce527e5b4ac95109bad6b181ccb1a6e9d82b93b4243f80ae3f83492e14c5f8cf1365cc4256315a658874f42bc15d0947c58d8713730ea98ca9de3ad4b29a5fc4d98b33a70c779af1d64548b8af15d4dca3859b2626e9f861ad61864d49bb4628eb988f85aae649c9b8c31de284a88ad54c39484857a3e33cb295127e98832c4196b162ce8d12ba2d4c99092a651c6789bb92212598ef27e53d3b14719e19685ac629e2fc548ef2b251cb995322a3948bb0e5b83445f9631de54d3b2e6644b68e32b2424c4827d3713b2dd4f28e525710e316330c5893f1322c6684b899d0969a89ba7653c85953131594534b38b713e57cb58892de5644e90b27654cb2a4e2fe54c9aada26e54c939d624e4c4aa94f2da8f849a2e0fe1d471a125f49721651c4996f23e4c4848bf11e57ca98b2952216425951632dc42d370d8aa64d8a9ae623e75884866af2a584dd6329e3ac548d1212c68a394f362aa8a98ac98624d3b0ac96d2d4448a119a595354f42ce4b8bc89d4c4a39171262eca993b45452c555272765fccd97d2da38ca6861a7a5cc51d532167798222e264b38b291f3043048fae645523)
(k 9 38 0x2d2634c78af11e72cc99a13126bcb897d1c657cae95127e51cc898130a2aabc89ba9267cb380fe618731162d4750fa594cf96724e2ca57a620721ed590af53c1ca9ba762ba0fa9a8ca0af38d1f03524e2c627693a6eb6859d6519a2bcc28c233c2dc579631c6614608b1a4e84823cc312e5e8678e50b3a624dccb8b14cc3290927e53c9b1852ca65418e718ef19d63c4ba4e19ab1854c731090a69987798648c419630bd2ccb709d0e51331365bb3a33d310508721364246195916d4dc7797a0eaa48a790a1765985113a1424c88491210a394b290216e2243e96260851d3d071982a59331de49823cbd0d627c2f4830fa17a4d8a4b1e2240ea7188f284588a794a29ec09650e3264498fe182524b399d2ca13e98871b1e166758a499d2ca54c758cd2ce3bc930c123c52a323024fc4c53328e0fec7866931674302a589b5cc4249895e21649cc287198665cc0ad62ca15a85a9226652d59135464564b119d53c11e424ae96b29e718cf16e4cd6332d4d0b732e13e23d3718e59d15))))))
(br 163
(br 119
(k 8 22 0xeb11923ea294f132524514a493d132a989347c4798126e4c4b393d2f2564a79392122b4a30ad26aae82854b29aaa8554c1212998a2a4623253ca514b45430431660aa62b4428bf14530c45c5799a2ce98861b02186335230af2ba4c54f29215e1125e4a29312aa2e65098618b224d10af47c419151ad27a5d95d0cb9425b8bc8af2fceb0cd2c44c4a4a6692868d5713e9d8418a316e2b4b68759822f4ac9170eb53c98860a4649c9d89da6627655c5b94d264e9)
(k 9 36 0x109058a46578c7494b589f021267d256243f9672924f4b69bf48c53d831576b4b58545092da0929522fa9e465531234e4304478cf2ae2b45e88316e31c8ca9615a33cb10c72724989c8832464d45b99a2a2515591672469888d9191622a53b0c126a4944d4cd1a226427c8717a0d68d9d68f8638bd19a2425ba9a27628a4ed1f1d616e359332a67485354b27654d3704956b2362dcd19592a641875a9e17c9d96717a21ca493d12614c2d2a795e4dcb18749532368c8b487b27653c758ad4c42dd090b14cc26a3ad1f26e4642994927cbf0bf08f5cd2f0a995e4f45453726a2f45cd1929246c5cc8327648caf9860e947c55d352624f4a59152c648c998c329a4bd27119097514a48b78bf2dc9a91b152614614bc8bd2beb39550bc95128a91a9e27a1ec9c9575b44f5592d627a9d8554c324a4bc9ca6e38e3342c5592ce53c9da6624a30c3f8712b24ec4ed4f2da3e8b99452768a89d9d213a13a344c31024f4a78a107f334548ad17a464a28e925e98868d730d231c9d96d11664c2321fcb386318e2fd730e2b587d2ba55c9c91b1523a4cf92624a678a7a4e15e4d45495116e5c48c94510624c938bd47ccb0cb27a6245eac62fc40887116214aa8bb29648c4496b23e4e4284c72a242418c9930458c3047124c49ca313d54c4f8a50a523ea288f13d46c2c69393d13e4dcb591b2b4b8898a4a24e5b587131182264439452364f4ac8a30928a362447d1b424568a4a9a2c4295272a4494c4a5e179534ae897ace4cccf98b2a621c59d4917946c335811312942fca28af4949391f464e3))
(br 46
(br 88
(k 9 24 0x16e9d99d29a5249e88f29e2ec9b91715a28c5e8c104d9d24f4b294d25e4e426cb514633c5b93b0e947d2714932c3057924a15732c32d2529a24e97823ac64e45291b0733a44dc3711e17a338a992e0cb53c509272dc11e91a2e24caf14917a292658891464acc088f0e624c9293b1769983e857a3645c3d8890d24ec1fccb0ef23c15c72a8a1de6084b917136224b73342bc22493a3e22c2288f15a2cc224a1332136368b799624c5488b8fa11e2c64d97a49426c38d2728a2f46583712e1fc20cb716647c77b1e07d2bc368832fc9906118f1f44485194a25c20c4d88f12e28c188cd26425e2a56b24c2644d88912e57848caf45c2a41828b9265e4a789aa6632c28c8b8461325a84c88b936678568419325b8a558c2bca28a33bc146a4851a3e2bc32ca928a29454c970e945d270499122cc5688f1351f41f54f2662368c85a9454f42d5154ec176778b716a1264187b12e28c2dc778ad1121f51b24e509ae2aa132a28aba9226a8d8a52ca1ae5a86ba7a29a8c851a6e11f0faab93e22e264970a323c2d43049f1ae2bc5d8b322e294e908b22e2648c96e1468a8b58a34bceb)
(br 133
(k 9 31 0x1d22d44b8bb0921d4719351262a4308a30b753425c9915a5e853495a8a5094a1d29b8d118e29a6082a4815241cc1c69b84da562fc49a624cd2f0e921459c5692121c15a5e8bb55c26eab98929a45c548609325ac9885b1462945683f97a3446789b96e1825f899a5e938aa8a296e19e28c2988b3361f4718bf49c9e8c747c59c998671a20aa1c660a4e464729571334dc224e913231ccb0979195149b93126a5f4b68b329a45c55c9b8ef0454d48b91925e4c4c10b72944d4508aa03e154979192625a8d109926e1f4688a116a4c55514d0974c47791746ccd054d1b2ce1ac2caab99626d3d0c15148b8abae21829588dad24cca88658b8a5697847d4562451497b3a22e59d310e516e4c497ad6266514a591727a256335572a6aa8a285e87517631c43aca2244c9991ca604ce8b72a64fd4d15717a2643a9de0b72f4958e3236394a54244dc5f8a6966246ab84c88b3bc17a74a2e16e8481d45d93716660a3e16a6684188917e23c59a36236688609264bceb)
(br 151
(k 8 20 0x13133c44851a5617e8d9531155149b8578a34ec0e65493164c33ccd0733ac2fcbb0bf19a2953311949c2ec2ec970cf1762842f8570ce518af0cf2644cc6b0cb1cc1a51535c1cc32ca32122ec5f9331d44948c82fccf0cf25d2b13e19659d3313b266aa83a9274f42ce99aa62769b89d93326e5549e8a115a4ac8c8e6b1811265a4a2668c93d262266518a88ae1763f9371d64784c4d715f0cf45c335191d69584db0e5e44ad091091d616a95a7a22e3f832d635442a68c97e22a58d3324c2244c4689362c64f8bb17e23c958b393245c6393328a494594cd1634dce3)
(br 79
(k 8 29 0x44aae5ac409525149d8cd24e304cb0c124c9988319e035b1249ca899624cbf0c12cc1a4bb10923c1ca2ae6099a2fc578b30ce2a4b70af08f98215c5d8b311e24c68909334a30bb1cc4cc5b86d1161cc304a90fe2fc598cf1a20852a4e326c23247cc12d426c55c892b42d455c9895e1f49da2a1090ad47c778bb23222c4c982438b685149a932668aaa4e4ccb2893a76132664999652e233d090990994ad4d1212b53908f0a32243389326225c5b91922a758849372620fe5991917e31c6796d0d224ca294d09b8e34e4678bb22c998b50fa394a50891ca1f45291516617e5a8284b512e1f49307f33ce910914626c3a8c70c7166578eb22a16e2a4bb1093941328499e4cc2bd630a928a988758850b6344810a510933c448d215226d491090a92bc4dc7d32c4c4ad054a12136988eb2842846583e9322b45c4a533525)
(br 169
(k 9 26 0x5444d8a923249c9b8ef17e2bc9d8d104e1269c9150a921412e529330e235c5d91515a9289299e1262d4e90cf0a347cb70b513922a4f49295e2942d4e90932b426e6696e24e20c3fa3e0b70fc710971a215e7196611224c4d8d715747c5987128c12e8c8c707e3bc9387f16e2d93223e22c1183110611f1fc4587e58c3a94913b24c408851092dc75a362aa1263e8591274e45991f17e3a4424cf0b346c1fc759091765b97a07d07d534ab8b5304358c717e35c418a695a0b24285a94a146928518c2146689150498669665199e212305390cf0af46c75909182549512761cc4593517a425450c22d42fc46cd729446c8318e24e688cd0932b41c43f8ef4e449d1526449c2b45a8eb464779d22283885d9de49c304bd0550e2295090bb2bc4f4eb0c124a549420c153c66866ace31c9c860a1222a4d88fa8a0ef14642a4a10a758528a935c4e43bd5749c3625282256f47c54881142454b705f94a4945a8bd07124c8a9d22b84291b2c616e6696d23224c24d3d04d47c55c8d925312545090b70cf494848cd126305450214c153484a4e2e60d68d8c124e0ec2ed8b0a62cc4d8cf16e5785d86b926748494a5126515390eb0a549c2ed4f11f424184ad1c622c55cd11871d68d97a3d8958ca89fad63ad1b2aa4f44f460a12454264598bf19a928608b55245b45f90a1de2b821d5751435c60a6e31c26c5f8b31ae2849b867ac65b84f51b23e4253b14949c2245d83f8892dcb39372c649c6389b1c6a784b8bb1663046392726e38c4d8934cc4f4495351253bc38c939090a61ec758935549989aa363625ba7214a5549e88b0b7304b69190cf264264bd1334ec294930af2d4939153a469)
(br 178
(k 9 26 0x23e8d92728a55446d670e327a6589b13d55c55d2311b2be49cb39231360e2b5a622da7484b84d95563d250989091c4930714cc4941c54f464425711312aa494a793945c495490a79961c69e9232661714f51b11b52435d1911204d9966788519a9286b91915e53ce958c304939391d22f44d8b51062dc4485b99a0d61fc499ae1525d85a942438a78c1a624cc938eb2764e45da6e5cc9985692627a6594f14a4644ecc72a432d351a2232418294d718c2645497e1968a88ca2e15a3084783895e0e95ccbf2ae34423c6711b45c4cc6b13520c7f08f11b23e5f9155444cd3716d0639ca9f8871314dc9e849a921829a860a8a14a8b91919a71827a91ace4cca491714a4e43096b0874552713d24a2bc318a91252148b9492624dc7488da323442f4408d70c6212498d11424645248310a4d4cb33c450ea2ce1ca8d85a94527e33c46ce547c2a5330ea196938ab94f534266b593616d534a5a7a10e9a84fd090bf46c4d8cd29a3acb708134427a3a89e8d29c82e6679962ec5ace329a3ac9ca6e0b51c4458d1266514a694a26246c47a2e14a284688cd22e26235c2ed4f1d6224524e322a54933494544528a10e2142929173a4571492465a4a2867a964e4a696311f55c498a7ad62969b8a29c619e938a48cd14a998b58b53943acab9a217e24c5492719a2f42f4498a1116344a512515746ceb11f4e499a6a26652c7595f27255c93898a8a2362c6989191d24d54f45c28ab894f4247b)
(k 9 27 0x2a4a924c719310972f4448a119a4241965496a1264788513129424c551172564d898abe23e5545996e16e3082ed311d62944389aa3e31d4513133c23eaba4e26a1822dd6b0c153c849233bc2625acc11de2dc44a2a14f32ca2a3213645c5a8e50854544489923e28a8c839a9e142919d21521325244b89b10a6788f94a53c668959420a133c8326a55448c890a908723cbb0af19648c8f8bb30e52c3885490e71a4a09966c6788511e1245156924a57c59d5511f49c5ba7229628a5a8a5ac62a432cc124e5b45ac519d61022cc8b8b52a22b4919d223e5e8e31352965551b14f22e38c9187522a394b18b555c24c8ba1229a49431c9aa3e24c8d9192942fc6b94f14b57c778c795f15a5d88aa4e2367188d98f24e4b8afac622a2ecb70811d246ccf0bf29e2cc2fce324e48d174c4494124ef2e25b42f4634e41767585d9424dc938509ae4e474884996344494cd0a923623ca58c72467286b96619e3049189326c26ca308b9525787592719a344518a12140aa28c811424489889b2b42145489712634456a2a19628c284bb0af2b48a939092304428c091227a8485a99a3a8848cd1de49c49a662365348c85a8a14944288fa8a484568a69ca1767494a18219e988e923e2628d85797618e4984d9d61de848658ef454bd66c7b)))))))
(br 202
(br 52
(k 9 28 0x6b8b30c3304418579c61ae9d8b12d46187b1761fc4d8e313e514bf0c324c49c4f89b9322aa6244196e4285a8fa12117e2ec7196730c8f15527654d090e527e4255d0e32ba16ea9a3e18230c9ea16216274588bb04f986608931c61843e9de26a47ca58bea4e34e858a91dea491725629608f52d732123acaa88c9361895ccd19192fc465630bf2aaa99671912329584656542c3948a9c625642d4511915742c579311ae2853d0992a693842a9228a5549d89896e2169e95316349c4f982978b2a6611f13252573256918aa84e85ba769a95d061a624989895559cc28989c61322dcc38eb19a2daab94b2ce16a625311852ba84838b3a8f88508c952a48678848652da1b454932124408b1292186ae85faca186429c50c33ac30cbb0991761b4599c51021245888523c66a7a2161ae2fc9d10a2045b884952106918990852aa4789e9553bc729820eb4d4668d719e2ec5286795295a3626a15e27ca914233c554a596e25eb893d0af54c14261a8a19e5145b96217e15e4794a0b735c609671c64dd650a51ae8f8718ef3343bc9a93216647c7198114a1f4578a919e428294c33061fc678bb296335190af26e54c2a5490c14d45b97d2e25944c8851424f435c8fb2e4ac4f49b0c34548c9d61572e21ca2856919a9f8bb2fa4ac3bd3d12b554b19a5266102a2a129288c88caba166a28990a62144e9492ae22a6086b88c9762bc9b8b310a1d64c8b293a176298be98252573142059a4e3bd4926c4645249b5b40a6a4aaa28a2c6859551ca45c6b8c115530a9385296e0730815244faaa5944991f15542c9d0ae96a3049d8855b4bf0bb13a2925a8e527645c57a5609b2d4608d72aa5f44656510b194938ae8509ae2286b8c22163bc60a3633c91a7a182514918d72ca23e5b877a6233c9985bac69284649331ce9)
(br 82
(k 8 29 0x2ed2f4ec428aba1649c5b8cf2e24d555575510c36745cceb18e334688a915542c93850a9a2e6989850a12b442cbb0e95b49aa6e15a19e4c88f16ea285192f11623c284e92461ec5a9ae1a2176509de146176748fe054aae4e8a149416e2b4a124a58895866a4a116508a324e424989c62da8d87489794d21492a320b35cca68d706255c4ed5509742ccc8a894228a4649b1193bc5351b0bf162b28aeada23259484b0a0f69a88d88f14631c9f8ad1162d472a621d2908778d72a4930abaaa6147486515a5ccb29371a215a779270e546433a645090d158c719311422ec748cd1629282ae97aaa1ca74a7624e9088d8e95b41244ca6a1de3445696e5789191b07f52c568992162c442d272564eca984cada56449445a8a26a8c822d1b132ae8c709924c2d4a105f8bb09d97e5a8b7574458a115d20491898a4a748a994516e3929892b27642c639274251f)
(br 88
(k 7 18 0xb6264eb05aa6e2643e9ae14d2b42849930c2843e87f29a2fd2b099a766782dc41a7666874a320cd264b58810aa3ac3e88b47c334594618cd16cc108b46c256618bf31e8c8eb1461f48b8aa9826b89f0e94ec9a91f07d186778958eb46c1f4608811326684c952498b18c3176594608bf2322a44f85b99a9283e8751320ca5b89593616e6689aa3619a2dc33cd74940fa4d93b0aa24c4b8a927a23cb289f30424c6447d0e63a4928612fcaf)
(br 76
(k 8 21 0x5fae64bc4f5571d2182b68a31d61466692649c454ef08b0e90c46094219e13a2d89b1ae335370aa9463a47d0858ef2aa4993b4242b5810a11d221c4d8bf28a35c1994d0fe42cb710b27a304518b7276334b685f9c622c1f5271de464514e92144ec848c11a233c7585699a3bc748d716e8d8428428fa9287284bd551f49392316a2b28a83e9d25949e8ea83216ec08728b542433c1d50922a928495352320fab88d124e668978cf1ae494274e909b33475a6e13749c9e8ab99a232b691b13d424c08ad0cd494e32bc17e8d8ae9512d435c849825143ace915a344638578d72dc2da304ef1572dcae91933421c5b8af5645144f55726a2cc7190949d1f)
(k 9 30 0x15a21449c7796f2a227c31cb70fe22e6b89e8ad2ec9a8aaab25086b85b19c2bc5109b0a130c7d07d15e5f85b8bf46c31c424d71c64ec458830fa1441c8418ad0fa22c592321245f91b292214b50ad1424ec939590e54242488518e8f8cd0ef15a5642b4928ef21449cb72761768f84ea1225e5a87d0c30ab8f64ea3610a5f9a22362165697327a28c7188d9de5248f89b26a464668b518e4988f8619c63bcc793b0be45c99861a364bc9289e8833ac284d719a1424bca68514242b46503923c388191312fca4842a321f423c5a856a3e249821a24cc41813a929092cc5f96518e15127cbb09d2dcae8c09d28f87791f5b42ccc309d0b69381493a3a41c9661ac2f8570c21d46793322e4ac6386517e42854493a3e1467494d22c2747d0bb09f47c3d8d71864f43e91e24e2146b87d4640cd27445a760fcb195122a304519490cd23e3bc4591749c4ec7123229a47d6d28a56830c3e87f1666084e99a4b83a85526c26c395272121f49889738c2149990924a5482fc568852328f87d12e5a85d8ad24e12e9789f18e13f1de989592dc20cb68b713649ccf09b1a233c550ef16e42856a8a2e63bc8f0c18b32a62ecb72da9e85b9090ae8f82a88b3a47194215212f35c5986316a21cad0fe26c678c70d7304304bf12b3ac30c95a362562d4e321225e2328d88caba9e88da3e186778c18651d61fc779d229a46ccd24c81)))))
(br 20
(br 228
(br 145
(k 7 18 0x1d68595f292544b54c56517a1d6c286ba6a264998c29424254d18533a2dc568ef2ca9c8d283fa6a615891391de32c569851622949da4e1328f85991f08126a9894914223c428ad55c176c289e931594e914d1273a44593d2124e5450e94543346084c8e22ec1846918e2624fcb727a13a544ef22a14a7196305b8d2678668ef2a22dcb10a54d525)
(br 175
(k 9 31 0x858cf24ec592f2aa2948c8e92de0cc9d9331ae4543f8531762364cca7ae621629265933242bf853d33216b384e90b08a96a408bb09b2f426c3f99e19e43a560f61a51f10b0e62ec9f0d7039ac695917125334ac8eb27649c1cd190a12dc4ad57050a66b38318cf2f44d432d1960c8f96208e1ec4f8b72ae4e4ef14519622a998b530a01f4552b26a262aa8b5a3e4242c695a7a2664f85e8e91966789c9090e627cef24c4ad2b1ae594478c713e2bccb16e5c4594cc981524b685e8ca2569c89995a16a24cc1133214204d10b53a435c9e93229a5884d94a1ae524688a53bc4242c54f2964cd8512b4645545296513d42d1f06b8cb1f53512b1ae4cd150af0754242956319a4c52528c2d42744ad0b1626593f0cb59c4ad1b167194b683728a16e9a9151de4e4569190bd09b0d61fcb50932bc56935162464274b728a454670589964cc95a4a2762ce9590e0ef21c16a95aaec384b8732728b89293129442cc70aa9354acb496d15a514b28c3a7a52c998bb1621769292112b0fea4849a3215a8a89aa726b89e89d49cc306926a25627cb513204b6a4c131e49c46ca515a2aa294e90a798722eaab1225629e77b0a2aa4d5390d110b46caba3e0cf535190e918653cab93922ea286692b28a162a78710d129461a4a0e949c3889917633c688b715a2c49a8bd454b3)
(br 25
(k 9 24 0xce2dc5885291e4244f88a9022643a85b9a211e4586197a14a638ad0609ae36852a8a0c31a43e90a26a16e4e8b333411ea587d2bc0fe598498e67583a86d0fa1642746101d4d726c6907f4d432c710d70cb1f4cf13342c4c49e919204136658712dc2145e87510268874871102638a28cd2b4b514526a232478cb19e16a6b9651621ae318c74ecbb1862d47592709317c678b70993a44bcd70d60e25983a93613a2643a8ad116658668a52145acaf05993a2945e89b0da1d4428b595e24e668d21595ac1cc6714a15a978c28ae2cc6788f8bb2dc2cceb22e6884e8af13e24c2093508a13a3489393217a368ad04a3349284990a6082d4610b51142482d4e91a42b4a511926432c7513519647d252c446493895a6a53c9e8ab9a219663a761ae17a9890927a3442d4710d71b44953319a17a598ad1652142d56d1652949d833951116425450e34558f11c3044e85a902214358990ef4ec678429c61d419e5e94a1662f44e96208f4cc598e316c2d4c487b29a4bc7496535c2cc748b12bc59460895a5e46c5a9a20da2745a8991c42bc9d8e61862ec608af16a0c25992619a2bca295a0fa2cc588ad19e24a7193e0712562649a8e92d43584111e27c4acb32323445b88c95e2166684797a16a2745788b26c569964b8618e30b515e35c4ea361c646d2b181674298eb18f4cc58c9593361432c4291f19e39884884a7a4988a9352cc2f45649d14a5b4c2865a8a2b46393917622c7588a95e24a58840982b48719712c6524b291512630c4e56d1574f45ad3327610b3a49e92f2a2614b885dad6132588988ea0ea9281894abfb4a2d64d4599251c64cd3713509f3bcb28e323604cad29a8e229e3f8a2ada45c5a465a2a099b7ea891b6ac26ccf13523e5b895a7a26a9d92f5ccbf)
(br 190
(k 9 26 0x5444282d50b4f41464e8ea16a9388f0cd2b42d4bd149236b285a96e182274ef056902a2826c8508a748a8a2a27a22a7789b264176a28b311e1f466a3225624e5a91915a2dc308751de58846d2b0d732c6688b24e2dc9c8599de3448ca6a0696a4b289f3126041f4b50598b64d4eb232104688ad05b5148489b4944e45a86916e59455d2526a2f44d85a9261ae5689291e3bca514555c5789b0af21cc0a5613e9a8bd26645c42c42ccb31c425272ca2dc4248f12f15e32cd713d2e25b4939332ce778a29d222e1453bcbd30259499a9e2a25142f4af1968c8aa9352da4f4479330bb53d3b0cb1de594c48610da4d4608d10e3214a2a4a145204348b529a1d43e99d1553043053524a2d6494e95240d64e89315126c8c9671161de938b8932292494750cd2b422c8f1192dcb111c16a4089927a0cb2d53512b45432d450b51d430d330bb494514d10c31026b81d53d4243a4928e31ae368ad0c11a24d4a299a0e61261ccb51d24945d8ad29e3bc9389d92b1a2424929664e84d8b31022b4308b52c41365e8931ae38cb2877a4a4ec1f53529497)
(br 205
(k 8 24 0x6248c95135e664cb98b35268429ad2afe29a59cd4b0a1d24f58114d5a446d7116516f534c597f52cac84f56555c3a5150ef1d24649898913f5a4615592e2b588a8d4b0a56452b3a14d2d52f0310e935c464b1996262978eb24e16b5355107491652909514545392a25d94d302454b493d15a28c4548519e2e68f8e30a14ac6681c5514245453307529e4c8619960bf524b10a51a2a287194958c29519494132525a704c8fe1f8a491653c6394d0a31162fc5e8b328a31c3e8cd0b32c4cb0669491f4759331661ec5d8c716a2949f13d24c46c3aa721328b83a8c0a364383e86500a5c49c89930535)
(k 9 25 0x1143a84c4a3292aa96319e4545e94526613e30427d2538c2c671a2e2722dd1b0388991a427d1f4d453c84a9a0d2424930af11958ca28930d74cc4ccb70b31fc4d4a299a166758c4a4e29a29e7789b97a47c658b711b16e334a10cb49dd12c42c4b19252564c5ad27a29a2dc5e8932de46ca59272ce312534b88b75549e94533a4cca4a5e25e25eaaa7624e1460fa6588b2a29a89b1de45c8c94530226a5b89593b4e42d645ca2ad2928c398924a978bf8a35246b4495452126049d860ada26e9cae24f4c31570b547cc08ad3526148c88dada2ae7498f22a5144dd2f2924f455c5b4b528a262659333021d621d3517f5254d14d14d60458d4516317aaa84da96544624a8969302ab85286597ac7875860986a4838d353068fad6858a69331335141d8c1b0e5a49398529616e658a5b164d434555085ac65fd4f14914c17eb192729659ca7a7a11e4ec438eb19a27639a6e0a692885a3eb68850ca4ec8a8af3461c4568cd21259c4dccb11e61452919185132928a49d624a8f88f9264d4a315727261ccc9ad27a4949396718952c59d5510b2a25b49d9274dc2dd710989969a98624e4c4b3861a36424668bb17a17e578a330a52c5688b942232498a59270bf55d1f0711364bc9e87f23c2d48494d08f3045e89397e27c438cd11f2b50b38d65))))))
(br 145
(k 7 22 0x4e52b15e658c111f59455c9b1c65e4858b7a4e15d4ad7d11e2b44e56d10a26a8d89a90b4f42629a9de24ec28779272da4e4c28bb1d645c998a53a446c26c4f8c11626596d0c14f4c28ad0b73941d4af1d215e2626592b2f4524b309d13e2ccc28e91822c45e91e2da5649913129e2dca51493bc4ac668ef2154d15745416e5954f1ad55ca589aa7a29ea989eaf227ab391513133c1a56313516e588b3a6637659c9593d2ec264e31533bd25)
(br 190
(k 9 26 0x9d89329a59c97860a125649c8b3966326749273160c34ec8596d23649d570c32769e92513353c59c4ad6b14f46c639172ca4cc939c63264ecb594f386758c7b462ae49c6b8c710b2dc5786b9874ec534b330a4941f54f58c2c4528ad0d7554b684790a1ca4f88c96617a77874b0a30a3a857a2a1de9c89e94949442ccb13325615a7792518e32c9909f14a9a899a4e16630cb1877a165b84d4b329a494998a89964bc58d0b10b2dc938ab90b2da454c32745b4c45788527a4ec4591b08a2f49c8639d2204438bb0af24c678d109b29453c9f16d2644bc35d3524e42c8909f2da568a495110b13eaa87b29e49cb313b29e5b8438b71a24f4388ad14a21471a4a5a8668a894d2bca49591d22566b885aca2427585953d49c30c5aa624d43bd330d6a369d813d330e69784649ea56604cf87b15a5b4334ef1d6424ac8e9262498b18d708a27c9994f16638c688cd212264579270b74c48c83a95a658958b51965b44994929e5742cd3509b4f4b28ef2f497)
(br 205
(k 8 24 0xab8588d896a2643f8a59964ac3aa9a4e45295d165262a8885a3615d3a4a69ad0aa3340f4a50ea46d190853bc8d9422c6658bfab21ae9885a8ea1127786098e1965f8a7a3e1322846397a29e8b8668459869386b92616627ceb15719a43895a7207b46ca54d4574a68cb0fa1b4668550cd214a88ae8ea3bc9c91b23c58c668408a527246cae89397a3356d2b455c1f5312a65b4162b29d23ac56a2a15a2f52f14f14f0c33aca117e0e68f8ad19629e598989c60d64cc71ac61968c86188a9d6428a887514a84a4a2623a43a5272324bc2f55d10946c2951f22a2369a858a92232928ac8cd17a264568b332c54c9395e2c65644f89a9823344d88da323a48a8af30a42458d270b54bc27d251a432ca587496626a8d9732a62c499858a4a24e978ad274e5)
(k 9 23 0xb19ae1d6748bf9634ec688a50c1334939311632d6a78748fa2de18f35c57a36318b18529653a458d570c6d98a987330aa684eca78e69c83bc8f8971ca59c3e92b54c5ea1226e31cab8bf0b158d2515135654c858eb4bc8b86586794229e588a4a5e684a9826ccd24e4c58f12f29e4283197a17a5d831a763024fa661674c45f8989793026b898a56182848c9b12266b68464b69ae9d8b2a3e1ae7784c90b1deab8978b11de5446706099a4ec8490e2da11e98a2e1362f4609d649824d4d21210b534bd0d1212528669195741a4d70ef4945885e9d610a55485a2e35a8a84c89c8fe32c4fa6a1353ac5889f212b88a98b50cf27d631531795fd3b2cc2d668d313564ec4ad53266316b18b29ad2ce544a9997316b789dae22cac092712f3128c8b589aa568d8b298b312568aa9315e4304ef1572e29e83f84ba66674cf98932e13a9890917613e778b122e928aa93d5b424e8c95727a4944d44f9dec99861555ac53d692ca0bf62cb396531e8593314f54c305630b5a62498b5a5e2c624e3356d29e16a9883e962485790a6a6263d1718b07d22e6698f5fc1fcb68a5a32c0830d635c453d850a510b1de608cb424e3)))))
(br 94
(k 7 31 0xd2264cb09726ca788b30e38c388a10cb0c138ca798e25e9b917276262464a489918e45ca993b33c4252716247c25cb30c321477939067a7238c8709ca764c44b89b109534af0af1424e523061926142988b11325681324da5e4e48491f26215a428ef2942bc3f9d612e294bb16731e2bc2cc33a5647c67833d2b45c2fd1910932c2fc8bb0e0b13ac849de8d8598bf24e4cc8b8e519631c6793b11f2bce90cf10920c2d4cb26e3bc568af1362ccb7)
(br 82
(k 8 26 0x5b92316e30ca12ce62c928929c620c5faca262484ad2da14249d391a546c494ef0ca24a958688d2925284938d70d22ec91971242574b68b4a9e2c69884295a2a55713924e24a75909236c284d85996e2642152b1553bc549335cc2eca793116a2dc938bf3a42644c4e92ca498448a695a53c8d8b71d27281d24991b3949b92729e2dc24d4d24a8c8509372724948ca6a13f1a24d45889f22e2ed2512b554919371212149c88dada564938929d20f6988c295a17e262a69ca1865b95e1972dcaa8c70b71c4428ad123594858a7aa649c9b8b32565b4498728919ae7488d9c619a2cc918e919e19aa98b14951f)
(br 88
(k 8 20 0xfa5789b1de1fc58c9711653c1ca4ec748d25f91717616ad68b98d715e64c4f9370ce1548b92325e758c093723e25c458730d74ec22caf2dc1a41f4b289735c759352d26086a49c92f35c4587495e9383e93b30c2d433ccb5343ac93850986115574599171861557f30a6745554d0c14d40d461ad615e72865a7215e67ab21ae56825c891420d4308369321325a86789ea9a8d85bb3a0e32651f1271127785aa7223e38d8904c9125684d54d46435c32d35494cd)
(br 52
(k 9 24 0x21249c272a985a66c9e95d18949424d2f0ef08a20ceb1252c65b49399a26ca993742c718d70c15b45fc9ba4e2623698913d22e4cd9b15347c424988c126658d2512510691892a3216e9c814cb71321143f90b3a44e4c71152ec26c19685a121d2758999ae25e938b6a464e4555891630e9394ae92726638d191891d646499a4a5a89792511f1ae5b949335650c493911454d1b2cc2d40a648d972722a4d295309d624498e32da16e4d8e9594304c492566c6687d0aa1127790b28447c418b30b314f2dc7f0cd27c2748b0b75bc1fd310dfa3e13a5b9d61f435c4c87f2763ac4e56f16658c8706b45c25c2dcd715e2b85fa6645415e4c8c138c33460a1610e3049313949d350678fa3a4428e32623acb694f13149c32d0b1de13a5b89a98e3342bd3d0cd4642dc8a88526c1f4598da16e0e2658831542745b94f2164bc4f8932ba31c99912182494bb072a6a33c5d8612723044c4b719a5643ad0b0933a42256d24e2164ec7491b24a4bd3d2d57d)
(k 9 29 0x32ccd1ae21c4d8bb2a230c4f89b96e3bc8ca9a1492164bc8ca9a3bc4d89f0cb2dc44b1a35a484d895519aae8262499ca56856a3e29a74828475b5a0243e8cd06696e6594913a3a48ca4a21649c7588910b25c7484d0b6328535090d71947595d1ca2b4a91ad1592d48f9253043042aaa696a48c0a86b9d26043298523e5756d0c115d2b48ca7616e16e1ecaa96a47c608e91ca4953d02989b29e3bc2b52707a3054d2763ac8c8e9152428988749268a82d855d3b3125345353306542c8b8eb4c41ca65a6e2768c8aa85aa9a3348aada14d75c30d5722ec085a8d69ca4f5090ad214424b68cb0eb3351f0cb136ac84584da667480a90949429a9b865a1654c55d1f266524274e90e9454465250ad2159b12505ba62495571d24ec42a460e34c492865a1221c7589b19a5647489f90a50aca030d2b32cb50a92747791913e26c8a83d9151de5b8e915a13a2d48509715292afa18f1f47493929a45c638b713749c2848715a1865a88faca4645353d13653c30c659ae3ac47c578eb11f42c5b48d8b699661875b0208a6789309316d30c4fa7622a1965a93a0b559430d152b45949c8e915e29aa98ad13a224d70b435c9e86b83298223e3e93d27224d3507d6941f5552fa3d8be94d21435c1f4af13a2b41f58139454c2bc6588349c4f8b29420f422465a6a16e4e86b857a7232cb509d24e4643d95a10b2dd1b33432c335371d629a958d717e1f52f0cd1ae33c6591f1d692847d730cb5f4a6967126554b68650b74f44d927049a7a858a890b4ac594929a513d5b46689b2ba49ca10b70652bcef42499)))))))))))
(br 133
(br 114
(k 9 26 0x1d2464c32264dca585699a4cc29cd324e4b51729232a8f8a90a914a5d89593d42429c5d90e1d230cb516614e12623cb58b32323349b9764f84394328c0e949c7191925624ca196326628ca726e6584b8bd11f3a4a194b19a5641f49327a524968cb25e4cc5198223e6bc7492727a10c2e92d2928d86586684b9969b8e31622a42a4a532a58c55cc111e27a32d2f0cd46c26e9794d1c646d2d13750c565810968cb4bc4d94f1162a443a3229e4bd4512d2868b8419d22323a41029e92d1522b45392f1a9515272f44bd090a199a16cab87f0334830fe29cd8a9e51891a7e212334bb0cd17c428849a617a34d270d30bd49c711272362a44e88f32c49c5d89d3a4334599821a6978aba6e8f96e23211923c4f87f07127a464c11765245a8890892b4c303f9362252713f21c2b4cd0bd4ac49893a3e044a9a56856a86898ab8fa28a5388fa1216e0b5424aa88f26e2649b10925c8989f15a1431fc919130d621c498690c22dccd32c5346194616325a38cc328a14e28d2b12b4248f93d1762d45b8408890f65684296312c2f4cb04291f19644c9916e0f61b4ad33459d270939861a4c11275252f31c23e38c548b113a22c4b89b09950cb7112212c289e91e1f455ca5061c69a128f9270fe4b453d431095c51b10927a97851a5614323e2ecbd0a61943888f2f22144f8891664f45195913a2c4e909196329a9392b2fe46c5185e8fa4bc7493328665825c6596e19a4d92f2869b82ec3a5430e25fc5192f236564a546421c2c4e9524cf)
(br 93
(k 9 29 0x1d653c9e8eb23c3aa5e20c438d116222c2a48929228644c96965054a8654cbfa1255c274b73044b4c31152cc4b45b8b31161f4438c311f304a48b127c3ac2751f3a40aa7494e1822cc971090b147ca309d1868d8564811623454d08f08f0e62d95a0e91372dc6915a5346196a0fa28614526a66c693a45f8a90ba4b44bd5506a2aa3895714f46c638b347c9594d15a28ca51550a192f18e4b43f88b47c2e89f0f63a91b11f30412444a6a116a285396a14347c539311660c49a94a2aaa689733411e61c514aa95715a1f4598ab9d233452abe778370ae20c698bf0ad21c21c9e8552ae6085fa360bf59c22677aae4b855ceb15aa48c724c2b42b4c70fe1ec2b89f2122d467817d130974dc778ab8a7aca4791f30a51420cb52dc6687d06186115a5b845256528b305f18e3bc668cf28c1c43bcc34d44c49e90918647d1b07b0da5382941245a84e8a65b83691e5243bc450ea4d54f2564f4690a714f15329ca51461842dcb50eb0fa2045329214e2d44511f4d444d2b15a4f42dc9e9860ef53c9e8ae0fa679d21170b4a8a778d228c9e8b290928a5b835304a108713727e2c45391e47c4f509084a3e4dc528ad53c11c9308f25c31c7d113212194a785694e2dd1707494e758d114f0e619cb487d2363443f8a311e4f453d091863ac3aca720c29d2b14f282424609330ce14a9593d0ca2c4548710fe344118530e929c46c3712614e618418e614a56830d4523c1a25b8c111e899de1d6424a18a32361cc9f8ad11e21c9b853a3e598328594aba9e4dc95a9a174588a911b23c388e933cbd)
(br 86
(k 9 25 0x50c25e638cb13a20c538934c4ab83053127cc28b5137042a6e204a292f0814c44188b1823a451499a2e4da4e718832c646c7491925650c5989d29e29c688c11262f487028d312944995723c16e528cb18224e63a3e1892924bd2728646c9897e0a2a3e528e92363444e8a91463046589313e2145a8871cc32c9791b1d255c2d89f10a4b4498bf162654b689945447d5723e4b4c711645ca198712620c4b94f14f34c34ce913712e1a698a5e0d32dcb108b08747ca50b71a66885b84592f13610e1f98e5e84fabe23e1169e855d2f184bf88f98222e4391e15d294bf44c16c4287497a25ac089f13f284598a511b4642dc8a8a72ae274b6955146295430a1a8a9585f84f88f31d130a198e98871863a561425b91308513a5f8aa96d4b51712f13d2746088f0ce1ccab8a324c2365f8a332c25e4f86394a274538938b52dcc082da6232c398989462268ba6e61828c4e8892048b22646c9899b29e21453869ade464958972863a842a8a13f2dcb108115526e9694a286356218a313e29c4591b0a25a88d8968c135246c9f89687e64498aca8b8a684c9a2ca84f85f19614a4492b1061b4308a318253c978d30f646c4e8b12845949304996f46c9693f2ba204cd8b30e60e66584598e46450d2b22e3049786393e8f8968ca85b2da9991728624c8f88fa4e126538204c728c6091b55ccd05b8973346085297a2fc438c319522c53d1b058a8aa58a90a7aaa1d4608bd302614a3145454ef)
(br 149
(k 8 32 0x4d4ef1662d49b81fc97aae2743a97f34a28c9e898a7e2d4498bf26e6149a89f30450cce87117a3523f8a2a9a33c554a2a5e29c5f93731c3bd810c72ae4bc53a3e2ae424a51451464285189718e33c8b8a73024fca299a25e25ea299f35e5bcbf95f31cac98b1664ccb694310648ca789726e1c464c9f9de33d5712f63c5151f0cd60455c17ea297a71427dad2ba16a3a8ae94a614aa98135e29d0926431cd28af85aad613e4f5570c74bc4547516628c57d3304555759c9891f33c55daf4244255529a214539350a2a3e4bca890913a3045893511f28ccd16730c9b9960a31263bc8f8619c6ab93117e4dca4b2a182065859514c74bca89532be53ca698f1333bcc0a2623e2f44188712f31c4f8cf292698418d594913f63c0d6528b12922cc60aae224970a521c2145b0bf24c25ca109732c9b87322619e4f89893a262518d314547ce9)
(br 79
(k 9 24 0x12714f2dc59ca795d1c69792d12f6545398705face25ea7a32262749810c755c0965fa9212727431d1f25a58cceb3a66a6e624a28aba3e20c988d317e5b9490b764c63c4b30e23e22647d951635a42c5491962d299859cc349c90a5e15749c659d21c625e8985ecb71d25b4af93129e9b893535550b71a22fcef0b31de38c49949262464608639963a4a30aa9375349f8691265243bce923247d531372d20bf26e6156925a34c45a265246549ba7e47c8488f91912c47ca795526e464a314904b1465a4aa8c355c9f9190bf31c539d62321867786186a44ce90b48cb2dc6552d2ca38c5a93f13528c8c99a23e2269b94954d7114f26e464528529d267844c5188a9522947198e53c5885999e14a5b8ef1376044fd1f14952c2828f8ce9511133049fa6e524524ef2c626e718cf55c23e6884993628c8a8cf12f38c5387d1665a83353724e24c8f9191154bd870cb0ef2dc830cb16355c30c60a4e2dc334a54d4214979092263bc459152fc22c6189314a1fc508892ae28ca791918232c5b860a3e23e898cf3a57f)
(k 9 35 0x19a1fca596307f2d4588931860fe4586586599b1fca592d2924dd2718e2aeaf849d4b09332d1f06185298e9b8e329e344538ef14b2f43f85ba3e66caf91e22669829cb70b730c658a198e23c4dca1a3e34ca309389d32ca588b18e34cbf08b92e2265f8bd26211345d271c64f42f4a308526e4c4a72422a2a491f0a897a344718bf27a778a186717e4f4c70cd0b714a6184d9d62c4998b193329c3acbf24e968538a508f4b453d1f17a534cb8d10d664cb194927a69a5e14e30c1c4bf0a726430c424cb0712f48f96e0bf265950cb1dea68a796324e47c8507597e334658ba11f28c77a5a2be53d1707d1dea48b789e9de2fc9696350c59ca788718624c8b92d316524d346c17e8f8ab82651b38cce92d2de3368f94536663c32d6b11f16c55ce90cb17e3a57b24217ea485fa2e938938e323e5ec8b11f60c23e9390919a61cbf89754c0fe30d272fe3a44e92d10e61ca4a9a26247c8f14d2ae5bc4791f44c424424c114a33425c9b36611b2fc8713123c13f14949cb50da5f92111e748c49b329c32c5a99e292a68316b599714e9f96729aa28968cf61c14f4fcbf46449c6091b22e2955712744d630e922e5fc8f91b5c45944c4b717e32c4322a62cb6a7e212c2898a6a54c4249aace67c9088bb1a61c26a46d315fc538605316bce39492e227e6199d2ae3349687f05ea368f91350c53c6683349755cef08da4e3368f8cd18623c678c12e24fc49d1334c53c4d93d059a3626c669de5ac4398f29629e5f9273ac32e16e588b312e5c4b18a197aaa8aa8be17a3f88f0b73442dd3111b34c55ccf196464748c128c83))))))
(br 119
(k 9 32 0x50a9a5d8c332a1a42e85495e4ec478992e255ca384b8750f61ec5b8ea344408b32565089b14e2a419a5b94a0696259d0d124c26c52a820b24c84997e0aa2dcc30bb03d2dc344c11525054d0b714a0ea688a925649c6095e08346caf99d176504a38b3a3e4ac0ea8faa62aec7946aa8ab844d552dc4993e2ba4ac8fa5e29a5e81a4c15b42f4ae971352644578ca15949c3051319e24c0a314e34c755549e8d13365044f85547c51d2f15526647cbb1471952d05d15707594b30e55c338a90ca97b1e6944bd7911626c438b305e976a18e317d20cc10830d427c2e96e142174a512f19e1135642e90211e3f89f2ae102448e314724d4d5141f42a99112e5142ec5b88128a508ab13e29c678b899a5042e85b93230c114af1262245492f0ca6b831e6092e2cc938a72ae15e4794715724e59ca394635caa89f04097a2bc3e92615e2f49909922407b204608e219e4c93a2265b84ad1b604286b39334b51507193e54c558bb28e6241a48f11634c6784f986102688cd1572cc25e998eb2964fca388b2dc8d82ecb70894ec4f95530a26c26d8114755c25d2b13f21c4aca30d32644aca70bb33c5983d8992ae2245589996e4ad1b2842e2c888d9424fcab85d0a14bc2fd2b0fe28ca50b716610650860a561ec4d095aba174a19991526149995325e27cd7068a36304304991436649e868a9617351caf986182228c092b61455ca90b75ec30c4ed1b4fcaf02849f1522dc348af3045283e9561827198919a66c5986999e2f614a698b99d646c514b72ec6c42ed2f29c624125533366ba3e9282dc104c14941c647cc11461125d8b994e3a8bf0890b66883a979166574cd1550fe114284bb174b693d0544b88ea29c51a4a5784ca9a07538c53a5a2baa29b109924c47cbd05d97a9782652519539)
(br 117
(k 9 26 0x2848992d17a4cc4ac9313a2565789796d67420d7912b55424d3104bc50a56a389b13a2be9fa860692245749914a4b45ea9e25e5d89587518e4b84ca360bf0a12ed2f13e4b49d93f1365549996e0b6912304988bb51d2309913f4aca70b889d2bc4f9331424b4aa85b97624c4192314e3d8b305d9395948a8a530a5c44bd2510e25c598a71065548f0751022648a89891323c4e4930c15b4304b312b1825a95112b2fc54c54d5d27e4cc9796e16e224579733365049789ca7a5342dd552da4545fa3627a969ae22629c5d8d71264ac4c495a5e256cb889af634c2fe95a722aa9685aada1822f45b96529a4546ba368b824a5b92f35c9588311e27c6882848911e21c4089d13e608b312630c9d92d17a5184e825e3f88b264bf14315e494c10c12cc2ec550598fe4f85f97a13228ca715155c4e51705daa21fc8f0558bd1733048989f2463f95731c336aa93d2d42ca608bd5b42ba5d85da8a336b284bd7f0696acd71ab6b45e85d94a132958609461061765193e146264b52a42845786394a594c39550926041fc9f2361325391707f2f4598a334d1f)
(br 137
(br 107
(k 8 24 0x25cb392b32cb50b53349283f96620c1969395624a30a15e9e96a5144f96e08116a659522ca5344d13d16c264448ba25e32c549261321325491e4545d89e82e88f2ba3348b90227492840a560aa4984128446c578a92fc24e3f94332a1745f89317616c5b8a115e454c11454b457c9988915f0bb5753d0ca4944f84f88f93ac289688927a93832b121125c4aeaa20931fc65a563a855472a362da49d3d0b74542652d12627a3948f14125e2aca38bf1162ec454b757c4f4af9270ba6589e95349428465a660a996311e57c92acac28a9a7a3042e9711852fc47d1750c2cac29732565c44995d4e469)
(k 9 25 0x9f22465da529a4e4c497308f2ec2a4509c60d3284a6ada2f44e4930b518e4b9a6638b7a864f44d95123c25c572a62866086393e1a6a38545471ec59d330a395e8d83945f932cb8ae8c732c5c42756727a4ccae8c755c5a42bd7113e2849892d27a54d5f04f8b992645432ce505b2ecc713a65c3daf611250c2d45c5430b52a46883f95e144bb0409769689e8d119c1a51517e26c07ccb0890bf4f5392dc454a3931152504ac93d272574a291b2c624a2b8579821a6638bb4ad2f133075266284978504af4549f2861a21b5390754f42752d09c9571d4345231567183f89f20c5554712f1862cc06b2249910e1f43d8b307f27c5588132c8a9533942a64e4af46c1ca6589d1065f8a397a9381d4c103893a304508a90a951c38c609391741ca6593224e668929a22945e8a3976578939a61a6ae9450af0c215e728549a62f4b692d31e5749e9851235eca185790e5148f0a389d15e2d493a3615265892a5e28a6089f04789f2a2204872ec11e729a65f8578528fe334a986b17a0ea608408e65b4264b507f32c1fd270bf20c28e9393e2ac2243395212726454d2538c1d460823d431c63f89f24c5d98e2ce55c3a85d8d2274938b31065a457d551675fc73caaaa61a620c571271ec57446d6717620d470cd182102508ab1322f42945a90e2cc490b51395944e4a511e0ce4e8bf1552cd4112528e4b48db0215757c6992f17e4b4aa93927c55431ca1a4a5145f97b13ab889189f32cb747c0699ca55c9997315620c15e729362fc1a8b34e49919157c7189d12b25c284bb0bb2a4394a699d30a2ac3e8b32da20ca38bf25a9389984cca123caf92328617c2f41aa9e2fca0850d452ba57c1a55747c534af25a17e2ed9514125a30c41a4e23e53ca1898a8aa38448753229796e2ae0d22ae3a94307c5d8990bb2f4285391550d4578aaa4e16a9792d30517))
(br 141
(br 143
(k 9 27 0x28629e29d7103fa860da5b8cd19e0ce29c9c9a61a69387b0b4abac08d10a5182b8852d552a44e4a32f208b2fcb88cf27228c6b92514e334408a93942aa574a114a28cbc89229e4aca19811465e4b893f15f51d576240bac4ada15d1fd5117a0869e86994314a53a9e394b725659c334d732a256a593b14b51c52c6988a57d5530216e9f8b4aae1272beaa96a112345510b71ae4ed5d0a92ba35ccf17a0a7554931251b334d3d053aaab6aa61124f45a82ec698bf1964acc1ade28ca39870cb574ab869ae216a60aaa1272944485d28e5c4c6a722bace8265555b44e4bd5042aa53c698bb1c652cb98bf16f4f5430498ba98854893a7ab38a19272aee4849d3d2a6334b89516541a6b3a7650452ca98c19532aea197f28261cb98e31261253f09ea4a4eca08931a61955d17a3360f62dcbb0922f46694a16e1843a8d31961524589319e28c3685a8921964e82e97a02f1c65b9320ba448448bb17c6682fc9d1021124c9ae0f6539ca12516a6b927126558b394b2764fc29d512be19a69892956156aea72b281d55d16e2aebc9472a6264c88930d34f4295510e52d52f)
(k 9 29 0x595672764fc1ae1aea5aca2eca793b25e58ca38c1aaa33c5549f96555c35caaad225e2487b28216a50d531952aa69449d850515b45e88f1262a4678ab2765182a9a61ae5b55d0d71fc478a919e2f4cb0695043d94725e29c174bf2ba152439531534ec9c8cd12634ce54f4554a522a09753c9f8e522a2fc53a2e28622a8b8a52a233a644bf27228445c24cc31a65449c94f0ae65451aaa54c22a3499e0fea086989fa869ea560935553309789789389d2fccb19a7285f97654c5092b2aa11e2fc2aa509c64ad17012869274478619424f4328cd14f0cb2744585f0f65a8bf35c4fc4fc6bb1222a9595d22e3445d9270d7284cf0a529c095952388fe5a4508a309214a6895e0af5345f92b14e2ccbd05b93a1745587d32a2a45a868a2a4ec454af08324c24ce31652aa5f9829881a45092b2762a4aab1228ea9857aa255ca1850cbb2be264659572aa4e5650ea1522e21972a5651810452feb28af50c9c93353ca39a927a4ac59457aa628ea884f54f1ec5f9ae1324ec718a71122ec3a8a528e3342a8631463045098611e15e9d92b34d25))
(br 153
(k 5 21 0x7b2ae718bd14e2fc4996d19d394958aa8b729a595393028b93b2a653c4f92d1964945192f)
(br 139
(k 8 32 0x48c57caa8cf11e334ac9732ae2bc3956518e9c869a5e2eca393113125e5489b2fa49cb697f2d61654e41ca4c87d0993344985557323c508d10bf2a42a83a90227e6b8bb28e0b32658913a2960b6a2a5e8f8bd95718626c40b021ca5e81ae5baca989272daa1824cab85daaa51d4332a5f4d598f3025b4a592358c12355c3a97f1865acb725e614aa96357462463cb9a5e2d4c295f0c35b458c5aa82554c08af0c32aa6aca58cd19e4bd5728e9582fcb70e28a8638e313a2cc4d9392be2fc95aaa30c498972964fca08bd50c698af2fa57450c5e8a917e194a593f2be2bc5aaae6a42d2a1a622be2ddab11f4bc4c5151576544c52730430a2ecc11431c633d312824bc23cbd1432bc4c9392da52d4d1652ae4bd2d)
(k 9 28 0x13923e2bca7a466944498e25c6196e5fc5d95530e4ec27c47d89186554b487b2d628c19e9f95754d250c72fc2a255c54a3e65c2a4514872ae29d2519a30d4b0969152aa5b98213e2bc2968f854a4ac48891a23342d551142296bf8c10754e4cb0aba46b693d06791f55c3a8a52822aa9c89728e2e2928c34ac4fc63a9a13f1c4438438da28ca58bf0aa27e318a90c715e2e29c8ce2ae2a5551162ae50455c53d3f5944987b14254c2dca318622cdf8b890e3f847cc72ec47cbf9692965ac5d8a3282958b2ace28e53851a7625d4311e2645183e9526394d1432a62ac9faae0d22a45294d0f64fca114324c4fd8b19622c618730b295531c968cb1434fc9e8c11562a66886312333c47ca92bc2dc9f1672aeb585497e0b72a450cc114a28ca68a12ec16e50c9298e554bf93d0ca33cd78a1976454aba7609c99e23e688c12dc6589fa8622c6194d52c6c424a8f8e50ba2fc2dccb27e5494311f1d4a6a6211f50d6d15d0cf48c5d96b29e24caa85fa8630c55ccb1554eca6aa218e53af6141394508cf26cb1818532caa857b362fc53a864c44b8a31065fc5553b5942dc48d392f62fc4b98f1064ecac8a11824f4a59952fe28caaace30c4e55315729a2a52d28e5f48a8a6ada19b2ce4ec598bf106aaad258d27))))))))))))
(br 154
(br 76
(br 128
(br 117
(k 7 18 0x42cb70e916e4649f9ae3443a4bf09fa324353910b51c4dd2f16627295832e97a568a89786195e5ac8a87729e35c30461a3242c30c933022328195d0bd48d0f28c548d10e24dc358bd16629429e3b95e50c4e46394e13e588578a334c2bc3f8bd43c1a43054325e604d70af18e74865ca508a27c9b88b162344609472160f66989d1034bc8c8a92fd1f)
(br 107
(k 8 25 0x20648ca50e22bcc711f2c4ca96d2760af40ccf1035344388f96625a5350d1d223e5f8c311929a18c32a8ca0605a9c88b17e434c10e918653d3708ca964cd2f0a50539969193b2d670cab8a326643440d371194bc5988d12333c618bf2dab188c88c89717e2950326e4bc868e95142bc60aaa0c6284618a52fe59c9e94d2da5149d9372aa50c4bd393ec5b89f8a9a5e52c5855516b53c53d51199232b688cb022ee31291aae0c65ad5d1c92d6274a8a3e16631c459772da574508c115e9c85b5892ba40c5494f1424654d0a51194ccb594d2062844dd2f5150f13714a58c2bcbf1392ccce94d16e2462fd1f0734cc24c459860bf4e457a061865085b93a2321125092323e40c7d887106246558e91522fcc711928a234aa9713121a49f94d272594c10a560517)
(br 97
(k 9 31 0x45c55c638c111625c554fb25618eaba7213a9984b88e33ebd87daca2c291a2e28c284b712f14553445a1a2562bd511335ac4bc8b97e2a659491a7a15e594ab9832469b8979652a252caa97f21e2fd0b56422e958a31f642cb29235b42dc688b295e48c7d9374541ac515172ae42c868891455849996b40c24c878b722e40d1904985392f26657c50ab24dc5ba2e42cb7a861034649990d2ae5ac4f90b22a4ac9b94d16e28497a8e26e28c638bf13e2bcb69472d6454e907288b15e244a592343c818fb2aa21cb694732c9684cd0f26e0b43e8912965ac819a925a51cb692b1462868cb0227217e5b94b1573ec45d472be5444f93d14632c565152d615e32c5fa3216e9b94320622e40ce910f48c3ece325a9d85342852f1574ac7d8a343c9c82cc3ecaf19c7185798e22c2dc8314b4dd170fb25ea18578932d62444597e32c4545f94728a4cca68979c60c68688b272a888c8930bf4bd0315725e1acb793318e544a28a31334ace910325e9681793326e91816e9c90312e605172a251445d0d22a32c998e31f655c5194e21e0d25b8e92724cc5192f12b5ac6889128a40c604868a316e5391a14317e8b9a628631c878d313a304658b714217e819810c74b47d92342d63)
(k 8 31 0x5cd391f6184cf90b0fa639590bf2446711f4fd452a223e7b89c93b53c50c8b2460bf16e11c9d93f0d62a5451161f4a6a326642fce90bf4b42fd8905ba7222ce505fa8a6886794321a3a45590312f31ca79191a24b8348a92f42a47496617a5189d0a199638c45cbf1f62cc50843ccb27433c5f8b29824a86a49692a5e88b8fb1963e8318b728e518878fb23e4683888b27c45c970a1a320a70fd170ee2fc3ed2b0cb3dc718b9a1e4342068690f30227245d431c64ad4703f07d244c087728e32c7192d55455c32c9121e38c8692e21e8fa9e2462ae2549787d33a605172da43c228a793a2329691f09f454d10970ab8b61fd1716e244358e314731c59871a1e0f65f92d0bf43453d1f0772744bc1e89d0f66894a5795d))))
(br 134
(br 104
(k 9 39 0x57a4e5b4598bf1860335750c4755640f81a8a60a40d449d692446087bb3a2ca0c92307d2c2c493a23e2482d0a22d22e8274334591866f4598191420c45eab21f4288490ba304391656945a4eb029cc319e42c5083a97e2f48fa5e46c2e8b70925282bcb28eb1821a87d14a46c668515c413a8f8cf28e3dcbaa4a0a516eb28bf156274a796d2765c46091212333a28e618153123123e9252364e8b718213a7588917a124651272c63048d8b719e2f5330314e40c4ea847caf09d18642c678b714e4942c8050ba5b4315a4b89391422f43d0ab8b48ea6698912650c7594725653cbe94d2c2554b699500a0f432c618fa352d28190672944ac15276322624391426f49c88a1731864ea5a1ee225450750af21647c8788fa66b49390755cc53ccf11f6f4d28931692949d99d28a0e4968bd2e42b24b49d2ca515410a6a4e5646194f16e3049c84e8312e42843a99a272758acaca08a1d5251a90491d59d0b922413a3a87d2343349c8ba2f413a22b4a2b2969450350e246c2e8f72165649c89ca5a2dc4483e832124a294aa883a8c14645d41731f4b186220c228651a91748784907a0641689f3aa5945185d565244a18abadab488db5a196a097112f13e5fc6596d2d633c8f8f70fe6c4a1a321969d83e8a36245b85798251515)
(br 181
(br 88
(k 9 30 0x3a8555a90a46b9450692445157117108a3e866a4a4e412d1147d0750d40e8bd4642f4b512b24e50822c4e8b60c4289451222843bc3bcbf1ae24c95aaa1fc468bd2e427c464a719e8a84f8a711a2dc5f86692e19ce30c10d216e4592a0fa1469689d16a2446507505b3345a91217e5445c9332a6a0906274518470a317c3f80522a0d44b56516a19c4889709f0fa17c3392b11a9d86512a2cc2dc19ceb12e5f84b8b712a2cc4687d12219c3fae60d6ce86786693e508669261d61a4c107d2f4658254930ea1f42456525a28c4695120632c2d47f35c3bc43d1921638c4592b0d746c81986058488a38d71152ca349451228c8d4b3216e4bd5909132c35c8d10f272938818cb1de2cc5f9862ea5cca2955332e084b4b1ab229a9c88d2e413a5c89c99ea0814cb917e175511030ca1f4598b70d732c678b93a42fc538971223dc6797a0a6508668cf1de7186e1de19a8b94f13349c5cd510ef17e45ceb1c625a858cb12740c2fc818e314632c5ba1e1220ce939ee14758cb79411635440c8f70c35343dccb0cb2cc4ed3735c63)
(k 9 27 0x67861a4e35c5e86792514e29e5b94a16a4b4bf1961d6a285c849a16608508b914a3e85289319e4b8a2852a567b847cb538c4e41652b1261de0c48316e1d44ad2d17347c6b84f9126685f8349ae32c35d0307d14740cc311f206528d48a5206048a8b3a2c249c910cb5b45b57128210349d630cb11f49c7590333a5b57529e16e30cb991f2061c4a78c106a294448832a266840cbf286534669851124bc958932c65b4a79412e418b5858919a654b69472ea25eb88d6a829688f834ae24b4bb8913629d8858cd19e43ca58f72564ec71859d0b30c7588ba9a50d592748c844a3e7591719e2aa53d272fe4ecb08bd28a25450c9791b24a2ac47cc13340d466ac62d24bc730bf43c2f4644b92447489697f1ee58c5e9511d2ac85c947464304650831262e4a39450a32f4508c721e2248c8cd294334e303519a33c9d8979c61cc8c99609314e5f89f13743cc198606514e9991f1264641265389517ed288911f1c440ccf1ee13a65813ab494f49c274eb2ee4ecb694128a3a48c8a606947d3735d6512b122274598971d630c7b8ef0c358c58c958f727c27d3b12b1deb889985b33c4bd0f1190f749ccb0ef38d15))
(br 49
(br 82
(k 7 24 0x9d87f1463dc5589318e19a818951122dc2243a83915e074b51662e42869d8b2a065f87b9ae062116b2a8a13a4cc7bb3a13a3dc448950893346113b09d59466aa219a2d4959422a2334618c715eb986688d94e3dca088309d2dc5c866aa25642cd394b40c27b8932f446448828d652463bc7514220ca692b2a23a50b)
(br 203
(k 8 29 0x1693bca18712de2d4a28971663393312732c638b70339865395909da8e5c94f12f2fc2449992529e31ceb11233417e24e61a8e2d49987329e1867583b96e1d663858a322366683355125a45c639912864bc9997228e3ec8192729ab488d94327617c7594f19a196638ef12e5349111556475097a66244639262c646cf70af12f45c5392317224e8d8939963ad2b11b2aa53cb68d283a8fe2fc77a4e12b564b6ae228e388619515344ad4507517c599c628a30cb69690e349c9d8998c35841c6978b75644bd150f725e4889d88c99a8d8589d687825e534a315124c044af14e0e4638fa232b78609ee674695650d22442c2b199a06d1148c9722542c41147712a5a84a8ceaa25985c8b51ee494978c229a2e44992f14d5c48c8ea0d22068d92f22418e7b8e218232d6935c29c7783a97e58ca78f718e4ad0b)
(k 9 27 0x588a751c718f72162c6274b69693345cc8913b5942fc779064dc3dd2522a0d25a44ed391de6545c99d25a40cb393749c3bceb099a5a46c929731874dd5129a04ea4e45c92a8e1064a8891f43ac419391de5b5411a92da335190b7a724b48a8e925eac8398971ee42c5392d0fe15e519691734bc99a560cb30c588f7272464595591d615e8aa1e2e658c9d93918e2665c8b100e8349864e8a1162504450b94b44cc35072224275510b935c2e8bd0b9087aa25a45c96f2669396329e3ac38c4e9693bc2c4d70a71ae2c46d03d31c0c45d1123e85f85e8b925a5c4a0a5e3bca7a160da4a8349631260e41a49d2de2c252cb7b2a272b68bd2166c4a896a0a751c8b9412a23bc60885a3635c46d331622d2a18b521e38c2c5390b1494cd10f12f49c968e916f4e55955430c32c3291929c7785847b8c76b48c9412bc1de538830fe1dc3e99a1334ecb29d619aa78d68b52e42d4d717a489450a358c668b11de498a113a494464af1474ac9385650f54491850573266162b292746c2328d93324e48ca88ef13a31d2d1330b143cbd099a8a1265c96d2b22bc939656744ac998930fe674a18c713b3bc879d6061a8e2d492a762cca185fa6624c978579ae24e45d2d0b6a66ce8a192f21eb2858a4631dd30b10979266b8c32561628792733a27416ceb0b1284890bf32c2caa884325a19c5e87f19645c639f62762fcb78932660fa2fc4b8c145c45cc72461263050f0c321e5b8579963ec49cb19433bd151370d74cc4ea060ef2f43bc5fa5a32c81a1612b49c2d4d718e2dc6694310f3ec2f4ef0b725e2745599d142449ee0b730c658ac9272bc2bd3b1653dc49cef0978d25459d0cb4ac49d0338dc3)))
(br 82
(k 9 24 0x894e4668b918931ccc88d9861eeac81d49799e0ea66866a72194184bd12230cc312e5345c9892d20643286112263830c679a50a29c9121ae1c92e4618974cc2d4c7554710750af274a712f16a46c9c97e0ee106388c717e6a49c8a109d0ba448b517a0e85f8a71661f43d8830f723e6b872112a286682d881b42638a985aa4a274cf0c747c47c578a8aae50c4987b272514bf0e330c684bd03aa5e5b46b867286564a2aca02d2d42293928c17e3484519e6644885d12a24c508bd29a4e461a363f8979a716151c8f8f722e33c959450670ea2caac92b11628c678b312c46c8312f25a46c6792b664a689395714222c2cd1b29a40d691275450b0a71ae194389991412e4968b492a0ea24811ccd0ca1d4248af2244b82247719c5e8a105b25a43c831a95141943a822aa247cb51512864bd590e34e4b70d096a1a4598b917a29c67867862748638eb1662fc5789719a2725a8758b509335c5f85a98e25aea86b8611a4254cd03a8d26748914325635c7b96129a25c968cd515a117a2451912d0a71c63b87328222c4890b0773346189da9a28ca188d92624a28caf11b16e7b8a10b723628ccf16323665cac8e306742c7b8a14bc1ae5b8cf1722d448a3e0914b4bd0d73a4ef)
(br 170
(k 9 29 0x5f8f614e2287715e5c81c47b0fe668088920da28842ca086a2c8bf42c9f26643c1147f12e2bc9d544b88c331227c57925282588259912d22bdd501488e3d80c4ac90b106229de15e2c88f85793a3880c5ad216334c48b4972a38fa0b2092229590451c56504e8622a2669c61691f49695124c1f430cb10fe5086685a07f2745787118e334ab8b92361447794d2723a4910af5a48196549c4cceb18e30447d6d0ab8cb2da4e91f2cac493b1421865c94f12f29650c87ab213a968d71061c474899a824e469036845274064cb29a172589250622cc2484e92e08ab093909d304274cd159144748a10e4114668ba2242243887f2162c45b92d14219a3e857ab22cc9512d07d544bd14f0cd6949391f2da6c40d22cce30e2115392c22e45cd5915917242ca091b23e49c9d9572da074d89892742843903899a2c44e9d50b91b55109d2442c4bd2d413a32ca729e22c274b714631c29e3496a2bc24eb48d7146224d08c716a8f8b08911d6968509624ec274d69652e4d886391f10b49ca593b15e5355911f14e58c61a7213a08e4ec168b730c55cef29a16a859c61ae46c618a316a40d510ac85791f49c9d9331624e94f1a93ac4481fc3d2843883f8cb28c2c4d715924435c968a129a494b907f31c248fa2d219f4bc1dd612744484bcaf10c45d4312d2c44591b15125ab88a59270d63bc5b89721e25ab0ab22d4188b18ef2a29c88d94f36255d3733475)
(k 8 24 0x45c4f88b92746c2c677a6615ea884998e2dc30d2f0b933c244f71d617e8f8fa3ac538c316a2ac5092f28a2dc1148c97225ca783bcb927c638978c71de3a89b99e1d62e5430c332d470d4a8e284a187123e2e4489a51854dc5c45915724ab483bab21721a4388610744cca89031421ac8d8f714ccd04e99a2bc8a93b16e1fca287338c1fca591b14e3ac399330c1146638758c725c3049f0b925e19c60a1622e47c6392219a7ba561462c68185794e2328d88bade4bc1a4b70e22e648c8199e0d215e2747719e778588c124c28a6796f25e6589689294f544a092f28a4651f0cdb1246c9d9ee16e1464e89318232c625252561745a8952e213ab499a6b832c9d27647c2d4b128a2d2b294f09355c6a4588b94942c4950af1620e4cd0b92d254446d4d232234a28c219633c30d2517d664644b92ca464668ea1722caa296e2ca27466891a4e97897957454534959032762cca79511de47c5a4cb5650f))))))
(br 138
(k 8 25 0x3944bd632b212767497a5612b49d851375b40d159d572e24acd593718e24c5fa7a1725989b8bf1372e4c109589595e51c9ba4e24c7187323251424e51c675371f432cb318e6186255721caca5e624b48a31865b49399d23212f2d6ac96d5ccc08b32765c89b85c9665ba1e24e2d45f9653a458d430e315e6a42f487a564b4b693b45c24c5e8870c34b4564af2e66049e861a862cc749de17216d5ad2747c49c49ccb13f4ec5b89db021d2344b9032d6930d4313b62416e32d430c343c4f92756450c4dce95142bc689713028f874a567d89787193717e4b4b3a4e8d8b6832d51065a56b09411ca2769e8fb15947c5b94713e9382cae20faa192f091514c09193dc2444bc5ea1e20c4f92d0bd50c9597327647ceb)
(br 140
(br 129
(k 9 32 0x1ae2363483181d4d729e2866593728ad096b35a7b83fa6643c5f84e5a12368f82e45f8c719a28ca68f724a675a118435c8f88729a184cf0b919a62ce31810538c65a4690fa62c8f9452b20e4451473164dc8f8c1a4a28ea1aa60d74ccc30a78cf2249b9452b23ac4891f2368584cc2fd0b224e903728e1f48f8e927c35d4322e3049b96321ea784253c2d8912c648c879375dcde83933a4ccd48890d60c113e6ba763a450c1b4d712a538e30489ae4cc9c8c11472e51f0b1972ac8a18e9196a289c9476b424ceb0e928e47d0b1332d66186788f8a731c0e4b524a3dc558af2c64dc718bd11f2fc34ce90bf42c548bb93b46c494c329453c35c418a73dc998931125cc8b8e918642c5f8e331643c6359438c9c90b1963a4a2866b8a1648fa7e29e39450d470cd57c2c8771c62fc58cc309128e46c6b26e4ec334a693f0a228ca989f9722a4498c117e4cc6193b35c878b88d728e8fa7a07f35c65c3e94512e43c5f89358c678e30af22e1ee6b93d17e33c3fa861eece8538d73a421e9e9592722fcc31434cc18c2fce916c17e9e8d890f35ca293b1254cc7189ea8634a678d62d62b2a1a3e272d68879393ac47c758459d246d0b0a3a8628e6b93d1c6a689d8228761d47181f0c212214496972514244b517a0fa3684885ca6e42cac9451c643c6509297e30c4b8cf1ee2d86ba9a13e35c28ca715e2d4cd084b1)
(k 9 26 0x8f859c2c52f2869689e95928a5845cb020c63b96d16617e74865b561634bca38f719e5fcb8aca28e28ea2a3e27e2869694d29458d432ce4f4bf96d5945889125e304659910b95842fd710c3684bd42c14eb296328e33c608d11062cd3911f2bc594574c088951447ccd0f725ca393327a4b4b98cb53c42c5e8af3bc5b48f8ef17e2f4b2a3611b47c5952d3ac9d8d701a4a547c294f727e3442258111f5ac47cb70cd1f470d2f24a534181684b51a22a4578a32d627c6199611f27d670b19a11ac9992b2b22368f9c6145724c08cb2b24eca986133c4886b8a991f1a29d93311b4dcac94f08d9ae6592525e15eb18e31863ad650b194529eb29332e62ca1e8cb0a517e2bcd711b33a564a9a3e0bf224128a308a2e4311251f43441513b3426787211f4e4978cb2f44ec8f96623e594ac835b42514a687d1663ad0b0d71d94bcd88aea3e60434a8d9813342bc54a4a2e6a68d117a0d154c61a7653c2e4a6ab29e8112112668d22ca4887a2f45787712a0ca5c9590b922c1720489119e32c578c119a3586792f1f452c4bd6324a3aca79452b232cbf2c50f))
(br 150
(k 8 23 0x18e4dd2f30a15947ce912633c21c388d34e449c978933eca688f89ca0655ca68c111f3a44e4978e913a67a2e23eb696f16b29a998eb11f3bc39425e5ad0347c918ef14f5b4a39ee2064e4b78932a2274aaac20a947c618e9282584b39632da3ac998ef1628d84e4fb3444bcb8838a723a4b19612fc2827b9472665ac8d8c11965452b13723e13aa79632da30ca28eb1de3449592350c4ac5195514a31c758b935212a5b8fb25e3bc3044dd2f2828b9230aaaae2a2978911ca5d4c096d2b2162b8a3e0e5171665370b9624a09332c68d83ac95b122828f8d150d0b)
(k 9 32 0x1dcfb5947183f88911f1ee728c72824aca799a0af3dc5c8fa2562ca7d8cd2944acd714730c8d8668c31a62cc3e9a519e5a49da4e8b8b888b95714a6696926633c32d5113f296554a88a50fa2e4a98bf11b2ee2d2b286592e3bc3faae1eea7814ccf284ce85f96216232d3335c554ab9651661ac1c87b1f65a45c83e8ee7181aeb8a9e4dcaa95f28e55cb596923654c668c71f68f8ab8a7a3e595390234e316a5849eac628ecd82fc6919c8b8a107d294295511724e43f93330c6a42c438ca52bc6685f9964cc3e8b2b3a28451ca99bd47c14ab496523e32c47d895440bf47c669633364ac5498719eb49a52fa51c9993d312664d599d6545549993d34a6748b9ab29a5f4b08aba8e30cb949d0f09f21e2ee518c710e27caf95714e45ca193723e4e55d1ee61443d3d35c6243f0f734c35caf1525cc4e45545551717e8f9510d7614b186ba465fc72823e555512e47d0cd05947d711891c6394b19391423dca8ac207e578cf95211f2e42fcaf22e071972ae8cb18231c578fa3349ca1ea784cc55d4f43c970cd27a2e46b06b8fe5c49e8a532a20cbf96312e5543588922e7489993d30c2a28795526617e8f86b87f12e29ca69171c64ccb15a45947b8b92be32c9f8cd2e64dc418c2a3e2247295516238c9ea360a799e2946b9372aab28c31694f47b8cd0e31f4749334ec1a417ed38ab14e2bc20c8716b3942e49f169554bb852abe8f88f99e5842a230ab4a3e6683f94113e3e80fce31f635d1709f0a5624f705558945ca88260fa2bc5292e0d625d330d730c2a287a7a19e1722fd3d11210e8f89c9964dc728e30690a747d550a53dc544cd46d2740c29c35c28c7703893a1fc3d97e17c27d2f12f2d49b8c71a618e538878ab97e22c418d326e59ca18d618277841a8e17e8d8a386b25e2a4a792328634c7795e2e2558548d745c59a3e4eceb))))))
(br 94
(br 116
(k 9 28 0x5945449394a282cb852a3645c29caf25e8696b0872fd4729e48c3bc14a869333ac4351b10b29c4b8c710e30cbb0b522e23e578ef4ac1728688d95e678778eb0b551d711514fc52c579452a27d8989412ca574368a72562a5551590d22e5390a8a1a284a29272b21165c88daca48c5951710e33c54a5a15e07f0e686917254618cb17221a538779063ecc294f19e2fc5086d1525881a4a296d29e564b893b272094588955943bcaf4645cd21057a3e728234c323e4ac5a95915e21c5d9191429e84e44a8d64ec5088317327a26e2ecc724e3ec5294e0a547c418ca1f62328fa2e1f6998a392f1f64b88f91942c32eb9aa22721ca9791712e31d4f12f32c42ca888594a4ec5897e818458458d228c45cc317631c3e8cf0da4ac2c86110e254468308359514c49d8630fe2aa3b89707d2941f638a060ee5383e98616e128b309514e4684a87a14e14e7287107a24c9595222e5f95e186508579821865545d93f1521b4998cf0af4ec598a317e284b1061a5620c658a716e53c5f8cf07a47ca8a1a25e4ac498979869688b90348c13f2945492b1766f4ae86d11a3053142c0ee8f85494e2fc5292f11a2c44dd2312342c598b73ad01)
(br 101
(k 8 26 0xca3448c90b1f640c3692e0ea508771628a8fe5f86b0974049d93d26e1d45882a54d33c43d590cf0841751914d0832fc9e86b1372c4c30ee48893a3e22a7b8548c31ee22c5a8d10cf3ec9094d0bf404818c15d422c4653131c4546188d12a2ac598cf14253c342678c74c4a69512b2404688c15842622a44185497e19e3f94f0ee48848a7604896a5f8c71c6545270c72ac598f71c4248b709729c16a244688bf454a79032324048709108b47c878b71ee1cd39)
(br 91
(k 7 22 0x7f25a21ca90da3ac298770ea2344a8548548953ac3983894a3488094e0953ac590a5514598438b53041a4404fb1c62d4af117184294d105a95d1ee42c399331c42bc9d9a22a44194516629d1912d21a404a890b059124b493111a4f4549422160e542c4695231c5788aa1e11621e7d94621e97850a1a5543ec4186903aa1643c418a921c998a725e284a50af4e4b9)
(k 9 29 0x711272fc2e82fc5d14e348d10bf58490897a3243cb98939c622a5494d28610b0e225c6920627a28843c712bca688b8b48ea172b58d16242cc81a82172308b4a9216a869510b321633d154c42325790f0fe33c8f93d2e638c491a110f2e48a919266124588872e2778a48b53dc2cca18a523e2bd390b4962164578a50912e428e8594e14e4988795229a9c89ca2e14351d153ac8a972544688b10e32bc5a9012061fc678f709329c5347b90152424ca1101294938fb0922a44684892e21a0fe5c92124614a2450f0a54042bc53a322b277a72119276718d112e2444193126652497963256454454fb16629e77923067a6231d0b09ca767ba8601c5032bc7d1de1de48868a1e2842344890f28e42c8a8872c67d87da762a43bcf72662d42e4a710f25c4e4244af49c5904ad0b0f65647d94311a9789794e1fc438972424dc579010fb49c9d90f10f4e41fd0330c29c4542e50b3bc42cb329a21a9592110e40c4e5270ef43c5486892e75868842cef21e29cb905097251c7108d12424457a4e0932bd3b1a12942e4689412665953910f21c184970a719e5489393740c49c43d393dc29cc346ca31171864ccae95129e1172bc919891ee2846397f2d615e9791f14d20d0f061a1e45cc486b1622ac6888310f25c7ba2a292a2855d49262938348878f70d2ac9890520e44196129acc85084946c45c404af2a440435a0629296880a7216620ca38a92664e49592d16249c8d9170b543ceb08a8971424e496ab27784590f0bb30ca796d2024c4688589de858544af0524c4618554971a4499a1095594588391a21c450a1a0b218e508a49d61f4548873424e458ad205650f206619311de3e8f721a25e4a85107242c22c50c951261ac3282912e3dc599625145486d464c1))))
(br 88
(br 116
(br 125
(k 7 25 0x8ba7e3bc9c92b2764cca69032024bc288b713e091454b91962ac30d250cb47ca792308ba7e0ee8a99e11634ca395126624c598831de29c4b92724a30c8193d24632c4d0c316e48c5a94f2662cc6794a29232d0b0c311249555)
(br 129
(k 7 21 0x21a1228ba6e0fe34d1f0bb51425dbb1373ac29c5b0bb50c4186199642c0a218caf22e42c9e88349c27d3b11f0770c645847c8b57ca88a8a5a4944653b11f5ac29cab18223e6595723627227c96a4e24a97848848a32495172fc45c93a9a25d0d09f51c3f94d26e294618919762fc5089ba364fc4dca793b236929431451474ec92a321522e448a7a27e4ccd493b4044645a93324a1f82fd0145c26e0fc49abe2845445b47cd7)
(k 9 30 0xb882ec5f9d61cc57c1a9722dc1f44cc930b3244a689f0c22fc5b9ae16e968cb3ac938cb1725949691524634c5b9870b51d628c8d8d70d72345b875b0e2892b0b753d3b0eb1ae2d66994e0bf47d0b05d94228ccf12e16a578244d717628253c538a13bc4489516a16a53d6315e534959568689387e5ccef13346c50877a76554a19372ba1765a850a9e22c524eb2ca32c9687794e1123bc8a89133cc28b70932fc5cc968972923bc9d8bf4ac2fd3d18c4bc2467789789788949c6311b4ac8583197e8683f30c46c6b93b266654c297d175524a694127255446c448d20faa79654941dc2fc630670970892bc24cd714e6194f23e0f65f89514222c2fd0b06723e4e4d304d23e1862fc6320c0f66b8d35ac35ccf0970b929c4a89217e2246b96e1862aa49982868e545c2453f04181254516a8f95525e1d69583ea4e06b47d390ef56434c8f9222e223e4dcb546c4dc9291b15e47ccc850a2ea385148b8a712e194d69bd116654c89592821899e2365156509112647d0b434a508f89f1f43ac8b1412bc3b8b312e17e538cb0eb30c5b94d0af05d2fc5b8951664cc2fcd70a51662dc7f03f96ea7861aae18624497093152654619828b86b8bb1464f46592b2ac29c22d1f1ae2cca98d31761fc9592328a1b4ae92d14667a021de3ac8f95926e2cc5794d0c145c4ccd30bf29c27ccf03396a5297d0a51d65b89d8eb22c3ac34d1753c28e8b88ba964548d92f29a5149198642c3ad3f10b32d19)))
(br 101
(k 9 36 0x14345423e48c959552da5793b2a256496887a2a24a7b892a92535272e65140ab29a93a9224a3dca88294ed0d07190349c508892561549192509f484b99454e4ae8939152ba61c99892a068d85785790328e8793310f38c9b92b087a4a7b96d1f60ea2443f1525649693b052514aea9e21a206a7a3222a85849d0321e534e597310f12527c4648b21a2344e92b2bc43d5d11f21e8d887a1612243cfb1250754e41d51909223429c893dc4644f96e6685789b9f622c4987f121232a78b308195e46caf95d47c2bc5f0af1563b85590621e67857ada2765f8448fa19ca28911cc122578459424cc28d150fe2cc4185793a48c234fb03f1dc224b712613940ca711b12743ce30bf42c19c51d19534c30af13e29a2c6d89221f45583e99e09230c5f8f76044e83e9521ee47c5495521651d6d27e0fa13a6188317e24c3dc8b0f72448ca760a4ae857a824cc2866787d23e3dc959712be2ac599331f642ca70915150109126624451ad649caf92f2721068d94d30ca39432464f4a892d242242578498aa0ce8094f13a3046044fa4a15eb688785096a6681fc931424dc6795129e1dc4a8b751421e405491f44e49291529ab485a8a48fa4848c9470a6548a79212a2514a49571224349592d2464048c9150f62bc4f89312b5aca38ab2868f8a4a820a924a3e96931213e358929420a69c83e93a05d1f4690488a68c895075122274b5066a4a27c3e9060fa61a060924948692111224c489392d64ac8c8ab22a554af94e166115124a729a4948790d08946c2d4928ee21a9c88da662668c8274b51663d8599060fe40c41a8e15d4cc4e8a931229c930aea2a23e4492121e1529290d2324e4aa9467b8a790127a524ba94311218650d2310f49c43d2f29a5b49c891922206968a49430a94fd1512d21e6685a5215541a50d3ecd7)
(br 96
(k 9 33 0x4b88b89da1a0928783e9524b41f5193325a49c8655174042344a88b564a08b683eab221a77844a3e4949ba9e22e3bcc32bc25d4509721e4188f89524e2acab8a30a32342bd170e63dc4b94313e20d0313a12e5980c6868d250ca6844a020d28b83684993b2022bc818750c63488311a2547d0ab91b276a486327e5ac999852ca53ca6a1e21e1f47ba8a2ca0c8292a1a02534ab91b28254881a5a28213d17e4e89f21aca8b5146234a7a4a0809124357111a1444e83ba2e4943904f56328aa494329a494490890731f55113b22eb48a7897a661126189f16a1268b9250420fa3a897a1a8c88b90313e2553935c21e3f8b742c55c6b94f2564f4618bb0f64e8555244a8a32da2068c89322e26e1a4af29a2820c844872544a29690894e44055909215e5b88193317e2dc8791b28222ca90632021d48ba1612a1243489d1555b4a896927a0fc859593bc2d49f3ac0971d4818930421121ea322ac1489f05250f21a40d192162e83508a0fa1544f9692ae3b9650a20ea9688c8da25a3488c87d4940aa6b93a24a464b312506a1144b86d0e44353907512440c9c91a564cd)
(br 91
(k 9 30 0x3ed592aa6c4cc91b2d24f42e48d8eb18658c5d9552e24550b21e17522a448412ca46cb38b90fb50c719550ac9a6092a888b2365d44e971434174af1155a58907d9ae092529522ea434b493d09a1dc1151d45286d13a0fc3096928245c579724843bb121a85d48788db122e94314e455191852ea1128685d2d24f4a105197212a8c89f1425045555913a9682e82496306a46c2253b0e66158913b2a433d271c67b845c8b21e4644f92f0492344a8a907512a5143288d0922e8a10844ec2868f9ae1cc3b845c5d0e63dc5d933186ab8ab9d66641752d05d2842242a95e09228475ab20850102a89d90d0348095e42c998d30ba5291225c2d8909421842948d089514939511d6334598b913a21617286ab2172cc8419521f62a52d050a7a3acac93b232b4a9a21a1723122a2469ae2d26688918622e2bd4f43c284869a924e8d8579522429d86251721a47cf71734652509d8a32245c8cd1660491864948da1a2e4758cd23428d1910d2bcb282cd172328092d0a71663484493e17e29c8b07b8af45ca994b2664bc50d231ae49c668b91d646d21119049234b28779122ca5785a84547c464b311627c5fa1e13b1172bc7583da32d293314e2fc5a8d31124a89d880a8646445cc31724b49391b1de4956313b1255cca7886aae21a9691f067a2e27d210af0892950108f98534a50c86912d68e33ed39)
(br 81
(k 9 29 0x3e8669f60b95254d0d74048a92d17529a8c88c835172ae85c94223e2bc759a62ea2bc8192d142678668b95041128c89d2aa3ec8f9151425a8a710d10d2246752125a4044689211f35ca914b0cf4849692b2666749191510322a7d90110134c22a6b8b523e674f711f3bc1250b0cd1725d90333cb194b27a25c308491425246992b1d63345a9231662e47d90d26642c42cef53411f40cd71d654a8624645440cfb1d61728585ca1e60c9d9862ba1ae818af12e2321ae2e8af112544b505d50425d0b26634c758c314e2ea674490cf1c642ca883515e124488d31d62e46686b986092538678af1741aea6a66089175414346549b9031665acb494123e4f4548b5a569388c83b9722a41f87d1268a81f4448410c2124d72821744893311629c719273dd1b05783e8cf43c5d8632ae2ac1f50312730c4353b143464890fb236698939ee14a1f4d70cd10f1861fc5792f2aa40c8908323e9d8f706135c6a4451034645992713aa483186b87529a4bc1f50f1fc458e30d73ec538369120fe5d8c30fb34c40d192e419e6b952928224b524a284458c31d629c469271a6124b196d2b233433c508938af9de33c57877a5e43ccd23e1fca6867b4a1225988d0ef23e4ec46d0f1d61ae7b9592ec47cb18b32e6698112778470ca5643f86d1dc224a111624cc343408d294578a129a8789114e3acb196d2b21c88791f2364ec758cf17230c539332865b52105085397286a5a0b935c678908c222c33ca729a3ec35cc31c681835cc311f53c7596324256433c4940539)
(k 7 18 0x10f1ee0c65cc67a3219a468d32061fc3345395e21a77840ccd21e20c338bf0fe5c91f16a8692109d4941dc971214e42245da3217643c8307f21a5985dd0f30c4644b881ac65388797e20651d1735c21a2e9754546248ca162a414a1a45c94d434cc85aa724f4548a8a5a67c4dd6910d1c661892a8216a175150d73dd2709b9190ba8691507e5549094d17142c42d2d1264e4eb))))))
(br 82
(br 91
(br 128
(k 8 25 0x451f62544489d8b098647d89266ab88fa8604a9f6388d70ee3ac9b8e327e45caf0a21c61088b14e2251721e4cc538504711841ec870c4b4a518a798e0f458d451d62cc5450d1160d747c9d8eb3422bcba989146908419ca9c83122869c8e32bc892ca084b88190521129d945344246484618d1624a28eb1c64dc9890b22e2cd4d0718d242d2d09513908947c610420d44e56129a07a5347714321e42c998c313c418bf1661121a4a925a089184710712667282bd1f4bc224a746404d21e9c9120c42d85d2ca5c4988a966414f3ec618349062fc438cf29a3447156430c45c3582116651c7b9891f60d26187319e1866382ed6316621c6792d38d392e2024224290891741a94d33225ca114308333c284c32a648c398b32a24345bd1f26628ca28972162ec538979d62fce9)
(k 9 26 0x23e24e9997735ccd8b4aaa30c224cd0af23e9c8830bf38c2ed3146c4f8c484e53b14d55d1b1412e445d7329e4c4a299951c46c8c8b91ae9182250d0a10af2253913a664225191667b87b9a20e221c8d95724228c4589d4b45485c493a4a674ba9232c2504cc93114223e5481768b88b1a27bab24e450d2d09ca3e8caca2de23e4ed3916616c224f73522ca5c8a104229ab8844b322fc9b8b8ad24b4acaa21761712325a969282112a2957069084d4955434688b93bc47c578971a6554a59390fe49cb28a73a455c998d713e49c2894d0924e4ac8b92862cc4cd3b2324b4eb0a1a2e55c12d595172a4598b931208a4656126629c2e48b08ba3e7484ea9a092a8822d2d30c2e4549a228a51c8b8a08b512753d5707727c47d7f1d630cb19122a221ab288910e22e2e531242344a142c1ca224b1a325a41a4a110b4c4b8896a72494b98af27635c61091898a368f93b1395bc47d651252ec33d1713b3dc47d192160f69981d47113a1849c89c9124cca684909a2e68c898a4a5a84ec9d2cc47c2255754423e4492312a4c4358631ee5784493330c3128f9192626882ec7716a4e433c9985aa3e6b8a69061722d8638d223e7b8bf2ca2cc2e44513b30c2e4449a28686b92121a0d29b91f2722cca143c42c928a12765d447d1710f594ce96109d8a1332449ee172ac842c2f0ee96885a9a242a183489da4a09448467c6792545da107f134594a118629c22d2d1a29c849493a7253c9798928247cb490b51c47c3ba660971d44489f1067183dd8328e594ac85b0668e23485113a29c9990b25a24a5c8b2942868918868f72848f99910f5a435c9d07f19e274af11f1dc43d0b10f344a6a622724842250b3a4fb))
(br 116
(k 9 30 0x2666b8bf13e0c4b494109990b4645389da2eb2a0622c4653f1a62168d9230a72bcab8a114f5449792b24e3bc5942ec34857939225250594d72ecca94713e5d4b530614f4943589357c2256d22e42c2fd4519b564508819a649c9da3e04bcef154bb26634c4b92722e2062bc8f8511561f4929170d26b90b0d292647c578bb06e114bf16529c15440c779862fc559271161228f8448a212e47c6916523e6990b22e338619461a12ec8584d28a2488f95f0d74bc4986192f3bc8589713e2443491724e2bc1449d97e5aa1a1425983bd1f14e21c2888d0722fc8b8650d25c847c5797627cb792722e4cc538ef1a62165f8a1484176154284490e22e451a1a2cc928a9122484cf0b519e7d8ba8818d342cc195728a49491885aa22cc8f99513e57ca68ef27614e6b8619f62166792b4c44844e4908d72ae50c9594b1064cc30c5d059cbf30c4687310625c2f85110e2549105f29c35ca107a22c4dc5387f2621544188b29e35c7b01ec552bcb31560e50dca927e8b8909d6216514728910aa4fcbb0458a940c348af2b24ccc193103e976758911032ac9d871099ace8b8a147c30c47ca715650c9f9751ca1cc978871162cc4f90b48c5cc618971162cc4f9460e50ee3889105220c5388917e1f48f9231162eca28a333c2b24ecb195f16112e48857a425fd1713133c52c9c8a730e21cb38971fc4ed3f28e53c5489f15642c9194523e22c998a33ed01)
(br 81
(br 156
(k 7 17 0x44a361a22365aa3e3ec684f74349192108f96a35c47ccd1761769d8c31514cc2bc5d8b333c0c4f70d09ae342a78d11225b4544eb2b2aea1e0e23445ca5a1ae3ecac8b925a50c11a87a3eb288d9123097525a4cc728830bb1ca5a85c91618e7d845aa20288e2564b699e0f43187725a5788c92211233c3095508a5443918681835c890614842ec61a324342ed0f0bb3ac30cd10af38cac8831192cd01)
(k 9 30 0x19908f90321e2027d8b51de38c4bc75a1621e249272258925a4c41765492a24e55d0d10608794f0bb40c9d8eb224618d76252500129294120620690912112ce844aca21a8592d262c49330a9664698c346c404210929ae8195e1dcb523e0e5484bb03219a248fb1210e46847533ac489290d6644955112a29a808d307d0ea42c4a90d2026392d26220c5103ed2f1864cd0126243477883244598494494b533a2544892b15643480b124c46192d16668853446c6250f1869291220c4a8448e221e688618a942c3ad0d125184489311660856909d020a3e434d72ea4c4b08ab29a4b440d2f1de23e4992109691f6249388742c31ce308687f35ca69631264bcaf8872164ec71a3626223e928873321068196904d4849da1e5c815e30c668eb10f4ec22486a06a69512ca47d893521894045788b21e46c778d321a33435cc30669127d8b517438c3525a1c64ec668ef10d3ec61a4a10d2d46192d34420629a8688b15e33c892ea38c58cfb1254ec224d15a44b49505d9125a4698511a24188f9662457103b898a064b45450d19d3ecc188b2762ac43972172b28831662548089156416ab298916624c968e518e3ac66851da128638c858c725e5d4b589f2e42d45caba0e25488b1592442d41d4712d65744f90d116448565a11446848592d25ea6828e678c715e60c488d32565bc8696350c9994b1d62cc7793b0ef4b487a9e1334bc8791b30c184859a219e2067b9632663bc959472ce2cc595a949419e9792528620c7191f25a116488f712527c688b35c431c9d88b12f30c4ad331a220c718b340519))
(k 7 24 0x21e7190b14e22c4c4bb1a23345a8b305a8bb2fcb90893bc3bc9d1691242ed2d087aca3351907735c464f70932a430c8b846565434af1252fe38c968539aea889690f4e44cc7185da6229c75ae61a62d4598759a22ec21cd71474641f887abe2627b8a92728f84643289d2a222421d6d2c645cbb1c64bc464cd2be23e938a91a630d03))))
(br 58
(br 101
(k 9 34 0x4c4262464b50a2234711121746894d06a4943e85a89222a6086094608c96a4895726631c1a8490fa4946090f25a4054f0c11641ee9894d06a2749690119e28c5388728416a5582d4913ec689250fa3053b050922344928c121e9c8b7050844a921c4aca9e0d28683890d2448d87188908d0e527101112688564ab89f24e4e48d8d2224c10a71592344912a1429684887f0c62345183514e122224a391b11a28ccc9511c51505a8e21148d8fb0632765093a0fb1a28692d29e292929732462768a85a8c12245251b16421aac8d4a4a3eca19815a416a8190114627c868951a28c82768fad623e939a314e3dc292879f650c9185aa321f64651521a46c3ed6910d21e524d11471ee38c3395117e34424a4a9895e24a2029889291f43499898a2a2628d81a4a11124e45188312a2fd0f216398a693123221c9d85f13e11b38c4493d2bcc195f2022164548097e25a4653f09793a1c457d2740c6085643889d0725a84cc57ab24ec2a90b0fa5085a92612e338458521424f8858921424685a92228c25c48a322b29c83e8a12243041fc913441643063896a3449397e1422744593330251c27445ad21742488d1124948a9391a25ba1e6182850f12518527a4547b9612021dc690a215e2ac304b51f41ca92292148a49f62021a4493522d24888a8e221e2dc1c51522404234a1a08b08b244ba93f29646c9191f2764ccb5146494618a716e2acd490d25a1448089313e8c9ae989513423dc4391f2663ec459031ae24c3e8c72d20951c4af0c3274289710720951c46913e2ac538350ba0692d4912922326882ac2bc692748c84b96a186518a70721a22884e86a5c4a889f2921a11a4910ba8687194f1f629c7b89f27e5ac6888729a544b2a7223242c4e56513a9684b49d11260843c59234cd)
(br 91
(k 9 27 0x342274c310e494494c130a19c8a830c6901c4e31826185a8fb33c2082bcc70e32ca6189d30c4b87f1824f5010c308c30cbb1a41863885222e30c368c10d41a4609a611a99942ac89088795e38c45d0121a1cc148cf1764cc4590b53c12d30d592fc1a44394e115624508c4a1a4045383047ba2e435250a31448904f8a72d4490125172361844595e22495043c85a6221e5a8b20a4d49252362b2869152022542889db12124d10d10719234eca78871ee42c8f8ab14e344b54644b41a521071434435510fb23e8084923615e4a8d10e33048ca722322ac4e94d0fb15c618af13e07da1a45c950892d5570af13c2ae448f634c484a70c221a4e4449a20e24e48591a21e55cb29820c12724a86123627c538f72329699a12a22ca693924a594309190bf137404c122a28e4e4b508942ca184a90d4b44e4a73ac146604b29570fe20c108512d4a192518645c5f89f18225443c9d089284539a904e8d27d844a024b4d705099e07f62445c8fa1a23e7d83fa660732866051f1a44cd59274284284cf20c28c8704ea1e9084f8a31f64481dd1b1de2ae8b96124253850a5a23e4b4c282d97e7242852f09d6042747709a1a441850877234565650aaa5a2848f92f084248ab9820a26888691285846821c5311634cb293b274618891a2142538ab4f442c4f8e5272224418ab236304998a315e71886a3221a276618b09f63445392d454b9)
(br 96
(br 129
(k 8 21 0x9f2d4578c712e4ec7b8e30f7334465172aa1a44e88d1421162d4a8897142234b886913a6b8578e528e43c758d72aa1a4a89493325a4b889d1f423e524b49725841c447cbb35ce489711f54447c511954f42ed6313d4ec2bce31a1464146ca9ee9281727185589f13a8fa4a332a885244fa4a289390e3564669473123dc85a4e27a51cc49392b231c4490b15e1ae8c9861ae22c2bd1726622e9d8879864b4115392162b28ca0214211616a5f97224e47d171433ac4f45454923e6b85c91b57450c8bad20d213e35cb9176544b488d55c2bc274691f4292459690fa9282c8f733445c5088b93a1c86393f27a2bcc318946531)
(k 9 32 0x8b9ee4fc439231c622c698bb0891868a86d2d24cc38ca30af46445cc71312d42d49713a27c96853caf0ee1a24f9d60fe3ad0b0c32024185a8a693e5c8969311d64acb889729e11642c8ba025f82fc9693e45c2e4872e6216ab889232254508ab12e1dc45caf2aa4e49d9de0af4c4ae9392d24b49988b17e30c75a3613a14222e4cc61b2a27c5fa0228c47ceb1de32a8d92d1174c45d9691726b832e4396918e2fc4a8eb1162e4a78c329a1728b8a125e4cd4927655c45d2d23e224d0955272938caa4a12d27c3b9692922ac57857a624e46b8893342e65c86b8b586312a27cd68d10cab2e2bd274545d8a12aa4bc8d94d5244551f1d653c0999de16a4b8bf0c327c718af1a4274f7092a485c9125441ca4a594404b0a76202e882e51546435ca8b4215324e23e998e313358cb98eb146545250c35c44993b312595690692924eca88a14e4404ab8771de2fc284a895e2921dc27c69454b28809d62a22754d12353c4ac5f8ef4ec4ad272aa1a28f836a72ac89582846938c778eb27a47c5f8a31067443ad1b16922c2846191727a6b84eac253c024154a112b13b2fc6b8c710647ca78af1a49e9720b5ad23494f17e1c850a9a15e15e5088b29a28c30c5917220c7b93b13e276524ef0b52a24f4b290b12e5f83ba5647c664b091f0faa788b97b17e47ceb56425c4f85c9862344591b3a268861969494674b2a321a24aa623424f44e8b93350f))
(k 9 31 0x1ae4897638c4188b14e3bc4685099e34c244cd0af24c24aa489122a34c468cd25c4a82854927413ab490d1de1247b9a10a233c668a70b29883dc89344454539d6292858448579222549284a9a23ac6985a9868c83ac3896a49c449150b542c9697e1032965cc918bf8b0a6e5bc9784729cd71a212135ccd0cf28e4354310324e57c6893147c23e5da1620c4c493266106718939de14e47ceb0eb34c434c308594e5f840c8f9492de4bc5f96a3bc7190b27a1444193318622475a3213a2bc2464f57710622cd7131126778cd10e58c758c317e4e50f09d10b2ec57a2a5c8ac86b86b8423ac61a321445393907224c2251946d892ae2bc2b9512ca4bc4b89f1265a88c8fe232558a71a60cf1c4998d307b10e778a713e9c89c98e1124c48d08930c25eb29815a42ec9108196a1c99a02d5390fa42c819123eccd1ae255711191892d49895912aa482d42d42107214453a324e4610cd1863dc9d043a721cc2669c9860d43882109785a99e1cd591645d819e46c5d8729c9221f46b9420bb3ac9d8af24e112678c71a60415c48d1f6342ca8d70921843889d2624649ca4a0e22a2878e31de55ca192d27624a5253104354925ae8a9a0a27d96119a30c9088fad20c310d3bda14e416a3887f25e594489254641fc2328184d6847787221a46c2bd0327a3188691f27a3acd30779768582892124a0e48586331c2ba4951f1860eb4348197649c7185da720fa638a78c623e51cef1a621a7d83ed4721aa188d91f20655881855a1a43d2f10d0bb43c44a9a0ef29c4f88729e5946992718e85b1225e14e22c7d94f0ae21cb298342c8188f95e19a9386688743c6988598e1de998d0a3225e40d3d5641ae3890b26627661897ac227c4bcc709343d152e4a3))))
(br 116
(k 8 25 0x5088b9312b21548a99e1c451a0223e4f50305518445527186494af12b22a154308690e24cc3b89310629c7298e10145c678b3434639522cc9198726645cb588b29e34c308c321a206b28618a90a280922050caf1461dca1404b70c346c29654880a064ac9e951236454868c335c434ef11f3ac49c3b94f2623ac4989725647c49ccf1de858678b286751c22a5788b27cd484d09f29e4cc34d0b4ac0ce31d1524447cd70d70a74f5250254e40d28aa4212b0cf126578aa244454c70a11b50d2e40aa35d0115215e405151124a84c435d152ca1dc9b88327e5042bd5929e3ad171961d62bc638b707d21c1093710345c8a94147c40c6b1174ac5c92723634234a45d012a22e4b28a88da5d42244987f4550d0893bc9e88b88696e47c7590319618d0b07f494c1)
(br 101
(k 9 28 0xa892510ea48d72826041282bd49159304a69414049e8a693a10ed0892ae272430d991016a4275691591449f84e8e20baab22c95127a6684ac490959422acc10652748592714e4341ca4e8c14945653d1250a15243049d15449c998c32d28a83943e9a927a9299a34830c439011ca2ba34942268434a12540a125629b12454808ab1ae29243c7d13b5a43045590118c99893a160a12022dd8913a30c8a80d2167d89291b202484a712a44845453834a663ec4593a1740694d05393a9e8a4a022b26687d244564598ab1825c49294731246c80844a1e524d11210459ae304a09ad242242618d128a4ad0108946c5655112a9c8a783f8718fa4ac3196b20624c4ea62304a68a78ae26292863a8a2064945188924693848843caf33c970d60af4048b03557499893848a0653857a3611f494266928cf08b4050f11219e53898a3614e8a89594d21e4947d0af0af43c8182898e18c939f609d33c8aad20a646c8f9566b8a68a393d4948a95914e22cba91b4844c50b035344a9)
(br 91
(k 9 27 0x5d8c15649c96534246c928210e6184348aca02186ab8a92e22c64481684e972a68ab10124a438928808d2544515391126b942186514d10229421425c81528794245cd70a12249c89a10f2eceb0a11ca4842850f22a3ec758f70a121d2710b33430c8b9532d62ec43d231234fc33d271571864f48092f4544045f0eb59c3ec45d01172a784550150c2a4f70a10b91127da4224e53ce30929ae8d84548789f2e4558690ab1f644895182868929172de50c8d85da1a38c7b9de21a2ec224ef4e4af10f054a1e564a18e32721869093f10f3ac68a0214252c758d11c6868618d119a19a9c8eb26ea386790f1d64fc61972202a88d4a7a04f45c45d0f1174dc298e31de5d8908aca2e998a7871a427b89c93749c3ecab886b524cc9e8719729286787da025445d8999d64fc9e8f734c2e4388c122e4cc309371128a86890f2c24549e93746c27ab0ad29d86a451112504a193b2b245c7285c9174e46685793b3dc3054509293a90857d0f4c414e5c9a20874949893b2b24bca1845a36344a297528229c8b95221e334729472724bcfb0a98a9aae8793f2369389c8a933a6543eda90d74ec988d128a8086788742d1f)
(k 9 30 0x1ae3ad7104249c20d031ee16438866a722444b8d1166254548548bb4c48a850a16312042524c487f0921b4a8a1a14439850a721654953d1a142c4f4ef0d721c29c891034840d49110d454b90668fb126134688f714220c6b8a715613a21e6691b3948927242cb682c9220a12250d1a113a1941a93d032908a4a2a4c417634c3e89719a5d41145d8e20fe29cc322a2cab204d1ca4498e1420e26692a2b25d47d8c71864e4669410a24f48585093d164908a49124348a8920fa1ee1768083ea4a6b8a19f6564938d3116262688931d6549461a42ec45c959370d62ec9ea1e21e4e95129e22c13a30d0f08a53ca395d0fee288b8e55044bd1f0210af4c4f70a48a09ca43cae9611868a94f00a0f71a5992d22e4d08a12063e8a4a662244f4668128a493a0e41a843c9d2e45484204228834b322243e8b4b2a544224e5494172989a2087a9e5d47b85123e1ee43d3b1526f54931251432a348550fa594d09510722ae5851528a6b8ca90f5a42a4eb0c35641f48b1a2b888f8f70d740d390166619612864c4cc8d28a810a9a33475871aca47d0b01a45b53b30c6bae253c2254508a22c35c7d0b34c4938174892ea18caf0a21a52741a5692e412e2bd710e638ca09666b5490ce064958831762544eca313e1c4288ab0312e41c9994545c45daa208918628c578b32d6a0a720bb4544909f2723dcd10928d25440543430c27d0d0ae2cc718978b3166618871524dc8b85743ca192b1c642c1dc454d725c28a9247c7b8618690fe2762b9512bc9f844aba1522c661b322c25b4ae8453325154f0e211f29e4bc8b9ae9c82bc388951061dd0f27e3dc8f94f0b30fa2bab21862ae1aea18c345c4bc5194b27631861aa2382af9450d75344f871156574cca6215e4cc4f9d60a90e47b9a20ee30c559990d642c719591d627c45caf13947c8b404c1)))))))))
(br 133
(br 94
(br 160
(br 132
(k 9 36 0x958b0848a8a49c45ce523ec68a28b20ba2a84119d0cf16e7284ace522e49c46b5226c5f9850aa7496706103089b2562fcb38c712252a8a9887294565420c7291f2622ec1852b1823a4450ba9456342c92b061394129671940d25b92b092304ea97f28628ac28e52d41d21658d18d614ba95728646c4885b9964a828c4d5241462cd5d0e95156d1471765c4b686523628cca92b2fa59ca4b9231a1465b8f719e96840848a621152f2ae3a4294bb12e3054514632ca195d0b92345343533a614a489b0bb04a32c4d8991721641348319422d7105da9a5a8950a35b433d2d097867a9e8f9ca12a1ca1224c83a3045c8220d651c3289518e7d88b9263dc20c8f99d0ca2ec25ce91262448d8cb2da19e518f717e2946159427e3dc7792311e534ab8b723ea29471a91f64ace50a35745d8415443dc9994708da8ed1824c632d64b45488316e49ca788f09ab185499e23eb285ab0a0f768c5a9760a20cf264690aa51c638a312626c618873941d232c9987f2d4264b7048952728c10a931c4692d0aa254898eb0e630c2d4ef13624e958659ee2cc6b067a36698729729e84785497b4f4a891313d2dc19e9e8bb20c264b50912e43e82e4b71042dca38ee2cc4bc9b30a2a22dc4197e13d58c3992346c2dc0e84918244ccb097a262ec26cc1236615710b316e72a2a2362a45f8450fa2445989192b12e53ca391b12f45ca516732c254294c722e2a4a696e12a5345511711b53c2941a4b74bc7d87d1664ace516512f1dc5492d2563ac32cbf47d01)
(br 116
(k 7 23 0x1ad3127e48c8f81d63f9272dc2495d51c5957129e26c167295174ccc292f32a434a796e1845988692a48c8f8a340418480aa223e2d53d117484404a299e24226c8b93f2262e4398c113f33c7786794695822cbf11e25c4a951166264618a31823bcad0c317e5445c94511e44c4acef23e4985b965166684479232021f43bd5127a21c958c3236484679760eb46c9f91712a53c898bb23e33c569271724f4b10b912745ce5)
(k 9 32 0x52862cc310144c45cad2d228c31ccb1a246c7785895122a46d330c360427ec4a564c889a460cb624b4a4e1692656d1452028f858d151de9e8b499e091294638a31de33c589014b4404a2a9e10a10159cb490d2a222c5a8a31012c44992714745c9929a07f21a4c98e3045d9d608b9664c90d0c728c6792d176514568b211e22a5da6224e7b8404404a513612c938808ce25a568b51ca4f43ad151ee38c1a4cf28a21ab493220444d810aa1043ad3113122a608348b22ec6896e0e29087d85d84db529894f038c9b4c45da2e27a968b39de1ca6788aafa1961961962c6146939c63ed1529ed494d2862b41ac85015c436a469a263949111521c4548989209a5288a89895a75832ca38fb4549b8d327e3048f94f0ca5c45d8a529a39495ad22d244c8da4224e6749392246cb88489de2b47292d176304ab94304b9222b51313133d1525647c26d4f10e2949088a8923ad890bf0eb4f48b0938825883e9332aa3ac458a32d233c8d8625552ca98889b0a3950109b12d32cf70eb31a6a4b188529a4b422c529331d6898529762d4a28979432365549695a25a9e88090e394135272d21764cc938eb17e4c5151134846596e54844d2f29e47ca183592d1de46c458492a2624a3a1a046b524896929e9e8b49430ca514598a54c423e5196e4844849890d5342dc11e9787734c4385fa3630c4d8930e324424cef09328c09b4bc6b11523cc49a110e2fcc711f50c58871a9e48cad056a5e4cc938870ad25a5b9030fe2c4a882194650c8d92119e53c918f755c25e9385ba9e2869694526e72856898a5e9597218e14325e3ec618cb23e4fc7786638c5553713351d310b1a6231c8face22a58898916266248cf14d53c7b88a90e19690897a7a2625542fd1512d4f42fd372563948f8f712f48451846d6333d27095162808b28b512d21a42856a2a3bc4b4a30851244fcbb04b90a808c13ad49)))
(br 184
(k 9 28 0x1334547792d18ea898e9e9652ba514ce8a11f65552f15760446543096a9243d2313d22acc887a6e1191361ca24c991421d4c72a22322b49715151c264ef0c730425c438bb1511f6c4aae1168fa2624618e25caba26b6897897ac63bcce97527e55c60ad20a298e3044b95744c87a9a0c74fc31d2f0852a4a894d14e5a4a4872a1e47c67a0210a514999990c4a8a2ed150821d4688552dc50c7185a97e5fcab92b1de5549b89796145423c9687d32c454a68b25b5770c32322d28a9550825b4a28a14844bd1b04b9011166194d21e33c5b9d212218e594aa89722a2fc9b9691453a4659212364ac899861365b863aae47c678f7434484869191221f42dd2f10d3bd4f0244348a75946190f32a9793330a5f47796d27e2fcba8fb23e2c20a94bd4d07b9968a9511821a21a5011015d45f88a9de0ba8f843d4d3a54912a44c4641d5494ac1328c94d5741652a45a9892462e8898b29964c97d18223e879a10308471342a895132958198c78cb4acc489916e8a94d08992e21e548810815942a895132748308b5122264c689522c12e7494d11e2dc9791323e22c69915082254728bb292a8a8a0a33427b8c722a34c11e5198222c4accf17e26628ca396e2ca454a697618e1464c94e0661de4646394d1f629c8092b23e50c3510e2dca914d154185454b50911509f90a22d4914610a2268a9320b23a8bb04c97e80945149534638a38c730448ca790123e5688a9012dc28e9696d1463045d8ad0aa404a894d12d2449eb3212231c514bf2a42dd0f08d952908428bf0fa51c878a91462ec6188792e3bc4c84c96a1de9983596e5343bd1325e254e90e91de53c4b95111f5148a8c71132dc4bd0f12d17e46c5494f21e54501424eb)
(br 190
(br 88
(k 6 15 0x5c89091549c544ef0d23048d843d155a450c77a321d65496a304a695110651ca788f1224648799616a7485199e18680913)
(br 64
(k 8 32 0x1312dd45362714609c934a675092ce6a4a18294a2a12c6829109594d699130a2b4212528608ea2ba6354d46446495042549534a296a214b684c44bd755248992b30a8685a9a111e574529190e2154608852123484c5752a41dc5692b0c226cce96d34a724d09692921246086d30a214869193a46341854548413116e549132ae064b286d1225242c8d110a2545ab1a54486aaa2427289785a847aea2cc389462125b8a729e2b44d8850aba92a2849a261f6348a10514844654314d18250c478ad3221c4b489b1ca464a90ef3ac4a95503ed2f21e60458ca29965948d8d342429ca92861c44a91915a55531028a123ac619d29e8a896716528c16e23c4d84da8638cce92b21e9892110955d2f1190b1aa28498510e3aca3a361634bc8994b24657ca99572a2484389433029e84bc9155515)
(br 52
(k 9 30 0x152294728a72ba1228a8752020ce43c43d151151d4458831152ec438b3095a8a31aa4aae18e808e5304c0854826ca9304538a12025243047514ab08508c14344c42e93d464395550a948443cb09722322e49593d29e1dc418ef11a21c458bb122254759270c1152508cf1662d4710c314a53c95927292434908eb0c242844d2f286286b48608ea2e48c85a8a521241860a1a232808979ca26249c898e52a651cae9ab2fe63d2121e12f2424c4b955424e9096929e28e8490d202ab96e11e3bcc299d2da152b08953122665984f54f524245431c62148691910e25e61871a4e142728b294a10a1348aaaa26290a3628a28ab4822a92254a19523043581291e2cc468951421dc5b8c714e988750c4a56b0860aba212248878e225649c8713151c12e849ca14e80826d315543945aa4222a42848a1a14e8c8638e516a8985a9866589792b12b43caa88d2c225435921097404514e506b3044853d13d2143ad0d04d0a4a127293d21a2e4cf1654641066791314e30cbb09e92b10e5a9611362344a8853bce9)
(k 9 26 0x4cd1b09112a514539474c44c5430953a44cd5710d3dc1d287a421d29589887132c196879572866387b8a749c4049517252449262514684eb04a332188aa8da1642e4e512131c50d610b915a308b50712144651b061a32524b093124429aa48ba9ca514d08a536240cc091933a22aa8961424ab8d084d84918e849960a51c4479570c240c539d206599d684aaa2a11e32c910b9136389450b5604908ad1d2394535191a1294429492a4511511d2644cc8868545456748198f2ca8c8d09d60fa97949262608a693f16e3a4608a10925744642dd091d2a2898aaa2aaa88778e95245a4a90a94843bd0d05ca2a59460955292124748a92a23dc8f1314042e4388c12c25748688aaaa284a6898a3221a4c5490613a4634a91154842a4849652aa80874aa29784544886590f1825492114a524184e912a46531092075454899511614245c85c9d214a2e58f0855252b149212438848e921aab8535312aa454ab90d3ac58caa865a2a254248f728e4348c88746c19655c7594f28a5496931a2948995129a3a430874a420c286849157242a48a490e1d4136988a54252709b0a92d4848e50a951442852a4214a8089521a1544c5491490e28c85a4a59430c2574899454542a901292294914bc090a295228a584aea2a262848c111b4644c43a91953424828d15484b681f509544304a8a1a26216a2690d3a4286869451d2308534b92324354912f2124c4aaa021822a4aa949232484b694d0953a53f14589))))
(br 178
(br 52
(k 9 28 0xc15752f2ea55c5254327e244388990d1a7a2444d96333a45c8cad2ca8a7342644748b4a125b48f91713246501312246b08b690a2c68a981087a7a53c5f9471f6574428eb4cc264508639a932a45cb1ad22124d8f712e454c49813944f461a6e1854f49b8e5312938585150fb49c5f99523e5b4a78e95541ca8c97210a2e4698c11222848a8b743427a405611724648f91721a3a51314a2862869b9131870854f49ba3e15d50d2318945c51d1512328eb088f94f29230c758590ce194c99b727a1cab48bf136212878e310958c428b93529788485aa3e3dc9b86b1ca38cc10cb3128684bd093526049b90d27aab886a4ea28625432c62ce9793d0809134bc5f94b266514b6ac249c22ceb10966c405a10b76642a55517220c3128ca8e176728b099946c51480963212244af8c322ec08b0982968658c722e11eb092d0a546c2a48b0cb50c5c8b5054a5e46c108389362346586108b2547583b96927a5844d8c711a1d43f8712845c96e0714bc2a51b1964f431c75172152b08952fc16e2e8810a91c42dcb512a2e4a4838996ba88483691516a32c404a92ea2fc5d11a1d41348125c5a44d8508a942426d151960ca1c44514f1365a8eb30421e849151362543885d89121e574a52c22c28c84da922e4cf14e21e23e5d88111e3aca385908a04a25c43c9b254809550cf0f4608710b72349e8b93a531)
(br 76
(k 8 23 0x4553751416e8aa265345150d2ee28ab4886a36226bf96d12d3942e523048a2a2d2868aa94a514728b092f3ec5356d19e9391f06153c30497ac6b79451862947589329e4cc5f91f29a0e616e458a31820647b8a74b43525c85a29eb48434a519c53456ada33d511274f48782a4a511331c3f95d21a47c6790f22e53ca6a0221a74858c7494a2a29797f09344c5c88984891e728a28fe16f514bf85917e19cb716f3dc2951f0e514ea785151f20c5150f1232268085c99e8c89f92f12f4f4a692324e4cc4654510f5a447d5118911f4654310f29abf84b51922e1ac8d9515842544b4a51ee2fc2c86194e5b40e8e914243ca88b513d25e4b5451d6a383297225a4f4a292210644d1502327a43c4cc44d2f53c58c4b0b946c46844cc71965448d98606aae889a9a28a9188f90e2464d88fa2e4544f52739509)
(br 64
(k 9 29 0x7d9522694a06e1349b08b524aa8a10a61368a85b88b17e7587d8da16e3088d8a524412d3d0eb29c6888d96a2542868a8a31a23ec538b51822dc590ea0ea3a43695d27a5548a8b531228452986988988910728685289266447986679173a45f87492634c3989992e2a43a49b12a18643c8f9462623a8a1836a625b803531304b6845cc32444c4cb1314bc26c4c4a534431c998d122e34d130988ea1469e96a10f4c45f86196a2dc7b8a728e21d1b1371474bd151455251909b13130c8f90d12a214728d122a524439992da44cc494554444c454244290ea574d4a62434c28b1aa21826888ca7a2c6248899ca182a28a8b3255447d6d113164d88611d6968152758c34c49f9132d662430ca2a2a294cc88725a344aba4e1462ec5354723217651ca79490c4a8e8f88ca464385b8a50b46185383a8a551d2f18533a174c49ca1670eaa187711746c50c8b0d644c5f8b524447c978a71425445b849106194a382c9ca3d8a489ea3675829498a3221c0e8a10a66145f94927a116328950bb3ace90e52de244cb0c712a32cc10898772ec730a29ca1ee518c10d64d89783aa621367d898a3e614999271ca3442d4ae8c128a25443a7a0a53a4638911862d4bf43d09)
(br 196
(br 16
(k 8 22 0x489194c4a28658a14b45689516e194428308569471d45095510a55c72972172424491550b94b43ed1529a5b45295d1152d4808cb2a23885695729a688249822022028495222aa48535091572e44c51521a5d4a894519d5242a4c112a9384886992d1a25685caaa0e49115a0a4a4849174808bb14543c44c970910c2398849423041f6989131c4424344b921e758424b51b4404405092a44b444d192924c45a8a90c6a624b4a28728da454244b506d2a4464490a3184184650a9305090ad2aa404878d11ca2d44b8c10e22a4fb75c50a624b42490d28a22ab49271d6554328ad10a524184554728ea194b90493042d4938e21f654880a26af84892a9789891927e0e4e9)
(k 9 27 0xd424c451222842b89507a3a41ec4d14a0940c9490c21723a50909b14a49c4915122649c879011d660498848a1215aa48cb14926250884ad2184092619822124b53f1d431c5f8b909a5845690d22a3dca69172aa46ca790f0aa8cb53ca991f16151c4fd430cf14e254191432e42fc8f95a0ea8ca62172a88989095a45148a88522628ca59691722626091f2a225a8d90d49c49d49131236454968c229a262a29d21d6534645312c655ca594f2d222a2e4a594d25aaa95d115544424568b093123d4521a21a4c54907121230c898eb17274a5eeb884a9a50cc78a717e5848f93f2d251caa94515a0ea60a6254433c65a5a2122489897225a7b9490d1434424988c14644c48a92d18453c9f94528674b362022025251f22a172868868e25a422a389491828c82850918444c8c9d20ca182514410e20ea8c8cb15a28a7486092a082688a28c25245ca6225a2d4659450412a48a9492455f1910898da47cb90ba294b686523253c152368b74c45d90f131404a490d0a93042948aa122d42b4538a517e43c618e518e14ab4949176404868972122d4750b93442948d8e32aa3948b86d24e2a4424b50a6a125185a90a0a92fd2d05d2b4a48318e51a246cb91933dc91096972394b49150752448794529246c808a4892434658c2212464e90968ea1fcb48c11a22d47490d28439))
(k 8 26 0x2362e4539812d21225185928a2dc468a293d1ca22c719a911a548492aa2145543ed690428725c88d2ea614aea2a0392a501052a122152d12d2b44a88a8e2262184388c322645caa8b510a2540e4a53a4584ce8a29ca2945c98726e554968712026044256923e1fc568e912a5088490f172cc8848e92ba1c48189528a4b55108a8b510a1c8ad1c626c6192d332544c104c51b2e50d0a28bb30a54414aa2947215430b95346585921a1c40e53114330c2a4e912a30519)))))
(br 88
(k 6 19 0x44cef19640cc09491d64847b8651191d4242554f72e42e4748a949cb482ed450ea524c28b51d649c4ba1e2ea8087b9ca11922d3d1494b432ccf)
(br 208
(k 7 24 0x10925643d4523228a9889115a28a958a291e6c412298aba1892625a8a52565fc749696359d34a5d46789b8d5a1a2b4758a9214264269096043a55518114a2d4aaa420cb2d4749271824acb49190b548442a7a19e32c878a894523c3a5550cf38c424c710a2a286a062122aab495155c5fca7874a264ac7b8e31f64dcb49ca2a251c9b9991d649c95891302484989750ef42472955152968848749091324b4a511a051294968ca25a7585299e21501)
(k 9 28 0x2121462268481fc3aa1245c5a96e46c95b12434908a283894a8c919262484869852565748b94f092214ba8d162438a020914c48c9012b42e4959611754c41485920248448b02232b48544a2a321c5031094f4425570879196247b8c73921648488d27a202728b512e15a50a920968e56245ba12284425452aa5a4cb10d242404aa93117231a5286515a464e90a493125a614568712ea3958910a0b2a888d3042dc5544250128ac48e52ae6146354910a4f4c88a29312aa21561109724b492d23254a323bc758fb1194244651326e53c4888cada26e8186551933a5b43e8eb38253cae9514044b4a9049ca2a5aa89720a5465b11011de46c919031d64cc6588c9451de8994f644ab8a8b025d4464e9063a4e2e53d2aa24e0d68c92b2aa214389b13226243089114a5a8a29810ef44ce30e531a654ba8b52aa60481b321ca182a2ad219e3dc8b8ef29e5544892f434990b1aea43cae94f18d6048c99d123644464a8b0a2149585d44d5145684f4cc87d15a194392ea244c09320ef4c49799d15a4ac4299128ad888cad230a868969752a22b44299121a1424c96d62416e43c598bb424424a510a2d4c890d1842323ed3d2861ac478a10fa6047584d0c24ac4d8ad25a4349888b90927abaa92212464c287d14a514a90c3109284e506396a294c484910a3942a96d2d2435550269529084c4a53aa714c096d22e14aba95519e614e48c88c2664b48350c3394a490d3a481)))))))
(br 88
(br 184
(k 9 31 0x2321452568a9370ee2ea8c8a71466588c9de45ca081d2a29552a2a48751494545b92b4348d8959232b2ab87794239440486a060d240d2104bc99564658a323650ca494d15a1752d0ef2ae4b43a5150e92fc519191963948dada1ca46450d4529248c484cb1192925a88c9d225e8a8fb0bf0fb43d2b08ca2e32c305494344cc5d521149454ef58c2d41d40ea65ab2194b68930ba2062d54d30a655190b719690886aaa24272890b0213248541089132154be8751a432d3d0909ca50890ad23045348c94128a5e4ac8c48d2808bc8b70a34652d3345491f0a91325444589692a25e4f896a661413a4d307525c55cef14225aa68749452d23bc608752b2284550d3116614bf95f29e24ca38ef23e1fc4b94d4f42a4c4a4215a8c8a894127e59c9089996e2a46085ba5a8a85b8cd23e6588b9ca8993d15aba9551de43c8b89708da5a4f46914624c254b31192ec66825469102664a397922e154ac96e25ac080ea8d932868a48ad27a5090312d55c12d50c996144f4c128215a2022a897932a282e95528a9084b51953412a8c86a27a5488f9193a428c464bf1822dc978434bf47cb508923222e3bd49454eb)
(br 160
(k 8 24 0xbf1ee25a6752f155654678908ad26e5542e9792dc4b54d2d223e4b559041112348758ad12d2e45aa9229255c3518319e8185a94d1ee60c6789532c3347794f46c57c67a7a23650c618cf17e6745497527a44c4a93227a50c8992725a2645189b97e3dc678968cf2dc33ccb4542242fd49206514a796d29a5e48f8cd1d6608e90c31d68f93258cc094909f2e459cd312e18c418e52562ec5b8ca91f4b452455cbb1062dc9689145c3945b89b122264958c35342fd030bb14a7b88f85c9032862494d0f64ac5191b292264cf11b22a65846c8925e57c8b835117674a18692b206d264b90419326084c99666a1a12e2fc9589b13317e1f44594344c8d89912310345cc311334c53461a5a17ea488f99616e668668e933d01)
(k 9 28 0x16e1865180d29096e16e5c85b8d317e968349430826a4808ce16e4bca312f5444bd150bb09690d1422352f30d4912440c80a3223224e4cc618cd124cb27a13723eab92b2fe24c818b90ab996868454cb6a44b4a103345c284868e50cba1a3bc718b3a066a48792b1674546651f34a4f5950a7aaa8b8caaa225a548cb4bc4546591a23e40c9ea8627a21a97a021962ba21a65875a8624c96aea44c43d150b91b432dad0eb19ac2865a8a25e54895464990930b744c349150778f713eab8bf09249c8ca9240c8f8619962326684a8e540444c8b91550cc108ab0616a4cc3ac4518dc509a5d40ceae94aaf83f97212f654e514724e6244552f0e550c4649311f4ad45031544454a89036b4ce86793f26e5448fb0209ba32af8c319e2e4a787e1a633c8a8c324e4c8a4afa1ca4aca105cb2a4fcae94f14a3945091f1d68b8879450eb1428b93f25e53cce983132aa893887a069e89590f18253c8f8e523447d1304ccef30c8f94f11f49c9f9131d630452aae226454c199623e555013a41dc16e8c86693223c7d8b90bb52461893aaa4ac28c66a8626e7585091730267cb596f2be4ac729791728984c8cf4052d07ba5a4987f0cd1193dccb0a525c8787283a99e2e493a7a0a525c3d8cf1463dc89881a321ee968668cf27c4f4554a125a4645496e28a65a422322a4608bb2664ac8b8f730212e818a10cd33c9e9272923ac4f96a17530c5b967286236aa93713753c274cf0b9142668a4a7a2a489850a8a304ef1331592842ed2125622ca4897136244518a498628a8b94b0cf46c53ceb14925622c3397f28e5544889f49c2ecf712f25646c7b92628a4cca89210ce28c9392f1ee6989918216e65865a3219633d034354d)))
(br 160
(br 70
(k 9 38 0x318638c14c5170da164489a1392204959852e2184a89795142e4cf08546c46d9919628a2a8194bb1823343389113e274691755642e4659125244c4e90850aa2748d90e1725246089f146584ac8e92e22248bada2ca274bf9a110a614a89571214f45b849af25c4958cb0b95a4748895344c4818aba8a47ca392b29428a549491d21649508f8609765342ed03256988611121d2b6874b0a584514cb0bb1524a8550e955ccc8254488d12561142aa62a49510954f55d13214f2ecb889526649c3495d06744c44c9f1663bc7d84d91b0ef44c9317f1762ae4491b15762ca19472da25ea7a3e09523e3dc4d8b919eb2a921822547785496e30c5989d1721553d05ca5e46c910a528a4f52b424424a491f1322b4a28852066146097919672833c698cd2dc3351b1d626c2ccbb15d4cc958a314d2be21c958cf27c9888fa061caa48679d224c334cb0e914ab68224b719634cad06596e61846cbb15a2a4518b713e19e6592e19e10ab29494f5010bb1453041128b8689322e4b70c12cc2e5810a540c2dca30bb16e8d86992b182748818c14c444ccb0a50832dc688b30aa38c958ef16532cc31315241d2528bb25430c5b9ca86844ca497624418cb30c130c524c70ef18e5c84290e1de2747ba360fe4c84299e23619eab8ee0c120c214e52622ecb7089ae2658a48cb0cb30c30c3ba6e3ac3e9210cb49c7b8cf2122927d93127c274b89471ca3bc698bb18ec08176ab98610aa49311c62a427c930a61844c8cb2b515)
(br 76
(br 128
(k 8 26 0x568eb2ba434c292d2aa53c7492b2362aa5b91f16615269831ca912e5443b88728e1fc959332362ccaa99617e678678fa5b4ac82fc4987d996194719521666794b0933a44590314d34c4285491f3acaca8a2125185984297e24c4b9172ae32c518ad0320b448909274196349ca17e31c5b9861d630c5151f0bf24c8989b1162547294d26650c9592314655c48c8f90d14622c428e51d630cc70e52b42a4898c34b447cb308192e46ccf2943ac9696312626c8b87d2da254438a32ae534a18ad19644c5985296e33cd1)
(k 9 32 0x2b45f9510fa48c15ab898e2caa38d344c55cb92b239434d6315718e226998a31a658cacaaa2e228eaba7a17eaf85c9f633c7b8aba2e28a32c8b95f27e17c5f8a305a2e43e89113d4bc55c8b87d58caaa4e1ee25c679de28a1362cc358b919620d1327a6084dc9eaae554c4b022262e4b1a8617e50c779451f649832d2746c2fc55cb71de1a48b9d60ef58c274eb3322da93897ab22c67d91706593a5c51312a5142e45198e196958959433dc294759150ef12247d1322e5b46585b97127a8d8998d33eca6877a862867b87ba56358b592f1ee534a192b13e72849d1b1f65b44a89b146514898931962cc6685289522a334a295a2c28b8a39ee19695849c9e89b2865b9ca308ac8529ca514b892b33d2d29e3a422c1122b24e8d24f82d2c628c6887596a10ab687d0eb186528aba9a16aa186892626e8d82945a8ce8f84fa06226166968ef2ae47c689450b33ac7b92211f27ccb0a294a3049511709f2fce905b9032aa4f84596a45c7b93614aa783dc6090a2742249528646c544b514a6689691f06a3340d54714f2d41ac3488a3a4448a52e44dc4786116638c4d86694a25a619030c332c16aa299e1728a9ca182334688cf0c632cbf8679d2534b59132aa4189b92f1ee47d2b4344b427c24d47106898cf0b72fc3056d30a2ce49cc295329a106898b33024cd3d13d3a451c4993f5548d97f12738ca787d84f95f4bc598a329e3dc22a254449854f52724633c31d2d23625ea18e932c2e4608a529a2d4a795523677853ca18b328e9e8770cb33c718a522e27c9f981246097554639f6728598a31ca2d4899812aa2e452a561552fc678f711e45c918e340c60c398c70e546cae8892da72c654bf14b5ac4789eabe45c7788d8b733c22eaaa8e16ece85a8895c42e4ae93e51455cc10c7306a18ae96d28a9185c8714b43169ea5e28645cca8a524e18e97a5619e2fc51ca50bf2d4ce96d1723bce947d09))
(br 64
(br 132
(k 8 25 0x2365f8a91260972ec9e9151264b44f8e252446c8712f55c5989798614946d8303f2445d4cb17525ed18510cf18ca195516557c594954f4529c50725148a91731224cb505a99646c618bf27432c4e8a304990622e5d8cb23e8d92b67418347c83055d1f19623c9f90e4bca19ca29e4bc5d99e1769694726227cb72e212640cab92d11e0ca9789f09d25a5b8244b52aa6588ba8a25e31c679171f672a9a22e0a533c4e9172e26b42957508f394b692747ca497d2ae32c2dd4d0a52cc308aa8654f455cef08b93a4a8c33a42fc8a872a7a20cab897936176a689512d2ae5b85485b9ca5c4959961ca7489f0c722a448abaa2146618cd0c22e8e483343896d16e8f8455941a85516a454b18454692be5c48fa9214527c27cbf1ee2d4cb071a2a4e84489d4ac22a22a2eabe59441a7a196a6823c950834544f8bb2621de3191725e534a2a5a16a2a45d89513a18e9e85540cc1)
(k 9 26 0x2145283ea4e224c08552da12b4b5590ad2d4a782b4cb55425aaba2e242312448c12ca6696913d524294e91570cb5242a52d19a304818e92caa68295850854b4b29d615a154428d119a1a4488c10ba3a4328bc92d294b29860fe5d49699e13d5949511f1552c63dcac96731a59477aae3045552f0bb33c554aca2e2daa68591174ac9b9692a2a289e8b1a9a28c5b8c10d215a2ec89856926244668b71941a4950a927c33c15aa68b70520e4c4969152ba8e92744fd2b28e22624c668a496a0e4c0abe11b57d1f0a496a2a88f82755d3a4a50cb1ee13a5281649d1525a84d94623c5349f18e3bc5b88ba3eaa84f5652b252430a5a0a958c5d8952aa1dc5f92b0b22b457ce951414a5d85d93a14a488cd1a229a6097f1260d43454928e19e9584519608a3a5450a92b4154591353105b9d224e5489d12a2b4488abad22d4669ca16a304b48912ca226214b29524f42a8e50c316a3346912ab88968c10c1152499270ef1dc30c4c4c11a43ad7108d952b48b70914bc25e54a260feab83e9120ad55d4511728624e2be9eaae182a4ab226267a2a11f1764488db0605aa48a498217e3484e99611f144e914925cb28a48c35345b8618478b72ec748e31a23947b8bf1362cc418912624ac2952d45c0d2c4844a8a32c7494933d0d))
(k 9 28 0x9189ba2e2ec2cc5645c91343448c99a1a514aaa2e534334d12f21242d8b92dc938aa91b25e5e4aca421012dcafa8616e24ca955c55c2d0908afa1aab8491525647592728c2dc28d4f2fe4cc4bcae927584aa9812861268da124ac17e8ba6224628c30d1b18c2e4ad0b524230cb2849a12236809271011ca674c089d1064844a93715a2d45ca2e10a318d308ba1a5f92b1174c4549d21652149b9270c2124ce89112a2b4449811573a484893256438979171372dca594f0e967c31d010bb62461d4315f3bc3a48b27e09f144eb24e0b745d310e960c1446985a17eb584f8ef28c1162548917256893a360d320c6388f2ba2442f89f1464bc4bcc588f10a5d480afe25e958a288d8ee38ce508550c9399e28a09a448e516631caa95711e1528091b0b71dc6746112234460c3b8e224c1fca30c717e4ac850892b48747c19e23c9b8eb47c31d3126618e9188d9ee60c3d88d8c61eea68a3a4e29a47d210c712f2fca38e516a2145c9211768b89095a1312fc908e528e30cab923176236c192729a0a28f9d20e92fc9b86794648c9388515a43a06183424458831a21dc5b86910a1134bc8f8ef1ee344a391e30c2fd1b077a3650c27c8f19e2dcb90e52b423e6795f262ac85855721a4accc88f8bb4bd171431032a46891b21c5841525b8c32be898419722b4405310b94ac50d035352d))))
(br 82
(br 178
(br 140
(k 8 23 0x9889ba5a638849ee38c2b4a70d2286a787192617634d1b0b71fc5449697e14d2b44b53726652c3f9090d28b88099e29a4c50f0f718e918989371434b51f0993945d9ca4245496322e51ca798f2f643454d2314b574535031371dc878a1840a069887298929e43ca39230d2b088f9264cd450a19613422d5370bf4c461881a2e44c4994d3a460cb197f1ee43cc488bad6584988a320248c17e7499e24c0e5950ea4b5590e310a0bb5ec535631d63dd2d15f2868f86915d52ca7858d2d1267284992d29647ca7a2e4344dc6a5472f2584a190d0e352cbe94f5645753117f33d2f)
(k 9 33 0x16e8f854850ac22c253c5d87b16e7288faba48c4057913643d2f1c618e47cfb063a269984786391729a5b8bf1863dd4303da8a44c8d83097230caa8752265b89712223cc09a91ee33c5388312f2e4c489f246564851632b2bc844d454045d84cd1314548c8daae28a2aa638eb13e2ec8992622e33ce914d2b257c67989126a888b97e2b28184c94722e22d1f4343aca3058433951106868d31a233cb196e16e514b698628e3491b27e16e9b90f0e347c818a916a2fd270408899011f63ad8908145c47d0933e978cd0990e51ac38c5fa0220244ca91a21ca5c872a2e24e418c49022aaac8a1ac617e2049f2dc204bb08f146404a18aca1a2bebc84352f6249f8869c62b268881157424c316326eae81c686a5e69c654ab8eb24e5dd1f2da614689cb26e57c8ba8e23e12747d471a21a4c6835ac22045c89bab258d7512f0b731c848bb146614ae8d110225e81a9a08f8d2435436043ac93a362860bf434990bf44c808aea3e0b928c491c617268959176a8a5a0e31862125088b94e34ca78d101951740cbf0c71ec6684d96a0ea5c8bb15547d2f0c74b4c1840cbf14e5d45d4c33124349694d1a63345c8f746c0e29791f17217e8d99e22e1a4ba88fa8a43445d2d12d534b70ae91723e49ca88d14bcba98921a4b41248796e60d5905f841aaa19c8093328651c4a8b945c618cf17644c91861926534b09d298822c618b918e2445d9314b4428a103a0c424439131344264a2af225aae826902224ad))
(k 9 33 0x23e1ca968baa6e53c10310aaa91e28e4793a8b95f27e254408a71a23345489128eaa8e517696851b3a5545a96726e394c88fb22e674d097912a4fc54b2a344a796e5f44fcab8e528e6757519e09693a34aba15f3224ac1250d135454bc33c4b4ba9631d5190cea32a888c8695794b44bd7529e5fcc292b2aa8484652f2a652c9b9852fa31aaa9470a116e8489d29e4acb68aba1a6056109b9ca0b3a8e48cb19330fb52c89889a7e2f24d9194b4a282509157c5e56114228eab83a9ca33c84871aa25fca792b21e979812642aa45c484692dc9595f11f28c28ebca32146498992a228e5150350c1a426438a5e5d41c872a1228ca88d12da4650111714323eba88fb2a284c49013065b4869614c4654544574a2af216a4c92716e8f8869612845fc8791328649d8312f404435571573942656d10d554d088fa6232a4e813a818b516e30c4aa62135173a426e2f631d2f28e22691831c4194719e5ba4e61c1a2aa9d61a24884bd5528c55454a360d14bd01054a26172728bb0c3404a3a8a4ac3dc30d451462446888117631c4f839202568568d10a3204585631662e4758912561a28085d9012a43bd1b4652d11243433ca393f21e45ce91331fc5641892b21d58129e509021dc4289315a28c108390a26848c92f05ba86584611132a44ea421551873a48696d0922e5211322d22425d8aa96e4e872b3a1d6c0833af20bb3a54531a256a888694746c2d2959264dc6243124494f4850105a8b743413a215951ca30cba94531a5452f12124c2650127e4ccb6ab21d2344ad14f2a41a29789ba8a61cd092b11325eaca5a12d2aa89a12ab8ba8c69212020b65497f1a25b83d17224ca790f17546c675ab16a55431c7b91724e5fca790f2b4978848fe3a5310cd047a3228c5498e34425e5197615a6185693e232878e940d4d))
(br 76
(br 166
(k 9 30 0x24c30aa28a92ca658ba99a1f432c30cef11e3049b9171de51c978ea6bc4e88f1a22b43296e2cc2154509d12254830a0224e7b8cf0ad1ee498548856652d19912d165214d121e5c8a192b25e33aac94f1661968989b1d62e45496a137514aa959182334688a91ee58c9193312d50c978e91c653c6792740c1a5594ba98516e2a4a7a32206669550324ac5c98126649d3d09690a2b4b296d1722b2cc86799a0d40e4811a22d4ae94217944c4dd4525628aac9272da604a78e92d22d5571890a8a5aac94328a15913e9b8cf19a1fc87af225a81895ac65b413e96a2653c74969394734a28638cb19431d8516551c59cb512f394c090312d55cbf96d12f232604a390330aa789791910625c458e91c62cc99a2e1962e2969ee26687897a363bc1652dcca8a90ee31d2f19e3dc32d192a640cc08ef30a22d3d13f21eaa88c880a86604bf8e328e4f48d88da9e5b42e5551caba84f481ab246c608b931265cb38e911238cb68aaaae27ab084b4775943294f0675a4cea4e848214c11461f43b91b13a24c594bc8b72e4ac89112e0b749ccb0b7344594488b525632cf70c122e598ef0b9256394cf05c8a31d246c4e8cb5941ca5c96e2cc958ef16a6187b8eb40d0d)
(br 140
(k 8 26 0x27a3069b9131034cc595231333dc57ccd20228e3a8659a20ea6088a87bacab08a19c622628c931614ac4ad2d032cc1424699771ee3449b88f99a44c3dd4314e1d2618ef16eb585751f0f72ce96a5e0a90c72d423cc125ab292b23e40459a2e40c8494322e3dc7788f13e1f4c28d314e28ca791f25a3ac7509196e43c8189505a2d47798502a31ccd2265844f4a91d2b885a8e910947ca28d11364b4cf0a90d64ac6891f09321247c7792b27e5a8f70c338c6785199a18e538b308f9134bc428cd0851d49196e152c08b2a8a226b0830cb540d950638a7982514a893f12d2dc9193d39441899a862a2bf8ef1950c34b4a79452464fc99a8e4ac4351f12d34445d8530243c43c9ea0633cb9)
(br 138
(k 7 20 0x7530a2ae958712665fc395791de52c3bd5f25e4ac6787ba5a4cd570cca5e655611275fd3d0bc90a1c47789eac24cc4f91a25e2f2ca9a537a3ecae97f28a614baaa21ca09b4bd2d28c4bd6512f43444d81099a7a34c5f89d3a40f755d3d5b451cc191725ea18a396527a43c5b9172fe60c598e316a3ec9598112f50d552e248c469864b45188712226c2dc5a98e1c44f50910f3a444cfb07533c7b89f96b49cb28a3a1a50ccb)
(k 9 34 0x18e63c9592712b5ac4798330247ce28d306368d3d15744c654e291724657495b9a23e3a447d2f22e48ca8aca1ca80880b3a849a91722ca86825eb2a8a9b83a47155723e3bca5917246675091724dd85137226226424438cd1729e886a4e26632c91b3a1834f49398533a59cb5a3e5b87b90124e22c748d321e4fc999515e448c97a9e13f30a3946192b22628c639bd0a234c5f90338a32a93889b068488526e2e57f09388a654b292322647d6d12b6241834f46b59519a45c919714244258d33a6048196d0e925e4ac818c328e1f4a993329645ce529e4dcc2901172215610868cd0e4809515d425424e47c8099d2fe2a432b2a44c6588fb0a5ac8b9711015744f52b20648d0908a214ba8e52a26088b866aca47ca389eb0627ab89231d62e45955119ea1889857c6b58f202594cb31251cce9812065d45b91f13f256a19952e2848ef22e07286aaa16e12b5d4751454f41d55504f9962e4554b728e4e88f94759432c28c5bac251c358a9256728b2a2e182394930cb24e7b84dcb733c27c1824f84798e0da5b86508f1dc6587d0b926c7519a17e1724f9221821823a88621a2fc931de1964f4b287708a45c7d8ef12a3985b89119c1867793716e47ca30b733c4f4f709106b27c49ce52a43bc1a64dcbf2664f9171331dc678cb09f304548cd1ee5440eeaa8bf2dc6893a9782fc638672a225e51a1a1728f96d1554f4554ef0b958431cfb10e25e8488f90d32c28cab92f49c3352b0729965986389ea6e344a393f1372fc77957256618eb29d2d))))
(k 7 27 0xa4a5e5caea334508c727a2cc5d83fa022446091b17532c5253117540c5689e8b9684564a91015944f43a91226274826687923226b29311662dc938a10aa565090590931592e4334cb2062b4599215d4548e914430c668245091522b4748cb0c14344e8a116eb2902081a12978b6aae49c4285ca1a2cab4880b02244958cb0cb202908cd0a92b545044a4e31c5d965302514b49490b22b2669790a1424488a92262b4e5))))))
(br 139
(br 94
(br 178
(br 116
(k 8 24 0x729092968f8a0ab2286394215194e447d4f13158c9b89895a14e9694907f44c4d84992d04d9ca539432ba14e5691312e2845b96326e5253313b554a688f93325e694a68a3a5a868868832c426d0f0b728e7d88c93121a34a8f94d26e26258cfb1094e44c543162232a799e16e53c2dc3fabe5b4194b6a722fc208ad0a721444c6193913948c9b10953416e7289b0ca4dca18818b65348683f92e284a50bf13214aa79090ca604a90fe48c8db1e58c9b8410d624c8794305f9ca2824d95253440c6518210626c3891a0ca30d5d08d164538728c206925c9506131c184ad4c501)
(br 96
(k 8 27 0x4d9ee22c5b9470ea2ec9b88f0e624c9d88189525a2c4398f722a1045651908624c568d113126c9395e24e4189c88751499845a626391526e1d44294312a2644c4b525a24c399191621dc3ecb71561f67b90d1764ece30b120222a8792d0692b257887ad22028c843cb51762c4968ad38c43d390bb0e343d330d313649d0330c5cc8189323234456a3e0bb23ea38c28d14e4bf84648f40421d630930752bc3f8f724e3454311f4cc514c31361065a85d9311368a90f4242dceb)
(br 91
(k 9 34 0x5042a53114a5148692d1454545143904a8595050914e11f424988c20e2164309a20b23a83994220211a4050926e28a7d88aa4e3444254d21e2849695521c29ceb04695621caa9392121310cc46a2a284528ad0ea5c9191451ca808af1562eca2a763ec0952d14e1343688d12d2325484c8af11a1b40c9a20ad1f65289228a1681ad1949c2a4410ea038a0252a620a923280a262862bd1510115e44d0d08cab21c44a8991645146110d2842844788b21e20c998672320ee3985fa2a0d67b8bb09a104469311192a4368750a5345091431c61d49b9310f72ac514939f629c3dd5930e11eaa91321a11e579721767588a1414543dc9b14a1d48c9021062fc504b921e2b42145914a1940884d2720fe3898907a09a5083fa021874e47512a15243d1914134421cab8a51092a48c82c9a21525785490a0e24d8509d61ca5cab217226ec38c204d2942149b2042a4205093124647da9a3d811ea1a322869889c90927e4c443a3e2fc0fe729c627e5784e5452e47585d863a028988090a53c2329c93b10a1c42a48ca0238c5c8eb6242629c93f22627271898b523aca59915d440489909504425151414344c489aaa1434cc918eb29e28698ac2262514fb058d432628c8989f6434b093f22693829e808fb48c5050d24e5549988091f4e4424718fb23e57c26d151d64cc898b91332fcb0871a1a98aae038a728090d1d64cd370aba122c27b8af1d62ec6996b21a4648993326e968b994f43c262809091094e42650d22a21c34caf131574758b925a8d8d207f1a4688a50bb4cca58bf24e58c3444f0ab12e1d880a9e11c3385b19e2022fd4322a4dc7b84c8e62265681189c88653847cf72e446c405610a1424cb880a9e0ee8a91f2e6226a185d9ee2041cc750cf2e47285d9312b4688a723c3dc339f61f658ca19412622868091521a234899c60af4047d93310138c8983a96a29c9b0b19762125f8fb34c4cd0f0bb3ad2f)
(k 9 31 0x15f1a649cb08a71c61672941c8c315e2c447d2d17d29c514e31a2266898848691ee728128b28c83f8c223438871a9a23e2ba4d8728a5464398509a618e36850ac64ec3284da9a24429c8540429c4683095e4b47196d2663ac67a6e15e4dd0f10110144ca1aaa21a29a42426d0d2ce0d258a02574455551151225c8808c497e5489314e2e49b8c315e47c33d7b4c4a694b1ee4cc3b91539439417e72952a288093118e4689990952461c5787f1434dcbb09b1c64250f1691ca2c481933282282d49990c4ac68489896753452d4921eaf88993728243453d5f4b426c55489a029c8998a5a722bc9b96321e2127b94f2260b15350146411e7292d1a24fca287117e534a0899a2623e465391621ee8691511f554434e310d43c38d3711f40c7d84254317b2a46655f3223a2c48a0a9a2be9c89c959465012652f04891f4645c89cac2234464978e314e1a29c8210611224ccb94c44e48f92f1c60722c6979434c450c8129a498534b93ec2a5490bb1a62349f95525e38c7d91f2c44bca78a1a9a28a9c8a12aa59c5893b1c63ec469ee14318e9c96129a4fc9794f17e184aa897a6e43c718fb2642a45f94d1f650ca789715e2649991f1ee2c5570bf12e59cb69852fe4dcb08bb29a664aa94909a51c9ca820e32fc20cbb18e25a4c8b91621dd1309794d2a49c84d94a14a1c8a690a2ac295192921d44a898aba2c424a023325a49894913140475a2a56824cbf0bf21a19ea791e2665386794719c53555045214698871471769b84c4a940c49ca3a7221a33c548e226296884871322604ae8e525a4e467884ac240c9909fa86286549c61562bc328c30821dc2bcd306d0a9244bf13129c718a194a2ae1b81948f0832fc558a507b5cc508418d61dc4c56d27221c618e310929c698fe13b1243f90a8084b8af0914c48a8eb266568808e30af2fc9ba1e15e29c969273dd1b))))
(br 160
(k 9 25 0x16f4c4ba9ca28e4cc8f88fb3a4e4958489ee4dc56a8a15e7d8ac9c6754909490c16144bc9991f2120a5424991393dc5b5c9109226a29211332b49f88497613f1ca678bb1393dc908ad2dc1368191b132718c21c61ca5d8479ee4cd55069a7258c958931c6c68bb2942a92d16a2344a94d10a30a65c5c9321c61c6308cf3aa254a4852a128d8388d133a6244085516a46cb494911a254a6885132e48c29d21d244d950b53050d07796a514978e512221a898bb10d4e43dd210e540c4b4ad2c443437a989ca26c46d5516e1ca6785b886a3e3bd47109106608639c64dc2dc679f61824ec4d962046c7758454a125d8728609f647c868869221de8d9ee27e24cad45453c988a1a124e42a823638a6221c5b8a694f0ee84895ab22c42bc4b98647c47d3b0c31f45f9ca2124a8d1071312424a68c69d20f4588d14342644894f21a1c4468d32dac28294990925244d854a621b4c295a212244638992b26f43697511a6645685daba1336153914d40c136aea862f6c493f0ad16e6996d44c16d53c9c95e2dc3589315a3a4ca834d8532a8990a1394cc979971621f44ed5918625e44c9b1671332dd5f13953c4ed6d14346c53c4e53734c0e24c8b766446c9c9596241334e5132ae57ca1a3e186a481369f8c70ee749030b22ec3687d1a65348d846ce91c53102dce510a5f9431ee1f47d8e31062622bd1b2ba26ca4952aa8548b71a61046188da866144ecd110a122568e31362861222a51b2b22dd3145501)
(br 172
(k 9 28 0x5a90f12209240cba83a9eeaa9452de11e718d363412e58afe176848b511f4649883a8b20b78eaaa94512a2945a9310f63385d99e31a8788ca560e313652d0d28a4fc8787b95f4ac6985da123ad151092424647b91521e9984c921232454e5047abe3bc998c71ca49c698b54e52f10d51c31c554af22a25c328aa8aa93328e47c4a8912644c51529e4784ca762722852109b132ab88a91a0cab69091392be30c5887b09261484995242434264e511aa686789534c09b394691621cc3886d1224ec618638caae8a1a92465010294a18b30e24cd012761549083aabe9c8b909b4547581c986202a4887a8a4b4404d30e349c54880a3214ed090a1c612e28a18671a1e2d28491f634968719f605fd4530a26977424939752aa7b8a28b310e264c288512a2bc9c91a191534d48e52ea554ab9432723dcb10870772bc418712662ec4a93b23e2c224e2cd2b25a58d0927e2129787b91e1062c49b1553940ea57a6218671831a9892330aab83ba5687a2a2621cc264c32762344284da2a25e4550906198e4389c90943c25cb109b3dc26c26d152f65244c54d04d8d24684921257919404c11851393948a90d12725a2868a8a3a62286868455435540d2a19762628780bcb512a2aab38a11320e4a28e54e41d450a9a04a95e8f8ab14e25c4c963276654b08e51365348a9312328085853128a1768694d21246b1210123252884a1a52c4354510d4c44046093627293884a2a2c6578aa90d32e2028fa2623e24e71ade22a6984c9f60ea34c8a88d1325c8eb13743d2f2dc24e5a89b05ab1a2692d14d39442896aaa2aa2c53310d0b725eaa8971554c45359530a0a516eaa89b1424ece53122345250914d2c44c84a84aa72aea021622665bc8f92b21eae92d464e9)
(br 166
(k 9 24 0x2dc2dc2dccf424a48849822321488cb5a0ea08499972172204590e31443ecad19524c548e907d92d6342ed090c72e42d5191a13a4c30ef0b799e8492b23250c7d9035dc5bc7d9214bc0ea25e8c92d634aa9671a138c232c6a42212598a48c13ec9585ba1a184f70549813325a42c8ca38c5c8451f66547b82c8c2394c88e9292214c291a1c63bc4396b15e2dc434cf25a5dc7b93f11a4c8a49a128e04d25e0913948d6343a884aea44d312423ec584c49ee3124c4528a115a3a49988a2641493dc555332623a4608a928ec6a5a464868e30e4524878909ee0ea8685c92d1ec5489916a28a2b5190f721a644209992aa2a4998fb11a5a49c9822927487b9ca5883126352f0f630cb6a723046841364791316634c5b8c15d5090e22922c8c49523a42dc8687128634cc484d922424ae8a93024c83e8a51320fa428ca32a264b113923426d891424e4ae91b2122953127e48c9b8548b7286979911094cc2a4424c36843a454b0225e46c911625a4b0874a427286148546501)
(k 9 28 0x2360c30ea57d7503aaeaa390f2ee2eece8baa062c2c29572d233640d551ca262a2a720e31d489a425a8752625741263a92743c2e4a707b33c12151c60aaa429c512a0711d57510d65443d451493ec0b9434752c6514ae8913dc1d4810b7182548ba8a48c1514251955a451ce90a2a924e408f204753126950d0cf3a50913239414e9c99528a38c9784c96e102a4898aba484728c2c681358d4645745d4a493b4348481a531276749a53422b4b68a530a2a47289911b0aa91e2648990d2123f89b30a21246ce50951ca7488d89534c4c4849822b40f6ae89b18e434528af15a264624952dc57c57d552924cd2f4e4294a48e52d23445698915227289a4246501071ad2202549452c20989824ed893ec4052b21e3325849919d31e5ccd4999176554428c12768689397321a46c9fa128a8574a29474c4a191329e3dc4c490b22212408988aa184e489533a3a4455010b4a2a8688530a3944c8424958911de4cca1921262ae9454e451486a925b48d)))))
(br 88
(br 184
(br 128
(k 8 23 0x1ae1575d4aa98916526541256286b68aaa9e14a8982115730d412262826b8a90da6045556d21e2ae678aa91f2564dcaf0fa74b164dc8995d25653c8d9570aa674c29553122654d1750d711530ce92864bca694f52457c1f4d73044bc8fab218244ca497551428a4499a16e50453d2f2861d28a887a3615e2ed570d74cc264748da2be34ca198244c0b6c68b72aa6f45d98134a5283499a0c330434a8a282cca1a29a5147b89713229cad046d9d2ae4cc89963276b49cd30a5b45695d28a6a45551533256435c694842862b57532a61519)
(br 134
(k 9 27 0x15e1de394cd18f294148970fe2fc3bcd725a34c224eb0c30ef11a4493708b33c6b8bf0a125e5249b0ef0a426c7f0e51222d89c9654643dc489662321a8678af24aa688793a2720ee2344985b0e6464892ec8f1395641f48d82351b11b38c9692b14926c8c95930c3bccf16a34c670af1863348f91314a1a4999a50b62cc9689d92d17ca50c34bc898d715e3ec4d889b0a2cc31ea399a22671866a329c8535190a4575a90893526559908d3ac1b434ab20cd4642106a274b701dcaf8d302535c339395242e8b71a4a19990da2343ec3b939065514a19251892c644caa99965430c5786d3324e48d2244a8351392aa0a4cc9a924a504968b73227289da9a6088a8c488ca721f4b682ea8a564c31ee47cb595713633c508eb12f0af01d3953913a2845a99a22a5048d1651423ac8987d13a3dcab8af534514a6899a5e47c4e9ae0524b4334f74942bc778c30861fc758d71224b51b14128a4949694d3223349c982232232348a24c8a385ba662fc30457a72494186999a615ea788b12b25c34c959d618635c608bf0e523c9792523e4ac4589716e5aca195929ebf8a68a124a46458caf43c47c75aae11a14e699431de53c6b92546c30c4687f136574ab92b1a656475a2a23e30469a2616e3bca19592ae22ca790f23226c6989733ce9)
(k 9 32 0x479aeb28671ca1543e89b2262eca28ad1193352504c8cd32a6145aa32a389294323290892a5e1ca2ec489492b235c34cad08f4b48c8eb47c46c23cad30c53444d253a435c9c8d31366082dd4d1764bcca95712a304918e52aa4543a5491034944e4929c6147494b2a8a1154dceb2362923a49d939232a7851474969276554c119e184ae89293246ca693923295a1e494878730fa2e661ac648c9797f2ce1862b4a52864dcaa977256564488af12b292b783f90f2de6b84b90f38c5bca1a4225a494a90c106194730261467883256b1a4a26c1a4d70fe136698ad2b2245150995b42d464c34d2530ce929e27615e92a3e15e11f4949f92d15e69a267d8aa945226484a6867a5a998958528d314e38c7792b25e4b4b68990a72b5390cf26c2bda90e51121ca51499a72084e48b307a1125d8478d2504284411de2c6878a6aaa2aad48752565b4cd14529a4ad590690fe274398d305243c578952662d433a9266420653c418811665b54d15a11ea496525a255190b521e4e4529330fe5b42bd2146c15e1b8b50cd264c108c8c12bca90b319a488548bb454f7)))
(br 160
(br 128
(k 8 21 0x11e2ec6b99f2e64ac5588198611e3b84fc99292654ba95508f18c9595e5da866b97319a4cc498669c61126186d1062cc4dc772568d823d4d0a19ae2bd1b2b219a2d89d1663f85788912f2366b8b316d33c7192b30a9c84c94915e4d84c84c8fe0fe8d8a50994ecbf09c945264d30bf2924e4ad0acb1229e5491f2ea2744488d0af1545289786a2b446ccd0ad2aea2854a9a2be53c8680e4a50fe26c4489955443472a9a2ae3dd4508d2cc2644a9a69c891857a364bc8a93350cb715f256614a491f27e1fc5494f2b2186578a78b71362a44c97e1522751305534c47d6d0a52cc1946d0af2543e82944a90d2bcab86d33ce9)
(k 9 27 0x11e254af2725b84b9c63bca289297e33c19e5790335c4882a457a4a34caf97611f1ae454a2a4a9785ba9a27638d6f2562062b28f92b1c696850ccf19c17223e72a4a3bc33d1512233aa185d115224958928e52ba9c88aade534990728929062b4b492b25e4e4719f6534968eb28a6082e46995f4949b92746c29255c819f65545f92b126352ac91f29e2bc759452364854726613b28a5d84791216e5c89912551c4853911f4b4265270d33ec6a45c9ca14a718579364ac4e48a9821575245c8b72b22649599a244f70d715e33c3397f1ee3bc3bd1b5b43bca487f25e4ac9c96f2765a48d93716a3ac338d72662b229e81a3e74817e8f98b494b296d2b22ba5b8e90a94b4cc85f8bb38ca693344c34c30424ac48eb14a5d8d32244d8a48eb14a33c83189182cc83529a11211277a5e0921e83388211223c6788d15e112a294d1735b496a7211a16a53430d37224b292d2dc1123bc8f2442442da3bcbb2241694d08a2dc1a8a50a434d2b03e94516e2344d8ce0b5224678451a4968cd2ca244991393942724dc7592325658ca58d32dad48995642fc13a5b9a61066785b99a11e5b4bb1434ac4897229e51c4e53b22616a7596308355c2bccf12e2c68d9550971de33c9da667489c8e50b74bca398131261cb185c976534928cf1392bc4cd1b0954b44cc9b29224a236a4a2a07b57c8f84699e334758bb25a26d6d35d0d))
(br 178
(k 9 38 0x3345da72103334549c6286678cb90337634d3b0cf2fc49cb498615a6ec7ba9e08f40cd709fac638ca792f43d2503eccf276929032922064b45b9c69b8910655b4554c8ab213b494e907f1375a4ac9391395b475a3e27253c4e56d6946790f24e55448d471a638c40cc310f2ec33834c692aa4d9a1087a9246c33b1220d251ee284108e906a26e50c9d94a1f65c8ad0e3264758912da664ac93a1ae24a35c8d89d40caf9a52ce4dc488e52aa2ae879472465b4ba8f76049989d89d94928625eaa8e91a4ac91f1ee2ae4948da4e3025f96d15a26e4881cd690ee46c979331221125797226e7587da5a8a867824a9234c9b8f716e3ec4c8e91d62e4999991225b43ed3953440c51c718bf4951328a0af50c3052711b63c9285b26e2444e95914324ea69990cd2b24d97b05d5b45243051b2f65b42e925234176609a606731a93893a1e1b47589118d5d44bd452f65b446cd31a4ab92d0331725b8a190f0b91222852f264292a191f19e35c50d3324a43cbd8d32ae534968b71ca294e91431d2c0a1a0d316350c50d131a935c5755f0c31d2aa86ba361a69d88d8e914a2656d4e4a784fca19222b49d8d32b233450d6921ea489d89d8b62769f8d722625c7b91b1131fcab90f29e5b8a181ca3e65c255a51825ac9d9671375642869ca925b4e097532253cab93f51447cbd89cabe44cac9c129253ca1a5e14319e2ec6699d31212469a922923f94510f2866088a96e644ab89943411e5681c96e46c2493b0cd5a4ca94f11b5b460899139514a18e9322a683a53b23e5acab88d2ba1d2a6b020ba58cd49a1322664c48990da4eca940411f34c4887f21e58d3929a2a42950112e33c57857a5e19e176569ee1721ee56a4a0be24a5fa2629a868339031163ac4b8af152276928f723c47c618af2264bcb514328a2725750116a3ac20d0f25a4948996e21a4b4698a3a06534c592323e748758809ae4343a92525a3dc818af30519)
(br 166
(k 9 30 0x1c64654734a6c4ae90f28a0c32bd391764bcc894909ca8e3acc892b2e68d85db3a34c1f4aa8993050d0e355d3b28a58cb993925e52c3d96d25650c4791b13b38cab9910755247d99e16ac68a2b0229e43ca29a14944bc4e49fa324988cad214f51cd799d1ae3ec8d871a5e50d2105246096a868a5166394a1937256604549692b2515330608b7434498e531a6644b8af1022a49f9812d2484a291944c51c69a5a0a2a3252474957142a392d2ea3948d92f21e3ec7192519e8182ecb916e26c488a4a5a49c5547d8f64ac2dcad05ca5a2ae244b79392ea2d5493344353307724a6984cd2d26429e554ba96f266a493928a4ecc104895e286a792d07f242495031492e449866a8a8c9ee16e15a2dc49292624ca8abaea50caa81c8334abad25b4892322325b4a519d62430c7d09da5ea489d4845142b4970fe2ec4e8911ca35d5d0a4abe57422543089072728599a68d82dd19312524a91cd3a4112514e52761f4a489d2aa654c11320bb27e449452b216e91b021ca294a287d0ea1244cd5731213a574959452366244dce5604608992928680fe55c398aa22caf96d236695392561ec2e90d0458bb256175391342b57512f5544b89913a1f43a89c8b715a10d26475624112729d20ea2b54928501)
(k 9 36 0x38c67846a8a5d49991f12251c5d90f04921eaa937256132a184cb0a2ea90841066a8a808352da12d5540b41865087f2aa5786b1de44cae8730e530c690620141693734a3a8869221441fc6d1d60e66446516a16a66850c778d31223a9724c9450cf1865d4268cd1764688094a28e21aaa8c6a02352555a517e34a7184cd8f34ac28c78eb5d4405230baa1a4682350d1c64dd4507d93b1ee2fd55286b18af96a5b8228294b7434b307f0478a51a47189b31a0c4ce8e52dcab852a8a24c328615452345745aaea40cb6a429c8c888784e96e5c96d0694042dcf71f64ad151010d244c669271d62bc5a9551025d4272348e50fa204ab8950921047599d1d4ca87da5a60855c950bf4544b54511a294ba96d2a450c9d85d54349c3988aa8a5aca790319a3ac304868aaaea244958b51d64cc93a5e2e54910d0994ac5d947226404a29852da4b481a321724b4958af0e52461ca968699068685a8bf24428e5552727e4bcb798326e87822a7222a8f8aaa6627209b455494041f54f10f21a4fc99861a022ea5794f272284268e52344aceb10d44c404ae8b534a528ba887a8e8c84b53340ce9)))))
(br 82
(br 178
(br 116
(k 9 32 0x236989392ba2849193718f17e24caba3e35c4290323612541116254ac94b0ca4649195d13634ca91034ec2fc3f90312629caf03fa0248c489563ac091424548852fc9b95d4cc4e4404b722426c5b84912234c7592323650c4e54b11b25e1244c8a12965643288927248d093322044291927e5743946989c90a1cca094312e1caae8a116e999862664c4ad02bce530a254428a92c64fc4ba028988f9331322a4a08451ae1c49b9131865a847cbf11e2649b88b11a16a538852262dcb90b715257c5a91943c206224e52961cccc8b51025749f88f9a67d810a808811a62e54128618610a9988b39491889106266aa8a78921caa393721e694488a743416e4e48781ea124c50103122cae8a9092204489191a62d45ca9a1f629c4d95723243c4b8b511f2fd2516701fd0d16a6ba6646c3984da1e25c5791311f34ca688311629c2dca3a4a3ec9d0d327221a21e4ece523652c8f8852fc5387295e21ab693713135c10687a9a2125c8cba4a24a7d87da860632dc18c4d88629c558931522fc41923404cf)
(br 91
(br 132
(k 8 28 0xcd49c2fc1cce34ec44d971a657c38d1913625e55d4f0892ec38cf713129c274419390a72ec33c6717e968718bf14f3dd430a7a1e25caf91917644c8d8c70fe808389c634c6183d14e57469132174ac9551a54e4405990c21cc3b98522626c448d11a10d2868a28e52041ec80a9a1769694214f21e1cd010c744c9689d17634c6795e26648c50c918b92de3894b2aa4c4a393f25a19d2aa44dd11062fc71872a6633aa1a722620e29cabe2b25544196725a51c5f92f28a53c9f9af172d2834dbb4ec4e4688c72be0ee5152315f3945f94b25a4382ec5b29c226af843a8620c99aae0bb4bc4c93a15d4e4ab9595ad1f)
(k 9 32 0x26255c564495391a61c6a194b2be28a33ca58fe27487897a4e26228e9394e7d8bb2662f6494af89f9c629d5921e7248d94f2c22b438d3924a47c6892d14f34c26c9691f15a53c398d357d3113f0bb21e9294365c494991313343952729a0b912a9885d2e22049d94f10aa29ee2861727d93315e1ee4b4b88d72465a4ac8fb53c75b3206525a678b92b24e41c8329a61eca091f2462ec398a726657d3711f276448302a197313643cb59472c649cf729e214b895908523e9789cac2143215250a1999214a58751124e49b97119e2ec98a9a35c3b8eb2764b5190e30fb1fc5d986272898ac8728af1a41374e48f9ca4bc8791b29a1cc328972640a78d2728970ee2bcc084a5840c84e469504a69591c44e485089a725658510f15e535190973441a4cd09c8291390dc87955322604a79612b229ce529a5146886217618e349190721cc5088529a2bc89044a82b889d94d16355caf88c90a50c578d49ee48c8d8cbaaa5484e4e5236cca02147494a08b926e694ae97f2e213a6b9811d64ecab8491555a45d8b4a8a176ac899a1e1452145156940453c5c96928a1a4e506b90f1a631d4f038c850ee4c9c915e938eb28a55c4093b53455cac9c53624b4a396128a35c5d94d352988a292d28e28e429331d629e878d70328c8ac8d70cf4945d9012aa46c9892d3350d))
(br 86
(k 7 23 0x6393213211e2bd391d63d8810425a43dd2f12550429c7ba3e172468719860c28989291f2fc34c9308d0c3224b68eb1225d881a660c3264a78bf1a25c4cca0224e2350f0978810924d9271a62e5451391ca988458808c24c88931c1c8af12e4c4428913322264088f9765c45f8d10af2265746b8bb26649c4093130c4e52f0d743c264b8881226968204f71a257480a9a49519)
(k 9 29 0x44a3217222872834a3e1150920263847844ce531c7d92d30c08f1c67288b30c7dae204531c6995643c14531c9b943574cf02d9120a4d59690ee3ec3892719e19e508ab29a1949690f1ee578338228fe21c3987115e15e69832a824a86192233a1a68f8fb33447c23e8493315633c9b98e35c878fb2d423ea18af172574678622324248f92d0625f848867a32186968cd34443c21250cc318e80880a3e12447cb915d46403a5f8d727440c8c94e2be50d3125a2322e4f711920244c9988d2629c88c8c329a3346887330e3ec5590f25a4e4468a71ee718408911012fccf1131411c64cc538f750c282a199a33c558538cf1c63dcb91432fc6b90f1331c6938a2b5223e9c8214c715e33c759132763446b8bf23e8c88991f18640c7d9372aa57d2d2642644348090f1f64993125a29c408d112e65c4cd1919e0ce5c8aa93a2727b8879c63ac31d2726c424464e52d421e4788f8cf4245ec8c93b4045789d1ac8491321e5149393311a2048c94d1ee4ec498853942fc89131344405550cf18e38d2d047a026b8fb0bf2d45c9522b2534a08a11364e4aa91326e3ecd34bc12e2d4548d30892bc690f62e40725f88a1ee1d4c71994bc49d0f11f3ac668938bf07533c879ae15e2767198608940c688b90ce2066b8d30e30e35a50d081a868f80e4d72a44fd0f0672727b89cabe0c73dd192141c68193913a29c6187d91357c8685c9ee12e8c8679ae33475871a1e47a4a2ec4949b85350d5a4af8af8cf29a8089395224a5c8eb2666a41716650d5b412238c46ad21fca69c92669892d0e520230c96a721c62e4538718990e62bc8097e84849484a865a85a99a133434849a62be878f717620238c29d0d1312fc4e56d1d61c6938af96a494434b925a28638d0309733430c5d9ae12e5485f9a62be878f71ed1b))))
(br 160
(br 128
(k 9 28 0x11f2062142544caf62a4a78e52765b94335a062395610e92fc4883a4b718e548619394bc4e5990c317e2dd1b04d20671aaa15557c5d8af18628a3a4b719a33c6391f65c634ba8b1b326885b8d0aaed48488aa9321c468ab20af9125bad22de5148d89f93355c55c4cce95ec4bda91a25a4c6ae20bb1572a4cb96e4689d85b9455ec3ed4319e2f6ab8770bb40c4692b5f40be748a28cd4bc5b88b26c23eaa91b272c282648da72b687485496e30c2a8cd07117615e5b85d8820e42a9ca16e428748a216e63854a8a1844887499d10a4c8214994e438c749133562ec998b32364e55709961423c424b307d31c6b9391d21443a5850c23344519d18d272e09612e268a9a1d20995cc0eabe3345d8c71951ca5b8bd93955457c614b747c2dc84a8a14557c5349da665a4224bb0853a48d9632969782bc668fb57c678b31764e48d8e955c4dc1a4e52e24bc26461a12564b48729d21ca428b329a6754309996e30c9888b12e2ae3b8e926d0d1991123a4ad)
(br 78
(k 7 20 0x9990319e214ba94715e44c7d8729ee25e9092d0b50b519d250af1ec24251d25352424b7906266494d709924a50c84a3e17e1ca9d89d99e17e6b9132ea3ec9088fa4a23e41890afa22ce90e31362cc9b85fa762966b8998d31c61cc598852b28f97d2ea276929631f61ae9686ba264847b96e1dc8d9370ca53c7585b2624fc909472ae2a45792d1c65b8f72b22e4bb)
(br 198
(k 9 24 0x19e6550d24a10a4cc479725c48186b8cd2544349110917272892a2624a9084d96e16e5d85d95a24a4345c8ad1ca7d84885c9ca2ec568ef16e71847d0908f1248109c92a30c718b91a240d3919a44c5f8ef1862ed250b720430cfb1252a417692b322062e45d95a1724e484a369c92f1de2d4ab891152584719992564dc3dd1b15a3ed5d12524258c488d708fa4a9c8cf2de51cca9275a42d45b9d224a2429ca9a05b976848e91ee214678bf11e5746b89115a4dd330f75b428609669a560d26b86313616a4986b8f622c2fc679060e21d20bcb515c50c759334dc46c9107138c2bc5b06ba666180785a8f66645c89327658cbb434892b209da36999371c62667797523e136679271525644cc84a06484898fb10d11e7b861a8a23e10a678cd1392d4618bb23638d2513917638c4348329a114ba8e5086aaa394a697528a23e4588d0c22e496a121063ec1e94d0c222c4299920428a5c9a217647c7b95212e2d4668af0722a4204bb1a22aaac8fb3329886a4832721843ec8691220475a4a15e2ecd72dc394498872c64dca799d2c22cc619131f65f49c92129a109394cf147494aa9d21123ec47cb912e204488e32b44d)
(k 8 22 0x33a0f746c5b9252e42e52b2da0e45b4b49452ba5d49910d1ca088ad10d38cb089c8934b42e4bb10d2da4885ca12109264ab92a10d4bc389572060f45d8b715a4b42910223e849395544259710a2b41ee5d91f4943dd9919d2422ed6904e4f74949592f23e67884ade23e748b7a9a05b976245551ae2b5331752aa484c30f75b42d43ed551393325b9950cf3a420d1b0afa723a4cb99949420ce30cd24438c6b9860f647c2dd2f2ed0d2a46993f24e46cc0886a121c4aa93315a21a718a2ac619e428849ee28a49903242a398f29aae96328e2444988515e554cf4acd305b31ca69632aa3347186692228e77a1a1025750312b2a43dd2111f35c34c8195a1f661886884a5e1ee8d92115a40c5a5251722a4bb05aa1a2be2aaa197b24e9c9471ae4dc5d9032ae48456a66d0838cc312a3445491b0e2334b69210c33a45682a9ae469121ca4aca38b925a174b68ad24a1c531))))
(br 166
(k 9 23 0xba28a12d4245a5211094c4248a1a323d8ab9722659b038c391713dc4689906393280855c7b4cc265030d133d9b4e42765b8cda72288b490d0b7142435092321d44c90207ba5a514909312e64cc509571263d9691c61192e24cc4c92b09938d9b1ae4c4498808a29c95a132404468a903d206848264639012da464498f635c67a72108685092721c4288810cd2243348519e2b846846a8e9285c4cf0fa2b4288993422d45c93308a40ce91390a93a48088524240d590d11a64845694525a3dc5c9191321712248092b2629c89c99e1724045104099e748908e919a49c3a53928a4c4968811ee31c5c8ae1129288d33c249671162847788f2064b4428450ea2d4688e319a31c5d8f75657704996f1c624e3bc6b9434cc5da1a6344e49390f2ae988b789d9eea283bcf748434ad0a321ee578a78e31424ccb38c71ae4dd2d04c9ee25c6b89d09734c38d992d23a4fb1312364dc74a0611948423d3921a262728cf1572a423c89a1219a6884ca36132748a18fb23618e898b9ac65bc4ed330cf3a46bce32ae5ba0231a4c490a4a978b984ba361ae44c4ba5e55c5b85c9762262ccc08ef16e514434a113955c515310b72ed091a13ec4cc5b8831224ac5d898a3635ccc8892742dcaf15a112748134bb46490826d7307b2dc67d573024ec55d451394ac26d6d0d796e2449596d65c4e51b12f2be2bd430c72b44345b8991ae25c999d22129887481f4e95c52103f9a28ca021c62e48ca5a23226caf880b1a2326b86397646c4e8d324e12e68a06494c3)
(k 8 21 0x14e4cd550ae98543416e8093123eaa8619d2266698aaa4e2ba26a722624356d026e619434e5015148c85da420751f65b9752ee968808a1a622b8868ae9d24e87d87b9ca1ca8695d2262de878bb21223e9983943883892a3a8d14e414234555404394a90754644042a48551448a8a50c5cccf1032e650d1f1c62729984889fa62cb89c8e3394a117e29c7b8cf28a344728814841d49c8a1124394c6972122484688989724e847cb72be65c99a5a13a548619de0ea8c91e34a133555013a4394638af2e634d8d1722fc5a913286074751de4cc4e88691329e4ac99b2e21a38880a3e1a6206af94526649ca189b256aa8a19c62a4435192652f030c4bcb7274248c69ca51d3130a724b09091615149c89c945404484851315b48d))))
(br 160
(br 76
(br 128
(k 7 14 0x1661f46783ea1a5742451505f96519e8aa1222a1a4b29861526b853cb687d1362acd719e7284ed152ba4e4a695911ace8ab8bf15d33c5991510a5648692a21235cac89c8c334d450cf2123a4498e32da63817ea2a722724994f1121cacc89d3123a4ad)
(k 9 37 0x15523e05c91225ca2a064b4ad0af20672a4a5643eccf049d6533c449ae15a22449ce34bc25a8f9d2244958748a29134944895512e2fcb08d71863ac5793725649ca18e351c50d1b2da0b510307d8bf594c187716a718cf2e4188719a230aa2889ae2395250ad0e41125699a0b925a53c939f6334569611d630c5f8b515ea39591225b5392ba1c6a684eade16d594a68e51365849305146949c08d22409447aca29e6389d16692892a9a2d4a295d2e4494ef23e2bc274e52b224a274cd04ea4a59cae95923e958910ef5b4f708d11e2361364799a08f47d5f09d10a6884e89b1ae6088f97e30c344cb96638c3dc478e318620c564d11d64e4b70f72365a8958cd1ae5148914b15d1ca5c94712e24a579391863ac4954525a35c5f8c624a18cef15d1d655cb88d725658c4e92d12e89895943236aaa1a0931d63343f99f0ab92d57cb2849a868985c96e1ae8f83942f9673a56d0e94eca2847c891726149d88d4e42d4ef434548ad2069985946091f0e29c9972da49cb18b312e62447d430b727444d6115e23e498b1a9e2728d90d2d42d4e95549784989d534286b290d25e488ef0af1552752b10d12629a4eb4216a7b838d651942ac7b9655d43a4224952da584959555742e44a8c217247d2d18133c2ca7186387729e34c1c8650cf2bd1f13625e9584791f0d2308b2a7e7283288faca4345c8612562cd4542409b434a297e47c2ae8695530a514689631ee3ac8d8bf51c59861a6e38cce82dceb494938244b926e47c2c8971262ac548b31362bcfb0774ec31c4ed1b1a62369193f13609d2145f8cf236938938fb16e50cf713b24c55c63a5a3ac489060fe23e50cc11614349b8ab2121ac4687193a2a4698cf394594495452b515))
(br 64
(k 9 29 0x26c6689d2d20694c48f92d3046886111513609a0922146ba2a868958c20e42d495a5e614334638b5256ba86692730a4ad2d02ea1a214595244c44b4a921a5a54d0ac9863346b86129a5b82dd5944c4eceb0ba35cb28192da0b48987d2d2514328931360ba558cd0c496a4a86691e8689da56664549121662146187ba562dc8a8670b22d42e89b09b2a4728eb0cd35c4c5992269282dc6788b35c4cceb2b20b43e8c33a4568b4849c8323e214618eb12235ca393326ea482ca929525b42c8b515a388d1342254ac82ec8f05d89a608c314735c678bf1a23344a82c93a1825a8928c20ad244618d719e8d85495912a152569c95a5310c713324ce90b50ca44a060a919e2350316630c89969072564448cd16a2748d8e516e3a48aa420729522dc9693b0ce4dca389d3042748723e33c8992519a15295895966112a6861a5e173454d71221c6568989d27d85a91525631c5f8871160f64486791325647c438f717e4e8490b509234c468c72544d8ab09503f8ee334ba8393125344b96a12a35c7293a23e35ce92dc13aa69220f612a114b709a30c4585491a24c488ab17413138ca782289a1943e9492a4488979362cc4585b9d2176448c30aa2548f0890a91ae47c718ca2ea5b8351260b72864e92a2064d8ab09d1ae5d4a290d1264fcb515712a274ba9730e32d41dcb31561562763ba36286c282685d2fc4d84d92628647c3b9ae4b42ba98a5e8a8ba88319a1c85f55525e9582549d1567498219a2fc5991528a23c3349518509)
(br 128
(k 7 27 0x35cd711233cbb2961f423d1b0cf40c3b83490a55c498f70e916e2b44492b21a1dcaf0818a2a125486d2722147490e25c28a549a61ae1a4818d312625cb685d95e624ac9391d2434368550fa898a1842a363a4b690d29a4e4b330a1843885d844a2a2a43f8d333a214b6872a9a44c7493a1ae4d82a4b734420c4d8ad2b22cca28d10fe3a4c309b097869594ce9892b25c4a487f2bc1a49d1562ccb68851a2112a299a10a2b491)
(k 9 30 0x4e8b4a8e3045489115a6543045ca8a12b3dc51c579575249792b2762bcb08e31d65c93a09d3dd032260eb2a42ec9d2ce52d1f0f729251d0d09d3a447cd715a5a5250e918423e19a2e4f716e1844d8e909b172868fb15a1f661a4a1ee9596d0bb28a31c9097516e20d4d1ae4486b8ad32a3ec2e545112b7835c608c71a2334d49032b2524488bb15a225852629983452521a3344d8f726609a42a722422255d09d91f29e1ec6b939206164b88c31344d8b91225b4868614240e25d8b724e20c5689b0fa15a6984e9860fa7188f9f631c4ccc103e9527b8911093343ed212727285692a24e13a24a558a920c4991f1d62bc6b91b266133236224d70da1a641a1a0f72be92976236b685cab21729c89293933428e86a261690f72ec578cf1ae17235c8512e929591d218226d390a94cc6194740c2dc4c4bb2e2224a39391d2ae88694d2722a444a8a1524a84292215e274718e910e26c09a609f631c434b7332254488cd2727280e86b1ca1ca4bc6086b95e3882bc8b2e41a86085909225c388250c22dc45156172a28558c125448828ea291e20c16cb712246c748a79ca2544495284831ca494d08a4cc618d10252e4748610e22dd3111256aca0772bc758d72d20ef1dc8d9372862dc908af0ef26e47ca197325e2146b88a1a62dc832e4304d4a121044243bc8f9724bca18d726e1058d0b91092ba6144e95910650cc110a494349375842e4e31362246a4719092ae20c435431de26c5988530c0af0d24dc92957304208854347bae20f7286176778b310638c2bcd70af26cc12423e8434479092e47188916426c1dc491124a8609ca23e1ee46cbb0b24941a56325e0fa7283e9ae2c25b8979260dc429372a42246109d07b4349115a077152a383046535c5c44a8822b24d8e30612b42dca18b90d71f4890a91722c8ac854982728913ed15))))
(br 76
(br 172
(k 9 36 0x18325644c5f8e331a51ca18b926e48c9393b2ae86895a3230a6089d1d41729cb8a43c30a8cb4a2962eaa69864cc30a9c94b2ae424128391723a4c893335a6948c98d5746846850d25430a172a692330655d0d1524dca198d10d4646982bd0d232678e9266304e52da05b838a128fa724cc7485128eaa8978284f72c6254b391326e47c8c8bf2562e44bd550f71d6c693328e266618c11d52d14d27e4e4ab8d122640cd284eaee5544e51f2665b43949c8b72aa254998e90ca969470b42763950d322674b08252662d4aa9a51d255cb688ca9a6157d085234a281ee578a1a768c812a3e126819131f64dc322aba5a55438c464f74bc4bccf0284e317e8481dc251a28f8cf1ee9c87b94743447c4b53926e2d45851928a2348692212f276434a7a32878394f725a3449f8bf2ae4dc718978e32c686849a261828788ca125544b51f0aa9c62aa50d1f21e344ce9374e4468ea23e51c9d0b50c72546788d21a274e959430a608ae8728590ce22c4a88d424578578f64bc305650b738c1d49b12b29c574cf1662fc1d4c30c1051255450a198e1c45f93b0d633c5388b1b53908494331c898b307530c4ba1a1865c4ae8ab0c13942c9451666054d10d1f4594650b2a7268857889a8a4283d96525e48832ada08530430d45212244348a74647489d4041caa188313b0954b459d1f3a447c910e51d46252b0b1a8638cd49612be47cb88ef25664c3997b2de55c5554b34a2a4758d32664fd2f12f16e3bc7d94726638d0f03eaaa1649193313a5ac8f92f095ac28482d2ae6085544551410d4bc61aaa0af2e64bc58cbaa1aaa88f27e25e4db1215550d650fb6049193312b424d29575f45848d0749614acc0830457a4eb2933246234435576141c4b08c13dc27495853a5e8088089d5b515)
(k 9 24 0x2ca1f666a4a3a49999e5bc9c85bccf2ca3a4aa94342461826d3944c2748f2569789714226c3e87b1d655c488b58998d715628495926638b29a22cc514c10911822e48d16d13a174749c91222845b9452ca618618b616a21e5c95e86810f5952526667892a8a244b793911942461b1a27215530c89077a7684886849a12228b28f611b4344256d2565085b93a2324ad8d10926643c778cd1723ecd08c30cf2ca214878fb29e9c89331a4ad57302272818ab96f4bc514b4961494e30fb21224a42489aca30d2d09387b1c62cd19057a3255c8d8e31de5b54f2564ec3e83a9194944bc9ca1a172464689121a25c46252f3922569c9672da6686693a0f6c084e50d2c24b5991252341c68c89989150c968b30b53bc9f981424f710902ea8a2a56521a724234a12ea0c14257114525e72486b222cac4831c61aca48831c69985266508d73225c4b091915a3447513a0eaaa82cc54922428a28e521227468b3a2aa4647d1d260501))
(k 9 30 0x10d395091f6244688c31522cc5c8729823a45683b87f49438c57a1e24a524c690a27e2b4979264e429271a422128983a89293a424bb10919e81833d4709d4344991317640c4355918d4e5851490908b92063342e531624ab8a4ae219a40a4a242ac96f1220594c57509d0cd564e5042b1a9c8c6a127b8425312e248430c909d21d4669810a9564509692927245c939112998c69210895bc344899372563345090d4e4998c4961206285091092e4b48abab2a28978391223a46893346c718669026b4488c11890e46895d0a14345693304e902749c94c49b84ead23ec2ed490a113a2c818284a1ab88305093dc1d231ac48d14c4569c91493dcab9612d26642c8328cd5c52502854313625e579134241c86b9222dc928ad1d4334104bb0654247492726665454886ada16e4087515a44811497a1226cb490d09b394449030d72b47d8f726ea28b68a916e2b4850929ee4248688690a21a1d5910cd2dc7489115a5c85688f1ae44d395940b2978335390c1565852d2092b28acae22ca988509714242e2a29120211824c4424a115ab289d0a1564751d21592842b4668bb113304049372665b4958e94e4e88c30cd2724484128a142305711211443a48b0212b20e4b885112e30d09055d894c44b92127226c56885182704749692666c4b08e22442242dd0927419a50889164e50bb0652bc4889d1a25143e8212d2524428b32a501))))))
(br 145
(br 94
(br 160
(k 9 32 0x1154bc1dc185391762e5131663051f2ba4ec5a9452c6394b78aea8e21a9b85da5a2268a8a91362e49893d2425b84045996e8d9330bda5e1471dc4d89111661cc796344c47cd312f19c2bc870b72c24ad3f266848265132424cc5c889a12cb846caf0baaa24e4998912424c52f2925145c8a938c46c4bd0d2c423c5da0616e15e42458a0220c5692b32e22c9987328e21cb190327e7d85d87f27a38c5893126e43460ada16e4252710d27204797639495a1234d1f25e38c58c7124253434d3326e176185031432122da528d310a47c4a8578991362b43e8911522144e4d30e323c64d6d28651c8a83b9961bf5ed2f44c47c69a06395011012da50c899491724848fa7a1091849f830a3e7d92731c2b23f8e32861228d9312ba4f4969132ea5349388716e4ac9c8ad3bc3049c89ca8a55cb089114a38c588849f623e9693727a22a578e510949c424939452dc4f54729a25a818848a925e0610fc9919f23c4255927a5744d8e510a2c44ec55404244ef24207f2065792125e2e4778b346cf70a68a91f626c9e92b2bc778b532a2365c8b2a623942e51f1ee4841fc978a34542ed4514f40c26ccb1013a440c8fa7226250d270fb10626c46cd322a2ccb69512563dc4ad390cb2724bd1f0c73a44c527424cf)
(br 166
(k 9 28 0x28e15e7186730c4c8a3166176a78cb1363a495933074a1a58a1e14f4c53d12121c4244e44bd091a255c429631a6898871d64cc4d8b91325b92d03094a234588752a612221a5793d2424c52f0e92b2ca857a5a29eae8578aa10944c4d94f19638d7513921c565850a78e943c99848a125744c92d1094e4e50998fe344854042129c94f27a3449997516a54ca2921186212968b14fc2025b85652f4e49d9491522e4a28e94dc0750aa80a5e1c68688728a8c813110caf4bc439213ec0fe978cb10e8182bc8787b0fe514418e51722a49c98d15a7192d1f640c439092669385d846a260b9272b69c627244d7b0e34fc9584056d30c38c61a862024349889b2564cc9e89e9863f884913286a98849432ba2d4958cb29e4cc71a5e18669865abe12f44c9f8471365145a88d1864341fc469067585ed3928a61c5a9334dc684b2a4e0850852945a8e30fa89a320cb404a28b533630ca988d2f634cc592721e1769ba060b74249693d24254c4053f20649cfb31c1fc878a32be4fc5254326e1629992f1f621c5692b31a4f4988b725a4e48d9de058a028d865a1e21e2445293d25a4646893356446539172047a9e2283a91a20c4d9392ce84886a8a14a29e46a0615311a849f614529e38c5aa620ce2650321a50c9b881a023ec38c4d8b72bc2bcb11192ca4f4b94bc4ac7d8bb3a428cef33c28ea18a9172264309a116e58c5d8ad2a22c4599452723bc9b92b27a4842cc81a3243c2943a88d16238cb695927243c9593727a4848c98510a3950113b46cf7)
(br 184
(k 9 24 0x4f44bd2d19e2dd2f21e4cca591f2a22266586584f45b5450116343430cb326eac875a361de9d89695950c5654f12f236604a193312256444d2d16a294a904ca1a1594bc698ac96e8a8758cb40c778211151744b4ad18250d4511b0b0a8e29c8f8cf21e14530d2f2ae868a91ca0d1159305014f43bc8da2a15225e8693b116344998fb07250c7292d2c226ca31962b54907d8a7a025496d16650c9e91b21e0e4ce90d3329089791b29e2ec5888714e4fc404c72664ec658a799e2b2778b0aba47c81a3221e2dc328852ca26c438a527e1de8f93b0bb44c4cc61a0246c515031ca1013ad3d1134647d8cf3a430c515214e44042bca92b27b8538d31ee4549d95f23254431caf0f743c55c34d394b432c7491b33c3dca18b3a723a450d2f20632ca783b8a73ac1d431c7f0c12ed1312f30c4e50f16c1828f8969ee2264c8a1a025b44e50f14634c6783d9962ca32d49139394394e92a22863dd191862de585152364388190d0cf1ee7d8e91a618e8985ba3630c3a50f58c2dc2d4a3182394868aba2a4eca78cb13943c8989ca36202748c32cd09)
(br 172
(k 9 31 0x2c274893a1240c1d4f70c71ee9589ba3e38c3eccf0e308751c6191f32c2626792207b9752da3ad475848691f26e154cf9512424c4ae8cf4042562ed456747290f0c2aea584429872c62649f8c12563449996d0c15747289ba8a3dc819491451273050907514e33cb093121a3dd2d11324e2029896d2a22124384da5a65880863a2a4cc9b90317629cc314531a19e9693120230ce91150578d280a42ab855d2d21e2bc7b8a49754549b8ef33a4848093d23258844c7ba122ec578e52da38c5883dca328e394718c30c744c4fcfb0e549c65a2a53c3dce1a7a25651c710fb196678a788c8e286886a6e1152dc454f748433c434e34c4484a49191c60af4549088aa327b8a3a7a4c44c49d99e1ee588c34041ee49c89a2a5146ed0d3bd43594bb96f0aa644af99f14a61c4fc6751f2be848af24e51c678ae8d15b444d2d11f40cb0847d5d4c45753315f23e40432d134f457489986226718ae9093763a4658b33224acaf9272da21498a1e2125a842459484a3e38c87aba3dca18b924ec289588fa86a28618f721e5145a9623bc14680903485390b722a176849190e514a8088091a13d212a88a8aba27aa18b724e4544246790f5143ed2d1032024288797229e4b50d0b7286b988088097344d1908f34cb78b62024e44f50f10f454968a194b43438c8a93f464711de212464808af109454f70f716e21a878cf26629c675030f7404618969de2ea98ac62624f45250d2329b851c9399716aba8eb2664fcb18f71526948c8bb25a2948a94521e394659394852f)
(br 178
(br 52
(k 8 23 0x13d099424868478c151418eb09131624dc5d91f27a748a3996868e92962d49f91f1964bca194510d28a848849ca1ca7d93d13d22a46c7ba02a4884886a8e25a3eccf9154047296e0af24ea4ac625e1ee609032262dc96899574212a289b24e1c49b8a955c5848c90910123251ce92ae5158107188d996a4a1e4dcbb19e34cb68748cf26c93891142524a187127a21e548a49c60c31c51b1492123ec5a8952bc5c881a3226e51c86ac21d21d28192d21a538678678b62dc388e314f43c9b867a921c68c8d48e91a64656317531101063a263acb6945264658b114e46c5789787f09b29cc324e15d4050f15d50c514f711321e4c4e31194cc23e968b9a622d4a4867a8a2ce33d6111f32c23eaea322325cc4d90339444d6342539)
(k 9 32 0x754e49398e46c5b8af1f629c478c12da2a4748848ca544394b910a11a868b51612028a85c8a95143dc84a3207146430830ada15e9c8989720ea848438711162e4a9053a8a4282e92220216e2e509236244658ad1d238c308c122a2a48d08f1720fc2d4af03a97238cc70af49c1c50f1093dc3dc5c8cb24426cc10bb23e29ca91ec210591522627495d0c7206545452864645b9130e93ec8a88a9ee6643a52d0a724e25e6791322a43c608f723e18ea1a121154245390e4095d4251f30e5b46591b20649c5c93d28a9c8c316a4cca78fb21a2024f5610c738c0fb23e808c28a8e912f4645158111e04bd134041dd1f4244fcc326649c404eb19646c2e50316153c404e311f4344053d1fc40486a6e1eeb183dd0123e115545470c7574424eb26e53c4b5631516544e56d0b94f44089c90a272a2865ca320c31ca18e92365b4759011f65688c92d2a431c5852d1eec08464c725a5294e27a22647ca78e9424c0a1e11a2728f94f15716c6582da5e58c9393711b4f4294e911543c4bca2a1a047a72198e921a1fd19052a0211e848b92c632c40c80a7249c2e4819062722c8849031d27289ca1e24e9e88a679322924644d93f1962b4728a92ae3a49e91f19e574525012064b440493a722d42bcc309944c5242e5433ec5250f199604b1))
(k 8 23 0x24ec29452ea2628199e3a429e879763ac908b993f2ce53cc29572c24851315d38c53d1b28621e19e4e575152808c6981206484e51515b43ecb115e3bc16728a9ca5650c8d9273dc212808f73926844296d1628c83a45cb2a51429c68a72694a488512a28a8c8b11313ecc28e51ee50c898898a7a8e2dc4bd190d143c988a91d23dd011131863ec879271ee15e588612a22e45389511965453d8528a2d4b09329e8748ba82854711ec68951361de7185526621448848a0219e8786998ea49a11512e48c8a51326150d0a1a5e58c50d270b3a7ad48eb0f74244fc8694346c9d945089aa2434939672865745852155d15))))))
(br 88
(br 160
(k 9 29 0x24a0ee778b19362c6494fb05130c2e4ad1432642b58509b1433ed270b9514978eb45422a6b8a78b72da8d92b0d751c4f853d3b3aca188a93b28646cef11b4bc2ae8aa9216e3bd330d74b416ea796725623692943136132578a32925ec6984cada4bca28ef33c19ea78a29de71a1a12d35c458a309946ccb0979f633c77871a864ac5d8eb1ee0f712521143305591250b73ecc291b2a4276868669de2e47b8a19ae5b43dca90b74b4ba8d314f33c658ad47d1b1965b45496f25e34c9f93317627c759450991de8f9750b96145254d10d4b44b4b71ca4ac5689b24e748a4a7a4e435c3ec548893dc9e8ad236564978c4a9e292999470fb1ee939210b9152485370cf5b4494678f74e44944954f3a429e514568994951f06b8510e951cac9cb5448d94d2664ec5583f8a6932524ac97b33c97a1a24e26cd340c3ac928af2da534a180a29294d11630c60943434bd86327632c4d92b15aa88619a63bc2ed630d74b434c8a8ef1d6544a6a5e29a55c9ba7e49c55ce31274f4495390fb1522d52144c2a4196a193929a5ec3dccd0cd295650a562451d8516615455ca18af25e26cac97519e8a8679d20fe5d8b69862b42a48988db524ccac899a1a13a2a5152dc454579a60d21ae5295909b15e678a49393341eca90ad2365d8d339501)
(br 184
(br 134
(k 9 27 0x3f88fa860c155ca28b715e2443f96d206bca9a29c6682952533c52492a364aca18a79452c644d2f0c15d435c9b2420cd1fc9591317630c33caf13629a6b89785aa766084592547d89057981535992245344b52f28a2dc4bd131454545152508d28a2bccf19a4c85b8a4a36304d307d19a1a4a485a8bb1824ed4514545448892af616aab88997928e292bb8e32ce978a8a56256cca1e28a1330949794513a4dca58348ca24a8d83911b4545a8eb52446cc4aba28a5b89295e292a18351324840a1224b5292304678d3534265993bc29a394992866148f89514a484a2915292ac8b78baaa25e4d897b25e564a592125661446d4322a1de758a8a66122ae86b83ea9e29d0323e8c814c28cef35c3496513250c458a69d6284538759a614e8188784ecb735c729032948c85aab212a274534b514e22ccb0a31ae678494d746c5b44948f9de2e617551176564a18d30caa483f9192862347792219e29240c5447735ca191326c0911446988b3bc9d8bb2ca46c538cb2260fe8192b30ce9)
(k 9 35 0x9e8bba1e3022dc9982bc7d2ca0fa2d58105b1d50f0ef1a943c95ac60c65d95e53c4e8a31764cc458e31de67858cd4a1e15e8997930c9ba4a03483eb02878ab19e2ec9ba4a8f8b1aea149304f70d715e55d3b067a1e2bc9d933294de8910ab9f6b6877ab20d70c11ae33c4d8b50b72945d949494144ef0c11123a4508bb19e51d3d122125264c31894ed0f15a4dcbaa8a27a15e3dc6593d494998a518627aac8a70af196958bcace28a7186594228aa493723e3bc7d94f4bc17443ccb4841d22a28998115e674225852561c6c8850ace87899a9e15e549492764f49b8f7332244b695953419e929372924f42ec6092b5147b8912da9c80c61d85119e4845b89943c43d6f185564b695114e4dccd0993aca185b8af19a3a4c4852aa224a618e32763ac8aa3611323e7da5a34c8c84cca28af99e4ed2526e26e8d867a725644fc57a7a14e9796d13d4841ae54a8e2664f4a392f1d65647d96d1fc4b4619a609933c9e92f2ae5b47d97928ea787b94526e4e42254f2da4ec759595442345489294a2d4bd8c112234cb69591d68f829d6713f1254f4b28aea8e4cc9c86730a2667b866aee6b89992508e27c3e86714e5dc9d8d31861dd371d62ea8f9594644f42644f4c30c64dcb18ab0d75ec8ca4a27ab68a6a8e28e9d848a72564534eb1824bc699d209933a624d72c6564758af19a24a678c129a4ec9797b28e4e50f40c30c394618e935c458fb13650cc288da5a2864ed571154bc5244f5815d4464b6a262cabc8b69a95741d22649997921e72a9a25e908394550d23a8264b73ac2246a4991d24a8a697525e25e8a957242ac88c86c5654f4ab92d2b21823499a1572ea6b899226464bc94f2fa4bc90860aba5648794d1f4232d28fb3325e44858512a394ac8a70d23a44b56529501))
(br 166
(k 9 35 0x11e59cbc89f2ba5149f8570ce5644d95119e81858d4923221ea2a4a23253c61997142938b312527a898a49894ac49481a5e1191866b93b1d22cc959132b29c89eade21e2f2b99672ba4ec549492da564a79392de59493aae50c28ea89492ae1dc9393930215caca6e05da6e2445a9932ae2a4b394930e28c978af24e818b32da5649c93b24265ca192b3dc19b44d2527a5bc9d92731653cb38a92864dcac9192dc2d4879d62a24645653d28a7784851327a4e49d94316e464e30a996329e92a661214f435d513ec1514950329e50c5ba5a1274641f4928c3302264a895d2662e4d71494e44f5211ca2dc718929de3aca192d46c3ec4b55d15915921e27c9d97930a53c45a922ca9c8ea2722296d07d8c30624ac22959484a509da061c8e90cf2a41462a43f88b15e34c508fb1d62b4618b71821244485d594990891213ec4bcc313d264548e9032a424f5590af44c30d0f3942943345289f28e2649da323e8a492d1a62da9e9374cd010e911228e8c8bb0e92dc3a4ef147564092465751d4958898eb14a26687b0a03d2dc77a8a0ef30ca29722a244c5ca4a21e4dc9389f16e7282694921e1ca579820c343d031272026982d5511865146595d0af2ec1f4b19750ca1d47296536219c5b9b72ae43d3b1f6136c08a3a4a18232ca7a56336978af83b9de26c608b71d661465a6614a2e52115f1362ec104b7404d715111b28ca286b96e394ac85b9c658c2250125643ca482bd1b50c052579f61ae818524b949435ccb0d310f494e933d0d)
(br 172
(k 8 25 0x524968e3362868ef2a222ca186592f4844915225e1ee4bd2d286614809322be24e65a2a16e6984597626e3949f90f2664547b9011a62ec77b0612b30c8a95730647c434a191f3345d8f710332c5250f149404a30d3196454998fb23e28e43472a061f6958bb10d049485010991164cc8092143ccf12d1324dc8090327e3dc779212ea4bd9d04ea5a9e88f8ef1ee674d48391325e48190f0b29794bd3d2a2514c11010b1a5e868485011767591314a40d190c11472c697889a8a3dc95860a920af435191762ae249010fb3623bd3d101484ab11316547cba93d206644404c316a49c7b9451721ca96890a1e202998ef4e434c608c30b522a778b713644c2dcbb14533c30d2b1ca22a3bc9594f43c4553d10346447d0112d4e4e9)
(k 9 29 0x1790ee244af24e16c7594517234c3348194e24a5d8b7ac61f628a869192ae6b87d857a3e494f71491d24e89c8cd2a24cc2a292892aee4c84cb02236a48a88b92f2a78a48994345496d1393ac334a7854a26968a491349c2e44c83a9f643c8096d4544b48aa8a23e40c929150bb3dc869274643ec8f9451d644cb187da9e34c9389f94f55cab1031032bc808fb11b4343f96f29e312879270fb29e968a7a3234c1ae9f93732c35cc49a317252c9b8fb28634ce912515143ca28a7a024b47b9192dc6360c6b899312c2892b6225e8996f2da60493830c6746cba88d9d62327488aa8a24aab83aa7a292a188c91321ebc88ca722065483ab4a2922922ba58d396a4b690d3022ec898a522a8080bd1f02f4bcc093f1195148d892a262028686b90d2023344f8398fe0ee538d310d5e41fca911444d272ac454172a48e94946089927440c7b927236454a286b8eb434b18bca2611654a5a2061fca38b725a46cb78bb25e1a95250f2861225e5010af45425a80a2616e4586594f49c081494d72d45249c9433ec19a8690129c4dc9c92d23629ca194524e2dc7d9ee31abe20211a232999431326b8b50a332c3ed6f07b88d23c7d95e15e3987b9162025446596f1bb47c968ee2be9f8af8a330c38c7d8f749c4348aa1e23644ca290f25a464a912734c5bc8d90f0e945457496a024fca793d0e94649296e16e47c7b9030b743c464b51722727d92727d3b11927621a748b725e264ab89f92f196454ba90f544464a928a2767b8a79854dc43cba96d604b78a294f50c4951f10f232394e309987f454869f628a494878912ae50d7912519a9e8265194e43ec818d322a26ca28e31ee244408a92f29686b94f2761224e57922a1ae8c8a793612d46d811392944f4e9404cf)))))
(br 160
(br 70
(br 128
(k 8 25 0x11f2ae50c26caf2124f54308a27c558a6b2e0d4335511d22644c41955d2a5650912b415284868a723a4a515d23e1dcbe9031962bca498d6241fc7b94334c30c598da1d24e846d4d19a47c5690a1a22bc4e8691223a4a68a515444cb19092f610a124b70ba16e38854932254ac95111334c4d8549d615246cbb0aa30c56a2a2ce2924e4329ae3dcae97721251c8fada1ae2ec6185926e33c658852865e4294e929210a4c895122344b2a1a11b06532c958af0d73eca92b22544d8e9206294294c32721ae13a748e247c38cad0d73dc0fa2490914f1a4569592ec30cd30cf21240c718611965241c959334e5)
(br 132
(k 8 21 0x2768194a2cc898ce92f47c574b714d11455da90a558416e31ca51ee23c608ee154958e904e91f2942a89925686867ada0ce9ee9d8b286111228c74a3e5b4575030bb2066092a2ba2bab293329a33c2689d1725442a9ae23e4e4b09331521362a50312b3dcb69510c238c47d3b5142da49c5754321ab2a9229a1ae3dc5d94727226c4aaca5782cccf35230c639430b747c40c9c97626c9581c4b7152719ca15e15ea485792744ca185b88947c4fcbb0b738c50cf716133c35d1b11b4ed15)
(k 9 35 0x2ae899672a65957132a34c6889b1722266698313a30c6b93b2ee3aca796125658c9093d2922547293317633c35c51d4331234c4d8b316e264146548b715e544488aba7650c3f9f627aac8ab8f751450d1b1430af3ecb0a4e1ee27649caf0af2ece304495e5686b86b9253dc618a1ab2514ef1570f72e4928ad28a32d1f1d60c75ec2bcb70af544ac8ef2c6196938612868983096326e4952f45444d3129a2e6624618c48d31823943887b0c728d310ee1d6a884c52535c1ae929f61864c86995a1ee132a8a362ae9084e9961ae4bc9b04faa229e6785f0eb19c1f4c70b220c658929f626c9989d9ee13e329471ae254890f75b41ee6088514a31c6188928a2645c8ad49c2ea5745d9614c49e96d2a2264a2ab213127c479d224a3ac61947266574a693b2b23a4b092713734d3940c0ab3049794316632d1f0ae1ca5b84498e156a48578c625448855ab21512ac4d94318e2448d89d2e428c27caf2562ccae95918640c658911ca58c308e912f2748d9321150c64e89518e0c65292b1729b853c898e917297a9a15e47cb09332b23a45c88fa569d8a28b916e4cca485ba3e4bc44c9909d26c2dce935c51c5b8e31064ec818912c64ac429a22ae4ccc48a795d51c9b96f242454ac86ba061f6b188b12527c6384c959394bd9431060ee40cbb2562066892f23e51431cd30b738c35c9b0e9254cf08928a2ccb198514a33c33cd3186244308e33bd0d)))
(br 82
(k 9 29 0xc7020ce351c758a31d246c47cbb099544a685c4b727c52d3b11f11f544619991f6534349ae25e3188f97216e55cbda6611f35d6d12f26c47cd313327617144d1f0c63ec4da6e25a34c6b9de176c48b90d73a433a364bc9097b25a50ca29591a626c7788313e4ac4ace311b3943bd1f33d0d0892a49c8f70534e331c1ee2bcb7122224c299e5449c898a8615e959331760f73eca313146c0832dc698a315e6787da5e868939d23ac49ca3a2619d4bc579430f760c3dcd313e1c6478a18ae8e521a4ac7131c59ca28e54ec434b91521569885d8b73a438c9c8e933d1f4241a6262a38bb0ee0bb49468aa28f823cd328e264869592429b8a79ca23e418929092422d4618bb4e434cad2da272a691b0bb3a4494548a791f3a4435471253dc46d6d16a23e989211254e4668c715a30cd710d4cc53d27047d252a4668c32da5349c8ad1d27d82e5372725b4939511864344953129e3a4569368188d8fb02dd2f2a45688917565c42884aa22ea7484ca721323a4429372f64ac9c9513954d11b5b42a46911b2544e51f14f34430c1dcd71f64c48fa062261a25791f50c40c56863a264d8678979762cc3b92b0a931c26446ccf19f4248997b2545685da723346188d9a223672832a0616e15284857a36334758ad2565b58510915240c9b09928647c898eb2660a5514b407133c48a122646189f1ae3a459899a6e5b450d1f0cf212264728e31a230d5112d0b7424c713112f30c9b43501)
(br 76
(k 9 27 0x16e34c9391b10d05aa26a3963304419d651d450832d427cb94541c4cb0f750c30d1b11f40c454ad0f74f4958d71d22269c91205aa1a23ea28b8a2a58c891663950905ca2a4244511524e3bc8d8d71ee99840d255345487b8728c28082154721a3944554314332c758e913f1ee3ad251de1de999391ae53c9593d072a2a3ac5b50927a3a49c85ca4a2ca4949e97b2d44245494335c958371153bc2d49e99634c4e4f747c8d826cb911f425030cb1364f46ba02202a6840d2521a2142dc5b29e21243886a664ac559712c25349e99a3f8818fb212434898cb18696821a51caf47cb193711622a5194b0cd3ac2bcd712f19635d011155f447d3d1251522b4618d116a4dc868a8a021c5030af34c44c9e89f49c2d48685a93e2dc938d34cc35c40c86a66a688a8b716a3345c9252122028693d24e3a45993346c49c8190923e394959013dc9d0cd2a22a68993f1724e431e638639828488995131a4ac54a9a4f42bc32d132128084e4c74ec0c74249ca3e438435470af4bca689d27a4acb6884aa24047710d2964fd25057a3e18e849160c72dc9fa6646c15e8085ba2a9b85c95921228a9c92b236404f70659ca938619de7189392d2da4fc929451963bc718cd07d53c50c929f612740cd717931250d1f1d24ac1de6b91528a0893348f20626c958af1a28687d90d53440d390e91962dc435033024ac698f723649d090af1ae32c5b8a30b71ae1b8c70d150ca88d313616e47959404cf)
(k 8 29 0x2a22dc348d328638c778a499e4b4489590cf2150d27a2a47b8292929ee3ec9686ba7638c35cc4a362444ed430fb19e938eb0ef56449d2f454434a488a9de5643bcf72ca2a498a3e0e492135d0d53416e27410e8f982448852624b41fd5924e5d4a194d27a16e71a2618e38c9399621a28c968519d632c438c316626c938c719e46c9893d3a4244ad1310a93dc678d32b257435c678952b29e898a5a1ee7d8e90cf1528f85a9122629283953115a4d869a1a12a5655140c0e46686150d2d4134e51751843948694329e4fce51226592b28e21cce89f23e23e6b94908a0d4594092ba5642dc952742dc5d9d20952dcf70bb19a53448975152968548549122444aa8a08f8e24ecba8e32dc8da2a06b9520daa2aca154728911662868a8611865448f0449522d4224b713a49c268ce8c1a868a8439365345944ed1f3dc2745144d4c42245d8549eed48638b538c50d2b30509))))
(br 82
(br 166
(br 128
(k 8 28 0x1592725d44e5850f654c6052d2ca25a72af22b44e87b31a2f2c2889a724acb09a5025344ba98115130ac8884b921caac9322b23229c8a110a594c291a27243c8194f5b44bcbca861855644ca321ae2f26398126651c849521ca74886a620729089682bd19344759812da21230d3b0855d4424312ae0fe899c903a394ac90f10943446457912232818308e52b45d5210992842242424496e2a4568993a57103b872942868892566149f8f71ae3ec274c301fca1186728d70fa565310e517613b1dcc330a4e4aca421f62843907f22c4887b9a219a35c4e4390fa428544b72722cc2dcc313650c7b93210a5489da321632269793f11a394bc9652b21ca84890a860eeba9850d754428d2b15a25e5446b90f236425390d11734bd190718391ae2cc958ad2b272a6211e0e4909525787d8619ae3dc678bb40c46c2eca90d744c668c315a21281881a724ac1f5214b589)
(k 9 33 0x3b90f0d70b30a135c9d96f226184458c32ca53c90a1e10f35c75a6634ca1850a6e28e4388798e312394af1472a44853902849d841aca0bc54a265b8b90fa1945191b2662cd092ec4251911b21496827e24a8788ca9e2bcd713f46cac92f13e5da0621e9384c9f63bc2ca26c4192f166869671534ac9b88d15250c204fb12f24a15ca98911362ec41892a1e8488da424e453c46ca11a21f4c596726e50c9582115e3ec5ca6224a20d2d1795642a49f0fb24a8182e46ba1a21a638cd1664784e8bb27674816a6ba062bc3b92f464276869de6782dccf1863f87727651ce51320f45594527e1ca9787295215e9289110927c2d4849764ac2bc97a2607749497a1e0a92dcb912f18e43c7b0aba4e127434af2e6604b693b1a2334a28b91f62a4850992864ec9993f21e2ecc08a9256634a2ab20b74247d9271422ce4c98510a5b495a7228e4bc3f89110a5c43d94509f4e49293f2264ad190b88cf4252d26e18643cef15a7181662dd251a684891176264728b91034e4494d72b20b72bd0f04c4b70ee40ca295112258d0927234c879271469d96d0e31f65687d90a30a2ed372561ae908ef05aa0624256a3217112215e9795f13620c9fa12a18878cf1a24cc9c92125a3bca18b946cf7))
(br 172
(k 8 30 0x1fc879571ca1727d87b28a23e6389894e334574b51862cc9b8ef25621e53c958c328a8489c90a27214ebca42212b091912f2323949892119ea1897a2620628aa38ef1ca28c87a1a2a2424bc8ef10a584a792d2329988491315e3ec439c9145634bc8852321ca8692d26e2cc5c9c61031c42d5392c2394868c32ec4c46550d1762a4778f713143cc28989ca21eb09092264e8848b98e31094b4208a11729c884a8e2ce50c57b0a6a444d612c6394a78eb11f43c4e8ef11f10f44c5794f346664779672a650cb097525a9887b8fb4849b8aea322ae44c75951096aae514e321e2ec2bd19434b709588fa325445197623c4c9271de33c5989597253c998fb1865d4b69391ca4c44e9d227230c208bb2da28caf8b316e14448848a324844bc7123e34501)
(br 76
(k 8 36 0x23218e2bc338f714e26c3f4e450c40c72a3eae872906204618a1a4e2ce978a19f62a496881b221ca4889d13951d092c60af464618e325e50d7912f0e350cb1a1a2124344e93f25a50c549571362dc618af24e51ceb2da03f9ae86ac21f651c20ceb12239471a9e0c3464ad1191ae4fc728ad1c63dc9c897a068d846c7599d1522dca196f27653cc096125e38c67a329b85b9d224e286272a2a3e4645692d1862751314f21a59d0f0819ae3ec2724fc978ce848cd0fb4ec7b8651365ec2dc4d8cf23e9687b9a62e621a8da8623e6884188d9aea784e9520ea7188f95a0cf2a50f08f94e4cc418d713a43ceb0b19ee8c88f89793b31c688d725a30d1349425a46cb70fe2247187b13644c8c8478d730c35ceb14e2b487851ca19913025c5090b744c2dd191d6584538ad18663830a1a244688399523a501)
(br 52
(k 9 29 0x2629791e47c7b8bb08f18e1847d88313625a578b91762d4459831395c4c284592a3a84bd5d33c46c998bb26230d6101c4c323c5c95d33a224b885d10a86867a8a17246c46caf22620c4d8a911621e5d8678e23ec1ecb528a318478c34ec43cbd88195211e7d94311f44c2250d0f74645d847a1292840c6791e2747190d226404848bb16a334639562c627653c61a623eca78eb202664968ea0eac284aac22ba928cd1a684834ce510a8c83a8b524a464938d713a58c80a261311c4745391ee8783892d15f4948113910a4dd450a15c443c43c9c92734a174b09334248094522420ca90849c63acb189d24a2149b8d723643c405131a6318142848ea4dc539451022250d0f72e43eca391b22638c7b853983404ab0ab89b2c229caea12494b188b28a19c9b8639f62ec1950f10d50c395011094b4424a917234c7b99e5b81763b96e46c5391911a4dc2ece520623c4d843d2535c868679a621a5c8fb03f30ce9)
(br 64
(k 8 25 0x17646c979c912a334a19751862dc30c2ed311c666ccc9b133a614b885b8a114320c2dc9f0b723c5489b494488baa320c323d632368487187f13a35c8ca261034950f08f88d8ab25e719031ae98881a323dc89861a1e72855c898eb25e464478e520630d0913b46ccc90f25aa88678668978924644a96e35d0d09290f4cc9f93b2de34c43c4d47c2d9c919a255093124dc23d030cd4345085b8a111ea191b1ae3948910d05d892848a919e3ec8790351443c30d192b4464a290d2146348c91b13a24a9988488f94ea28cf1361766b8819a6206568fb186214e9)
(br 196
(k 9 26 0x21a21a3882ec71424968250710ea214a10e51ee5d4388ab4244d8ad29e38c248fb2364ec5088d5749690d24a5c8424968e24e8148d110a22c568a7176285010713a43ec5a95d28a1a23a5092a44249892d22648815e7196e3dc8d8b521e34423ca312a0e2748911190e28189c90a0e238ca933c28c26cfb11f25e4c50329e2a4b088ca862127589d0a722471828c8c8772bc508d70c7224548bb14e345010ad1094051311f2861725148f1c66789ca1e14e42826c4b54307f5148c8854bd0d0a31ae3ac4888b28e4fccc9852722d454919119574728819ee26287a360e24048c9d21761466784d98e23e4292f1ee46c424b394e2622e4d711b50c575190eb2b450c55919276718878bb44c2ece90cf23e2b4519472267d83eca313615658c8f1ae214448e9435250242a41148490e2844b5391833945453114343421a5c8ea2242252f12225e4e4d11832124e5451013a43dc5151f15e8c8848e51a22067d8d710944c4e50114525e8689f87ba7246c809092323a5830ad1d4ab0468752e44287f1222848989b0652a43448f11246c2247da0229c49c8f92f4355f0f71612e43dcd10d14048c89c9192ec3a8910d1224284b510f18e6185b92523650ce34ec390878d119e46cbc93b068a3e8188d9ee2848688da860d140d390cf1763082a4669a28488f9d2928868b7152a289510d3940e420a5a1525146b94f1122145691b0ad44c910aea4a8c83eca915a3a44490d40571)
(k 8 33 0x2d4464638b521e448af2c22a44284651f23655c3285d2c22bc4296e16a68c428d305791e20c7d9372c64cc6b88511f2f6878b993340c31c9b2a4a887d8c72a23a85da322123080c43f912062ae9192069c8848bb1c6618a911a30c6989b14e34426c750ca84854a063dcb193706a19e30cfb1ae112a18b3a2609a1087d90f1045751907440c87a3617928e4488199a50c225990828680c5032b52511911928c8d8b710a3dc8790d3940a91950921a46c9ca5a0e325a9c94321a4881a239418a122c2548410ca5b96d26e2142dd0d15aa2843d392841dc6189b11a2a4284d7122112538fb1a61766788515a748678d11ae6c4668bb33a2b48d94f14e4349b8a11d230d01)))))))
(br 76
(br 172
(k 9 25 0x21a424a692711927ea2897aa253c9b88690947c405331162ba9e8809090af304689ee16a595390b985a9963dc9da2a202b295d26e14281872a9a27c7791f12f1c649c9b8ef2c23345c96523e8684048791f434b0a120b54bc8f95d22a4fc534f70e3404425130da4cc518ae9d629a4ecef14d40d191011a245460aae212614958d123e40c2dc424c11ca40c48aba5845953d21e3345c8b51de9c8ea17145481897a1a2f28fa5a127454b38b3276674a7989127584a18f72ea434a390132c688b919a2a4698eb27e3044393316e3dd4d10d4b443d031014dc1968a83aa5a43c3dd5747c2dce911f115434ef2744bc9c8b287514521d1f0e507530a1f461a9a59501050a9a514a796151c515790b99429e82150140c4bc9e93a2724f53314321a9382d5093dc4f58102c87155c18ed49d2604478389962561e9751614bc938a8a1a4049984bd5123ea186591f4f5151151827789f8868c14548f8ef10a10e7b93d2f2196a69032028c8fe10d1a64248c8cb40c938818ea2dc778659c658c4bcf710d3ec32d2b0b29c6a184acb2a129c8ba93a07f4e50105ed2d2a249ca7a06464a1a7a15e32c6387da1234c2dcf72028a94e1f62da5850925a11e86895a9a24e778f708f40c1de8698516a3a47191f53c9b88692f50c53440d2d34447c8193b13e32d190488b931643c418b51f6818ef2fa234a6847a2a50d3d1094e426c59509404cf)
(k 9 34 0x53cc095126e3028d9910cd2ca2145a8e926eb09792da19111e6ba1a34c938ef11b25e28a1654fc7d8cb0ee40c5852f4244bd4f2763a44ed791791655cd331a62068ca4a1f696887a564dca18ef09d1424248194315e0b5232cb972868a791925e70cc68e52ae49cb39372563bc8794321aa999e14f334630cf0af40cd108691e3bc3193f10a2bc27d193024b475ade44c43c51c4350f312608b71a2604668fb28666448887a7e2a45c91b19e047a4ab290d1475ec43492986544a999b09150c51d2742454448a5e21e5147db1a21a778ad26e2a231d2b13f16549c6792f2568c9c610f30a49d1311316a1649dada16a284a399661c428b3236644758d72f2344969031de3ec9992b26e9c840c7d99f102654ba8b1b0a38c495732ce235091ca21440d4507b55c25a51cae8a928616a08971424878e310a6444894559450c7da7649cbc96d1432ca8c8ef2562329c881a3654c688335034dcf71252ca9e8728b994f32a3a46b8cf27e12412b1259cb698d33a0d42294234ca89852e25844e8868ca8485ba5a60439491232089a72244969ca5688c89125a2cc3f8ad11a174a910a152212868fa19e5b47b98134501))
(br 146
(k 8 25 0x1963bc7198125604563cd72c21842e4751315942053d15d5442a5451492245cda117b1deb88548af2c655cb395f27aa78164b92f238a1e1727593b0cf1f652cbd8892ae2be998b8af221ea28999de15e7185d9d617268a1a1524dc448d32be5450310f1572e4568a910a1526588793a4ec43cd727a3ec77a261ae21e1dcbb1f622440ccf0b955c6986798e44ca184082a58933c274772dc5ccab9512bc4fcc48a88a9312879c60d333c3ec9f96e9d857840abe544c48d30fb4eca19033dd090658a899e1f443a1e5946395728e3ac448c32764f47d860a0644ce9)
(k 9 30 0x10110140c28ec496f332a79532f21a28688697243c46c3e95909d10a718cb1312427d92b1595c4488249123a4424c115a4e475857a064fc0ea86a262069e8a95d44dc86a662360a4aba3a9095d4f717613b15e6090319e4dc898e930265421286a022446690918e1043088326e1dc748cf1222a44dae24e493a923445b8b915a1723a4084c11892a468a62149434cb071172344f705b0092ba509490920af23c8997221a5b8ae99a614335011131d66885095a262092a498221221248ae232c084b88b20fb1c61646b8b914253c89a12434891d43125c8cd2143345c9132729eaca0591a2624bc8551861843f8c1092429090f72e4344a91d22245d8a243c6140d6526e3bc9587d1123ec898771961468689b16e2cc5583515a284a889d27a6142a861a420b2485591d24082850910f2e2718d126633c9b92b1de0a130410887a5e0c4248590c226c778509c62450d1894843453910d3ec262849ee0ee3d89c95a17635c9ba062424284c4e332d4510310f3a48d8ad1822b22494511250c958749594348993917131221eac88924221c4588696e0e27b8b987d9ae3dc9988b1d22dd3940446c8699e04047113b2dd890ce0e428a6219e8686693a13a61850a662049f9491332246388d8d71865d8679d250c2ed1309d245091010c11962bd3130a1ee488ad2565488d87d8890af30cc116e16e15e67a122b222ccb1312b42bca938ce5)))))))
(br 157
(br 94
(br 160
(k 9 32 0x3dd1516a304a28e516e31ca688aa5e1eeb88bf27e53cb68a50fb206909610b50c7455311d2186454528b32ec4fd7f11b20c758998c72a24545b89144c44c74a723bc46ca492719650cb49591d6294a296d1d25fc5693122620c9ca3e03dd391453a51f25eb99152923945ccfb07759c3dd430ef2fca78609032263dc2552f4f41ee9eac21ca1cabd8ef12222a59a620bb44c9c8b632a2fcbd965352514658c733a59ca48fb11b4c47bac6099a2661cb39432ecb18e51f63dca89395342ec8aa5a19e4e4bf8831ca93a120ef1ee2bd0927a4dc4b8bf19e1de9393129a38c728b12429581968f8d316e57c3b8fb2ae4c44193327e4bc5d8eb4548187b9625444c8bf1de4ac749390b144d550a29d21ee849491451945c8991712149584aa7228a309211091724e44889523414669a5a2a2304550bb13238c488c719e31a528611c41de588d36543bc5d8c726e33c7b874a8a5a89b95712e31caa95f17e1dc719514544e4578a51325b83ad1b0b747c2c56712e4ac7d90330e23e6396520d0d13d057a364dc7d9592baaa8cb1860bb55c9ba260aaa6869a1a17e988a8a6617e34c9711b50c0fa8d86d11b1524893332a574658d33dc152978f723e34d0907d9135948d08daca4f47d94d33c4bcca96729e4352d18916650c9c8e92aa20c679370529324cd1b2622b27d91f1161523a4a30f7146438294899328488dad22867596e236146b28cb12e5f4aa93d2f65b440d4325a38c3e9511f63dc698b11862bce51492ee2ae9f93d2f632cb388996e2ae718899a650c9b84c95a13268834a6623e2b271937196344244773dc50cc313715e3445d8931064b49992f3ac624a19f68a8869134ad01)
(br 166
(k 9 27 0x5c9ee2449b88727a30c848eb1f64b45ec7193d2061524996d08f20cc69511a64dc7da26206514618e3464212639514fc5b94a22c5487d2924f43dd0d0ce122438d311a25c14a9789742444ca79031f61f448a7e14a98874a6e09e759191868092b04bd0925a7ba4e236588c490d2425249e8bb9164c45a8b4a6e3a40cd1909ba366193f03b88738d271014ac2caa79512e47584bd2b2024fcb28ad27a4b4749f623246d0909b89727e53c9e9552ae212549431a63ec5ba5e5d49094744c4843dd0d2266383ed2f0ea2c45a8c724e40c849ca2ccaf084995544515332ea4dc4354725a49c524f70f74f4aa8ad25616e7d84789715219c5a8af2aa3ec958ad27a589de0e340429e0ce4194a2c4ab852a421c69782395e8184796e23668d0914f1dc53c86ae62e45ccb31214fc34ca59492fe49d33052a867b88d9494dc4245d8833bc12f46493a12658868cb4ac748869f66784c4a908713723cbb0bb16e264658ee2126788696625e7d8554a297627aa99de266568435970a94249f95d2f63bca48fb51c46c9e95553c515211450b533d2b10d1552e4849ee11a2ba4c4b70991865289e9525249985b96b55446c4cca996ea78aa8a4a62b68a8a560e290a02151434b10b125e2ca618b914a2cc2cccf0619626583a8654041f47493112221c63a56126264b59de27a4054f10a8c8778fb2124ac9093d49d0f)
(br 184
(k 9 24 0x16a23623e878e32064fc5da322a446cab8ad0c21f50111f39443d3913d5ac2d521119162968468a926e4346996929216a8ca2a16e25a8a92123e3a4fb15323227a2a28a94925a979391de688728748d125a0d2ac96e5a4958990660b74b5011012a44b42dacaa3629eb290f2fa4ac8fa322363dcd3086a8a77887886a5a7d94a2328c92d1a65d52f10e5845d92120626656887a36236718979033042ecb712d4e443c9ca3e3bc74897852a6629e718b3a3e4846396526e4550d04c8b60ba55c978b79328784c97e21e9986110f11a688698a92323e846454a5e5945915947c74a0289851c9797e0b32662caa3a323049c9552ae8788aa7e2064bcd318e18e34c3050f2ec43c519471823a49e89791a958638bf38c43cef11350c4047492d22a1c6638ef3ecc313d0bf4344550f0bb2dc2c4990b75149f85ba7224c47cef12f4b46385fa0675867895ac65844bd330a94b44bd1f22631e8d8baaa253c524ef02f22a47c8d95329e5b9431513a46841ee869490ef24ca885e53c5a8e51d250c89a7222ab285284b49ca66b18e522a8c8c68610ea50c8d91925a304a88b508f5948a97621e2ca969432923a44cd1312d4642a87d8ea2ae4e551068a5a6548c91340420ce51015744bc9691928e52475a2a2d83a5452266747296113946c8a951126404698ef065a3e584f71394644552d11530c8709999e1d247d1b22640447d151862ee8c92d2cd09)
(br 172
(br 151
(k 9 25 0x3dc25439a121025a8409a20a52545098e212338851621013ec908e51762d48a868a1212a518b11ee2a4af0533ac618429152e40ee1725195e2c42bce91423dc658810c70bc7d07590319cae8c324e3dc2e4590e33943dd0f0b70bc408d319631c9901cc771c65791f1962ec9399e03ba123dc9b9551f62e4548992dc679de1ca31c548af1325f81c65786328c659130fb23e2346787ba1e3b8578d630c5d8ef17e4885150d27a1ee32d0f10d29443d3120653c9b921133464404c31d619614216d0126e8988188799e5f8869de1325884a87d206434908a11465d92e0c744c8692d19615e5490f0e346463d1f10f2ce748468a933c12e878e32ce47c758fb1ee33c7711921e5f872a7222a4c43b8c721a3449c92d17e0fa8c8e221a69825499272778c69394849331e898af29e5545553d25a1c4a48529de2727b8b926221245450c99434454aa95d29228c488ef0f747c5313d34427a808849de8c8869016ec53c89a6e18e55c4dd0130c44c44cbb2728188190d3ec4647b8af206b18a88c3926322ab8f726e226454b71192ed0f0b914a5d46892d4848f)
(k 9 23 0x908759092ea26426469951435391ca2caa4899a8a4f434d2d10d13928c4e50912e4cc7d92149c5488fa2a2aa7785c84299e38c77871a2622c44cbb14f3dc485612660909f6349334043ac879322aa48499887a4e9c855d13424454869134b40851a490b1238ca88d113208715e215392344e54527a4545a87baa63ec99a3e5b8588b74642c45194510a4fc9b8ef26638c9e91922a61aa258cbf96726253c9c895a263ec9693713f1ee4dd571551ca544a292d2729389c9de212b0889a06286595190a1a2a49cc312723247cb111f3ac16aab8fb1ee53cb291f2d6524939192aa879820e522aab88716e2ae67889a6621e8f9370772c444c5ba72146ba89bac211924cc710950c2c45b4cf49c434e311511e3949093921e404f732c424988a99ca4e4aa94519528a86898b122a29689c8bb1372ae8796325a1768188fa0223e7597d59423e8c90125a33c5c8eb2c43bc898c730c2bc6793327a424818fb49ce9))
(br 178
(br 67
(k 8 26 0x5bae6194b3a1233a9ca3e5b45694f10f4f4b08e3173286ae8e515a294549532da8f96129e5549e8849ee8085c850a126888798627e938a29273ec2ba9c9451965547b957186604b69611c6bd8898f740c454a8a6e1524e450d891274241769ba2619e74a5a11f1a4a188b11f4e4e88a30bf30c568b919618c424f71c634419e84a4e4dc1a4fb5244545b88fa4e554719371f619655cf725a408a19271ca4e4898a7a6e1ca8f9451822128a89ca1e32c2945487110a204349133a42128a90f5244f4a28ab2a649c8f94938d19)
(br 155
(k 7 24 0x98887a2a2d246d5d10f54ca29670619512c4638b711953c5d92f23e33c7da1a232688a290d2642c451d194b4b08968bb40c47c2d4e94f51b29253c1c95d1422c42bcc12ae15e978a30c22b42846094330c0fb1ad6119e4c82c4691041a4e91192943ec23d49234a887d8c11d2988d14046bc1cd031f62fc8f8cf38c50c9e833cb920643c80aa2604f7)
(k 9 27 0x2dca293d34218947c47cb711a685090a92c422d2d1430f746d030eb11b4b4899322263dc2951f1722c4868c221247d151092725a8849153ec2ec4b50121e524b495127214aa18b522a1b4284751d6292468b14bc18e23c8d30c4348a88aaa22129694514943c9e9692722b5270732a25b4758c31722148d9551ca21a9691524e524569394cc404fb17e5547288530238ca8a5a1ee49caaa2a25e758a188f44c49cd30b72aae4823d132a43ec818f724e5687ba6624eb4893a9225a6089794922653d0f1332029c889889a1e748b619e22631c8185291314730d0f11353c2ce9791f196244619131ac9385c8ea18e25e479760a943c3a51b1472e44a8751022c44899e27249caf6942668191b16a2bc8f9c62264348d8851c64048f8751823445c88115e5ba320a50af30d2f23e202988b53424cc16e988e529e51c5493d0b74650f0bb3a2184c724e0bf4044051938c4646593133c464a892d45440cbd95327e5745a93323e454f7067a3230c51d132e42ce8a9313ec464404e8aa23a50d0618e94f43a9152043dc3dc212262343991f0a340447cfb0b94f42e4b491945422c109221d24650d0b54bc4548c9a214a4084648130c14a8093323e31c308fb21a4542369c9ee272468b50b51010cc6792220261932132206579572663ec38d1316a2026185593316a8a8d2dd8e20972928d96b1062c4ba95724e10f24e304ba90915e5cd7f4549c86b20624e27a5149889899e879034bca388d92f50c5d8849ee1324549388c9a230c9f9c60b743c689452325ec2e69797f4cc6395727251c5b4f711b50c464a1a064fc8f1032121c65f9734b44547b9273ed63)))
(k 9 26 0x11944cab8a944c8c9311965553320650c1d4c715e3ac3952b133232679271551095448ca360cf43c44d332361d4a191924eb7887a4214533cfb1315d4464e30a29f67b844c7ba8a33cae962087a62aa95114a1b4e28b111a50c5492b242464679a510f395011451455456d12f23225e899471d621e90887a4e53c778a49ee0fb2ce9792b23653c938ef1823dd090e52324247788f162304750fb21e2cc719032266a4b38b12861c47496a2061ee8790a2063dc719131623ed751091f643d312aa9e8214878e9172245a511e31c2263445c95e2dc6388f21e33c5d8552129c867a6228ee289ca661c6ca842a4219e2bc46c6791e1c4428bb1de2e48783bd394bc3dc9096e3a90102dd392da404c08b96943a951102624e28e91de52838cb71de55c7b94718e2729392b554215194342865c9091822dc44c38a624cc54884a8a19690887ad259c44ca28b32ce38c9394316e8c859d0121a3dd1b063a123ac7d85aa1e2e47ba7a2a22629790155515))))))
(br 88
(br 160
(br 134
(k 8 25 0x7b95e928fb12e264898c119650c7b8528fa514ac94911513a5784c9221827584c97224a454c323423c9b88e27c2dea7852b2e3ec7b92d2022422d49989ca02348cba8a29e65c4108911b53cb92862369b8729555641128f89726e564bb12f15155c999d21f61ca8d8d72661ae30c298ce1f64f90111b44c1128d8f72b20a4619763a45bd375cc4bc15eb9a3e44c7b9c63acb71132362365c87d2ee59c619371ae16e4b8eb08e2445d8af25640cbf0729452b240ca492b1d23ac5c8c3234908b52aa236234af11f44c4f8bf08e4b56d0448a33dc9585326e2443389c9721f43b8b31d22fc24abd9330914bd1312b3ac8185189746c47c3387d946578898af2ac3dc5199e6986085fce912f1d6c4a3e5541aebca36236b588d966236ab9430d7116b1846d1f2a22eea2906244244229554e44cc8da9a23608a5a8b92642448f9514dc4e45ba421120ee528410921a4aa8e91892bc3353929230c65cd7494ef)
(k 9 27 0x548b98a49f624e929ae4f427a939222365d93309b95e9786b98644d1505c9f69686791334ca784095a4e4718bf1271ee2f2394ae94950cb69392be1ae06323cf725e49c4fa4215f2fc4f88d2b42fc9ea260f746c2a95d272564b697511a608569a6254a283dc6797b13e34c93a4ab29332a28187d8a32f22d4668cb1664843ec8f0cb27c238cf1c653c5f8ad27a4e48987d9a68f82bc6b8ad25e8a93925a4fca78bf1c646c5d96e12524e819d24ac25e6687d99653c568bb27a3a435c4ccb730e2bc4b897a6e898549335344ccbf11550c6785b8af19a4fc4b93d2d65345f8cf22a698979c625e8182bc5f88b44cae9491ca34c7d98622634ca18a31ca294b796d19e53c7b8fb2a6968ae94908a2baab8399521524a88b15f19e728d30da2ae6688a87b932254748fa1a61a6b6a661951f46194a8d87da5680a8647c4696516e5b4a588a8b7574455332a22029e8c11d25349f897a8a53c575392ea2949688125649c908b53ac44cef))
(br 184
(br 134
(k 9 27 0xe30ee6b88199e0d75cccb15e3ec9792107d49425c759660fb57ca88eb26e4845350f30c5345b4cf2a2a785794938c33c61a86145264f70e95642bc514c111624465a7218226630c8925e1f44888b2b25d91a15e3484788e27c4dcbf09919a4e438d451250c999aab94f1c6bc8c491b1ee22c4e92d2263eca523e24ac0855c99564104a2b5215746ceb087932618928295210af5e48926e226a292d08947c535811576a4ac8759ad1f646ca893925a334b287529a5f4ac932c184494d312148909594541ae8f9132ce50ca794d13722c9285aa663ace92dc494224fb0af264898e91d647c8786913e2fc23a561d246c44c97845a3e2ccb72ee4ac2dcfb11b52428c970b733c3a50311f3ac0c2529ee698534b508f4947d90f22624aca8608995544a8a504a84d29260a8a34a4954f11b24a5f852828a4a9084494d179514ca9752aa4e4b7057a4a55c908a52da34c48b52132ac89c91b0d73dc908b709147c224a518634d2f1952f249447d3930655c16ca58b74cc5156f11311f5cd470eb24a2bc494d72a2234acb522644cca89862fc1ae5d99e2265454d0a4a3e8789992f116a79d27785b44ca2a0eaa88a7aea2545a92105ab4aa689694d3ac134a685d102194348913a440c77ab22b25b89792b33429a335a516a3a4958d316e244ac94a26e47c4dce919e186a496526625aa38bb14a54c90b2a1472948f90f1de1b44c8d31962dc668754e519)
(k 9 39 0x9bab2524af89d0c3554458e519e51c7b8a5a9a5e41f55d1194fc6088ab121493a4a7a3e119454aa93d5ac2dd5708a9ae44c4e94f09d4f4524c11ca574668a51663acab94d4ccba8ad1c62325549e94f15a294ba95729a9589e91a1ee908608e927a7d88c9de24258c44d572663dc338cd2f62fc8ca4a13d1d2878a6aca394af95d15a254ba91531255492a362aa152264d726659ca49790ef4f4b291f1d63345288d2f622c5697529a4954508ca1e9c87d8e95b417f2d6caa2a304be9731ca634a496528a554b68979190c29e9793266244594f15a16e7d9752ae4cc8d8cd1de5349c8a554424a284459f696890a8624a2268a8672d650ca694927a28c3e93928a2446692d19e3bca78bf1d646c8c9a617624a2666b8a526e484a912d51c484f716a5242eca30f74e42a8cd2a230c3dcd30d72b428c9099e05a9aea68b2a5a26e38d250ad24a9f89e856a8eca89c9375d42fcd346410635ccf1212927b8c32b2264a393f25e4684dca39ae55cac9491a65144f95125e7488ca1e818998c3056a2a5ad3d29a5b46694f1c63acbc94905956d2928a87512a3343495f46cc48999a621e9584bd3d3ec3944cca94b45288785d92d15e3ec758d329a33ca91c653c528fa3dc1132a46790f4f434c8d40c5e4b495929e524a292b25ea189f8a321e4582b5151ca51434a4216b1a699921236266a496528653c52a3e0994f49696d23e2dcd29212f23346595911659452852a9a2caa194f46501))
(br 166
(k 9 30 0x908d72868d89f0b538c7d849d83494488d328a28e56892aae2329f8a494f4dc4fd1326624a978909ee24234c9793326e3dc939594b434c991190b52a4e91494e4484484f757419eb49ca8188c9d61f6778a39790ee2b4a78c3077af253c813224e46b981166284ce8a3a925747d92b1ee2f25953d1ca4ccaaa1e23243c5f44f25655c1c8491723a4b69431f64cc9e8b51323dc9c95d5442a47293329e59cc89372ba2065ec9f92f16e1542495719abc9591790d744d3912d3a444d951394ac27290a8a28a878334a50c35141f49946450c549192663a53d0f71ca4cc7d90f52450c3952d55501069847a863bc404c12245b9510a485b88f28c7528a294b90bc93349c899d20ef4bc93ab22a2658514878f70fa59c3a95529e33c5bb2e50c8092f0ca594122bca36494990cb25e494758c11d243c6b86ba429585b87b9a6194778c31332d4ac89128a49ca8a72172394528c31f61213bcd7196264b294512f1de8987baa2226a38a4a6e0cf2344f9131a69585b92f3a435ceb1392a23a4b29592924841e94526e2449592f43c28e90a4ab986792f0ef15e9392b24a5247b8c10af32c564908fa12718c91077a72899c602696a28c7d1122642e94f34a4e433ca795915e328b90612f23bca799511e5281ca920cab28a392f2ca4882e4b28915d4754650d)
(br 172
(k 9 25 0x4c8fb4547793723e5b450979089a2a2fc9992f26e53cbcaae484a4858d4525a22ca88879471ee3ac89897a3e38ca792b2644bd491494846985c88a9325247192129ea184bd893bd0d12b0b74b46597d2ca5b47791f34a2a4195212665559d3ec938868ee19c4792d27e5aca78a19a61ee15e6599e25e4f849cfb2dc3ec5b93f47c4355717e3ac77aea1222ae51a06292484999372ae2fc264b728a5b50110f12f44c969791423345c8ef2069e826e978869964fc9985334a4b4ba8e31524f4991de40c5d9472028c8808aba1e4bc7b9272a2196a4979149464778939d6334405031154b4c105152113228a9592f574ba88faaa2aa2dc2d5210c3394879130b511626465a8a86897a0623e1a6aaa661ca514aa93349c47d6510d0d3674b696534a6452d4e4256548fb0cb0fa2444793317e15e7585a97634c3eccf0b72e461a2a4dc17e8c91340c40c8aa5a16e1764650f0bf454a887d2924b42ed130bf34c4bcc314740c2bccf1492350d11f21a43c938b525a58d3915119321e525452ba44c9793913253caa9a52564cc7d93d3bce9)
(k 9 29 0x1251a6bc96d32e5cc6594329e16c152b4a262d4d293712a514a884dd451672be4e43a492a6e5dca885fa6628aa38d309933c2fc18c419aea78b1a1e8192f4644955d0af234514b72aa1514b4fb1191535151f11f25a4e8a89ee1f61733dd251d21ae618b794943c5487bada21e488a4a362927588794344c544bf25a4642d450d492322e5454542864b4fb29e38c7b9492365e4a293d2064e4e50618609ae4bd1913e33c464a31ee2a245927226232232318cd2ba124cb2ae18644cab92f29e25c518af1eea185fa4a0f734c3a5432325c82365aca194f174998bb0913a4608b928a8c823a3e44c7b92519e4784bc488e921e318471195144e8c119a55cae9132aa49418c8ca864c8a48aba867d89996b0a52e4a788c9864b4348cd2ba5544e8fb24a5b896b0225e15e5c8a49d26047d8651c653c4892514a46a1a26e14f18c698cf0992dcb4a360da8c8cd14a272a2834ccf22c1a68da7e2f28788c9394bc22c4e519524294335393dc394a28ae8a31ca2bc9926e554a994929e2a51f096a263dca190f23621ea484ca3e8688c8ab9ae4bc6790f23e3dd1516d29234c969153ed01)))))
(br 160
(br 70
(br 134
(k 8 27 0x45472a6e35c9c9452426a4b388aa4a2024846ba2623655cbb1155ec2be46c488e514634ca4a5e4c467a662e6a184cc69a26184498cf31c50c4bd6726e818274808d74bc92ac22026896d02750146c488c72264854f109266a88978979f671867a5623675828cbb11b2dc7589b8e916e4f8609c614a638cb12211b1dc5fd251d2214a19721814954f0eb4e435c4249d39446caea021324cc749392424946397b28a6792b03713e33cb79a28f88f8609ae2865d885202484959251ca212ac9391095144242ec89294224455090b2404678951962647d0a5292488449a225e163094a8982344a78a52364cc8f9210929ae4292b145264488b72725c9ee1763dc848b315e21447c7b97224c6796105d9125294f179292564e30c257422495122264ef)
(k 9 29 0x2bc1ad374542f94f25e16e6b89292140c38d1b16510640c9d0b722a999510ee2bd1b4f52535c719711f6236418611328a8cd14a514279330af484515273dc53c6b836957454638b719649c598fb106514688a51c61ee32c8da423a4cf0e31ee14915e7ba2a32c599670f72dc44d332da584a78718fb18e9887d9ae1f6939511d24f835c6789d17230d150aa5b4ae913266594a68bb206294a29222926b92729a1c4428b724a25e4c8cd14a7b87ba9e484598ac8a93ec569612663a4a89ca1252247193f15749c9999d2da4c4b98cf1a2584a68e929e4bca8afe22653cac9512de9c83dc5c89128632c8d8770519ee31c728bb1c660892a7a0fa4a8bd8912749986109f2645c4ad454b485dab215f495131d24e51f2561ae17647c6584899a16e4b8af0af0cb2b5151d22664c84c93a8988f93934c22a549451152ec9c9ee16e14625ccd34435c8f9452cc47c4589717628c748692625286688f9ee2ece506ba26344999860a53eccf05793744c678f738c0fa53c9c8850ee1528a895266544d70e53345c4af0af16e2ec30aca25e6185b95a1d2528d146c46c668a51f659caf89d13e4dc7492f1ca2b49994540c47d2b4044548d8b714a4ac408d12725d46392724a484eb1133bc2742dd012865447183bc2952f44c9c967133514a49511d640ca18b31465d89e8a553cba852a4e394574598ef1f6514cf1014ac27240573099394c38ae99e304bf82259d182a28af13931c674579d21de5152b16516ea188da922ca7194f0bb4f493a3e2ba1764a945145294b19012622caa694f2ae7b82ed7f29246c489631ca5c4625010a918e2e4991733ac7d92745509))
(br 82
(br 132
(k 8 23 0x832645c82fd1f2663944f87191f49c868869ee388979432ec2643909f154434cf05f88329e43498a3e1727b91310e49ca18c316646c5d9a60f7264a182ecf74347591b18c31c5f8f726638c5989693a2626784b4bf4045d9520e21c68d9de998e31de1dc4f93925a143224bb17213a6688b1a65445189795e1ca404cf0a31de7d88998e16c38cf724e28d391de59438976204678ee2a48d9430bb274dd9313523944e4b916623c404bf0bf38c5cc72aea0b61c48313117e38c4e93e8f96e20204389d44cb713f27c988af29e394a695530e28c5997633c30cfb0eb2fc81830d7719e8d899aae49ce9)
(k 9 30 0x2263122b22aac485b2dc9c84b8a91a258ca9a8a23e758a29f607d96ec49ee11f3a4a6ada17602544cb74b45a4b3a86057a9a5b9392ae1c4749431d628c9b8f75ec0d28d8ac9ee1dc5f8e3395011a613f44d250e926628cb18e515a2ed210caa9a23672889172564749812725a44b53118e59cbd93316a5d4ae9451a64949099e0a7af24b4d49892be634494c48e32627b9831254fc8985d8bf0aa334568c30d280a3656474838a7231c17e548bb4bcbd858d4327234447a422aa998679a6819a250cb996d29e38c3094d1ee2ec678aab2a4dc8f8555892264496916a5d4ac9450cf23e7495d1022e4728d3544266899de2269585d8668ab8aa96a59495aa225c688ab0d223e4f85da5e38874ae20e22a8c30721c61c4c717e17654450ce92b2654bc99e0cf20c6b8250e52e44e8e318627c898aca021ae27c6789ca022e44c88b186448ab8ab9ee4cc9c84ca024946191f1163489c89089d1a46894d11f0ce44c7192d26665cd495113a65440899aaa594808e515c0e49f12f099404c35c47484084f9125d8809d65b87b85d8990b51ca748e20143dd71072654a2ada07dae22bc3e8cf1860e4892de1550e4b92b25943885c93a2447292b1d223e27d3313924a4ac61072a3ea885f92623e4cd1b09ca363dca30b72365d9a619e0b935cf70854cc4bc931c654420d550b75645e49117608b14547c24976176678af24a749de8688d9552c2206594aa89115a27c75af25645b8e92de4ac7795126647d27))
(br 64
(k 9 34 0xd724a1aea4844c4fa624944392112222a6391f1c6154688cf1667d8b708933427a34a361f647c992da12e618899de56424ce90b3a266987baa21f69692b1dc308fb24a28c558510552d41c49916632c2589305a4b47186917e26e27c668e64ac1cd590c48ab1465348934c13a608991963e8978669dea485b8f719e2d45f9a22446245d9591caa188d8ef4c41325b8ef11b38cc313317e33c274d73a50d09f1451ae7b91b19e244908cd19631c598c315a1f67192d3522fc958e91de938a185a85aa423a4609ae2646885d99a2ac17cad2ce3ec334e313e1c66392f1274b42fc7b92224e2a8989a613d2a49b93f44c274c31131a68684855f4cc15a8daa28184f8971464dca89312ae2fc8d91515a4b49f92f15249c6392116e4f4eb13316e5348a9750b7174478490bb28c1f43506d0fa2f85b8e60e23949909d2cc1a46511b3ac6a54505f96e32c95912196618b28a1a2a6a41a92b2aa4f4c70bb2aa2743e9ee146394618bf11523cd485928a264910bb25e3dc678ab1542665b8bf1223dc4392a2367783dc71895a3e6585fa36152b88ef09927c27c718c321a5c420d6319e5b83888da7a7282369e915155674a290d29a5b94917e4acbb12f14632c930e32268196a0892d45d8a319e23ce08291662ac224ba88f254a484c93e4c416c9d1891142546505b9327299a13e19434d1516a256a188faaa23e7194f19655ca68899592fa594638fb292534759032aa3dcaba662563189789f1d250cab9de2e29682dcbb1de8d82ed1b1153dd630ef23e4b4a29692ca3ecb19492569f8675450bb4541a9632aa46ca907ba7a3a4a184fa3e4b44f52b083134554a92d22863ec1a4a95952730509)
(k 9 33 0x2bd250aa9f64f93d25a46d151152b44189398624c47893a7e2fc46c7d99e23696a7a6247197f16630c568c71f627c5f95527e34c910af3342a4d71151725fcaa8ad1ae40d2f09d53c27a81a263ac20689a661673ec3ed3f2f622ab88a295a50c668eb0c744cae8d747c11e47cfb1865ecb68cd122544d896f2862fca793f1ae2ca8d8eb12608922a7d94f17e5449b91b1ae8993312a57569059cf72f657c5988f12a5743dc978952a65ccae92d2aab193f23e5fc998c34544f8eb17e344b094f26e44d5909ea06748928a1a4e3ed3925611b35c8f87708d95e15e8993a196345510d718c28c930d74dc5b48997e23e25e8a9d60bf2749b9a61a2514890af1f622a1d2b2a3e2dcad11315e2546b8c20af46c659c616546c3ed1533c454f70bf15281889897a2a61875a568086252f26e26e2a2394f72f23126785c9ae2a29c86d1c42bc390af31c33c8f9662a2608ab14330c2549f3520e247ce917e0d23dc2e4cf06b4e425cfb2ca3122e5a911f1ae25d450890c74cd1306938c74889871a3eac8578fb12f44d1503495e8089791b19a6186b9d65b87b84b46350c5e5652264ccca9455b50d10d2964fc8d97d2de5b42247191327e5a4ac8e9654a68930394cc1155d04a10aa88a90ca9ae4a85acb533c56889a5a5d49592727a77827ab2a3e1c65941c4b52c65743eaaa0c1254ce9712723a4ef0c7a4eab844a9e1132c655c7494f2c257d654fc5c4d4a5e09f24eaa8b29c699838c4996a1c6418b913e5743eaa212f2d54d25a27a24eb299e23e4bc44a8a1632a4b899d2ba514a792d3dc224224b528a4b432891434254610aa8b72d47b94d1067045492d2ba4349d045a3631c4f88d98133c47cfb0cf4346986325e40ce50e50bf1942fd1b33a254a890d18680830e8f8c32a68d865ad61514052f15f31c46cd311b49c2fc48a8605d5553d11f33c50cf70f733ab185951b39449cfb0b92c627caa8bf2a233d0d45509))))
(br 166
(br 82
(br 128
(k 7 22 0x469ae151206c48e91894e44b9860c266857ab2286148748720e24c8a190f4240ee6b96611e5c466a3215e1466b9520fa3ec4c9ee2ca32a8c96d112434aa92128a234549a21662724c8599522368c88ca063a4a28519763ec6688f33c419121127d96727e21e4586126212f43d090722a42745493250c2cccf1333dc44cd11c64dc7588486192f224688485a52ca3941c9790c234442ae22a44e4689328d87293911b34490a5a08a2a443c9f464b7)
(k 9 30 0xee21e0ee9987110d4649892525a22621299a5e448b924a21c3e8a928e4b45789146c5197611325e869252ce53c8c8a925a2e56509f2cc4783bd0950c43443c9784ca364949f89112e99877a8e0ef4352110f464969431526b82a28792f1ca2045491b12e5d8418a10c222650c890ca2a4b7093264428af2d443c1de8497624c4896d2b235c9b943232484cd109266698d1087a1a9592704f9de2266b8d121e7d824c24d0f4ccc710f2124bc9294f1a22a4569210bb51c4292d13223c6392709d46ceb0548a7a32264d724a4dc4792f2863ec2ecc73763446992740c1468788510649c4344287746c4348c9662329c898a662324bd0910f48468967059ade2a4779471aea792d11b40c51c8da8621e958435213ec35c5990310621a7d91e15d43ca79312124cc43cfb3a44ac938fb10a40c5193e1de166998d124250c51d2710925e4cc688e924eb29031524ac8ca4a678aa96328e12e46c668d11722ac38a262149c886a4e15e61ca19592de5152f0b540c7288c92d26627c8492222663893881a5e2dc8994312f3bc20c63a4a4c84351b1deb6840d0d2ee18e4693124a4644f8b928c4653714309ca1a4bc81887106204a292549cb693129e4dc9693f3ec49cad0a34ace31211214e44e9372a214328c778d34acb2868a4e2728d9711220a35b40a2234198a89ca1f4aaa1a3444349f10d5158915a4dc8908d91227c698ad25e4ccac98d2ca5449b93140c544988852e231c6994510d2dcac8ad286bc80fa50c890c21c4108511a286893a0659498a4a17648446d0f2a41a68684924e11e908cd28a2b45b9652625644290221e23c434d71c6344668c715a21a5c9032b22a69c89ca5634c549322364e52d12d1331a650c7794f09f40c668994944892f1032ec9c90f424f7))
(br 76
(k 9 24 0x21249cb396d1a62e4a988496746c749791ae40cb89371a256455cc0a12928e923643c18284a1a5b469872aa25a4435272b23625646888f20635c498a92e29e85498e99886a8a1a69c92b2325c89f11a4e46992f1222a49e8cd13d42492943084a4e35cc492f2564fcef17954c494fb1256042e4d125a23646446d431528188d9332062cca282dd093ec8f33c2bc8d96f103434478c196e2e49989f12544ca78425032324344f8b933c4fcc314b4bc24e8496313e1cc568abaaa46c978b910a779370868d116e939f624e44c8d8cf1524fc9b93d5b4959c628659c9994f27a644b68912a22c69395915a344728d72365e49b92b27224a24e645612365c42d50f11b4e4a98a19614ac24e978b7296514ae9572e231c9c8ef2a243d594342c24fa5a7b8425133025643e93f060a5ea28ad1511ae968979334e4718eb0d725e818d110f3dc678a290d4dc43d6d0fb50c5b4489810d16245b872a7a5443ea3621a3ac50cc34ac3dcd311b0fa4fc8192b15e122979ad1861d433cd146501)
(k 9 24 0x678fb042849522123aa6230c2c9710b88caa4874a6e2361d5331a2b288514925e4253d18949c684b892715404284995189274698ea2ec2a9272e4d28911961ee49d3904917630c51912272b88848ca1ee688e910924e3ac6b9131d21f4b68b932a154a89393050d1a11725c521098898a2649c558cf2e25a44bce92dab29510654342a89d242408172869ee484510508d14346797329e13e909315642661a25d8a931254d1308089321e54513242978cf1c6244ab8b2ada2a2a18f70f749c81830469a5e574598cd1722a4409471eeb38a3927266569375144042745c9135d45b53932a5247493d4ac43c448989d225e9989793f4e415e8991631c46cf714f1a63ecaca92272a288d844a1e3dd210809165486b92f19a678ac9391d29385b867a4e28d090f70c343d2b12724246c89969152424e339433c224939ee6ac69886a8e6841f53310d2e44356527a312274670b8a1abc8a4ad221a21a5c96e0fb22513044a1a1c6899693bc7584f5032ae4dca39792563bc758b919e46c9395218e2cc419832ca52cb39571d63ec818a30bb51c182b99712ae5f45b8b91a261c549ee0ef2ec7d8c31662e4c491b16e28c9d12f18e084a10778f73044e8979d62e4638b31dc51c4fa4e0c151c638cd1d634c51c7b97657828ccd13a49c688a115e13a5b8818af2a4cf0e3395091472664bc899033a525)))
(br 82
(br 172
(k 9 27 0x14314693a7249cf712155c5548f2f28695104fa1a594a1a9e4fc50c5152725a30d0312124c40c9d1662ec50d3717e3bc75884a2624e99890a020aba1a90891212554b69332a249d0f12710f28cba9551d63bca3921226404a2a5621a14543468aaa5b4408ef2e25d44e44e5652d653c9b8ef39a6a4b6975574bc89d0a316ea8886aa62a4515211651565d53147c2a29890d11334ca194515155c47c851de19e3dc998bb2864052110f212214a91ca11340c848f70aa91e86a5a1f61a27b8bf1d63bc99896a265543bc899762ae71886a3e1f63ac6891334cb7034a1a4048f90f10a2ec5a869a72488ab90f0c624cbc95509696ed78a7aa247c488a92863bc4e93209113e28c878ef4352713123e554908ef28a95a5e0cf4b4a397d20223e8690f2da3ac81a3202a44d42444d5d12aa288f965434ab88ca6e654be9753425b4a78879ca266818a28b917ea88328cf3ec32284a722a230c7d8b2a6647d310a2a1a808425454ac40c95854a5e4e886a4e21a43c40547554e9)
(br 146
(k 8 18 0x2262266246997b1d23442a4e340c938bb23e26e5845f88da8647c1c52d1ee2e49393143447c33d1b176b498e34c51d5d18625a678b9a722867185b9062aa4343357f272d88d197b27e5749c97e28629e4bc38cf722647c3096e18c46c4c9a6b88a188d96e34cbb16337633c5f9a217e2e40e42696e1c6638b50d211e4e8478b71722d4c18d30e2998419325485d9330b733c5f8b52067482489f11a50c46d270a93dc265ad0b717e408ab9690f427cc708d5c44fc6992718e2b815ca92d48742450ca79472264bc7496712f2ed190698b742499927206464eb)
(br 150
(k 7 22 0x25e26686855d0d26630cfb109226809510b72263445d8e32e42a5032ea18e9c8912da404152bc89a1a38c488bb2be2a49b88710635c9c8bf19ea18848bf226698868a19ee9385d8b926e38c9995a13917e8093319e2dd19103286758264d717e204818912722a48995d127334498ab99e274698bb1721244348ca6638d1b)
(k 9 27 0x808e923e4fcab8f725ea28fb17253c618b5097919286a28e929e232878870e233c7b85b912a28690922845c8229320e42548d27e1c51f10f46c5155124e58c4e8a34244645b451c44d03465391134cca79370bd889ace9c85ba8a53d1f0a2a3e7d89c8d29a946452d1f1bb684b49812e2232b193713a2ae4294f1a44244251f5542ae46c5ba129f85445ba328787d9ee728264e90d316e2128f8878b73a44bd2712755d4514608a8d85d94558c464eb11f1c6d787113a5550d232554a38ad2c255c5f8c727e49c14655509254b687499e11f2dd0131a9c9370465095c4ab93f16e49cb0955172a88809ee2328788f9332323a48d93720623c4b88499e2fc8789d1ee4c874a1ad681a62ce748872328488c93220c6b88fa8638c818852ae49c9ba8a5481228f89fa0243cab9272c6a28750e224eaa886a6e2b44e9a225e1d222ca78b52c64dc3897623c42899084a1e6788f9f61ca3a88f9ee28c718a8a4e25eab89d2365548112f09c90f1395cc7497110f394c0a3e848bc9ae40c25ea29433ec4e89c92f33c514e326e4cc5694f5742ec8f8770ae84ea3e24d3f0f74bd0f1974dc46d6d1a638c8088f9f6152545530b70ee194b09891c654c80a2611f1c68d871a262aca38d72f24dcb6861a02b38ab92f0b72ae87af62ba29e54847a2634d030809d2568c49a2226a18ab8a311f43cb096d1a65449c94305fa1297897af654c308879ee1c68188795a2361dcc30930ee2ac4fa6618634cfb074aa22a42b53944ce508996e2128d8651225b43dd431a64dd0d047a9e4e49b8a9a3e4bc1e8ad1d22a4ba8d110344c51d0f46531))))
(k 9 26 0x23e24d45054a8a2dd6529e4ac678ef23e868eb2ca5f42296334a43c898ea2722ae86aa221a5a889895a7272897af221e818a18a29791ca7b97f1d23ac7782521e4fd27061d275d4958e528a6548181caf2094b2889a0271880ada19e9b8186a2a021c4678a91de5e4b692729e9988f87512e30cb28c71de2ca8790328e3a44e52f24e4dc9597955412f44d0112260c9594718e47c5486592b3dcb68979a6226a18b2a4e1267788094740c47c7b9031ca30c8995725e7187791f33c19e878ef3a53d043d1f24e2bc34a125c46888515224e7293a13a0f74bc958bf13e55c599531a25444bccb1d28693f2aa30c499130ef4cc75a5a09310f544434cf3a43497510f55450ccb09fa56b58a19c6286608959ee1f643d3d10f27e30489aa61f6968b694727a2567b8e328642475aae21e4fcc31551d247cd19092a659c61d430633ac718fb27e9385cd094cc15f43c728e91529e874a5634c4f5431c62868491f2ce0f72dd0d13d49c968eb0b7182595014bd1505e52f454959010a91ca1f50917b17e65cb38b91d6b296d28a2cc3a497a3e22a404b59671d647cb6a7e2269697510f25e8694f28e2664b56111350c405030c14dc4bc65a4e21a7782bc84a3e49c9b8ef2067182545a90d0a91a43e97d0ea3450f10e2e4668849de50c8090333d19))))))
(br 94
(br 178
(br 132
(k 9 33 0x698a927e5dc6189b20615c278c10e628c4889303fa2618680844c9947cc71392028d8b58c319c23ce509ea261cd0f11525c2265b97616e0c22ed1320634d4f080a1e4b4fb14e1f69384f50f171202a78cea32454939393dcd787b44c218610ca3443a95307726610c3d92a0fe454bf29625c5188992615ea882a4af40c23c8d0821265c89c8a91cc1dd0f10112625c7290f03fa02a78411466582fd1918e61817e89b124e4a493d12640cd303ba2622a5f9d621e2dcfb0878e64e4579ee1963ed2704658f16a3482a5132841a4410ca28c4988d0a912a578750af30c255a902495e2b83491549c50ceb1892fc1fcd104915d2a43094a14211363cd48654041a4cf1d62065f8a31862344988a8e60c24047294a4cb4a2285d93127a53c5797b25a50c23c8098e33c5c8dda4e34a5385f8cf21e5150d12734c43cb70176a7a1a4e52d3dc31c3b8c11462dc678b914e2ba879270da1d4b58cb286194a595346423c5f8970e628ca894b0cb4cc7d83b91a1ee69903050a2634c4b8f721e5d8a70e51ee93b1e2a214c44d190ee1243a8bb1a218e559271463045b95326629ca5a2a2864cc8a9d62d830c39a361d424e6787525a5bc869192a243c5b9964cc8a8931362327b89ea0221ea588daa62824649e92d18e53c618bf50c33a359572f65442dc80b1230ebf96f26612ea18d31722628a863a9e16e5f92744d63080a36065404cb2de5ec578c317226c7b94b14b50c2d4d111b4e453c8da8e1f6a989ea6629e818eb052a8654d2d09893643c7da4e10f1ca2842c8d10a12440f4b711a3123aa0234c5ca2606391e8990f0af2dc7b8a52ed4d)
(k 9 34 0x8c8898aca625c4a88d14547ba1e2b2a296a19c5f9572aa2a44c97728a57d3719e584b48b914e322a18465372aa5849f89f8a91465a4938ad4c444c8cae6262468a71562dc5cd4338c4645c927142a5889847aa250caa9454cc454a89d613f44d3913122662cb095517252cd18d12663aca1a9a14d46549131266748214a69131d28c9531a65ac538b92863ad3d13d061a262fc4f4b119e4cc4c57729654c35a32262749551375245c8eb24e29c8aa362869694123e53c262578cb17638c5a8c313129ca18989d655c6384c5411a22645f8b144c2ec971361a287933065a6250c6991f272678389593dc53c71898a2693a061a62bc6795f28630c4d89716e49c33d0f3ec3ec4c8e32c654c9f9492f614aa894d13129cac85ba1e3449c8aa92d2b261857a7a1868a86890f1032fc619d62f65444a88527e33c5b8af0e23ac5294d14e5047b94f25a4d852a862c653c7ba321361d33ec6f5412bc3684ca1e18455d2d0770e26186188f2ec264eb0c32862f6a098e1392823a45d94a1242c8411622a54d14112d50caf92227a58c2652d53c2bc488b73442eaa08c32be664a88591a28a84796b2b21acb7963159344a195316e1366394f4642ce579532f62ec818eb2623ec50cc747c26c3087728e4e4395510a92dc688a7a325fa26808618f711b0f71963aa4e2d281849c75564a0945262147565131455c46082bd2714f2e4999372e251498893a3630c498cb1372fc5089998e159455130a68ea5892212e0ea7b99e11356463d4f34a122a2a3e0c230c8f9032265d8ac9690c15249891328234cb88cf28a7d88c9133a444c206a095e2823a51b2962ee3a461a5a3ec264f709953446d4940459c7d937069304a98a116e2ec58caf1192b26891b15944c748f743d0d))
(br 166
(k 9 26 0x30a628796a729865d4a296154430d2106796a46d27286242a78b7132344a085d5312864650918e176778eb0cf212264fb0fb296212879032724ac8d9370c27b87da5a1c62d47789918d2bc8c8d129e31c969411f6898b994328e2445689b27253c6794924e3ec5250f1c640cc8955242998879131c63eca0899887a065a45b91b26e3ece50d14ac8c88c9ee1224e42892b1721a27baea1ca3448c8ad2ec38c8510f554b8a7a434514236869720752e4fb132644548e928218626d1910d40c7592d10d44c296869392665749591b0aa2b47594131a514ef10f39443d5127a588619090eb1472ae898e30d1132a88970e32a4294ad11a12230ca7a322264d83a8a548463484a1e578424ba94744c9095f21e4649e98e26253c9694313656443c86a066785d51324243cfb0a514f2266884b9f621253c9b94334a4347491906e32c4d8fb21e3acac932234b708d96e6546394921e34a6251315f4c4748899311132149e95226646c908773ad5513d21e2a4b094f2665244c4ad25a4ac9c8b72821629091b19e242508878c332c639ca10d2dca189b2b2484a89951ca25a8c90f3dd01)
(br 160
(k 9 25 0x13123e818a38ca9270b69e93f0934b5091312363883ad1f2142125d8ad25638d1312d2944242dd1b28644c958f733a1c4b50999031ee4b4568bb1f69eb9221223638c95ac63ec228f733a16c8989a0bb3bc2fc7b94f47c7d92751440c93aaa18f5153926e0c2515210af1222144a87b96a7548f864d456a4ca8488932fc128b49391ee554e307133c5ba1a1496544a896a8a3ac9393d15a5d47d9211ca58825447d7524e172a2a12a8829489aaa4b42a5750fa25c488c301dd131f64cd551c14b4bd8625552ee564be9692ea21abd8f765444cc3133236758e231a5ecba90328e3dc86ac610d55cbb8971d65f4554b7063a269996f19e3dc9b11316c555370264a55555111a2aa44d4311311b5d4ac8554f44c4849ca27a95a022ae57d0112e8989b1a650c5dcb3ac6286a3867058922778424ef1362bcc999e0ef52c425433dc515370611131fc5a85326e2fc6889b19e5145c8ef1ee5b89e9551ee52c8d8b926ea8831ca92a24cc5185928a2e4619431de3dce30f73943dcc791349c2362a50128a424ac98f1ee5dc778e347c63c44c8fa0226c688b116a75828c5a8ee47c549431614f4424530e22449b8e3113404618d115e3ac7b9760af624ad0ad48515)
(br 184
(k 9 23 0x17e43cc70bf30ca887592e23ca290d1a62025b88ca9e29c2ecef1391d68d8fb1ee25a256608bf2e64fc4556114940446d1903326426cb717528aa7896aba2928781dd453a44555104896a31a3092d1ca9ca120b9986878bf19628a4650913d46ca795727240c46d2d28614351cb38d32ae2dc5d86895e31c2dc6144c30c8090329e0e64b42650d1d24651315725a514818ce26677889a723dc1ee455452a24e5090648489944c3bd0d12d404515432de4ac50cf70b743c8d96933a31a6755d069a8e50cb112b28aa88a2a9e2a29c88996712221e81a7a17ac625a2ae3bd1321e5445795d33a21aa48528e54645154f07529243d5505721e9e8425453ac4ad3911925a5449e9451c62a4998b714e5dc4b4eb1194ac568aab3a3dd1504b513514878b71495448c8899ca2bc3a4eb06514ae488c90a25a3a89fa02292ba899aaa054a268490f15e2aa618eb33a3dd156950921a32cba8a71ca574808c694a2bc5cd1928616e29c589472a29688ab3a25a8194f1094e444d3d0e30a73bcc358c2964cca2a2a2328695d2aa4f47188c835a2a61880952256698849f640ca78a384554729e8c93927a3bc10cb3a662343ecd3054a1234c57145232bda262c61cca796e1d24048190f3ad8f16c4e4a291b17631cbd90310334c5395f15250c5b88d91953c434fb10115d4649c8e915253c404991451844549e93928a588464992fc6bcfb44c294cf1153bc434808fb1de2d4518a719e464b49af2ee8f88091f099454eb1ee9b8c496927e3dcce9a910a5d4578e52aa1955550122a1d49695905094a9c830caf46521)
(br 190
(br 144
(k 6 23 0x80903272574718f7172204748a90a543c635a5101724204852320b950c998939c68a8aa95a1865d8b511539421e52a8a14330c658249462a4a28ad2325886194746c4aceb)
(br 177
(k 8 25 0x22627e939551136ac44d730aaa36b39431c622686869a5621a7b8868b52d2588a39271c66acab96910a294999de2aaa888695143d392264cc3951b256184e09591521f4b537a4aca7ac243cb48e31622f6809433121dea888692a21452b4a57438c5d90115e49c5389b1964acb48852c250c988ef16225486877aa23dd191731591325444290f27ec79032025d4a58a52d2394aa95d6544cc2d5316745449896951429c4c8a917249c4289b146244719550cf4ac28c3e96f2ba6749995128a1ec428c12aa50ca38c325c658779892be674ae95128e30caaa361761ccb711b39438cbd92b2e652ca18c314e808869592bc126719330e323c49ccb14728c49c6599e2dd0f095919264aa895b3a32c86893a8646c808af3dd15)
(k 9 27 0x10113d31c5ed751755445a89e9c61c6778f714a2a22dd550bba7a44d2b13349c3eca71621ee1ee3ed271594c4699332561a526d010a51548ca1a26626289a8a0a33bc7b86b1c630cbd92722646c34cb718e25430ca70f723c564aaa661de49c8690f1ee60a2a0952aa30d0116a18e848cf14e3bc7d8f713d1ca2a45c8b52628787ba4e34a5888518f19631e4f480a26226718a70b0aa24c45a4ef2aa33c638a72be34c65a56172256849ee50d1505c8c315a728851d250c988b10e60d1152c78c314e2e462cf72868a9494642d4405550b94c44c939115214425194344c4a88aa9a5404a511511544c454878a728655ca4b1a5547b8fb16240d5d0c314a4e444c63d3d2623a50928653c759272922927d8b11ca2b481a8a22842469a7a26615d0f10f544538b49f65d4a59430a8a2a464ef032d0924e8a9ee202aa84253d53c424eb1732d23aca9951296574a1ba217b44d311092ea555390a892743d491151154c59d3a5135cc5b8cb2725dc538e306e5545c887a6253c6185b9d650c43cfb15155ca49272eaa287b8e52aa405031131454c48c9552025d4a510f1154c4aa939149404baa1a1ca44c638a72064e4a58f71de3ac9885494a202262a8aaa232588aeaea214958aa8296c6a8e29eaa9731a63444292b5d4528552028687b869a26a284c8a315e44c2b84c8d62563385c98e2146585792e2dc4a84657312628c718d123c3dca70cb0b74252702dd093bd3312b3ad1563c5b07d32a46c4c4c31a24cc4c55119e2643087d8b918f5d44ca7a0994e4548611c649c638cf2ea5286d10a1364f43094315231ca889ea1e554998992d427aba87d10a30c938a516a675a51ca08544d19147206ae824e8788996aac94b33a27aa889ead258443ceb1133448d8cf28643457531454266869193bc71)))
(br 138
(k 8 28 0x16c5c8b5a124045b1574cc5ccc32ba2d51315f5543053129628ca18b99a53bc50d0d2ea2e64285f9010c32bc8686196a4247787799e182214e38a31c66645d8af202db9751612cea98a758c3bc8090d286554988a71365b8264ab8af29658cb595d1732e50f2023bc710a28ae9726dcaa8cb2eab19ee21e31c7b9337441727b8b0aae90855c9095343caa8b3a1a3dc8c9431de9382443bcc114b51c7292b21a49cbaa12122718959471ca31c3b91317e59c999871c65c89e94b2bc28c53986212226578c321a4ad0116b1275549e84b8b928a305671194342bcb743c2a44b97511e574518ef4c58f1090bb27a52ca397763c44d3310d214488af2ea1ee388a3a0229c2e5212628f8539090911ca2aa579272864249911928ce284d96e32c989750ef47c80ad20c12ec6187135249c2ed1321a226aa8e54b41ac2650917226c9685b2424cceb)
(k 9 30 0xa88a8a2619d3a42ec5931a9594729e28a728d1544294351827350926e1c4429271194b472d6114524e4dd490f728e4dc2287496a5850d12231a16963484b2a43c4299d10d2d4658969ca25a609031d447c8997b2d23bc9397326e51cd48e516b514b09334e44345450f1ca4e5310712724b5c905d8bf424678a717214e939031c6091424a18bb44c8f8eb06bd1f424758b938a49c5387511440c87a6214e2ec99ac208996a988e211323e5bcbb90f1d6574e2a121c4b0a721769b884a5a2326548f92b21e1cce285b26e1c49c8b925a7b887ad221e4cca191f1f629c718f717223e81860ad26a49b9275142668c8e91a22265a94319e29c7591f2564e4a29032153d10f0ea28a86a42091434092292caa8e5ac4b4fb10a6c4ce8a7a622dc30d6316a3049c8ea2644b4a795f2d250c89a1254472aea10348463428e868cea425c8a398624c658538b24fc5d8c11d4634b5121524435391135bc40d311d626416a3a85c94e5144b4fb1323ac98a3e34438c7b863a4e8793355443c17225a4787323e11e5799d1d4488bb12a5143e8b507f32d0d08f44ca893312d10d19ce91215749e886a3221a2d4a88fb27a4e4968a1264608969ca588988eb1463a49989916e2aa4cc9c93f44c44d0d0490fa44d750693dc27aafa5611e16e9c93147c40c31d0f30c57ca1a1226243549026c98a2629ca38c36542dce52863dc9c91f075272908a51d6bd8c691a1ca44d1911354501)))))))
(br 88
(br 184
(br 137
(k 8 26 0x8f9031252065786997e09b40ca292e38ca38a19ae1324a91504b85ba3e4c9371332248d88f9a640c4d88a95e1d25d92d0af50c2dd4d14d5649c85b8a1a665bcb1903272625471c6868928ca9f62948a8bb16e549191a937a5ec3a88a92a5642b53d2862b28c8cd34a2945554d14339426452aca1ae4ccab9f60be32c5b8c351435ca12062be59432d551f650d1f159182674c48a523216e5697e2822a64c9451f696a0204cab259d152022848186112514224c6595f12240d3d1250d29e8951423eda933259cc49791d24049baca27e3e95729a0b75e4ca96906d464cd1572f657cb792b26e4cca50a9394624245152b24dca6aaa1764644483ea2a32cac93d544544748a88fa132af9652021523484c96e24a5084c8c2a28a393329a514bda1a2324f53943c0fe1763391b0d22f24e897133534aca1a3ac6985d9c62665093f0d34e4a893d152464ef)
(k 9 31 0x90852a1a206928e937a52c6a549149564a885f8a8a1e484224f714e4ac718ad202a28a28d324415f5148799d294b29514e49e85a9a54642a52d22a2ce27243c35a6e5cc958af91a2325355913765c484fb13716ebd811e8c8892aa3ec5093943cb294925aa88235371374850308692b22a4f492ac65447d94e20669895a86072564a18b714e26ce30818cb2be87a8a6186189f17e55ca789b0ea5244e8c11322448a8ad2562a49e9392361c68c9de14314e27c718910ea8690129a4b49c92b27a14d40c80a422727d892ad2132ac95105d4f7434a68a494d53c9e925464624cb94d2024f4b39490fe125695192721eea289c9f62aa95a1e0d36248d89115a4acb49392322324995929a5449e9de66832ebba3654c9699517e5d49f94b46c8093d1375ac8a92b09924ca4887a4a54d19163256af89c90f2022e69e9a92ae2beb395529299843d5f26e4682454d14d3dc509572ba4f44689b272494958bf2bea789995329ebd82d692a1e4cc9694f19a21e8daa221a2be54448a1e45496a8a09132a3043e8a51192fc52d7b2be2ec18cb743c4550108629c298c329e748514ab96328e3b8869265449e8a13bc3bc53c5d9ee4051f0f72021965a88a9331f452880a3e54ca294f1de5485ecafaee484959250b7146618af91a3bca89392a67d87d91950cd708f1412fc8d94f115232574a6945182334a7932284699432061768f85b9034cc4648a8c2049a2a8796a21e9c88da5a3bceb))
(br 166
(k 9 28 0x8944cae92123224252449c9095e0eea88bda66232264a88b51d25bc549960fb525590b1a4244cbc9332563949316f163695650cb226264728ad16e4dc9589307d544b28e32b25bca11512ca9ca1e53c5e4bf96726e53ca19652824e496a8a3ac5a4728a912257c699893323a4b99432ca4dcac8f7292266a09471474b48d93940c3948c88ca922448d9991d6332b29392825d4aa9591192a53d0af27e58d2135c525590d74b43293d08a234b28879ca2be488a79ee2c69585ba361867584851b4641215d5191f4525411d20d71f4879521ca4c890a8a152464a08b744d011133bc2f2a78aaaea59cb18a4942684ac8b1a8e50c55d6f09b51443ca091b59444c931130fb564a0880a363dc679491a650c5753365c2ec608c340c44c3ecaf10130c5d85b1de186998779011ee28a608bb24cb28a39334943ec8994221e81877a86242698524d733c59453cd72268dae608929455cef17630c49943292244e30f721e13aac9752ca5048d925242524cb0b927234d2b05a95e30cae94f057a8ed287baca15d244cb4650d)
(br 160
(k 8 27 0x7586b96916ea293728e5549e8b3a4a5645aa2654857d0116e5445ab3207d132809751362d45292a49c2bc6b90119a2e4528912ea226aa9f628a9c896a9225a7b8515253942955d25613d404a493f2aa2d51b0ab0e34947b8b72565246b8e52ba5552115f1ee2047295d27a484618b92864942a4eb4544848d9de11f57c16a8da2626ca283344a8e5404be88d12e819431595bc778d31431de19c4f9950a55646b94516526c958a29a67b846c818c3655470ab2be3ec899032569286097623e57cb197d2420992d4348af9d23bc698bc899254404a52fa2e49ca2623ebb943292998558c319a18ca793929250ce311b0af156594bd8d3286244aa8ccabe565131963dc624d74550d0af08f28629e8f8732ee2bcac88693232d031215d44d9370b91967b8a7a36196958910e524a624d717f256494fb12d4f43dc8fa721453dd1514f0d7394a293d22a8088d9d249ccf)
(br 178
(k 9 26 0x8984c8a94045c97d12d554528969ca184b4881aa223ea2840499454a482e85e52d2648d91f226236aa9450c350c28cd31192dc4654f0994cd0d11521a3344e8c624e1a44cb2a4f499a3253c7591320655443426519292114d495d27abc881aa22926688694a206a2880ad2eb81c64f5590ea394698cd2648d951234464b51590aca1a5449911a2d4529692927d84659521a9289e9552ba465390751a653c8991f0f723e92881aa246c13286a322065fd3d1034e449ce516a1ee8a854a025581864347495327ebca0217949d49266454b48a4a7a16aa28a493a20644d510d728a9c84e90d3ec46c8c9d6af8b1813a9e899494a3ad2694cc8952f2544ac857cfb404245390348cb13724492a3252430d591f6ae88c9d60ea668af9ca2bea28334992be4cc92a1a0488f75751914a55c818fb1422bc759271ca554669450914f4b513328a57c6551924a8aa1e21a49c624b1a5a4fc49d3d0a3a1a4dcab8911ae404b193d24aba8e914946c58c8d9275a42028da722d4a889389924a13280a322d229c4c91f20249d1510d2024545a939514cf)
(k 9 30 0x8088093204b47299a514f720232a938a29434547793206aa4a1a32a7593d0ba851d2d29e50ca593f1964ac8f901624a88ea7d87d88ca02608265271a647c5d9491133045a886a8a5f480943152818454992ea5448d11517e40c809193a449c6995116a21abea721863345ca4249c8c91f1de34c74a1a44c5d88696a5f42648191f22623c518491824fd953322a43a5492a21952544e4a3aea96874b4a21a7287ba2a1329e9331d631e4ac8f9f6272909012ac21a5c94a1324546199111319a4ac759451964cc368953322fc8fa02524404e912d2dc5a8a71de3ec16e9092d4e48c87b88fa963945f96f0994048991511330c645392560c348489979172264fb4355f1a71272bea292b2664dc9e8c115f1821f49999d524434e91521492bc65a325442ba5f8cb0cb3a41968c9013221dcb38b9176304264e91a51543c2344b49c9632565f423d210fa19c264b517549c5da1a16e5299112b1c647d45121694434e514926e5449987d43c434e90991f68085d50d4644653d12b0b943c8f933454cf)))))
(br 160
(br 70
(br 103
(k 7 23 0x86abe28cb92125b96309d1dc9589310d3bca883e849a027b8849a68d83dd1550c4f44d89f1d24e4a68851ca594a28f70d747d3308f83e9ca8499a0f7454cb0b722a7188d9a20c2908999213ec3dc7da4a1364ac9e94919a424c710949c27c92898a8e5449e8912864047d88f99615e72871a4e2ca4248f895122294bb8af2ed03)
(br 85
(k 9 31 0xbc5311b1f41a62d95e182b190d12b1c662435d7b10a1844493224a7585b93622a56857a4210a494c48fb06a394ba93a244404898fb1ae5285b9a2212494bd99a28a454848cd1823a4ae93927aa88ae88fa2a494a493d122484758ad1a277a063dc3b881aa2294688cb12a24440d451362b4ba8e324e4ac779331ca23e8a93d27235c8d8a28bb22a2bc728e918f30440d6342415a8f98940447c2e4ef20239468a1ae5844c54a0248469898a4e4245953310d5ec4055127a0fb65c514bb24292a9a22649c49cd704fa26424fb2962e67786b9d61ae8d9030579ae40d630b21266987ba56244728498e5334394e30b72b49083344496e2a4958e312640ca4a022262bc8190d1ee1a6778819c6226624ab90358c3ac89a2a20672877a5620699875af65d88f8ef3459512b1522265b8c4a0649c7598e035d0d4cc4cd1f1762bc9893d44ca494b11f2ba8d8b9a565d472889a4a48427c5784497226c6094b15a4851511f1ae2ecef0fb49c3eca59092022ec8a9ee31c176809573ac18e19c7ba3e44c808951ca1ee8d92740d5f)
(k 9 27 0x3dcaf1132e47187ba061eeb192b12235c44ccd0c22b449447cc118634c818a315249c9d057982352b287d06523c668a31ae2b48909522a4346327e152428d111521a345010cb1ee126608a8a723a4a48a48b738c548809d62b4304618ad18e8188a8a9103494af10d21231c226b09791863ac50caf3044289b09d32c5e47d0c309d32d010608fa518639221866888095a33499028a124948684c8a51d65b8d315733468886986634a48ad27a7789290d4841ae2ed0d12b484a4889a1252c44c56a2a22a8d84e8f734c454ef18c47ca7889a8a0c684880a1a394488a511330c434d125633430d213ed710a1a2a06b3dd1f1862b43dd271570cb25c9f8850ad47c0f9371a649c8183f95e8984fa2647c670fa5bca184c9ae2a4268cb2922b4265010aa29489065a264992b1151ca404659492ea57495a362065d92106322a47cc71150bb424eb12506147c6989728a2945184d18624c5694917677824d3d13a2b49c8e92c24dc6550d1151c41fce513d40c274af1961ee928268f721aea85c90d15e4f49caf204d5150109d14a394275311134946594526e24a4550d08693a51452a02348928e55243948a90d21451430d0d4845113f28a24a4dc991454044995d25628a868808c621a7b9270c3484fb57c26205a84aca274594af27a2129c86681205a0d92b0b294a86840ccd494404551655242952131a21216e8d9ca212ba892871932a288682d2364c4cb0f721426c498809574cca88809d61267d89d1ee4ac8192710a4845787ba4a10a658909095249e898aea2888d92b0e3294404f709b49c428cb0975142bceb2ea22663881a4a2569082e4f73ec2ecef18d4d)))
(br 82
(br 129
(k 8 25 0x8f23e1dcc72fa4945685f1f657cab92164c8d93710d424a2abe4dc98ace0fe248ad286494bf0c751c4cd4d03f95e668a189f1ca4e4568cd0ee434e314d0bf5547294514d44c92aa221227ca88d128e654728e32e415f59c7f30c1a218d011ca434518fb2622ac4f8ad16a51c928af2864849702d4bf47ca18af25a4345452526e18c1dc4b95a534718289460f66397609298e10931c991a253c2bc3719a15c5d93147c3189707e1765589d1f6534d311315a274499361c6938578a924a4e46992123649c6889b15513e5c8b51ca1725d85c9f67b82bc868ce14547cc714650cb194d05746c7b8970ee1763f8fb0a31769284fa4249ccf)
(k 9 33 0x8982549c8c31222ce2dc2bc6b2d247cd11d2898638911c61c52d3322fe47c4ea6612e2bc988eb17628ca92962264b4fb1333dc678a693346c55c2fd2d0c226c7198929a544988fb19e3dd3f0c4a3659c488e92b25147d87f3945343acaf4ac4cc72a86808ef1395749384052d07d26c1449f1d64c4748d31de28a5d9512863ecae92b1ee1d233a4e4991472acab8cd1ee31c808a913e33a18e808a32624e44f87129e5b8255014b4a18b88b72745744eabe2d51f0d3266584cf14f1312668f9ca25a1dca595111233c9591b1f63dcaf05da262ae9992d2ba4c4728cf1ee53d4d13349d091652be1a4a29632d64cc57ca7945146b98e91ca63c265672b23ec618c732e4c45d8f70c4a02394d48891728f89b1a650c395392ba4ac938ef5549091b0c65bc2fcc31a2214a696e9992d26e28cbd8619f6808b916a1672fc9112632a6785ba8a12269826501272638236449572dcbb0bf23e2ec6993e1f62fc4e93614646c2d51f19e57c6189335c18628cb711b34c968c71765ec579ca1a6b188fa962369584b93317e2d46794b1caa184c8ab26647c6794325a28c499632962967d97b256a385e51f18e52c5789b19e53c425432aa5349b8a7a422ec8d96326235c2ed2b3dc50c265132725144d92d38c0f75e4511672ac3a4630f723e23c5195551c1ae4493229a17628c8924250ccf04d4b4186ca922089654e305f0e22445a84d092214a68e3184ef4341a61a68f943434434e310d5a49393f2422265d8899d23ac958a92a22b525))
(br 64
(k 9 29 0x8daee534b29251a232cb49a91d2524c592d2b253ca29130fb4c4394558b50b711e1ac7d8a31262ec448778fa4f85d92226c1a44c84f93616a7797e0d1264c48bb136164f709b52438d4d08f0a496a5d8fb29a344658bf33c16e8d8f707713218cb513623e1f4609652ec498cb0ef524d704e97674a1a113454c58e927e38c5d91b25a55c5194910d564bb9632564949887da425446393d30c3ed271d60c61f69e92b1452acce860ae217618c4d93d3a45946086a12a2888faea264488a913103f156594a187d21a609890957349689112d5d44f4633822642659d2e28a88d8b71a630c4989f18e1f6939ca13d1225d51b18e3dc7d94533c0d71ca38aca574289592a227c395752fa6242e89e93212a2a99d2e233ccd10d27aa682eca905b17e2f9270a30a225c31982176a689b0c132c59cc71221124c8c31942547b8cf24e19ebaa9212b21a65895a263bc62c8696729e4c4728f755c9f8958b8a9aa48499d613e51c9597129239486a3e29a0e28f9765aa121524294532a8f8552a22746889516a0eb2ed2510958c27d5523643490892a6223e728c30bb1ca3043199a176a68e309326c4249892d18e24c5d94d236132719222aa13a72a4e1334244d92121a5449712523e2d454931236286939213dc2444f4b510a50c4247d2a223e6688f98e4949099e818495131362449892729a35c5b8ef236454ad)
(br 132
(k 8 24 0x9e88690d23ce52028f92d1120a927a479431128a8b297217e1085948a95125a3acce91e4e8478fa7493a728b90e55aca199d13e4e426d0113d12a67423e47ace58ca1aca09546d6110d1f5ad14311b20647847a3e12aca8215d46748a8891ee584868c151408f47d1527a53c819751ca3347d99e06b126548ca2362368a8ef1f625aa28e518c47c8d9c10ba6748694511518cb5086a360fa778f71f613d46d015f43bc8f8d6842958318e522a46c7d99d2869384f4e51ae49c5a92d28aa682368aa025353f0cd069a3e624a890111f35c4056310127c95b2a14540460ae211f27a4acb18e224d5f16527447c1fc9f09f2bc5859d10d57c59c8fb162c2b992d077112808b88c21524993d28616a2a4658c70a95c4914542ca5a87d2e25d4ae86553513)
(k 9 39 0x4b9590fa254a189b1a2808c317e40c5c8cd182151404af0c21ae126579034b469a26115404eb09331cb7831d1515253c749373963ec9e8d32865ec96a8e0b3a2a2dca28eb2063345c8c11a68994d10331c7f10128a448b50fb49444cc48c31f626c5694d12253c5a93d1724946694338c20231d131822e47d8d327a2d419ca394b22a31c68a4a172404b711338cbb88aab226634c96881a4aa28af92d22a304698608d327ceb06d3346ba3e2c635cf714722a5346b99e12540d2716528a35c619632b249ce50eb2c6ae8244af95907d2b2ca8931f638c2b55120626c72a0234c938f710349467a7e19e57c47d454e44f52b12d26e53cb88c31d6334b393f15a4946b92b2ba4e4a69553bc122ca9510b74545a8e5186122758f709129e9693d17225a938939a62e29c95d25633477a362965744b8cf2de55c998fb2c629e9694508926c9582bd1f0af50c95a26266a3857a0222640cc311313a404928a311f27ca38e519e52d1516338c5dd1b0c109f13a349391726cc44d5f2f65bca58e51f64b4809431135647b97709b53c2e54d0b928a67827c9d1126696e07346c579372be5bc4892b29631c4b86312628c7d96312b3dcd70668c22dc6086b912454ac85c97e53c4b4c33bd0d)))))
(br 166
(br 82
(br 129
(k 7 18 0xb394f12e24c2bd2726e12738d4323615e4786395a2865d8a78cf08246c4e8b517624a719272a457cc307295ea88808e324e274a890915730c9b12134c334618b526615a719a221a4848d9271f616a688d32a22ec718cd3dc2865d8d3266544e9)
(k 9 28 0x2dc8989593730c878d70cd26435cb511921a43ce30a11d24688daa216e7284854f2a438c8d91349c3dd2508996e49c5194b2a65447ba121c67d8d30b72121cca58fb18e2446792b404b397b2f24fc30d972de4dc58c30d0f29ea394b06335c35ca32a616e7d83386333c3ec958cf1ccaf025ce92dcae93f1a22b4679252364847da6610d21235cfb50c1221ccf723c1547489726c4ac51caf34c65ca39de113464548b71de2023d9c60809ae30d5f25646443d471521c6688d18bd9865bd1315f1363dc67a12202bc871a3611357c2a4f7236555331a61ee38c8c8e911ea1884884a6646c719de49ae609d44c728cf31221a7194b0d71868d8899023a49f95115212644d5d0b489d2de5dca2986404668e915287889a721ca9885496a3ac688405130932a265c8c87743c5d88996e274a58eb30e3447b94f424424748e319e5ec57d3928634cfb0718f71f6514698a9214569392623ac8d90949c43c7b93119a574a88e917642475a4a0c35a4568d12965bc9f9511763a443d3924a2727b8d329e1ee938eb0d729e0854350146c49ca19c6099424a904c98e16e6890f1a6494618bb16a8c95eb282628092b3ec618bda9e59cbc94726e2ec53d1b1d626289880a6638c43c8095219e46d5113210f5452510f49c778518cba664c4ac9391c649c9587b8a343c25c4ccd744c46ca112b31c57c9591324c53ce908796a284bb0d70b94cc718a793312e5d8a13bd0d12516351c489391d630c6391315e1a3624cb9512d246caf8729863ec688a31d633d0112543c3ecf742557047a863ec778a5a02544ac9552724dc6b8404c744c2bc929861ee938639c62325d8245012b4494eb0992e233c6b88095254c50999102574778b946c404549512b24e4e51194852d))
(br 76
(k 9 34 0x6b872aca848b932a2a46897125634c5451b1223bcac884887884a1a705651de27a5a88691253cab85bb225442a42e50d2a2644a18eb24e1f4a78620b95cca7af2172aa85c90f212929594cc43443d3d1525c47591b2b224485084a125cd13394a98a92aa58ca788532a4ac669371d234ca89912f2564b88d1236578938664ca8e9584ba9912f25a4a79712aa2153d1a63449b95923643463a0610d44d4510d4e48c89f95313f32c1b91b12616a8192711b344a192b10f23649c5c8d14f443466a722b249c848cb464334849de67846c608af4344497931a5449e87295127219e9e89f31649cbf863996146928d72ce50ca7a122b24294219b4944256115a2a4688d32863bca795514221aa28eb2065649cb3a13a2ac5a8d12ca53c4f8b70cb18e5cc2bd0331243c308a12ca3044488f28a27d0d26e50c4344f8d116e4951912733c4651b1594f41eccd1992e4779c6147424b895928a394939032724dc8ca5a0b9494ab96512662ca79591252ae624ac98b29e5c432cfb14634c779530b524ca185c8a19968c8a194b2bd0910f2c6624119ad0fa664a7959172428a29ca2129c89e9535d458c998e3272514928851ca3bca9a4e0395e49587d0ea27423d091971434249c93325623ccb08f33c4cc4792b1de6b89988f55c23c8943424e579332ae4f4ce8cd10d594a29a212513e4ccce95327251509172968488869724dc6894f0fa24d1b1271223446689f18e4dc51d3f25a26e8d8ad40cf714f2264f4b089e93a514bc8ad1222266899d2e228a4d92b13d544aa8094249421cc3897531a3ac4889b1a21944e94556421e31c9f9515148511b25643caa8a31f415e818cf1ae3dc758a333a2b47294550c4f45150f2a444cca8429a239467a5a0488e32a4229715943448546501)
(k 9 32 0x9c949424c4a92124748e335a58ca78eb26e50c5c9132ba2621d63a9372a240c7b96128653c938e36842c8a4b32112548a4a66212292669020ea68aca2122a84243ec6989129e5c8478fa3a8ab2260ea5d8c31c6172999a52e2226689010a1a12608749028692b02d1a633c15557122194658ad20621e718f72562e2434508ab0a9115011131ee93a8a2ea1d4b8a7a2e638c7b8b71767546850d13a2e28082ab3a3a49e89ca4e524578cb236288685452ca204a48cd27a428618fb1ee4046893308527521098aea4045d4b91a2524748a90cf176bc8bc9011d63345790333a53ca48f721a2a477927424a884293a21e9993d5644cc50c999f614f2bd0928e4e443c749332dc1465ba3638c14ca91a61764e484aa222632cb198728a2a48d95d29e38c6ba5626630d27080a1e4e48d9271092ec99a0621e63865c9590135ccf159122256869ee7288685ca921cab48ad196112485031033347588195212738c2e5332ca4f4574f708954486921060a622a693a9287890866a92594988ad2a22d2898af1d61c45c887b32344548b20cd43c7b8ef31653c868cf15e21411289a06484b28d71d6664a4ae21f63bc898eb0bb2664e82bcbb2a427549072152b8899a0619e6884e8af2e4608818b93dc3dc5d89d15d3ac35cb91a2176508ee2062bc51050902142548c119a34c5c8af4f5090ef14b33c3f94f0b94aca184e8b93ec698c718621e7586ba2632c818513a525)))
(br 172
(br 164
(k 0 0 0x0)
(br 76
(br 138
(k 8 32 0xb985c8398b51964ac932f28c87114b4344695508554469843cc72a41146596e0ae8e951ca59632f28c95521ab28b390d16e218544af98f2aa899091a65949d17e32c3ea1e66cc68e52ce5c462d2b0a95844f4e929610c518c721a51c99aae18ea28959330b715327a51d0f17b514a8818abe8985baaa11343d650c352c5150d0c31512fc5b8ab2be5c82dd1315257c3889b1a4698608b92f2554a993d31c7f13f2d66784f4a9a1e2a68694b27e1134cd6719e938a70c497343c5c89eaae514aa89994b1ca2e4518ab27e63d2714e2dce30d350c21289a3e11347c2d4932a2554518b924e7789f8b922631c99884ae2594a88e54b40e68f98b01ba569e867a86296a38d78c61229f87292b55c50d6511f23242842965544bc8a1a8a2f2938a39452868688fa5a7b850d19226212499d610d44c2264e92b2bc518a712a26c7b9452123ad01)
(k 9 32 0x28a898ca97e1454e457c26c654b7304558bf113344a1a7a808aa9d64b4424ef2ba2ea11328a3f8e913e5d44e59d424aa8a2a024dd1f1451014f43950f2aa95821e57d3d0c7a1e4ad952c63bca890133a5d5091654b4a19451ca7b8898639095145284aaaa6747791f16a694ba95d2721a626c5b8e54b57117521e0e27d9a51362d6958b2ac23444f4cd1de3dca19a926e21e808b933c1a62bc22a064acaa88d1454047794e0e52723bcd793f424425513526743e8e92ea344a295528644d2710f38c3969389699e16e2fe939ee47c4982dd3932e53c1d25643c898b19c64dc2dd0110123eaf8ba8af1225f48d0e525a2444b8f719a24c6789b2c623eaf8b551458c9593750c3125ed3926e202af9431c419a9694312e44c619de86847c391ee1f63a8a39132aa4343895f24e3dc9ba062f65754f2a64fc655512862f630c5b9631de54493a7a3acd283aa661fc7185ba02202878b55e424cbe8594930e323c7b8479961c65783599e1f42ca679d21823dd790af5450f1434ac4f4ef1d627a8f87ba5a12a539750851ca2e45a81967bb1a5945951f1d452c1a152c2058d3dc752faba83a96553c1ee3a9434dc2a643c7523e4accf43454c9ea028c96540c9f8bf1276545c8d139a212c894f14a51cae94b16550c189a92f2674ba832ce528654ca797128e47c3e8c11a22e4529751a68988513e4dc40d0d0cf23e424ef11f266aa8eb0b54ac718afa025449d))
(k 9 22 0x3e90f15e4e43bd2d10f2e443cfb15d2864647da4225a40c9b14f49c40c8f8e31de4c55520223228e4dd9510a2caaa8aaa720ee484728e32aa4e9014341d49c9211a243ca885950f46429d0907f2e54710a4c4518a114e5c4898671ca10a5c9261032e4878e32744c48c9ee0729a63a94328a43c988e32326388ca021c631ca91031011f45493111f3ec7790f10d44c849192a222647c9c9194b453abe1d642447d0d1c629c2e4f71de5585487d212584728868bf4b49b90119a464778e31f66791e2261892e41259543457d5d2ea15225aba8e513a84887aa233a49c8697305a212bc921092a288ca022e65741d486861a02ca8afaea4cc3ed2d0c32e4168d1075424435192a238857cf726643c899472a22e471a7223e544998435393dc688e52023ecab0849331393dc7d931202202728eb2ac87aca29e50c43d5d25a4649391f11f38c5d85d9de3945399e5b82d4618a927e34c99a8a5441f419d0a486956b290108a654618c6abe545090d33ec53ca70e52a298927165464515452062e4a18ce4fcb18af1865f417655a2615ed2853aca3ec2a49f19e4049395f5e443c9d15f554e9)))
(br 103
(k 7 21 0x26447d471462445d8e512d404a884f85da1a2a54f3944ca8a544518a291a43453884a4a50d1f40c404405093dc9b811e81a4ab1886886a5a4948514f2128c87d9ae17e28d270a7a124e44652d14638c4b5331092d455d5146c2a24fca59334248090d272514929d226224e718fb2021eea29372f65442bd09131464488575314e50f)
(br 85
(k 7 23 0x23e818968c7262808bb10349444d330bf46c3ec929ee25a5384b4a734c495270e514e3dd1905d92515e818b72844c88f12a3942ecd319a2e44e8d117e24451d5744c4b823d4f3dc4049b14f14f40ca711349c1dc479462725451b0a723e7da1219a24c2dcc722647c425011c616e688af8b724e5f8d30b72ec624b912523eb4831d134c42fc8912d15353cb19271a22fd190a326653c809692122251b11b3a50d)
(br 175
(k 8 28 0xa790911f16e1222650144c548d11093dc2c626509272ae84caaa14e938eb1010c728649cc89328188983aa0225a29c8da120745487b90249c4b555262bc88f933286264fb0a185da1249c752c62c6538d70762fc748a926e4652508c8ea4e4998a929649c4c56324a87889a8a1261ca7b8bf0d31ac3f9391014dc405551ae49c44d0f1093ec43c3fa4a2325388a1a24944f8e506743c345311761349d2f24e47489d29e25c729872aa58ca8a0644c47d5727e2328789ca3621e988af14b35c4ccfb24e4dc0734251f1ae58c9b91b3dc42434d1b29c2a44dce518e53c5d8b1a8a2268793f0ad33446ca71793ec4e484945345010fc54c7b92528613e40472a12224494b916346427d691253a4584b4a8a2329b8aea628688d849a024dc4b5430c340c4252528a236758d712543c5f8508932027d87ba4e2ce514178cd21e3a4548b71121794047f1ae2d45c84b92634c9392544c63)
(k 9 32 0x24a7d892a062b4a887da1e40475896a36554425390b7286a28808891f620268a2628a26e899c620650c3a49317610a7b8a91a638c344b712529c30c5b9f62d8879031f64b47194f1ee34c8d8e51222a49d0953ec8c89b2045f9611a235c428ad0d12e444d510f7244718b89d611e2e4a78d133a2b493a0646c7290f0fb24a52cce9b12c22c2b88d126e2e4a7a1a25a8088c8b95a4434a884895727e3ec538b93945695d2024dd31084a4a6744290d0ba58456820489aea674579611262159511916c4e84297240438b425544644b4914e4226a88b702a50c9388515a2e48d94205ba8e34ccc9632664fca5892a5a2124a97165465498aa60e28d94f286172aa821084a1ab08b890a1229c8d210d47c434e315a24aca871a4e0ce7d95104a5bc7590f23624c80939089939464e5224752fa047a3e2bd031362a47289127258c4b9271ae2dc8c8f714e5f4312b895108a6944a93932258c4d92723667411429d472268c8a91613943dc914242a28c8e913a3ec9b849d334950f02fd090bf3a4ce93915a8f8d726e49c878a75142a4a894314e464ab94f272334508911f647ca291b38c17e8192511f44c6b91b21e2d25852712d15e4dc6b8b93dc4d850d3314e40c8d89323e1134b571172aa899a32126bea1a23e3ec136bd8bca86554be8e321e4e48c98e3448d9510a891921e434e5136244758d130c4b48f91b2aa2dca890d2725fa024c854857a1a4e48d))))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x200000000000000000000000010005014000000000000000000000000001, 0xc0008000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x200000000000000000000000000805014000000000000000000000000001, 0x100c0008000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200000000000000000000000000205014000000000000000000000000001, 0x108c0008000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x200000000000000000000000010005004400000000000000000000000001, 0xc0018000000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x200000000000000000000000003001004400000000000000000000000001, 0x800d4018000000000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x200000000000000000000000001001404400000000000000000000000001, 0x820d4018000000000000000000000000000) := closedAll.2.2.2.2.2.1
theorem closed6 : ClosedState 0 238 (0x200000000000000000000000011001004400000000000000000000000001, 0x820d4418000000000000000000000000000) := closedAll.2.2.2.2.2.2.1
theorem closed7 : ClosedState 0 238 (0x200000000000000000000002001001004400000000000000000000000001, 0x920d4418000000000000000000000000000) := closedAll.2.2.2.2.2.2.2.1
theorem closed8 : ClosedState 0 238 (0x200000000000000000000000000001006000000000000000000000000001, 0x100d6418400000000000000000000000000) := closedAll.2.2.2.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, true), (112, true), (136, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, true), (112, true), (136, false), (131, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, true), (112, true), (136, false), (131, false), (129, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, true), (112, false), (106, true), (136, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, true), (132, true), (139, false), (133, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, true), (132, true), (139, false), (133, false), (118, true)]) closed5 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, true), (132, true), (139, false), (133, false), (118, false), (136, true)]) closed6 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, true), (132, true), (139, false), (133, false), (118, false), (136, false), (145, true)]) closed7 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, true), (122, false), (124, false), (112, false), (106, false), (118, false), (121, false), (109, true), (136, false)]) closed8 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2.result
