import OMAStatements.S_mo_479127

-- Problem: Combinatorial problem in G(54, 5)
-- Upstream: formal-conjectures statements/mo-479127.lean:0 (declaration OMA.S_mo_479127.main)
-- Credit: @G-briel-cyber

/-!
# Conceptual proof for `mo-479127` (non-existence of 9-tuples in `G(54, 5)`)

In `G = V ⋊ C` with `V ≅ (ZMod 3)^2` and `C ≅ (ZMod 3)ˣ × ZMod 3`, each element `g : G`
has coordinates `(a, b, s, k) ∈ (ZMod 3)^4` with `s ∈ {1, -1}`. Since `C` is abelian, every
commutator `[g, h]` lies in `V` with explicit bilinear coordinates over `ZMod 3`.

The proof proceeds in four short conceptual steps:
1. **Abelian centralizer criterion**: Every `g ∈ G` with `s(g) ≠ 1` or `a(g) ≠ 0` has an
   abelian centralizer `C_G(g)`.
2. **Non-commuting pairs have cyclic centralizer of order dividing 3**: If `[g, h] ≠ 1`, then any
   nontrivial `u, w ∈ C_G(g, h)` must have non-abelian centralizers, forcing `s = 1` and `a = 0`
   for both `u` and `w`; their `(b, k)` coordinates lie in the 1-dimensional kernel of a nonzero
   linear functional on `(ZMod 3)^2`, so `w = u` or `w = u⁻¹`.
3. **Block-1 non-commutativity**: The six block-1 relations on `(r11, t11, r21, t21, z)` with
   `z ≠ 1` force `[r11, t11] ≠ 1`.
4. **Contradiction**: Both `r22` and `t22` lie in `C_G(r11, t11) \ {1}`, so `t22 = r22` or
   `t22 = r22⁻¹`. From `[r12, r22] = 1` we obtain `[r12, t22] = 1`, contradicting
   `[r12, t22] = z⁻¹ ≠ 1`.
-/

namespace OMA.P_mo_479127

open OMA.S_mo_479127

private def aC (g : G) : K := g.left.toAdd.1
private def bC (g : G) : K := g.left.toAdd.2
private def sC (g : G) : K := (g.right.1 : K)
private def kC (g : G) : K := g.right.2.toAdd

private lemma one_sub_neg_one : (1 : K) - (-1) = -1 := by decide

private lemma zmod3_cases (x : K) : x = 0 ∨ x = 1 ∨ x = -1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr (Fin.ext rfl))

private lemma sC_eq_one_or_neg_one (g : G) : sC g = 1 ∨ sC g = -1 := by
  have hu : IsUnit (sC g) := g.right.1.isUnit
  rcases zmod3_cases (sC g) with h0 | h1 | h2
  · rw [h0] at hu
    exact absurd hu (by simp)
  · exact Or.inl h1
  · exact Or.inr h2

private lemma sC_sq (g : G) : sC g * sC g = 1 := by
  rcases sC_eq_one_or_neg_one g with h | h <;> rw [h] <;> ring

private lemma ext_coords {g h : G}
    (ha : aC g = aC h) (hb : bC g = bC h) (hs : sC g = sC h) (hk : kC g = kC h) : g = h := by
  apply SemidirectProduct.ext
  · apply Multiplicative.toAdd.injective
    exact Prod.ext ha hb
  · apply Prod.ext
    · exact Units.ext hs
    · exact Multiplicative.toAdd.injective hk

private lemma aC_one : aC 1 = 0 := rfl
private lemma bC_one : bC 1 = 0 := rfl
private lemma sC_one : sC 1 = 1 := rfl
private lemma kC_one : kC 1 = 0 := rfl

private lemma aC_mul (g h : G) : aC (g * h) = aC g + sC g * aC h := by
  change (g.left.toAdd.1 + (g.right.1 : K) * h.left.toAdd.1) = _
  rfl

private lemma bC_mul (g h : G) :
    bC (g * h) = bC g + sC g * (bC h + kC g * aC h) := by
  change (g.left.toAdd.2 + (g.right.1 : K) * (h.left.toAdd.2 + g.right.2.toAdd * h.left.toAdd.1)) = _
  rfl

private lemma sC_mul (g h : G) : sC (g * h) = sC g * sC h := by
  change ((g.right.1 * h.right.1 : Kˣ) : K) = _
  exact Units.val_mul _ _

private lemma kC_mul (g h : G) : kC (g * h) = kC g + kC h := rfl

private lemma sC_inv (g : G) : sC g⁻¹ = sC g := by
  have h1 : sC g * sC g⁻¹ = 1 := by rw [← sC_mul, mul_inv_cancel, sC_one]
  have h2 : sC g * sC g = 1 := sC_sq g
  calc sC g⁻¹ = (sC g * sC g) * sC g⁻¹ := by rw [h2, one_mul]
    _ = sC g * (sC g * sC g⁻¹) := by ring
    _ = sC g := by rw [h1, mul_one]

private lemma kC_inv (g : G) : kC g⁻¹ = -kC g := by
  have h : kC g + kC g⁻¹ = 0 := by rw [← kC_mul, mul_inv_cancel, kC_one]
  linear_combination h

private lemma aC_inv (g : G) : aC g⁻¹ = -sC g * aC g := by
  have h : aC g + sC g * aC g⁻¹ = 0 := by rw [← aC_mul, mul_inv_cancel, aC_one]
  have hs := sC_sq g
  calc aC g⁻¹ = (sC g * sC g) * aC g⁻¹ := by rw [hs, one_mul]
    _ = sC g * (sC g * aC g⁻¹) := by ring
    _ = sC g * (-aC g) := by
      have : sC g * aC g⁻¹ = -aC g := by linear_combination h
      rw [this]
    _ = -sC g * aC g := by ring

private lemma bC_inv (g : G) : bC g⁻¹ = -sC g * (bC g - kC g * aC g) := by
  have h : bC g + sC g * (bC g⁻¹ + kC g * aC g⁻¹) = 0 := by
    rw [← bC_mul, mul_inv_cancel, bC_one]
  have ha := aC_inv g
  have hs := sC_sq g
  calc bC g⁻¹ = (sC g * sC g) * bC g⁻¹ := by rw [hs, one_mul]
    _ = sC g * (sC g * (bC g⁻¹ + kC g * aC g⁻¹)) - (sC g * sC g) * kC g * aC g⁻¹ := by ring
    _ = sC g * (-bC g) - 1 * kC g * (-sC g * aC g) := by
      have h' : sC g * (bC g⁻¹ + kC g * aC g⁻¹) = -bC g := by linear_combination h
      rw [h', hs, ha]
    _ = -sC g * (bC g - kC g * aC g) := by ring

private lemma comm_mul_rev (g h : G) : comm g h * (h * g) = g * h := by
  unfold S_mo_479127.comm
  group

private lemma sC_comm (g h : G) : sC (comm g h) = 1 := by
  have hm := congrArg sC (comm_mul_rev g h)
  rw [sC_mul, sC_mul, sC_mul] at hm
  have hs : (sC h * sC g) * (sC h * sC g) = 1 := by
    have h1 := sC_sq h
    have h2 := sC_sq g
    calc (sC h * sC g) * (sC h * sC g) = (sC h * sC h) * (sC g * sC g) := by ring
      _ = 1 := by rw [h1, h2, mul_one]
  calc sC (comm g h) = sC (comm g h) * ((sC h * sC g) * (sC h * sC g)) := by rw [hs, mul_one]
    _ = (sC (comm g h) * (sC h * sC g)) * (sC h * sC g) := by ring
    _ = (sC g * sC h) * (sC h * sC g) := by rw [hm]
    _ = (sC g * sC g) * (sC h * sC h) := by ring
    _ = 1 := by rw [sC_sq g, sC_sq h, mul_one]

private lemma kC_comm (g h : G) : kC (comm g h) = 0 := by
  have hm := congrArg kC (comm_mul_rev g h)
  rw [kC_mul, kC_mul, kC_mul] at hm
  linear_combination hm

private lemma aC_comm (g h : G) :
    aC (comm g h) = (1 - sC h) * aC g - (1 - sC g) * aC h := by
  have hm := congrArg aC (comm_mul_rev g h)
  rw [aC_mul, sC_comm, one_mul, aC_mul, aC_mul] at hm
  linear_combination hm

private lemma bC_comm (g h : G) :
    bC (comm g h) = (1 - sC h) * bC g - sC h * kC h * aC g -
      (1 - sC g) * bC h + sC g * kC g * aC h := by
  have hm := congrArg bC (comm_mul_rev g h)
  rw [bC_mul, sC_comm, kC_comm, zero_mul, add_zero, one_mul, bC_mul, bC_mul] at hm
  linear_combination hm

private lemma comm_eq_one_iff (g h : G) :
    comm g h = 1 ↔ aC (comm g h) = 0 ∧ bC (comm g h) = 0 := by
  constructor
  · intro hc
    rw [hc]
    exact ⟨aC_one, bC_one⟩
  · rintro ⟨ha, hb⟩
    exact ext_coords ha hb (sC_comm g h) (kC_comm g h)

private lemma comm_symm_eq_one {g h : G} (hc : comm g h = 1) : comm h g = 1 := by
  have hgh : g * h = h * g := by
    have := comm_mul_rev g h
    rw [hc, one_mul] at this
    exact this.symm
  unfold S_mo_479127.comm
  rw [← hgh]
  group

private lemma comm_inv_right_eq_one {g h : G} (hc : comm g h = 1) : comm g h⁻¹ = 1 := by
  have hgh : g * h = h * g := by
    have := comm_mul_rev g h
    rw [hc, one_mul] at this
    exact this.symm
  have hgh' : g * h⁻¹ = h⁻¹ * g := by
    calc g * h⁻¹ = h⁻¹ * (h * g) * h⁻¹ := by group
      _ = h⁻¹ * (g * h) * h⁻¹ := by rw [← hgh]
      _ = h⁻¹ * g := by group
  unfold S_mo_479127.comm
  rw [hgh']
  group

/-- Step 1: If `sC g ≠ 1` or `aC g ≠ 0`, then the centralizer `C_G(g)` is abelian. -/
private lemma centralizer_abelian {g u w : G}
    (hg : sC g ≠ 1 ∨ aC g ≠ 0)
    (hgu : comm g u = 1) (hgw : comm g w = 1) : comm u w = 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [comm_eq_one_iff] at hgu hgw ⊢
  rcases hgu with ⟨hau, hbu⟩
  rcases hgw with ⟨haw, hbw⟩
  rw [aC_comm] at hau haw ⊢
  rw [bC_comm] at hbu hbw ⊢
  rcases sC_eq_one_or_neg_one g with hsg | hsg
  · have ha : aC g ≠ 0 := hg.resolve_left (not_not.mpr hsg)
    rw [hsg] at hau haw hbu hbw
    have hsu : sC u = 1 := by
      have h0 : (1 - sC u) * aC g = 0 := by linear_combination hau
      have h1 : 1 - sC u = 0 := (mul_eq_zero.mp h0).resolve_right ha
      linear_combination -h1
    have hsw : sC w = 1 := by
      have h0 : (1 - sC w) * aC g = 0 := by linear_combination haw
      have h1 : 1 - sC w = 0 := (mul_eq_zero.mp h0).resolve_right ha
      linear_combination -h1
    rw [hsu] at hbu
    rw [hsw] at hbw
    rw [hsu, hsw]
    constructor
    · ring
    · have hprod : aC g * ((1 - 1) * bC u - 1 * kC w * aC u - (1 - 1) * bC w + 1 * kC u * aC w) = 0 := by
        linear_combination -aC w * hbu + aC u * hbw
      exact (mul_eq_zero.mp hprod).resolve_left ha
  · have h1mg : (1 : K) - sC g = -1 := by rw [hsg]; exact one_sub_neg_one
    have hau' : aC u = -(1 - sC u) * aC g := by
      rw [h1mg] at hau
      linear_combination hau
    have haw' : aC w = -(1 - sC w) * aC g := by
      rw [h1mg] at haw
      linear_combination haw
    have hbu' : bC u = -(1 - sC u) * bC g + sC u * kC u * aC g + kC g * aC u := by
      rw [h1mg, hsg] at hbu
      linear_combination hbu
    have hbw' : bC w = -(1 - sC w) * bC g + sC w * kC w * aC g + kC g * aC w := by
      rw [h1mg, hsg] at hbw
      linear_combination hbw
    constructor
    · rw [hau', haw']; ring
    · rw [hbu', hbw', hau', haw']
      rcases sC_eq_one_or_neg_one u with hu | hu <;>
        rcases sC_eq_one_or_neg_one w with hw | hw <;>
        rw [hu, hw] <;> ring

/-- Over `ZMod 3`, two nonzero vectors `(b₁, k₁), (b₂, k₂)` with zero determinant are equal or negatives. -/
private lemma zmod3_collinear {b₁ k₁ b₂ k₂ : K}
    (h1 : b₁ ≠ 0 ∨ k₁ ≠ 0) (h2 : b₂ ≠ 0 ∨ k₂ ≠ 0)
    (hdet : b₁ * k₂ - k₁ * b₂ = 0) :
    (b₂ = b₁ ∧ k₂ = k₁) ∨ (b₂ = -b₁ ∧ k₂ = -k₁) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rcases h1 with hb₁ | hk₁
  · set c : K := b₂ * b₁⁻¹
    have hb₂ : b₂ = c * b₁ := by simp [c, mul_assoc, inv_mul_cancel₀ hb₁]
    have hk₂ : k₂ = c * k₁ := by
      have hm : b₁ * (k₂ - c * k₁) = 0 := by
        calc b₁ * (k₂ - c * k₁) = b₁ * k₂ - k₁ * (c * b₁) := by ring
          _ = b₁ * k₂ - k₁ * b₂ := by rw [← hb₂]
          _ = 0 := hdet
      have hsub := (mul_eq_zero.mp hm).resolve_left hb₁
      linear_combination hsub
    rcases zmod3_cases c with hc | hc | hc
    · rw [hc, zero_mul] at hb₂ hk₂
      rcases h2 with h | h
      · exact absurd hb₂ h
      · exact absurd hk₂ h
    · left; rw [hc, one_mul] at hb₂ hk₂; exact ⟨hb₂, hk₂⟩
    · right; rw [hc, neg_one_mul] at hb₂ hk₂; exact ⟨hb₂, hk₂⟩
  · set c : K := k₂ * k₁⁻¹
    have hk₂ : k₂ = c * k₁ := by simp [c, mul_assoc, inv_mul_cancel₀ hk₁]
    have hb₂ : b₂ = c * b₁ := by
      have hm : k₁ * (b₂ - c * b₁) = 0 := by
        calc k₁ * (b₂ - c * b₁) = -(b₁ * (c * k₁) - k₁ * b₂) := by ring
          _ = -(b₁ * k₂ - k₁ * b₂) := by rw [← hk₂]
          _ = 0 := by rw [hdet, neg_zero]
      have hsub := (mul_eq_zero.mp hm).resolve_left hk₁
      linear_combination hsub
    rcases zmod3_cases c with hc | hc | hc
    · rw [hc, zero_mul] at hb₂ hk₂
      rcases h2 with h | h
      · exact absurd hb₂ h
      · exact absurd hk₂ h
    · left; rw [hc, one_mul] at hb₂ hk₂; exact ⟨hb₂, hk₂⟩
    · right; rw [hc, neg_one_mul] at hb₂ hk₂; exact ⟨hb₂, hk₂⟩

/-- Step 2: If `[g, h] ≠ 1`, then any two nontrivial elements in `C_G(g, h)` are equal or inverses. -/
private lemma eq_or_eq_inv_of_centralizer_noncomm {g h u w : G}
    (hgh : comm g h ≠ 1)
    (hu : u ≠ 1) (hw : w ≠ 1)
    (hgu : comm g u = 1) (hhu : comm h u = 1)
    (hgw : comm g w = 1) (hhw : comm h w = 1) : w = u ∨ w = u⁻¹ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hu_sa : sC u = 1 ∧ aC u = 0 := by
    by_contra hnot
    have hdisj : sC u ≠ 1 ∨ aC u ≠ 0 := by tauto
    exact hgh (centralizer_abelian hdisj (comm_symm_eq_one hgu) (comm_symm_eq_one hhu))
  have hw_sa : sC w = 1 ∧ aC w = 0 := by
    by_contra hnot
    have hdisj : sC w ≠ 1 ∨ aC w ≠ 0 := by tauto
    exact hgh (centralizer_abelian hdisj (comm_symm_eq_one hgw) (comm_symm_eq_one hhw))
  have hcoeff : (sC g ≠ 1 ∨ aC g ≠ 0) ∨ (sC h ≠ 1 ∨ aC h ≠ 0) := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨⟨hsg, hag⟩, ⟨hsh, hah⟩⟩
    apply hgh
    rw [comm_eq_one_iff, aC_comm, bC_comm, hsg, hag, hsh, hah]
    constructor <;> ring
  have hlin : ∀ x : G, (sC x ≠ 1 ∨ aC x ≠ 0) → comm x u = 1 → comm x w = 1 →
      w = u ∨ w = u⁻¹ := by
    intro x hx hxu hxw
    rw [comm_eq_one_iff] at hxu hxw
    have hbu := hxu.2
    have hbw := hxw.2
    rw [bC_comm, hu_sa.1, hu_sa.2] at hbu
    rw [bC_comm, hw_sa.1, hw_sa.2] at hbw
    have eq_u : kC u * aC x + (1 - sC x) * bC u = 0 := by linear_combination -hbu
    have eq_w : kC w * aC x + (1 - sC x) * bC w = 0 := by linear_combination -hbw
    have hdet : bC u * kC w - kC u * bC w = 0 := by
      rcases hx with hsx | hax
      · have h1msx : (1 : K) - sC x ≠ 0 := by
          intro h0; exact hsx (by linear_combination -h0)
        have hmul : (1 - sC x) * (bC u * kC w - kC u * bC w) = 0 := by
          linear_combination kC w * eq_u - kC u * eq_w
        exact (mul_eq_zero.mp hmul).resolve_left h1msx
      · have hmul : aC x * (bC u * kC w - kC u * bC w) = 0 := by
          linear_combination bC u * eq_w - bC w * eq_u
        exact (mul_eq_zero.mp hmul).resolve_left hax
    have hu_nz : bC u ≠ 0 ∨ kC u ≠ 0 := by
      by_contra h0; push Not at h0
      exact hu (ext_coords hu_sa.2 h0.1 hu_sa.1 h0.2)
    have hw_nz : bC w ≠ 0 ∨ kC w ≠ 0 := by
      by_contra h0; push Not at h0
      exact hw (ext_coords hw_sa.2 h0.1 hw_sa.1 h0.2)
    rcases zmod3_collinear hu_nz hw_nz hdet with ⟨hb, hk⟩ | ⟨hb, hk⟩
    · left
      exact ext_coords (hw_sa.2.trans hu_sa.2.symm) hb (hw_sa.1.trans hu_sa.1.symm) hk
    · right
      apply ext_coords
      · rw [aC_inv, hu_sa.2, hw_sa.2]; ring
      · rw [bC_inv, hu_sa.1, hu_sa.2, hb]; ring
      · rw [sC_inv, hu_sa.1, hw_sa.1]
      · rw [kC_inv, hk]
  rcases hcoeff with hg | hh
  · exact hlin g hg hgu hgw
  · exact hlin h hh hhu hhw

/-- Step 3: The six block-1 relations with `z ≠ 1` force `[r11, t11] ≠ 1`. -/
private lemma comm_r11_t11_ne_one {r11 t11 r21 t21 z : G}
    (hz : z ≠ 1)
    (hr1 : comm r11 r21 = 1)
    (hr2 : comm r11 t21 = z⁻¹)
    (hr3 : comm r11 z = comm r21⁻¹ z)
    (hr4 : comm t11 r21 = t21⁻¹ * z * t21)
    (hr5 : comm t11 t21 = comm t21⁻¹ z)
    (hr6 : comm t11 z = comm t21⁻¹ z) : comm r11 t11 ≠ 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro hcomm
  have hz_eq : z = (comm r11 t21)⁻¹ := by rw [hr2, inv_inv]
  have hsz : sC z = 1 := by rw [hz_eq, sC_inv, sC_comm]
  have hkz : kC z = 0 := by rw [hz_eq, kC_inv, kC_comm]; ring
  have ht11_r21_ne : comm t11 r21 ≠ 1 := by
    intro h1
    rw [hr4] at h1
    apply hz
    calc z = t21 * (t21⁻¹ * z * t21) * t21⁻¹ := by group
      _ = t21 * 1 * t21⁻¹ := by rw [h1]
      _ = 1 := by group
  have hr11_sa : sC r11 = 1 ∧ aC r11 = 0 := by
    by_contra hnot
    have hdisj : sC r11 ≠ 1 ∨ aC r11 ≠ 0 := by tauto
    exact ht11_r21_ne (centralizer_abelian hdisj hcomm hr1)
  have haz : aC z = 0 := by
    have h1 := congrArg aC hr2
    rw [aC_comm, hr11_sa.1, hr11_sa.2, aC_inv, hsz] at h1
    linear_combination h1
  have hbz : bC z ≠ 0 := by
    intro h0
    exact hz (ext_coords haz h0 hsz hkz)
  have hb_comm_z : ∀ g : G, bC (comm g z) = (sC g - 1) * bC z := by
    intro g
    rw [bC_comm, hsz, hkz, haz]
    ring
  have ha_comm_z : ∀ g : G, aC (comm g z) = 0 := by
    intro g
    rw [aC_comm, hsz, haz]
    ring
  have hsr21 : sC r21 = 1 := by
    have h := congrArg bC hr3
    rw [hb_comm_z, hb_comm_z, hr11_sa.1, sC_inv] at h
    have hmul : (sC r21 - 1) * bC z = 0 := by linear_combination -h
    have hsub : sC r21 - 1 = 0 := (mul_eq_zero.mp hmul).resolve_right hbz
    linear_combination hsub
  have hst_eq : sC t11 = sC t21 := by
    have h := congrArg bC hr6
    rw [hb_comm_z, hb_comm_z, sC_inv] at h
    have hmul : (sC t11 - sC t21) * bC z = 0 := by linear_combination h
    have hsub : sC t11 - sC t21 = 0 := (mul_eq_zero.mp hmul).resolve_right hbz
    linear_combination hsub
  rcases sC_eq_one_or_neg_one t21 with hst1 | hst2
  · have hst11 : sC t11 = 1 := hst_eq.trans hst1
    have hkr11 : kC r11 ≠ 0 := by
      have h := congrArg bC hr2
      rw [bC_comm, hr11_sa.1, hr11_sa.2, hst1, bC_inv, hsz, hkz, haz] at h
      intro hk0
      rw [hk0] at h
      exact hbz (by linear_combination h)
    have har21 : aC r21 = 0 := by
      have h := congrArg bC hr1
      rw [bC_comm, hr11_sa.1, hr11_sa.2, hsr21, bC_one] at h
      have hmul : kC r11 * aC r21 = 0 := by linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left hkr11
    have hat11 : aC t11 = 0 := by
      have h := congrArg bC hcomm
      rw [bC_comm, hr11_sa.1, hr11_sa.2, hst11, bC_one] at h
      have hmul : kC r11 * aC t11 = 0 := by linear_combination h
      exact (mul_eq_zero.mp hmul).resolve_left hkr11
    apply ht11_r21_ne
    rw [comm_eq_one_iff, aC_comm, bC_comm, hst11, hsr21, hat11, har21]
    constructor <;> ring
  · have hst11 : sC t11 = -1 := hst_eq.trans hst2
    have hat_eq : aC t11 = aC t21 := by
      have h := congrArg aC hr5
      rw [aC_comm, ha_comm_z, hst11, hst2, one_sub_neg_one] at h
      linear_combination -h
    have h1 := congrArg bC hcomm
    rw [bC_comm, hr11_sa.1, hr11_sa.2, hst11, bC_one] at h1
    have h2 := congrArg bC hr2
    rw [bC_comm, hr11_sa.1, hr11_sa.2, hst2, bC_inv, hsz, hkz, haz] at h2
    rw [hat_eq] at h1
    exact hbz (by linear_combination h2 - h1)

end OMA.P_mo_479127

theorem OMA.solution : type_of% @OMA.S_mo_479127.main := by
  intro r11 t11 r12 t12 r21 t21 r22 t22 z
    _ _ _ _ _ _ hr22 ht22 hz hrel
  rcases hrel with
    ⟨h1, h2, h3, h4, h5, h6, _, h8, _, _, h11, h12, h13, h14, h15, _, _, _, _, _⟩
  have hne : OMA.S_mo_479127.comm r11 t11 ≠ 1 :=
    OMA.P_mo_479127.comm_r11_t11_ne_one hz h2 h4 h5 h12 h14 h15
  have hrel22 : t22 = r22 ∨ t22 = r22⁻¹ :=
    OMA.P_mo_479127.eq_or_eq_inv_of_centralizer_noncomm hne hr22 ht22 h1 h11 h3 h13
  have hcomm12 : OMA.S_mo_479127.comm r12 t22 = 1 := by
    rcases hrel22 with rfl | rfl
    · exact h6
    · exact OMA.P_mo_479127.comm_inv_right_eq_one h6
  rw [h8] at hcomm12
  exact hz (inv_eq_one.mp hcomm12)
