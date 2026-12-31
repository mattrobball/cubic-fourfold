module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_target_positive_piece
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import TauCeti.LinearAlgebra.Graded.LinearMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.column_homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.matrix_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_exponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.all_orders_pairing.enumeration_sign

public section

open scoped DirectSum

namespace HodgeAtoms

open HodgeAtoms.BlowupCoefficientRings

set_option autoImplicit false

local notation "Idx[" d "]" => (({a // Even (d a)} →₀ ℕ) × Finset {a // Odd (d a)})

/-- An endomorphism of a free module over a graded ring is homogeneous of degree zero for two
shifted gradings if each entry of its matrix has the difference of the two shifts as degree. -/
theorem end_isHomogeneous_of_entries {R K Γ : Type} [Ring R] [Fintype K] [DecidableEq K]
    [AddCommGroup Γ] [DecidableEq Γ] (grading : Γ → Submodule ℤ R) [GradedRing grading]
    (δ₁ δ₂ : K → Γ) {g₁ g₂ : Γ → AddSubgroup (K → R)}
    (h₁ : ∀ w f, f ∈ g₁ w ↔ ∀ i, f i ∈ grading (w - δ₁ i))
    (h₂ : ∀ w f, f ∈ g₂ w ↔ ∀ i, f i ∈ grading (w - δ₂ i)) (B : Module.End R (K → R))
    (hB : ∀ i j, B (Pi.basisFun R K j) i ∈ grading (δ₁ j - δ₂ i)) :
    LinearMap.IsHomogeneous B g₁ g₂ 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro w f hf
  rw [add_zero, h₂]
  intro i
  rw [end_apply_eq_sum]
  refine sum_mem fun j _ => ?_
  have h := SetLike.GradedMul.mul_mem ((h₁ w f).1 hf j) (hB i j)
  rwa [sub_add_sub_cancel] at h

/-- The weight of a bulk monomial, computed on the enumerated variables, and its parity. -/
theorem enumerated_bulk_weight {J : Type} [LinearOrder J] {d : {a : ℕ // 0 < a} → ℕ}
    (e : {a : ℕ // 0 < a} ≃ J) (θ : J → ℤ) (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ) (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1) (ν : Idx[d]) :
    (E ν).sum (fun j m => (m : ℤ) * θ j) =
        ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) + ∑ n ∈ ν.2, (2 - (d n.val : ℤ)) ∧
      ((ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
        ∑ n ∈ ν.2, (2 - (d n.val : ℤ)) : ℤ) : ZMod 2) = ((ν.2.card : ℕ) : ZMod 2) := by
  have h0 : (E ν).sum (fun j m => (m : ℤ) * θ j) =
      ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) + ∑ n ∈ ν.2, (2 - (d n.val : ℤ)) := by
    have h := enumerationExponent_sum d e θ ν
    simp only [nsmul_eq_mul, hθ] at h
    rw [hE]
    exact h
  refine ⟨h0, ?_⟩
  have h1 := even_enumerationExponent_weight_sub_card d e θ (fun n => by
    rw [hθ, Int.odd_sub]
    simp [Int.odd_iff]) ν
  rw [← hE, h0] at h1
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h1.two_dvd
  rw [Int.cast_sub, sub_eq_zero] at h2
  rw [h2, Int.cast_natCast]

/-- The Koszul sign of a tuple is not zero. -/
theorem bulkKoszulSign_ne_zero {J : Type*} [LinearOrder J] (w : J → ℤ) {m : ℕ} (x : Fin m → J) :
    bulkKoszulSign w x ≠ 0 := by
  rw [bulkKoszulSign.eq_def]
  exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)

/-- The matrix of the completed blowup projection is homogeneous of degree zero. Its columns are
the coefficients of the projection after the substitution of the chamber variables. -/
theorem chamber_matrix_homogeneous {M L J FT IX IZ : Type} [TopologicalSpace FT] [LinearOrder J]
    [Fintype IX] [Fintype IZ]
    [DecidableEq IX] [DecidableEq IZ] {r : ℕ} {d : {a : ℕ // 0 < a} → ℕ}
    {𝓡 : Type} [Ring 𝓡]
    (cf : ℕ → ℤ → M → Idx[d] → 𝓡 → ℂ)
    (degM : M → ℤ)
    (du : ℤ)
    (grading : ℤ × ZMod 2 → Submodule ℤ 𝓡)
    [GradedRing grading]
    (hgr : ∀ w x, x ∈ grading w ↔ ∀ β (ν : Idx[d]) z k, cf z k β ν x ≠ 0 →
        degM β + (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
          ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) + 2 * (z : ℤ) + k * du = w.1 ∧
        ((ν.2.card : ℕ) : ZMod 2) = w.2)
    (hdegM : ∀ β, Even (degM β))
    (val : M → L)
    (e : {a : ℕ // 0 < a} ≃ J)
    (θ : J → ℤ)
    (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ)
    (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (sgn : Idx[d] → ℤ)
    (hsgn : ∀ ν, sgn ν ≠ 0)
    {Ct : Set L}
    {chamber : L × ℤ → Prop}
    (hchamber : ∀ l, chamber l ↔ l.1 ∈ Ct ∧ l.2 = 0)
    (chamberDegree : L × ℤ → ℤ)
    (sub : L → L × ℤ)
    (hsub : Function.Injective sub)
    (hweight : ∀ x β k, sub x = (val β, k) → chamberDegree (x, 0) = degM β + k * du)
    (heven : ∀ x, Even (chamberDegree (x, 0)))
    (bT : IX ⊕ (Fin (r - 1) × IZ) → OrdinaryCohomologyRing FT ℂ)
    (degT : IX ⊕ (Fin (r - 1) × IZ) → ℕ)
    (hbT : ∀ i, ∃ α, bT i = DirectSum.of _ (degT i) α)
    (hliT : LinearIndependent ℂ bT)
    (par : IX ⊕ (Fin (r - 1) × IZ) → ZMod 2)
    (hparT : ∀ i, par i = ((degT i : ℤ) : ZMod 2))
    (vT : ∀ i, fourierTargetPositivePiece FT L J chamber chamberDegree θ (degT i : ℤ))
    (b : Module.Basis (IX ⊕ (Fin (r - 1) × IZ)) 𝓡 (IX ⊕ (Fin (r - 1) × IZ) → 𝓡))
    (hb : b = Pi.basisFun 𝓡 _)
    (A : Module.End 𝓡 (IX ⊕ (Fin (r - 1) × IZ) → 𝓡))
    {gT : ℤ × ZMod 2 → AddSubgroup (IX ⊕ (Fin (r - 1) × IZ) → 𝓡)}
    (hgT : ∀ w f, f ∈ gT w ↔ ∀ i, f i ∈ grading (w.1 - (degT i : ℤ), w.2 - par i))
    (hT : ∀ i, ∀ a : L × ℤ → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing FT ℂ),
      FourierCoefficientReindex (fun l : L × ℤ => sub l.1) (vT i).val a →
      ∀ β ν z k, (a (val β, k) (E ν)).coeff z =
        sgn ν • ∑ j, (cf z k β ν (A (b i) j)) • bT j) :
    LinearMap.IsHomogeneous A gT gT 0 := by
  subst hb
  have hwt := enumerated_bulk_weight e θ hθ E hE
  refine end_isHomogeneous_of_entries grading (fun i => ((degT i : ℤ), par i))
    (fun i => ((degT i : ℤ), par i)) hgT hgT A fun i j => ?_
  have h := chamber_column_entry_mem_grading hchamber (vT j).2 grading
    (fun β ν z k => cf z k β ν) degM _ (fun ν => ((ν.2.card : ℕ) : ZMod 2)) du hgr hdegM
    (fun ν => (hwt ν).2) E (fun ν => (hwt ν).1) bT hliT degT hbT sgn hsgn sub hsub val hweight
    heven (fun i => A (Pi.basisFun 𝓡 _ j) i) (hT j) i
  rw [Int.cast_sub, ← hparT, ← hparT] at h
  exact h

/-- The matrix of the completed projections to the base and to the centers is homogeneous of degree
zero. The degree of a center row is raised by `r`. -/
theorem projection_matrix_homogeneous {M L J FX FC IX IZ : Type} [TopologicalSpace FX]
    [TopologicalSpace FC] [LinearOrder J] [Fintype IX] [Fintype IZ]
    [DecidableEq IX] [DecidableEq IZ] {r : ℕ} {d : {a : ℕ // 0 < a} → ℕ}
    {𝓡 : Type} [Ring 𝓡]
    (cf : ℕ → ℤ → M → Idx[d] → 𝓡 → ℂ)
    (degM : M → ℤ)
    (du : ℤ)
    (grading : ℤ × ZMod 2 → Submodule ℤ 𝓡)
    [GradedRing grading]
    (hgr : ∀ w x, x ∈ grading w ↔ ∀ β (ν : Idx[d]) z k, cf z k β ν x ≠ 0 →
        degM β + (ν.1.sum (fun n m => (m : ℤ) * (2 - (d n.val : ℤ))) +
          ∑ n ∈ ν.2, (2 - (d n.val : ℤ))) + 2 * (z : ℤ) + k * du = w.1 ∧
        ((ν.2.card : ℕ) : ZMod 2) = w.2)
    (hdegM : ∀ β, Even (degM β))
    (val : M → L)
    (e : {a : ℕ // 0 < a} ≃ J)
    (θ : J → ℤ)
    (hθ : ∀ n, θ (e n) = 2 - (d n : ℤ))
    (E : Idx[d] → J →₀ ℕ)
    (hE : ∀ ν, E ν = ν.1.sum (fun n m => Finsupp.single (e n.val) m) +
      ∑ n ∈ ν.2, Finsupp.single (e n.val) 1)
    (sgn : Idx[d] → ℤ)
    (hsgn : ∀ ν, sgn ν ≠ 0)
    (allowed : L × ℤ → Prop)
    (deg : L × ℤ → ℤ)
    (hdeg : ∀ β k, deg (val β, k) = degM β + k * du)
    (degT : IX ⊕ (Fin (r - 1) × IZ) → ℕ)
    (bX : IX → OrdinaryCohomologyRing FX ℂ)
    (degX : IX → ℕ)
    (hbX : ∀ i, ∃ α, bX i = DirectSum.of _ (degX i) α)
    (hliX : LinearIndependent ℂ bX)
    (bZ : IZ → OrdinaryCohomologyRing FC ℂ)
    (degZ : IZ → ℕ)
    (hbZ : ∀ i, ∃ α, bZ i = DirectSum.of _ (degZ i) α)
    (hliZ : LinearIndependent ℂ bZ)
    (par : IX ⊕ (Fin (r - 1) × IZ) → ZMod 2)
    (hparT : ∀ i, par i = ((degT i : ℤ) : ZMod 2))
    (hparX : ∀ i, par (.inl i) = ((degX i : ℤ) : ZMod 2))
    (hparZ : ∀ c i, par (.inr (c, i)) = ((degZ i : ℤ) : ZMod 2))
    (degB : IX ⊕ (Fin (r - 1) × IZ) → ℤ)
    (hdX : ∀ i, degB (.inl i) = degX i)
    (hdZ : ∀ c i, degB (.inr (c, i)) = degZ i + (r : ℤ))
    (vX : ∀ i, fourierTargetPositivePiece FX L J allowed deg θ (degT i : ℤ))
    (vZ : ∀ (_ : Fin (r - 1)) i, fourierTargetPositivePiece FC L J allowed deg θ ((degT i : ℤ) - r))
    (hevX : ∀ i l k m, (vX i).val (l, k) m ≠ 0 → Even (k * du))
    (hevZ : ∀ c i l k m, (vZ c i).val (l, k) m ≠ 0 → Even (k * du + r))
    (b : Module.Basis (IX ⊕ (Fin (r - 1) × IZ)) 𝓡 (IX ⊕ (Fin (r - 1) × IZ) → 𝓡))
    (hb : b = Pi.basisFun 𝓡 _)
    (Φ : Module.End 𝓡 (IX ⊕ (Fin (r - 1) × IZ) → 𝓡))
    {gT gB : ℤ × ZMod 2 → AddSubgroup (IX ⊕ (Fin (r - 1) × IZ) → 𝓡)}
    (hgT : ∀ w f, f ∈ gT w ↔ ∀ i, f i ∈ grading (w.1 - (degT i : ℤ), w.2 - par i))
    (hgB : ∀ w f, f ∈ gB w ↔ ∀ i, f i ∈ grading (w.1 - degB i, w.2 - par i))
    (hX : ∀ i β ν z k, ((vX i).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, (cf z k β ν (Φ (b i) (.inl j))) • bX j)
    (hZ : ∀ i c β ν z k, ((vZ c i).val (val β, k) (E ν)).coeff z =
      sgn ν • ∑ j, (cf z k β ν (Φ (b i) (.inr (c, j)))) • bZ j) :
    LinearMap.IsHomogeneous Φ gT gB 0 := by
  subst hb
  have hwt := enumerated_bulk_weight e θ hθ E hE
  have hr2 : ((r : ℤ) : ZMod 2) + ((r : ℤ) : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
  refine end_isHomogeneous_of_entries grading (fun i => ((degT i : ℤ), par i))
    (fun i => (degB i, par i)) hgT hgB Φ fun i j => ?_
  have hzero : ∀ {H N : Type} [AddCommGroup H] [Module ℂ H] [Fintype N] (b : N → H)
      (_ : LinearIndependent ℂ b) (c : N → ℂ) (s : ℤ) (_ : s ≠ 0) (y : H),
      y = s • ∑ i, c i • b i → (∃ i, c i ≠ 0) → y ≠ 0 := by
    intro H N _ _ _ b hb c s hs y hy ⟨i, hi⟩ h0
    exact hi (Fintype.linearIndependent_iff.1 hb c
      ((smul_eq_zero.1 ((Int.cast_smul_eq_zsmul ℂ s _).trans (hy.symm.trans h0))).resolve_left
        (Int.cast_ne_zero.2 hs)) i)
  rcases i with i | ⟨c, i⟩
  · have h := column_entry_mem_grading (vX j).2 grading
      (fun β ν z k => cf z k β ν) degM _ (fun ν => ((ν.2.card : ℕ) : ZMod 2)) du hgr hdegM
      (fun ν => (hwt ν).2) E (fun ν => (hwt ν).1) bX hliX degX hbX sgn hsgn 0
      (fun i => Φ (Pi.basisFun 𝓡 _ j) (.inl i))
      (fun β ν z k hne => ⟨(val β, k), hdeg β k, ?_, hX j β ν z k⟩) i
    · rw [Int.cast_sub, ← hparT, ← hparX i, sub_zero] at h
      change _ ∈ grading ((degT j : ℤ) - degB (.inl i), par j - par (.inl i))
      rw [hdX]
      exact h
    · refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (hevX j (val β) k (E ν) fun h0 => ?_).two_dvd
      exact hzero bX hliX _ (sgn ν) (hsgn ν) _ (hX j β ν z k) hne
        (by rw [h0, Polynomial.coeff_zero])
  · have h := column_entry_mem_grading (vZ c j).2 grading
      (fun β ν z k => cf z k β ν) degM _ (fun ν => ((ν.2.card : ℕ) : ZMod 2)) du hgr hdegM
      (fun ν => (hwt ν).2) E (fun ν => (hwt ν).1) bZ hliZ degZ hbZ sgn hsgn ((r : ℤ) : ZMod 2)
      (fun i => Φ (Pi.basisFun 𝓡 _ j) (.inr (c, i)))
      (fun β ν z k hne => ⟨(val β, k), hdeg β k, ?_, hZ j c β ν z k⟩) i
    · have h1 : (((degT j : ℤ) - r - degZ i : ℤ) : ZMod 2) - ((r : ℤ) : ZMod 2) =
          par j - par (.inr (c, i)) := by
        rw [Int.cast_sub, Int.cast_sub, ← hparT, ← hparZ c i]
        linear_combination -hr2
      have h2 : (degT j : ℤ) - degB (.inr (c, i)) = (degT j : ℤ) - r - degZ i := by
        rw [hdZ]
        ring
      change _ ∈ grading ((degT j : ℤ) - degB (.inr (c, i)), par j - par (.inr (c, i)))
      rw [h2, ← h1]
      exact h
    · have h3 := hevZ c j (val β) k (E ν) fun h0 =>
        hzero bZ hliZ _ (sgn ν) (hsgn ν) _ (hZ j c β ν z k) hne
          (by rw [h0, Polynomial.coeff_zero])
      have h4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 h3.two_dvd
      rw [Int.cast_add] at h4
      linear_combination h4 - hr2

end HodgeAtoms
