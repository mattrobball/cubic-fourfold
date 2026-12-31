module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_flat_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.Concepts.relative_obstruction_etale_restriction
import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution_termwise
import HodgeAtoms.Nodes.Concepts.relative_obstruction_square_comparison

public noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory


/-- Restrict one compatible pair of obstruction arrows to a piece and its
étale inverse image, preserving the ranks of the chosen resolution. -/
theorem relabelPieceArrow
    {M M' P P' B C : StackInGroupoids.{u}}
    {hM : IsDeligneMumford M} {hM' : IsDeligneMumford M'}
    {hP : IsDeligneMumford P} {hP' : IsDeligneMumford P'}
    {hB : IsAlgebraicStack B} {hC : IsAlgebraicStack C}
    {p : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {d : M'.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    (O : RelativePerfectObstructionTheory p hM hB)
    (E : RelativePerfectObstructionTheory d hM' hC)
    (g : M'.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (j : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (j' : P'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor)
    (u : P'.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (π : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (e : (g ≫ p : M'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ d ≫ π)
    (δ : (u ≫ j : P'.toSchPseudofunctor ⟶ M.toSchPseudofunctor) ≅ j' ≫ g)
    (hj' : IsRepresentableWith (HoldsViaSome @Etale) j')
    (PI : RelativePerfectObstructionTheory (j ≫ p) hP hB)
    (hOE : O.IsBaseChangeCompatible E g π e)
    (hPullO : O.Pullback PI j
      (𝟙 B.toSchPseudofunctor : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      (ρ_ (j ≫ p)).symm) :
    ∃ (potC : RelativePerfectObstructionTheory (j' ≫ d) hP' hC),
      (∀ r₁ r₀ : ℕ, PI.HasRanks r₁ r₀ → potC.HasRanks r₁ r₀) ∧
      PI.IsBaseChangeCompatible potC u π (pieceSquareCell p d g j j' u π e δ) ∧
      Nonempty (E.Pullback potC j'
        (𝟙 C.toSchPseudofunctor : C.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
        (ρ_ (j' ≫ d)).symm) := by
  obtain ⟨b, hb⟩ := hOE
  obtain ⟨R, hR_ge, hR_le, hR_f1, hR_f0, _eTerm, c, _hc_eq, hR_ranks⟩ :=
    PI.exists_pulledBackResolution_termwise (hX' := hP') u
  let m := dmDerivedPullbackSquareComparison hM hM' hP hP' g j j' u δ b hPullO.comparison c
  obtain ⟨potC, hCR, hCranks, pullE, hcompE⟩ :=
    E.exists_etaleRestrictionResolution j' hj' R hR_ge hR_le hR_f1 hR_f0 m
  have hFlat : PI.IsBaseChangeCompatible potC u π (pieceSquareCell p d g j j' u π e δ) :=
    O.isBaseChangeCompatible_etaleRestriction E g j j' u π e δ PI potC R hCR
      b hb hPullO.comparison hPullO.commutes c pullE hcompE
  exact ⟨potC, fun r₁ r₀ hr => (hCranks r₁ r₀).1 (hR_ranks r₁ r₀ hr), hFlat, ⟨pullE⟩⟩

end HodgeAtoms.Stack
