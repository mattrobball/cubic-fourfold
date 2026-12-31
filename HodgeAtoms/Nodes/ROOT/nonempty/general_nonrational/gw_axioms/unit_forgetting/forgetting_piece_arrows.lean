module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_etale_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_flat_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.Concepts.relative_obstruction_etale_restriction
import HodgeAtoms.Nodes.Concepts.relative_obstruction_pullback_resolution_termwise
import HodgeAtoms.Nodes.Concepts.relative_obstruction_square_comparison
import HodgeAtoms.Nodes.Concepts.relative_obstruction_square_comparison_new

public noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Piece-level relative perfect obstruction theories over `C` and `B'` sharing the termwise
pulled-back resolution of a piece obstruction theory `PI`, together with rank preservation, flat
and étale base-change compatibilities, and pullback records from the global theories `E` and
`N_glob`. -/
@[blueprint "forgetting_piece_arrows"]
theorem forgettingPieceArrows
    {M M' P P' B C B' : StackInGroupoids.{u}}
    {hM : IsDeligneMumford M} {hM' : IsDeligneMumford M'}
    {hP : IsDeligneMumford P} {hP' : IsDeligneMumford P'}
    {hB : IsAlgebraicStack B} {hC : IsAlgebraicStack C} {hB' : IsAlgebraicStack B'}
    {p : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor}
    {d : M'.toSchPseudofunctor ⟶ C.toSchPseudofunctor}
    {p' : M'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor}
    (O : RelativePerfectObstructionTheory p hM hB)
    (E : RelativePerfectObstructionTheory d hM' hC)
    (N_glob : RelativePerfectObstructionTheory p' hM' hB')
    (g : M'.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (j : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (j' : P'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor)
    (u : P'.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
    (π : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (i : C.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
    (e : (g ≫ p : M'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ d ≫ π)
    (e' : ((𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor) ≫ p' :
      M'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅ d ≫ i)
    (δ : (u ≫ j : P'.toSchPseudofunctor ⟶ M.toSchPseudofunctor) ≅ j' ≫ g)
    (hj' : IsRepresentableWith (HoldsViaSome @Etale) j')
    (PI : RelativePerfectObstructionTheory (j ≫ p) hP hB)
    (hOE : O.IsBaseChangeCompatible E g π e)
    (hNE : N_glob.IsBaseChangeCompatible E
      (𝟙 M'.toSchPseudofunctor : M'.toSchPseudofunctor ⟶ M'.toSchPseudofunctor) i e')
    (hPullO : O.Pullback PI j
      (𝟙 B.toSchPseudofunctor : B.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
      (ρ_ (j ≫ p)).symm) :
    let F := Sheaf.modulePullback (structureSheafCommRing P.toSchPseudofunctor)
      (structureSheafCommRing P'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism u hP hP')
    letI : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso
      (structureSheafCommRing P.toSchPseudofunctor)
      (structureSheafCommRing P'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism u hP hP')).choose
    ∃ (potC : RelativePerfectObstructionTheory (j' ≫ d) hP' hC)
      (potN : RelativePerfectObstructionTheory (j' ≫ p') hP' hB'),
      potC.resolution = potN.resolution ∧
      Nonempty ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj PI.resolution ≅
        potC.resolution) ∧
      (∀ r₁ r₀ : ℕ, PI.HasRanks r₁ r₀ → potC.HasRanks r₁ r₀ ∧ potN.HasRanks r₁ r₀) ∧
      PI.IsBaseChangeCompatible potC u π (pieceSquareCell p d g j j' u π e δ) ∧
      potN.IsBaseChangeCompatible potC
        (𝟙 P'.toSchPseudofunctor : P'.toSchPseudofunctor ⟶ P'.toSchPseudofunctor) i
        (pieceEtaleCell p' d j' i e') ∧
      Nonempty (E.Pullback potC j'
        (𝟙 C.toSchPseudofunctor : C.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
        (ρ_ (j' ≫ d)).symm) ∧
      Nonempty (N_glob.Pullback potN j'
        (𝟙 B'.toSchPseudofunctor : B'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
        (ρ_ (j' ≫ p')).symm) := by
  obtain ⟨b, hb⟩ := hOE
  obtain ⟨z, hz⟩ := hNE
  obtain ⟨R, hR_ge, hR_le, hR_f1, hR_f0, eTerm, c, _hc_eq, hR_ranks⟩ :=
    PI.exists_pulledBackResolution_termwise (hX' := hP') u
  let m := dmDerivedPullbackSquareComparison hM hM' hP hP' g j j' u δ b hPullO.comparison c
  let l := dmDerivedPullbackSquareComparisonNew hM hM' hP hP' g j j' u δ b hPullO.comparison c z
  obtain ⟨potC, hCR, hCranks, pullE, hcompE⟩ :=
    E.exists_etaleRestrictionResolution j' hj' R hR_ge hR_le hR_f1 hR_f0 m
  obtain ⟨potN, hNR, hNranks, pullN, hcompN⟩ :=
    N_glob.exists_etaleRestrictionResolution j' hj' R hR_ge hR_le hR_f1 hR_f0 l
  have hFlat : PI.IsBaseChangeCompatible potC u π (pieceSquareCell p d g j j' u π e δ) :=
    O.isBaseChangeCompatible_etaleRestriction E g j j' u π e δ PI potC R hCR
      b hb hPullO.comparison hPullO.commutes c pullE hcompE
  have hEtale : potN.IsBaseChangeCompatible potC
      (𝟙 P'.toSchPseudofunctor : P'.toSchPseudofunctor ⟶ P'.toSchPseudofunctor) i
      (pieceEtaleCell p' d j' i e') :=
    N_glob.isBaseChangeCompatible_etaleRestriction_etale E j' i e' potC potN R hCR hNR
      z hz m l (dmDerivedPullbackSquareComparisonNew_hom hM hM' hP hP' g j j' u δ
        b hPullO.comparison c z) pullE hcompE pullN hcompN
  refine ⟨potC, potN, hCR.trans hNR.symm, ⟨eTerm ≪≫ eqToIso hCR.symm⟩, ?_, hFlat, hEtale,
    ⟨pullE⟩, ⟨pullN⟩⟩
  intro r₁ r₀ hPI
  have hr := hR_ranks r₁ r₀ hPI
  exact ⟨(hCranks r₁ r₀).1 hr, (hNranks r₁ r₀).1 hr⟩

end HodgeAtoms.Stack
