module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.Concepts.dm_stack_derived_pullback_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Restricting a globally presented relative perfect obstruction theory along a representable
étale morphism, with a prescribed two-term complex in degrees `-1` and `0` and a prescribed
isomorphism in the derived category from the pulled-back resolution. -/
@[blueprint "relative_obstruction_etale_restriction"]
theorem RelativePerfectObstructionTheory.exists_etaleRestrictionResolution
    {X C M : StackInGroupoids.{u}}
    {d : StackInGroupoids.Hom X C}
    {hX : IsDeligneMumford X} {hM : IsDeligneMumford M}
    {hC : IsAlgebraicStack C}
    (E : RelativePerfectObstructionTheory d hX hC)
    (j : StackInGroupoids.Hom M X)
    (hj : IsRepresentableWith (HoldsViaSome @Etale) j)
    (R : CochainComplex (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing M.toSchPseudofunctor))) ℤ)
    (hR_ge : R.IsStrictlyGE (-1))
    (hR_le : R.IsStrictlyLE 0)
    (hR_f1 : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing M.toSchPseudofunctor))
      (R.X (-1)))
    (hR_f0 : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing M.toSchPseudofunctor))
      (R.X 0))
    (m : (dmStackDerivedPullback j hX hM).obj (DerivedCategory.Q.obj E.resolution) ≅
      DerivedCategory.Q.obj R) :
    ∃ (P : RelativePerfectObstructionTheory (j.vcomp d) hM hC),
      P.resolution = R ∧
      (∀ r₁ r₀ : ℕ,
        (EtaleModuleHasRank
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison M).inv).obj (R.X (-1))) r₁ ∧
          EtaleModuleHasRank
            ((SheafOfModules.restrictScalars.{u + 1}
              (structureSheafComparison M).inv).obj (R.X 0)) r₀) ↔
        P.HasRanks r₁ r₀) ∧
      ∃ pull : E.Pullback P j
          (𝟙 C.toSchPseudofunctor : StackInGroupoids.Hom C C)
          (@Bicategory.rightUnitor SchPseudofunctor.{u} _
            M.toSchPseudofunctor C.toSchPseudofunctor (j.vcomp d)).symm,
        HEq pull.comparison m := by
  obtain ⟨a⟩ := hC.nonempty_smoothAtlas
  let A : RelativeDmCotangentPresentation (j.vcomp d) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas (f := j.vcomp d) hM hC a
  let sq := (@Bicategory.rightUnitor SchPseudofunctor.{u} _
    M.toSchPseudofunctor C.toSchPseudofunctor (j.vcomp d)).symm
  let descent := RelativeDmCotangentDescent hX hM hC hC d (j.vcomp d) j
    (𝟙 C.toSchPseudofunctor : StackInGroupoids.Hom C C) sq E.presentation A
  have hDescentIso : IsIso descent.val :=
    relativeDmCotangent_etale_isIso hX hM hC d j hj E.presentation A
  have hEmap :
      IsIso ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing M.toSchPseudofunctor))) 0).map
        ((dmStackDerivedPullback j hX hM).map E.morphism)) ∧
      Epi ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing M.toSchPseudofunctor))) (-1)).map
        ((dmStackDerivedPullback j hX hM).map E.morphism)) := by
    refine HodgeAtoms.dmStackDerivedPullback_homology_iso_epi j hX hM E.morphism ?_ ?_
      E.isoH0 E.epiHMinus1
    · haveI : E.resolution.IsStrictlyLE 0 := E.boundedAbove
      haveI : E.resolution.IsLE 0 := inferInstance
      infer_instance
    · exact relativeDmCotangent_isLE E.presentation hX hC
  let φ : DerivedCategory.Q.obj R ⟶ A.cotangentObject hM hC :=
    m.inv ≫ ((dmStackDerivedPullback j hX hM).map E.morphism ≫ descent.val)
  have hφ0 :
      IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing M.toSchPseudofunctor))) 0).map φ) := by
    haveI : IsIso ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing M.toSchPseudofunctor))) 0).map
        ((dmStackDerivedPullback j hX hM).map E.morphism)) := hEmap.1
    haveI : IsIso descent.val := hDescentIso
    dsimp only [φ]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  have hφm1 :
      Epi ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing M.toSchPseudofunctor))) (-1)).map φ) := by
    haveI : Epi ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing M.toSchPseudofunctor))) (-1)).map
        ((dmStackDerivedPullback j hX hM).map E.morphism)) := hEmap.2
    haveI : IsIso descent.val := hDescentIso
    dsimp only [φ]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  have hcomm : m.hom ≫ φ =
      (dmStackDerivedPullback j hX hM).map E.morphism ≫ descent.val := by
    dsimp only [φ]
    rw [Iso.hom_inv_id_assoc]
  let P : RelativePerfectObstructionTheory (j.vcomp d) hM hC :=
    { presentation := A
      resolution := R
      boundedBelow := hR_ge
      boundedAbove := hR_le
      finiteLocallyFreeMinusOne := hR_f1
      finiteLocallyFreeZero := hR_f0
      morphism := φ
      isoH0 := hφ0
      epiHMinus1 := hφm1 }
  let pull : E.Pullback P j
      (𝟙 C.toSchPseudofunctor : StackInGroupoids.Hom C C) sq :=
    { cotangentIsIso := hDescentIso
      comparison := m
      commutes := hcomm }
  refine ⟨P, rfl, ?_, pull, heq_of_eq rfl⟩
  intro r₁ r₀
  exact Iff.rfl

end HodgeAtoms.Stack
