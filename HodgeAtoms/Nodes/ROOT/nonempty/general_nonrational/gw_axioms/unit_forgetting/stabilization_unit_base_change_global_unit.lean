module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnitBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_derived_pushforward_base_change_flat_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_unit_base_change_detect

public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "L[" f "]" =>
  @Functor.totalLeftDerived _ _ _ _ _ _
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q)
    DerivedCategory.Q
    (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
    _
    (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

/-- Geometric-fiber isomorphisms of the derived structure-sheaf unit descend to the
total proper morphism in a proper flat family of schemes. -/
@[blueprint "HodgeAtoms.stabilizationUnitBaseChange_globalUnit"]
theorem stabilizationUnitBaseChange_globalUnit
    {S C C' : AlgebraicGeometry.Scheme.{u}}
    (p : C ⟶ S) (ρ : C' ⟶ C)
    [AlgebraicGeometry.IsLocallyNoetherian S]
    [AlgebraicGeometry.IsProper p]
    [AlgebraicGeometry.IsProper (ρ ≫ p)]
    [AlgebraicGeometry.Flat p]
    [AlgebraicGeometry.Flat (ρ ≫ p)]
    [AlgebraicGeometry.IsProper ρ]
    [AlgebraicGeometry.LocallyOfFinitePresentation ρ]
    (hfiber : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (s : AlgebraicGeometry.Scheme.Spec.obj (op (CommRingCat.of K)) ⟶ S),
      let p' := ρ ≫ p
      let ρs : pullback p' s ⟶ pullback p s :=
        pullback.map p' s p s ρ (𝟙 _) (𝟙 S) (by simp [p']) (by simp)
      IsIso (AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρs)) :
    IsIso (AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρ) := by
  apply stabilizationUnitBaseChange_detect p ρ
  intro K _ _ s
  dsimp only
  set ρs : pullback (ρ ≫ p) s ⟶ pullback p s :=
    pullback.map (ρ ≫ p) s p s ρ (𝟙 _) (𝟙 S) (by simp) (by simp) with hρs
  have hunit := hfiber K s
  dsimp only at hunit
  change IsIso (AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρs) at hunit
  have comm : CommSq (pullback.fst (ρ ≫ p) s) ρs ρ (pullback.fst p s) := by
    refine ⟨?_⟩
    rw [hρs]
    simp
  have hsnd : ρs ≫ pullback.snd p s = pullback.snd (ρ ≫ p) s := by
    rw [hρs]
    simpa using pullback.lift_snd (pullback.fst (ρ ≫ p) s ≫ ρ)
      (pullback.snd (ρ ≫ p) s ≫ 𝟙 _) _
  have heq := AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit_baseChange ρ ρs
    (pullback.fst p s) (pullback.fst (ρ ≫ p) s) comm
  haveI hbc := schemeDerivedPushforwardBaseChange_flatFamily p ρ s ρs comm hsnd
  haveI := hunit
  have hcomp : IsIso ((AlgebraicGeometry.Scheme.Modules.derivedPullbackStructureSheafIso
        (pullback.fst p s)).hom ≫
      AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρs) := by
    infer_instance
  rw [← heq] at hcomp
  haveI := hcomp
  exact IsIso.of_isIso_comp_right _
    ((AlgebraicGeometry.Scheme.Modules.derivedPushforwardBaseChange ρ ρs
        (pullback.fst p s) (pullback.fst (ρ ≫ p) s) comm).app
      (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C') ≫
    (Stacks.Duality.derivedPushforward ρs).map
      (AlgebraicGeometry.Scheme.Modules.derivedPullbackStructureSheafIso
        (pullback.fst (ρ ≫ p) s)).hom)

end HodgeAtoms
