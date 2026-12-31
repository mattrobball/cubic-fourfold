module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.«def».SchemeDerivedPushforwardBaseChange
public import TauCeti.AlgebraicGeometry.Curves.Node.Relative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_unit_base_change_global_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.scheme_derived_pushforward_base_change_flat_family
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnitBaseChange
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered

public section

open CategoryTheory Opposite AlgebraicGeometry Limits

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

local instance stabilizationBaseChangePullbackHasLeftDerivedFunctor
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := X.Modules)).HasLeftDerivedFunctor
      (HomologicalComplex.quasiIso Y.Modules (ComplexShape.up ℤ)) :=
  (Scheme.Modules.hasAbsoluteLeftDerivedPullback f).choose

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
  DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false in
local notation "R[" f "]" =>
  Stacks.Duality.derivedPushforward f

/-- In a commutative square of schemes with `f : X ⟶ Y` on top and `f' : X' ⟶ Y'` below, if
the derived structure-sheaf unit of `f` and the derived base-change comparison at `O_X` are
isomorphisms, then the unit of `f'` is an isomorphism, and it is the pulled-back unit of `f`
under the comparison. -/
private theorem stabilizationUnitBaseChange_square {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (g' : X' ⟶ X) (comm : CommSq g' f' f g)
    (hf : IsIso (Scheme.Modules.derivedStructureSheafUnit f))
    (hc : IsIso ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' comm).app
      (Scheme.Modules.derivedStructureSheaf X))) :
    IsIso (Scheme.Modules.derivedStructureSheafUnit f') ∧
      IsIso ((Scheme.Modules.derivedPushforwardBaseChange f f' g g' comm).app
        (Scheme.Modules.derivedStructureSheaf X)) ∧
      L[g].map (Scheme.Modules.derivedStructureSheafUnit f) ≫
          (Scheme.Modules.derivedPushforwardBaseChange f f' g g' comm).app
            (Scheme.Modules.derivedStructureSheaf X) ≫
          R[f'].map (Scheme.Modules.derivedPullbackStructureSheafIso g').hom =
        (Scheme.Modules.derivedPullbackStructureSheafIso g).hom ≫
          Scheme.Modules.derivedStructureSheafUnit f' := by
  have hN := Scheme.Modules.derivedStructureSheafUnit_baseChange f f' g g' comm
  refine ⟨?_, hc, hN⟩
  have hcomp : IsIso ((Scheme.Modules.derivedPullbackStructureSheafIso g).hom ≫
      Scheme.Modules.derivedStructureSheafUnit f') := by
    rw [← hN]
    infer_instance
  exact IsIso.of_isIso_comp_left (Scheme.Modules.derivedPullbackStructureSheafIso g).hom _

/-- A fiberwise isomorphism of the derived structure-sheaf unit for a stabilization
contraction is universal under arbitrary change of base. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.stabilization_unit_base_change"]
theorem stabilizationUnitBaseChange
    {S C C' : AlgebraicGeometry.Scheme.{u}}
    (p : C ⟶ S) (ρ : C' ⟶ C)
    [AlgebraicGeometry.IsLocallyNoetherian S]
    [AlgebraicGeometry.IsProper p]
    (hnode : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne p)
    [AlgebraicGeometry.IsProper (ρ ≫ p)]
    (hnode' : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne (ρ ≫ p))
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
    IsIso (AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρ) ∧
      ∀ {T : AlgebraicGeometry.Scheme.{u}} (t : T ⟶ S),
        let p' := ρ ≫ p
        let h := pullback.fst p t
        let h' := pullback.fst p' t
        let ρt : pullback p' t ⟶ pullback p t :=
          pullback.lift (pullback.fst p' t ≫ ρ) (pullback.snd p' t) (by
            simpa [p', Category.assoc] using pullback.condition)
        let comm : CommSq h' ρt ρ h := ⟨by
          simpa [ρt] using (pullback.lift_fst _ _ _).symm⟩
        IsIso (AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρt) ∧
          IsIso ((AlgebraicGeometry.Scheme.Modules.derivedPushforwardBaseChange
            ρ ρt h h' comm).app (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C')) ∧
          L[h].map
              (AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρ) ≫
            (AlgebraicGeometry.Scheme.Modules.derivedPushforwardBaseChange
              ρ ρt h h' comm).app
              (AlgebraicGeometry.Scheme.Modules.derivedStructureSheaf C') ≫
            R[ρt].map
              (AlgebraicGeometry.Scheme.Modules.derivedPullbackStructureSheafIso h').hom =
          (AlgebraicGeometry.Scheme.Modules.derivedPullbackStructureSheafIso h).hom ≫
            AlgebraicGeometry.Scheme.Modules.derivedStructureSheafUnit ρt := by
  refine ⟨stabilizationUnitBaseChange_globalUnit p ρ hfiber, ?_⟩
  intro T t
  -- Substitute the `let`s first, then let unification fill in every map from the goal: a
  -- term checked against the `let`-bound names, or carrying its own copies of the maps,
  -- makes the kernel time out.
  dsimp only
  exact stabilizationUnitBaseChange_square _ _ _ _ _
    (stabilizationUnitBaseChange_globalUnit p ρ hfiber)
    (schemeDerivedPushforwardBaseChange_flatFamily p ρ t _ _ (pullback.lift_snd _ _ _))

end HodgeAtoms
