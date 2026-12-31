module

public import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor
public import Hironaka.Scheme.Resolution.Defs
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.NodalReduction
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.ProjectiveLine
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.Model.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.component_map_model

public section

open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- **Regular models of the component maps of a split generic curve.** Each component map of a
marked map over the fraction field of a DVR extends to a proper regular model with simple normal
crossing special fibre in which the chosen rational points stay disjoint. -/
theorem exists_componentModels {S Y : Scheme.{0}} (sY : Y ⟶ S) [IsProper sY] {n : ℕ}
    {A L : Type} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] [Field L] [CharZero L]
    [Algebra A L] [IsFractionRing A L]
    (sA : Spec (.of A) ⟶ S) (sL : Spec (.of L) ⟶ S)
    (hsL : sL = Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ sA)
    (η : MarkedMapObject sY sL n) {m s : ℕ}
    (ν : Fin m → (projectiveLine L ⟶ η.of.obj.curve.total))
    (hν : ∀ i, ν i ≫ η.of.obj.curve.toBase = projectiveLine L ↘ Spec (.of L))
    (p : Fin s → (Spec (.of L) ⟶ projectiveLine L))
    (hp : ∀ j, p j ≫ (projectiveLine L ↘ Spec (.of L)) = 𝟙 _)
    (hinj : Function.Injective p) (i : Fin m) :
    ∃ (M : TauCeti.Model A L (projectiveLine L) (projectiveLine L ↘ Spec (.of L)))
      (_ : M.IsProper),
      Scheme.IsSncDivisor (Set.range (TauCeti.specialFiberι A M.toBase)) ∧
      (∃ g : M.total ⟶ Y, g ≫ sY = M.toBase ≫ sA ∧
        M.genericι ≫ g = ν i ≫ η.of.obj.map ≫ pullback.fst sY sL) ∧
      Pairwise fun j j' => Disjoint (Set.range (M.extendSection (p j) (hp j)))
        (Set.range (M.extendSection (p j') (hp j'))) := by
  have hφ : (ν i ≫ η.of.obj.map ≫ pullback.fst sY sL) ≫ sY =
      (projectiveLine L ↘ Spec (.of L)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A L)) ≫ sA := by
    have h : η.of.obj.map ≫ pullback.fst sY sL ≫ sY = η.of.obj.curve.toBase ≫ sL := by
      rw [pullback.condition, ← Category.assoc]
      exact congrArg (· ≫ sL) η.of.obj.w
    rw [Category.assoc, Category.assoc, h, ← Category.assoc, hν, hsL]
  exact componentMap_regularModel sY sA _ hφ p hp hinj

end HodgeAtoms.Stack
