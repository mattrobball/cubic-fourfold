module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_marked_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_closed_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_quotient_orbit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_action_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_preimage_irreducible
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.linear_action_bundle_torus
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import Mathlib.CategoryTheory.FiberedCategory.Grothendieck

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- Retain the action comparison at each section of a receiving torsor. -/
theorem stableMap_contact_closed_chart
    (Y : SmoothProjectiveComplexVariety) (hG : IsSplitTorusOver G) [ModObj (G).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (idx : Fin n) (D : Y.over.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    (hact : ∀ (V : Over S) (g : (yonedaGrp.obj G).obj (op V)),
      D.comap (((TargetPresheafAction.ofModObj G Y.over).act V g).hom ≫
        pullback.fst Y.over.hom V.hom) = D.comap (pullback.fst Y.over.hom V.hom)) :
    let X := stableMapEquivariantChowStack Y G hG n β (𝟙 G)
    let M := StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2
    let Q := stackActionQuotient G X.stack X.action
    ∃ (k : StackInGroupoids.Hom M.X Q.X)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (G).X (Over.mk (𝟙 S))).X),
      IsTwoCartesian k M.toBase (stackActionQuotientForget G X.stack X.action).left t ∧
      (∀ (T : Scheme.{0}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice (G).X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice (G).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) ∧
      ContactAtlasLift G X.stack X.action k ∧
      ∀ j : ℕ, ∃ C : Set (dmFiniteTypeProperStacks.points Q.X),
        @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Q.X) C ∧
        ∀ (U : Scheme.{0}) (z : M.X.toSchPseudofunctor.obj ⟨op U⟩) (x : U),
          let v := z.1
          let m := v.fiber.obj.of.obj
          stackPointsMap k (StackPoints.ofObj z x) ∈ C ↔
            HasContactOrderGe m.curve idx (m.map ≫ pullback.fst Y.over.hom v.base.hom)
              D j (eqToHom z.2.symm x) := by
  intro X M Q
  have : IsAffineHom (G).X.hom := splitTorus_isAffineHom 1
  have : Flat (G).X.hom := splitTorus_flat 1
  have : LocallyOfFinitePresentation (G).X.hom := splitTorus_locallyOfFinitePresentation 1
  have : Smooth (G).X.hom := splitTorus_smooth 1
  obtain ⟨k, t, sq, ht, chart, orbit⟩ := stackActionQuotient_unit_chart G X.stack X.action
  obtain ⟨_, ho, hs⟩ := stackActionQuotient_unit_points_continuous_open_surjective
    G X.stack X.action X.isDM.1 k t sq ht
  refine ⟨k, t, sq, ht, chart, ?_⟩
  intro j
  let P := fun (U : Scheme.{0}) (z : M.X.toSchPseudofunctor.obj ⟨op U⟩) =>
    {x : U | HasContactOrderGe z.1.fiber.obj.of.obj.curve idx
      (z.1.fiber.obj.of.obj.map ≫ pullback.fst Y.over.hom z.1.base.hom) D j
      (eqToHom z.2.symm x)}
  refine exists_closed_of_stackPointsMap k ho hs P ?_ ?_ ?_
  · intro U z
    exact (contactOrderGe_isClosed z.1.fiber.obj.of.obj.curve idx
      (z.1.fiber.obj.of.obj.map ≫ pullback.fst Y.over.hom z.1.base.hom) D hD j).preimage
        (eqToHom z.2.symm).continuous
  · intro U V f z x
    let w := (M.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z
    let l := Pseudofunctor.CoGrothendieck.cartesianLift (F := M.X.toSchPseudofunctor) z f
    let b : w.1 ⟶ z.1 := (sliceExtensionTotalComparison X.stack.val).map l
    let A := TargetPresheafAction.ofModObj G Y.over
    have i : (markedMapPull Y.over.hom n b.base ⋙ markedMapPostcompAct A n w.1.base 1).obj
        z.1.fiber.obj ⟶ w.1.fiber.obj := by
      rw [markedMapPostcompAct_one]
      exact ⟨b.fiber.hom.iso.symm⟩
    have hh := contactOrderGe_markedMap A D hD b.base 1 (hact _ _) z.1.fiber.obj
      w.1.fiber.obj i idx j (eqToHom w.2.symm x)
    have he : eqToHom w.2.symm ≫ b.base.left ≫ eqToHom z.2 = f :=
      sliceExtensionTotalComparison_map_base_left X.stack.val l
    have he' : eqToHom w.2.symm ≫ b.base.left = f ≫ eqToHom z.2.symm := by
      apply (cancel_mono (eqToHom z.2)).mp
      rw [Category.assoc, he, Category.assoc, eqToHom_trans z.2.symm z.2,
        eqToHom_refl, Category.comp_id]
    have hp : b.base.left (eqToHom w.2.symm x) = eqToHom z.2.symm (f x) :=
      congrArg (fun l : V ⟶ z.1.base.left => l x) he'
    rw [hp] at hh
    exact hh
  intro U hU z w e
  obtain ⟨b⟩ := orbit U z w e
  obtain ⟨a, g, ⟨i⟩⟩ := stableMapAction_arrow Y G hG n β (𝟙 G) w.1 z.1 b
  ext x
  have hh := contactOrderGe_markedMap (TargetPresheafAction.ofModObj G Y.over) D hD a g
    (hact _ _) w.1.fiber.obj z.1.fiber.obj i idx j (eqToHom z.2.symm x)
  have hu : Subsingleton w.1.base.left := by
    have h : w.1.base.left = U := w.2
    rw [h]
    exact (isSpecOfField_subsingleton ‹IsSpecOfField U›).1
  rw [Subsingleton.elim (a.left (eqToHom z.2.symm x)) (eqToHom w.2.symm x)] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
/-- A torus-invariant Cartier divisor determines closed contact loci in the quotient
of the degree component of stable maps, with the same quotient unit for every order. -/
theorem stableMap_contact_closed
    (Y : SmoothProjectiveComplexVariety) (hG : IsSplitTorusOver G) [ModObj (G).X Y.over]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (idx : Fin n) (D : Y.over.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    (hact : ∀ (V : Over S) (g : (yonedaGrp.obj G).obj (op V)),
      D.comap (((TargetPresheafAction.ofModObj G Y.over).act V g).hom ≫
        pullback.fst Y.over.hom V.hom) = D.comap (pullback.fst Y.over.hom V.hom)) :
    let X := stableMapEquivariantChowStack Y G hG n β (𝟙 G)
    let M := StackOver.ofSlice X.stack.val X.stack.property.1 X.stack.property.2
    let Q := stackActionQuotient G X.stack X.action
    ∃ (k : StackInGroupoids.Hom M.X Q.X)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (G).X (Over.mk (𝟙 S))).X),
      IsTwoCartesian k M.toBase (stackActionQuotientForget G X.stack X.action).left t ∧
      (∀ (T : Scheme.{0}) (x : T ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice (G).X (Over.mk (𝟙 S)))).obj
              ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor G).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice (G).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) ∧
      ∀ j : ℕ, ∃ C : Set (dmFiniteTypeProperStacks.points Q.X),
        @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Q.X) C ∧
        ∀ (U : Scheme.{0}) (z : M.X.toSchPseudofunctor.obj ⟨op U⟩) (x : U),
          let v := z.1
          let m := v.fiber.obj.of.obj
          stackPointsMap k (StackPoints.ofObj z x) ∈ C ↔
            HasContactOrderGe m.curve idx (m.map ≫ pullback.fst Y.over.hom v.base.hom)
              D j (eqToHom z.2.symm x) := by
  obtain ⟨k, t, sq, ht, _, h⟩ := stableMap_contact_closed_chart Y hG n β idx D hD hact
  exact ⟨k, t, sq, ht, h⟩

end HodgeAtoms.Stack
