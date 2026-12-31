module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_degree_arrow
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_reflect
import StacksFrontier.AlgebraicGeometry.Stacks.ChowLemma.ChangeOfBaseSpaceStack
public import HodgeAtoms.Nodes.over_tensor_is_pullback
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry HodgeAtoms.Stack MonoidalCategory
open SemiCartesianMonoidalCategory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
variable {B : Scheme.{0}} (U : Over S) (W : SmoothProjectiveComplexVariety) (Y : Over B)
    (cover : (U ⊗ W.over).left ⟶ Y.left) {n : ℕ}
    (P : (markedMapSlicePseudofunctor W.structureMap n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]

/-- Two presentations at the same principal coordinate of isomorphic
associated families on a nonempty test have equal original degrees. -/
theorem associatedFamilyDegree {V : Scheme.{0}} (u : V ⟶ U.left)
    (v : V) {β γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint W.over)}
    {x x' : P.fullsubcategory.CoGrothendieck} {y y' : Q.fullsubcategory.CoGrothendieck}
    (hx : x.base.left = V) (hx' : x'.base.left = V)
    (hy : y.base.left = V) (hy' : y'.base.left = V)
    (i : Fin n) (π : U.left ⟶ B)
    (hsq : IsPullback cover (fst U W.over).left Y.hom π)
    (l : y ≅ y') (hl : l.hom.base.left ≫ eqToHom hy' = eqToHom hy)
    (k : y.fiber.obj.of.obj.curve.total ≅ x.fiber.obj.of.obj.curve.total)
    (k' : y'.fiber.obj.of.obj.curve.total ≅ x'.fiber.obj.of.obj.curve.total)
    (hk : k.hom ≫ x.fiber.obj.of.obj.curve.toBase =
      y.fiber.obj.of.obj.curve.toBase ≫ eqToHom (hy.trans hx.symm))
    (hk' : k'.hom ≫ x'.fiber.obj.of.obj.curve.toBase =
      y'.fiber.obj.of.obj.curve.toBase ≫ eqToHom (hy'.trans hx'.symm))
    (hm : ∀ a, y.fiber.obj.of.obj.curve.marking a ≫ k.hom =
      eqToHom (hy.trans hx.symm) ≫ x.fiber.obj.of.obj.curve.marking a)
    (hm' : ∀ a, y'.fiber.obj.of.obj.curve.marking a ≫ k'.hom =
      eqToHom (hy'.trans hx'.symm) ≫ x'.fiber.obj.of.obj.curve.marking a)
    (j : x.fiber.obj.of.obj.curve.total ⟶ (U ⊗ W.over).left)
    (j' : x'.fiber.obj.of.obj.curve.total ⟶ (U ⊗ W.over).left)
    (ju : j ≫ (fst U W.over).left = x.fiber.obj.of.obj.curve.toBase ≫ eqToHom hx ≫ u)
    (ju' : j' ≫ (fst U W.over).left = x'.fiber.obj.of.obj.curve.toBase ≫ eqToHom hx' ≫ u)
    (jx : j ≫ (snd U W.over).left = x.fiber.obj.of.obj.map ≫ pullback.fst W.structureMap x.base.hom)
    (jx' : j' ≫ (snd U W.over).left = x'.fiber.obj.of.obj.map ≫ pullback.fst W.structureMap x'.base.hom)
    (jy : y.fiber.obj.of.obj.map ≫ pullback.fst Y.hom y.base.hom = k.hom ≫ j ≫ cover)
    (jy' : y'.fiber.obj.of.obj.map ≫ pullback.fst Y.hom y'.base.hom = k'.hom ≫ j' ≫ cover)
    (hβ : (degreeStableMapProperty W n β).prop ⟨op x.base⟩ x.fiber.obj)
    (hγ : (degreeStableMapProperty W n γ).prop ⟨op x'.base⟩ x'.fiber.obj) : β = γ := by
  have proj (z : P.fullsubcategory.CoGrothendieck) (hz : z.base.left = V)
      (t : z.fiber.obj.of.obj.curve.total ⟶ (U ⊗ W.over).left)
      (ht : t ≫ (fst U W.over).left = z.fiber.obj.of.obj.curve.toBase ≫ eqToHom hz ≫ u)
      (ht' : t ≫ (snd U W.over).left = z.fiber.obj.of.obj.map ≫ pullback.fst W.structureMap z.base.hom) :
      z.base.hom = eqToHom hz ≫ u ≫ U.hom := by
    have he := congrArg (fun b => (z.fiber.obj.of.obj.curve.marking i ≫ t) ≫ b)
      ((Over.w (snd U W.over)).trans (Over.w (fst U W.over)).symm)
    dsimp only at he
    erw [Category.assoc, Category.assoc, ← Category.assoc t, ht', Category.assoc,
      pullback.condition, ← Category.assoc z.fiber.obj.of.obj.map, z.fiber.obj.of.obj.w,
      ← Category.assoc t, ht] at he
    simpa only [← Category.assoc, z.fiber.obj.of.obj.curve.marking_comp_toBase,
      Category.id_comp] using he
  have hw : eqToHom (hx.trans hx'.symm) ≫ x'.base.hom = x.base.hom := by
    rw [proj x hx j ju jx, proj x' hx' j' ju' jx', eqToHom_trans_assoc]
  have hbase := Stacks.CategoryTheory.Over.eq_of_left_eq_eqToHom
    (Over.homMk _ hw : x.base ⟶ x'.base) (hx.trans hx'.symm) rfl
  have he : l.hom.base.left = eqToHom (hy.trans hy'.symm) := by
    rw [← cancel_mono (eqToHom hy'), hl, eqToHom_trans]
  have h := Stacks.CategoryTheory.Over.eq_of_left_eq_eqToHom l.hom.base _ he
  have hl' : l.hom.base = eqToHom h := Over.OverMorphism.ext (by rw [Over.eqToHom_left]; exact he)
  obtain ⟨m,bm,hm⟩ := associatedCurveIso_reflect U W.over Y cover P Q u hx hx' hy hy' h hbase
    π hsq l hl' k k' hk hk' hm hm' j j' ju ju' jx jx' jy jy'
  exact stableMapDegree_of_arrow W n P m.hom (hx.symm ▸ v) hβ hγ

end HodgeAtoms
