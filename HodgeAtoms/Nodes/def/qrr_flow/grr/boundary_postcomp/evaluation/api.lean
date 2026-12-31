module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
import all HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.evaluation_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
public section

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses)

local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "ev(" Y "," n "," β "," i ")" =>
  ((evaluationProductMorphism Y n β).left ≫
    schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i) :
      (stableMapDMRealization Y n β).X.toSchPseudofunctor ⟶
      (schemeStack (SmoothProjectiveComplexVariety.over Y).left).toSchPseudofunctor)

/-- Evaluation at a marking commutes with postcomposition of a stable map. -/
theorem qrrFlowGRRPostcomp_evaluation {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {d : H₂(A)} {post : StackOver.Hom M(F,n,β) M(A,n,d)}
    (hp : QrrFlowGRRPostcomp j post) (i : Fin n) (T : Scheme.{0})
    (v : M(F,n,β).X.toSchPseudofunctor.obj ⟨op T⟩) :
    pt (yoneda.obj F.over.left) ((ev(F,n,β,i).app ⟨op T⟩).toFunctor.obj v) ≫ j.left =
      pt (yoneda.obj A.over.left) ((ev(A,n,d,i).app ⟨op T⟩).toFunctor.obj
        ((post.left.app ⟨op T⟩).toFunctor.obj v)) := by
  obtain ⟨c,b,hb,_,hm,hf,_⟩ := hp
  let z : M(F,n,β).X.toSchPseudofunctor.CoGrothendieck := ⟨T,v⟩
  let u := ((post.left.app ⟨op T⟩).toFunctor.obj v)
  obtain ⟨h, he⟩ := hb z
  let X := ((stableMapFamily F n β).obj z).fiber.of.obj
  let Y := ((Pseudofunctor.CoGrothendieck.map post.left ⋙ stableMapFamily A n d).obj z).fiber.of.obj
  have hmk : X.curve.marking i ≫ (c z).hom = eqToHom h ≫ Y.curve.marking i :=
    (hm z i).trans (congrArg (· ≫ Y.curve.marking i) he)
  have hmap : (c z).hom ≫ Y.map ≫ pullback.fst A.structureMap u.1.base.hom =
      X.map ≫ pullback.fst F.structureMap v.1.base.hom ≫ j.left := hf z
  have ht : eqToHom v.2.symm ≫ eqToHom h = eqToHom u.2.symm := eqToHom_trans _ _
  refine (congrArg (· ≫ j.left) ((pt_schemeStackMap_apply
    (WidePullback.π (fun _ : Fin n => F.over.hom) i)
    (((evaluationProductMorphism F n β).left.app ⟨op T⟩).toFunctor.obj v)).trans
      (stableMapEvaluation_coordinate F n β T v i))).trans ?_
  refine Eq.trans ?_ ((pt_schemeStackMap_apply
    (WidePullback.π (fun _ : Fin n => A.over.hom) i)
    (((evaluationProductMorphism A n d).left.app ⟨op T⟩).toFunctor.obj u)).trans
      (stableMapEvaluation_coordinate A n d T u i)).symm
  change (eqToHom v.2.symm ≫ X.curve.marking i ≫ X.map ≫
      pullback.fst F.structureMap v.1.base.hom) ≫ j.left =
    eqToHom u.2.symm ≫ Y.curve.marking i ≫ Y.map ≫ pullback.fst A.structureMap u.1.base.hom
  rw [Category.assoc, Category.assoc, Category.assoc, ← hmap, ← Category.assoc (X.curve.marking i),
    hmk, ← ht]
  simp only [Category.assoc]

end HodgeAtoms
