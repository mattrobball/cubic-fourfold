module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator_public.evaluationProductMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.evaluation_coordinate

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
/-- The value at the mark `i` of the stable map that `f` attaches to the object `q`. -/
local notation "val(" f "," Y "," n "," β "," i "," T "," q ")" =>
  pt (yoneda.obj (schemePower (SmoothProjectiveComplexVariety.over Y) n).left)
    (((evaluationProductMorphism Y n β).left.app ⟨op T⟩).toFunctor.obj
      (((Over.Hom.left f).app ⟨op T⟩).toFunctor.obj q)) ≫
    WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i
/-- The families of marked maps pulled back along a map to a stable-map stack. -/
local notation "fam(" f "," Y "," n "," β ")" =>
  Pseudofunctor.CoGrothendieck.map (Over.Hom.left f) ⋙ stableMapFamily Y n β


variable {Y : SmoothProjectiveComplexVariety} {β₁ β₂ β : H₂(Y)} {n₁ n₂ k : ℕ} {i₁ : Fin n₁}
  {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k} {Q : StackOver (Spec (.of ℂ))}
  {x : StackOver.Hom Q M(Y,n₁,β₁)} {y : StackOver.Hom Q M(Y,n₂,β₂)}
  {g : StackOver.Hom Q M(Y,k,β)}

/-- The remaining marks of the first piece keep their values after gluing. -/
theorem OneNodeCutGluing.eval_left (G : OneNodeCutGluing Y i₁ i₂ e x y g) (t : {t // t ≠ i₁})
    (T : Scheme.{0}) (q : Q.X.toSchPseudofunctor.obj ⟨op T⟩) :
    val(g,Y,k,β,(e (.inl t)),T,q) = val(x,Y,n₁,β₁,t.1,T,q) := by
  let z : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨T, q⟩
  let r := G.glue z
  obtain ⟨h, hb⟩ := G.baseLeft z
  let u := ((Over.Hom.left g).app ⟨op T⟩).toFunctor.obj q
  let v := ((Over.Hom.left x).app ⟨op T⟩).toFunctor.obj q
  refine (stableMapEvaluation_coordinate Y k β T u _).trans
    (Eq.trans ?_ (stableMapEvaluation_coordinate Y n₁ β₁ T v _).symm)
  let A := (fam(x,Y,n₁,β₁).obj z).fiber.of.obj
  let C := (fam(g,Y,k,β).obj z).fiber.of.obj
  have hm : A.curve.marking t.1 ≫ r.left = eqToHom h ≫ C.curve.marking (e (.inl t)) :=
    (r.left_mark t).trans (congrArg (· ≫ C.curve.marking (e (.inl t))) hb)
  have hf : r.left ≫ C.map ≫ pullback.fst Y.structureMap u.1.base.hom =
    A.map ≫ pullback.fst Y.structureMap v.1.base.hom := r.left_map
  have he : eqToHom v.2.symm ≫ eqToHom h = eqToHom u.2.symm := eqToHom_trans _ _
  change eqToHom u.2.symm ≫ C.curve.marking (e (.inl t)) ≫ C.map ≫
      pullback.fst Y.structureMap u.1.base.hom =
    eqToHom v.2.symm ≫ A.curve.marking t.1 ≫ A.map ≫ pullback.fst Y.structureMap v.1.base.hom
  rw [← hf, ← Category.assoc (A.curve.marking t.1), hm, ← he]
  simp only [Category.assoc]

/-- The remaining marks of the second piece keep their values after gluing. -/
theorem OneNodeCutGluing.eval_right (G : OneNodeCutGluing Y i₁ i₂ e x y g) (t : {t // t ≠ i₂})
    (T : Scheme.{0}) (q : Q.X.toSchPseudofunctor.obj ⟨op T⟩) :
    val(g,Y,k,β,(e (.inr t)),T,q) = val(y,Y,n₂,β₂,t.1,T,q) := by
  let z : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨T, q⟩
  let r := G.glue z
  obtain ⟨h, hb⟩ := G.baseRight z
  let u := ((Over.Hom.left g).app ⟨op T⟩).toFunctor.obj q
  let v := ((Over.Hom.left y).app ⟨op T⟩).toFunctor.obj q
  refine (stableMapEvaluation_coordinate Y k β T u _).trans
    (Eq.trans ?_ (stableMapEvaluation_coordinate Y n₂ β₂ T v _).symm)
  let A := (fam(y,Y,n₂,β₂).obj z).fiber.of.obj
  let C := (fam(g,Y,k,β).obj z).fiber.of.obj
  have hm : A.curve.marking t.1 ≫ r.right = eqToHom h ≫ C.curve.marking (e (.inr t)) :=
    (r.right_mark t).trans (congrArg (· ≫ C.curve.marking (e (.inr t))) hb)
  have hf : r.right ≫ C.map ≫ pullback.fst Y.structureMap u.1.base.hom =
    A.map ≫ pullback.fst Y.structureMap v.1.base.hom := r.right_map
  have he : eqToHom v.2.symm ≫ eqToHom h = eqToHom u.2.symm := eqToHom_trans _ _
  change eqToHom u.2.symm ≫ C.curve.marking (e (.inr t)) ≫ C.map ≫
      pullback.fst Y.structureMap u.1.base.hom =
    eqToHom v.2.symm ≫ A.curve.marking t.1 ≫ A.map ≫ pullback.fst Y.structureMap v.1.base.hom
  rw [← hf, ← Category.assoc (A.curve.marking t.1), hm, ← he]
  simp only [Category.assoc]

end HodgeAtoms
