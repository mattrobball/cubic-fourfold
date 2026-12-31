module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_action
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_curve_forgetting.ha
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
section
variable {S : Scheme.{0}} (H : Grp (Over S)) (X Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) Y.val)
set_option quotPrecheck false
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "A" => trivialCoherentAction (yonedaGrp.obj H) X.val
local notation "D" => (Over.forget S).op.toPseudofunctor

set_option backward.isDefEq.respectTransparency false in
/-- The fibre of a composite label loop is obtained by applying the
second component to the fixing arrow and then its naturality comparison. -/
theorem bigJFixed_label_composite (α : (A).action ⟶ B.action)
    {Z : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (c : B.action ⟶ (π).comp ((D).comp Z))
    (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ H.X) :
    let v := (yonedaGrp.obj H).singleObjSection.toFunctor.obj (op U)
    let f : v ⟶ v := ⟨𝟙 _,g⟩
    let y := (α.app ⟨v⟩).toFunctor.obj x
    let a := (α.app ⟨v⟩).toFunctor.map ((X.val.mapId ⟨op U⟩).inv.toNatTrans.app x) ≫
      (α.naturality f.toLoc).hom.toNatTrans.app x
    (bigJFixed_label_loop U x g (α ≫ c)).fiber ≍
      (c.app ⟨v⟩).toFunctor.map a ≫ (c.naturality f.toLoc).hom.toNatTrans.app y := by
  intro v f y a
  refine (bigJFixed_label_fiber U x g (α ≫ c)).trans (heq_of_eq ?_)
  simp [a,y,v,f,Category.assoc]
end

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the lifted comparison at the same fibre object, allowing
the equality of source categories to be propositional. -/
theorem bigJFixed_forget_value {K K' : Type 1} [Bicategory.{0, 0} K]
    [Bicategory.{0, 0} K'] (π : K' ⥤ᵖ K) {M : K ⥤ᵖ Cat.{0, 1}} {N : K ⥤ᵖ Cat.{1, 1}}
    {A : K' ⥤ᵖ Cat.{0, 1}} {A' : K ⥤ᵖ Cat.{0, 1}} (d : A ⟶ π.comp M)
    (ha : (π.comp M).comp catULift.{1} = π.comp (M.comp catULift.{1}))
    (W : M.comp catULift.{1} ⟶ N) (g : A'.comp catULift.{1} ⟶ N) (a : K')
    (hA : A.obj a = A'.obj (π.obj a))
    (h : ((liftStrongTrans.{1} d ≫ eqToHom ha ≫ π.whiskerLeft W).app a).toFunctor ≍
      (g.app (π.obj a)).toFunctor) (x : A.obj a) (y : A'.obj (π.obj a)) (hxy : HEq x y) :
    (W.app (π.obj a)).toFunctor.obj (ULiftHom.objUp.{1, 1} ((d.app a).toFunctor.obj x)) =
      (g.app (π.obj a)).toFunctor.obj (ULiftHom.objUp.{1,1} y) := by
  have aux {X Y : Cat.{0,1}} (e : X = Y)
      (f : ULiftHom.{1} X ⥤ N.obj (π.obj a)) (k : ULiftHom.{1} Y ⥤ N.obj (π.obj a))
      (hfk : HEq f k) (u : X) (v : Y) (huv : HEq u v) :
      f.obj (ULiftHom.objUp.{1,1} u) = k.obj (ULiftHom.objUp.{1,1} v) := by
    subst Y
    rw [eq_of_heq hfk,eq_of_heq huv]
  exact (liftStrongTrans_comp_whiskerLeft_app_obj π d ha W a x).symm.trans
    (aux hA _ _ h x y hxy)

set_option backward.isDefEq.respectTransparency false in
/-- Equality in the lifted family category identifies the underlying
curve of a specified marked map with the given small family. -/
theorem bigJFixed_curve_value {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    (U : LocallyDiscrete (Over S)ᵒᵖ) (x : P.fullsubcategory.obj U)
    (z : (prestableCurveStack n S).obj U)
    (h : ((markedCurveStackLiftToFamilies n S).app U).toFunctor.obj (ULiftHom.objUp.{1,1} z) =
      ((forgetfulMorphismOn P).app U).toFunctor.obj (ULiftHom.objUp.{1,1} x)) :
    MarkedCurveFamily.ofPointed x.obj.of.obj.curve = MarkedCurveSections.familyOf z := by
  have hv := markedCurveStackLiftToFamilies_app_obj_of n S U z
  have hu := forgetfulMorphismOn_app_obj_of P U (ULiftHom.objUp.{1,1} x)
  exact hu.symm.trans ((congrArg (fun w => w.obj.of) h.symm).trans hv)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the comparison with ordinary curve forgetting for any
pullback-closed class of maps and a label over its base. -/
theorem bigJFixed_label_value {S Y : Scheme.{0}} {sY : Y ⟶ S} {n : ℕ}
    (P : (markedMapSlicePseudofunctor sY n).ObjectProperty) [P.IsClosedUnderMapObj]
    {K : Type 1} [Bicategory.{0,0} K] (π : K ⥤ᵖ LocallyDiscrete (Over S)ᵒᵖ)
    {A : K ⥤ᵖ Cat.{0,1}} (d : A ⟶ π.comp (prestableCurveStack n S))
    (ha : (π.comp (prestableCurveStack n S)).comp catULift.{1} =
      π.comp ((prestableCurveStack n S).comp catULift.{1}))
    (a : K) (hA : A.obj a = P.fullsubcategory.obj (π.obj a))
    (h : ((liftStrongTrans.{1} d ≫ eqToHom ha ≫
      π.whiskerLeft (markedCurveStackLiftToFamilies n S)).app a).toFunctor ≍
      ((forgetfulMorphismOn P).app (π.obj a)).toFunctor)
    (x : A.obj a) (y : P.fullsubcategory.obj (π.obj a)) (hxy : HEq x y) :
    MarkedCurveFamily.ofPointed y.obj.of.obj.curve =
      MarkedCurveSections.familyOf ((d.app a).toFunctor.obj x) :=
  bigJFixed_curve_value P (π.obj a) y ((d.app a).toFunctor.obj x)
    (bigJFixed_forget_value π d ha (markedCurveStackLiftToFamilies n S)
      (forgetfulMorphismOn P) a hA h x y hxy)

end HodgeAtoms
