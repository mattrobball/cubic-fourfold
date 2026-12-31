module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.scale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonScaleComm.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.pushforwardTwiceExt

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] instSheafifyCmp instLocallyBijectiveCmp instSheafifyCmpAll instLocallyBijectiveCmpAll

lemma F_scaleCommIso_mul (T : Over X) (r t : Γ(T.left, ⊤)) (x : S'.Q.obj ⟨op T⟩) :
    (D.F_scaleCommIso T (r * t)).hom.app x ≫
        (S.scaleQMulIso T r t).hom.app ((D.F.app ⟨op T⟩).toFunctor.obj x) =
      (D.F.app ⟨op T⟩).toFunctor.map ((S'.scaleQMulIso T r t).hom.app x) ≫
        (D.F_scaleCommIso T r).hom.app ((S'.scaleQ T t).obj x) ≫
        (S.scaleQ T r).map ((D.F_scaleCommIso T t).hom.app x) := by
  let J := Scheme.fppfTopology.over X
  let φ₀T := (J.overPullback AddCommGrpCat T).map D.φ₀
  let φ₁T := (J.overPullback AddCommGrpCat T).map D.φ₁
  have hcommT : ((J.overPullback AddCommGrpCat T).map S'.δ) ≫ φ₁T =
      φ₀T ≫ ((J.overPullback AddCommGrpCat T).map S.δ) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
  let pushT := QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT
  have happ : (D.push.app ⟨op T⟩).toFunctor = pushT := D.push_app_eq_of_comm T hcommT
  let y := (D.F.app ⟨op T⟩).toFunctor.obj x
  let xt := (S'.scaleQ T t).obj x
  let u := ((S'.scaleQMulIso T r t).hom.app x).hom
  let v := ((S.scaleQMulIso T r t).hom.app y).hom
  let m := ((D.F_scaleCommIso T (r*t)).hom.app x).hom
  let n := ((D.F_scaleCommIso T r).hom.app xt).hom
  let o := ((D.F_scaleCommIso T t).hom.app x).hom
  let L := S.scalePush T (r*t)
  let R := S.scalePush T r
  let U := S.scalePush T t
  let P₀ := (D.push.app ⟨op T⟩).toFunctor
  let xa := (S'.scalePush T (r*t)).obj x.obj
  let xb := (S'.scalePush T r).obj xt.obj
  have reduce (P : _ ⥤ _) (e : P₀ = P)
      (h : (eqToHom (Functor.congr_obj e.symm xa) ≫ m ≫
          eqToHom (congrArg L.obj (Functor.congr_obj e x.obj))) ≫
        (eqToHom (congrArg L.obj (Functor.congr_obj e.symm x.obj)) ≫ v ≫
          eqToHom (congrArg R.obj (congrArg U.obj (Functor.congr_obj e x.obj)))) =
        P.map u ≫ (eqToHom (Functor.congr_obj e.symm xb) ≫ n ≫
          eqToHom (congrArg R.obj (Functor.congr_obj e xt.obj))) ≫
        R.map (eqToHom (Functor.congr_obj e.symm xt.obj) ≫ o ≫
          eqToHom (congrArg U.obj (Functor.congr_obj e x.obj)))) :
      m ≫ v = P₀.map u ≫ n ≫ R.map o := by
    subst P
    have finish {C : Type 1} [Category.{1} C] {A B E H K : C}
        (M : C ⥤ C) (i : A ⟶ B) (j : B ⟶ M.obj K) (g : A ⟶ E)
        (k : E ⟶ M.obj H) (l : H ⟶ K)
        (w : (𝟙 _ ≫ i ≫ 𝟙 _) ≫ (𝟙 _ ≫ j ≫ 𝟙 _) =
          g ≫ (𝟙 _ ≫ k ≫ 𝟙 _) ≫ M.map (𝟙 _ ≫ l ≫ 𝟙 _)) :
        i ≫ j = g ≫ k ≫ M.map l := by
      simpa only [Category.comp_id, Category.id_comp] using w
    exact finish R m v (P₀.map u) n o h
  apply ObjectProperty.hom_ext
  refine reduce pushT happ ?_
  apply QuotientObject.pushforward_twice_hom_ext (S'.scaleA T (r*t)) (S'.scaleB T (r*t))
    (S'.scaleComm T (r*t)) φ₀T φ₁T hcommT x.obj
  intro W p
  let G := abelianSheafToGrpSheaf (J.over T)
  let q := (x.obj.torsor.toMap (G.map (S'.scaleA T (r*t)))).hom.app (op W) p
  let b := (x.obj.torsor.toMap (G.map (S'.scaleA T t))).hom.app (op W) p
  let a := (x.obj.torsor.toMap (G.map φ₀T)).hom.app (op W) p
  let d := (xt.obj.torsor.toMap (G.map φ₀T)).hom.app (op W) b
  let e := Functor.congr_obj happ x.obj
  let k := eqToHom (congrArg L.obj e.symm) ≫ v ≫ eqToHom (congrArg R.obj (congrArg U.obj e))
  let l := eqToHom (Functor.congr_obj happ.symm xb) ≫ n ≫
    eqToHom (congrArg R.obj (Functor.congr_obj happ xt.obj))
  let i := eqToHom (Functor.congr_obj happ.symm xt.obj) ≫ o ≫ eqToHom (congrArg U.obj e)
  have hv (z : QuotientObject (J.over T) (S.A.over T) (S.B.over T)
      ((J.overPullback AddCommGrpCat T).map S.δ)) (hz : z = y.obj)
      (w : z.torsor.sheaf.obj.obj (op W)) :
      (eqToHom (congrArg L.obj hz) ≫ v ≫
        eqToHom (congrArg R.obj (congrArg U.obj hz.symm))).toIso.hom.hom.hom.app (op W)
        ((z.torsor.toMap (G.map (S.scaleA T (r*t)))).hom.app (op W) w) =
      ((U.obj z).torsor.toMap (G.map (S.scaleA T r))).hom.app (op W)
        ((z.torsor.toMap (G.map (S.scaleA T t))).hom.app (op W) w) := by
    subst z
    exact S.scaleQMulIso_hom_gen T r t y W w
  have hleft := (congrArg (k.toIso.hom.hom.hom.app (op W))
    (D.F_scaleCommIso_hom_gen T (r*t) x W p)).trans (hv (pushT.obj x.obj) e.symm a)
  have hu := congrArg (fun k => k.hom.app (op W) q)
    (QuotientIso.pushforwardCarrierMap_toMap φ₀T u)
  have hu' := congrArg ((xb.torsor.toMap (G.map φ₀T)).hom.app (op W))
    (S'.scaleQMulIso_hom_gen T r t x W p)
  have hn := (congrArg (l.toIso.hom.hom.hom.app (op W)) (hu.trans hu')).trans
    (D.F_scaleCommIso_hom_gen T r xt W b)
  have hi := congrArg (fun k => k.hom.app (op W) d)
    (QuotientIso.pushforwardCarrierMap_toMap (S.scaleA T r) i)
  have hi' := congrArg (((U.obj (pushT.obj x.obj)).torsor.toMap (G.map (S.scaleA T r))).hom.app (op W))
    (D.F_scaleCommIso_hom_gen T t x W p)
  exact hleft.trans ((congrArg ((R.map i).toIso.hom.hom.hom.app (op W)) hn).trans
    (hi.trans hi')).symm

end ConeQuotientComparison
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
