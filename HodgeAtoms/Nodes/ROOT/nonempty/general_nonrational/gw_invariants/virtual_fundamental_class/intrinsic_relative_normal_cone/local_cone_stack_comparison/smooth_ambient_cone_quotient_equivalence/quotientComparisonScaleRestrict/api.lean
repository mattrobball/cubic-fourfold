module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.scale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonScaleComm.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_quotient_pullback_push_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.pushforwardTwiceExt

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] instSheafifyCmp instLocallyBijectiveCmp instSheafifyCmpAll instLocallyBijectiveCmpAll

lemma F_scaleCommIso_restrict {T T' : Over X} (f : T' ⟶ T) (r : Γ(T.left, ⊤)) (x : S'.Q.obj ⟨op T⟩) :
    (D.F_scaleCommIso T' (f.left.appTop r)).hom.app ((S'.Q.map f.op.toLoc).toFunctor.obj x) ≫
        (S.scaleQ T' (f.left.appTop r)).map ((D.F.naturality f.op.toLoc).hom.toNatTrans.app x) ≫
        (S.scaleQRestrictIso f r).hom.app ((D.F.app ⟨op T⟩).toFunctor.obj x) =
      (D.F.app ⟨op T'⟩).toFunctor.map ((S'.scaleQRestrictIso f r).hom.app x) ≫
        (D.F.naturality f.op.toLoc).hom.toNatTrans.app ((S'.scaleQ T r).obj x) ≫
        (S.Q.map f.op.toLoc).toFunctor.map ((D.F_scaleCommIso T r).hom.app x) := by
  let J := Scheme.fppfTopology.over X
  let φ₀T := (J.overPullback AddCommGrpCat T).map D.φ₀
  let φ₁T := (J.overPullback AddCommGrpCat T).map D.φ₁
  let φ₀T' := (J.overPullback AddCommGrpCat T').map D.φ₀
  let φ₁T' := (J.overPullback AddCommGrpCat T').map D.φ₁
  have hcommT : ((J.overPullback AddCommGrpCat T).map S'.δ) ≫ φ₁T =
      φ₀T ≫ ((J.overPullback AddCommGrpCat T).map S.δ) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
  have hcommT' : ((J.overPullback AddCommGrpCat T').map S'.δ) ≫ φ₁T' =
      φ₀T' ≫ ((J.overPullback AddCommGrpCat T').map S.δ) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
  let pushT := QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT
  let pushT' := QuotientObject.pushforward (J := J.over T') φ₀T' φ₁T' hcommT'
  have happT : (D.push.app ⟨op T⟩).toFunctor = pushT := D.push_app_eq_of_comm T hcommT
  have happT' : (D.push.app ⟨op T'⟩).toFunctor = pushT' := D.push_app_eq_of_comm T' hcommT'
  let pull' := QuotientObject.pullbackFunctor J S'.A S'.B S'.δ f
  let pull := QuotientObject.pullbackFunctor J S.A S.B S.δ f
  let r' := f.left.appTop r
  let L := S.scalePush T r
  let R := S.scalePush T' r'
  let x' := (S'.Q.map f.op.toLoc).toFunctor.obj x
  let y := (D.F.app ⟨op T⟩).toFunctor.obj x
  let xa := (S'.scalePush T r).obj x.obj
  let xb := (S'.scalePush T' r').obj x'.obj
  let u := ((S'.scaleQRestrictIso f r).hom.app x).hom
  let v := ((S.scaleQRestrictIso f r).hom.app y).hom
  let m := ((D.F_scaleCommIso T r).hom.app x).hom
  let n := ((D.F_scaleCommIso T' r').hom.app x').hom
  let P₀ := (D.push.app ⟨op T⟩).toFunctor
  let P₁ := (D.push.app ⟨op T'⟩).toFunctor
  let a := (D.push.naturality f.op.toLoc).hom.toNatTrans
  let rc := (QuotientObject.restrictionPullbackComparison D.φ₀ D.φ₁ D.comm f).hom
  have ha (z : sliceQuotientObjects J S'.A S'.B S'.δ T) :
      eqToHom (Functor.congr_obj happT'.symm (pull'.obj z)) ≫ a.app z ≫
        eqToHom (congrArg pull.obj (Functor.congr_obj happT z)) = rc.app z := by
    have cancel {C E : Cat.{1,1}} {B B' K K' : C ⟶ E}
        (h : B = B') (k : K = K') (i : B' ≅ K') (j : B ≅ K)
        (hj : j = eqToIso h ≪≫ i ≪≫ eqToIso k.symm) (w : C) :
        eqToHom (congrArg (fun F => F.toFunctor.obj w) h.symm) ≫
          j.hom.toNatTrans.app w ≫ eqToHom (congrArg (fun F => F.toFunctor.obj w) k) =
        i.hom.toNatTrans.app w := by
      subst B K j
      simp
    let A := abelianQuotientStack J S'.A S'.B S'.δ
    let B := abelianQuotientStack J S.A S.B S.δ
    exact cancel (congrArg (fun F => A.map f.op.toLoc ≫ F)
        (D.monoidalG.trans_app D.φ₀ D.φ₁ D.comm T'))
      (congrArg (fun F => F ≫ B.map f.op.toLoc) (D.monoidalG.trans_app D.φ₀ D.φ₁ D.comm T))
      (Cat.Hom.isoMk (QuotientObject.restrictionPullbackComparison D.φ₀ D.φ₁ D.comm f))
      (D.push.naturality f.op.toLoc) (D.monoidalG.trans_naturality D.φ₀ D.φ₁ D.comm f) z
  have reduce (P : _ ⥤ _) (e : P₀ = P) (Q : _ ⥤ _) (d : P₁ = Q)
      (cell : ∀ z : sliceQuotientObjects J S'.A S'.B S'.δ T, Q.obj (pull'.obj z) ⟶ pull.obj (P.obj z))
      (hcell : ∀ z, eqToHom (Functor.congr_obj d.symm (pull'.obj z)) ≫ a.app z ≫
          eqToHom (congrArg pull.obj (Functor.congr_obj e z)) = cell z)
      (h : (eqToHom (Functor.congr_obj d.symm xb) ≫ n ≫
          eqToHom (congrArg R.obj (Functor.congr_obj d x'.obj))) ≫
        R.map (cell x.obj) ≫
        (eqToHom (congrArg R.obj (congrArg pull.obj (Functor.congr_obj e.symm x.obj))) ≫
          v ≫ eqToHom (congrArg pull.obj (congrArg L.obj (Functor.congr_obj e x.obj)))) =
        Q.map u ≫ (cell xa) ≫
        pull.map (eqToHom (Functor.congr_obj e.symm xa) ≫ m ≫
          eqToHom (congrArg L.obj (Functor.congr_obj e x.obj)))) :
      n ≫ R.map (a.app x.obj) ≫ v = P₁.map u ≫ a.app xa ≫ pull.map m := by
    have he := funext hcell
    subst cell P Q
    have finish {C E : Type 1} [Category.{1} C] [Category.{1} E]
        {A B H K : C} {X Y : E} (M : C ⥤ C) (N : E ⥤ C)
        (i : A ⟶ M.obj B) (j : B ⟶ H) (k : M.obj H ⟶ N.obj Y)
        (g : A ⟶ K) (l : K ⟶ N.obj X) (o : X ⟶ Y)
        (w : (𝟙 _ ≫ i ≫ 𝟙 _) ≫ M.map (𝟙 _ ≫ j ≫ 𝟙 _) ≫ (𝟙 _ ≫ k ≫ 𝟙 _) =
          g ≫ (𝟙 _ ≫ l ≫ 𝟙 _) ≫ N.map (𝟙 _ ≫ o ≫ 𝟙 _)) :
        i ≫ M.map j ≫ k = g ≫ l ≫ N.map o := by
      simpa only [Category.comp_id, Category.id_comp] using w
    exact finish R pull n (a.app x.obj) v (P₁.map u) (a.app xa) m h
  apply ObjectProperty.hom_ext
  refine reduce pushT happT pushT' happT' rc.app ha ?_
  apply QuotientObject.pushforward_twice_hom_ext (S'.scaleA T' r') (S'.scaleB T' r')
    (S'.scaleComm T' r') φ₀T' φ₁T' hcommT' x'.obj
  intro W p
  let V := (Over.map f).obj W
  let G := abelianSheafToGrpSheaf (J.over T)
  let G' := abelianSheafToGrpSheaf (J.over T')
  let q := (x'.obj.torsor.toMap (G'.map (S'.scaleA T' r'))).hom.app (op W) p
  let b := (x.obj.torsor.toMap (G.map (S'.scaleA T r))).hom.app (op V) p
  let w := (x.obj.torsor.toMap (G.map φ₀T)).hom.app (op V) p
  let d := (x'.obj.torsor.toMap (G'.map φ₀T')).hom.app (op W) p
  let e := Functor.congr_obj happT x.obj
  let k := eqToHom (congrArg R.obj (congrArg pull.obj e.symm)) ≫ v ≫
    eqToHom (congrArg pull.obj (congrArg L.obj e))
  let l := eqToHom (Functor.congr_obj happT.symm xa) ≫ m ≫ eqToHom (congrArg L.obj e)
  have hv (z : QuotientObject (J.over T) (S.A.over T) (S.B.over T)
      ((J.overPullback AddCommGrpCat T).map S.δ)) (hz : z = y.obj)
      (s : (pull.obj z).torsor.sheaf.obj.obj (op W)) :
      (eqToHom (congrArg R.obj (congrArg pull.obj hz)) ≫ v ≫
        eqToHom (congrArg pull.obj (congrArg L.obj hz.symm))).toIso.hom.hom.hom.app (op W)
        (((pull.obj z).torsor.toMap (G'.map (S.scaleA T' r'))).hom.app (op W) s) =
      (z.torsor.toMap (G.map (S.scaleA T r))).hom.app (op V) s := by
    subst z
    exact S.scaleQRestrictIso_hom_gen f r y W s
  have hrc := QuotientObject.restrictionPullbackComparison_hom_app_toMap D.φ₀ D.φ₁ D.comm f
  have hi := congrArg (fun k => k.hom.app (op W) d)
    (QuotientIso.pushforwardCarrierMap_toMap (S.scaleA T' r') (rc.app x.obj))
  have hi' := congrArg (((pull.obj (pushT.obj x.obj)).torsor.toMap
    (G'.map (S.scaleA T' r'))).hom.app (op W)) (hrc x.obj W p)
  have hn := (congrArg ((R.map (rc.app x.obj)).toIso.hom.hom.hom.app (op W))
    (D.F_scaleCommIso_hom_gen T' r' x' W p)).trans (hi.trans hi')
  have hleft := (congrArg (k.toIso.hom.hom.hom.app (op W)) hn).trans
    (hv (pushT.obj x.obj) e.symm w)
  have hu := congrArg (fun k => k.hom.app (op W) q)
    (QuotientIso.pushforwardCarrierMap_toMap φ₀T' u)
  have hu' := congrArg (((pull'.obj xa).torsor.toMap (G'.map φ₀T')).hom.app (op W))
    (S'.scaleQRestrictIso_hom_gen f r x W p)
  have hb := (congrArg ((rc.app xa).toIso.hom.hom.hom.app (op W)) (hu.trans hu')).trans
    (hrc xa W b)
  exact hleft.trans ((congrArg (l.toIso.hom.hom.hom.app (op V)) hb).trans
    (D.F_scaleCommIso_hom_gen T r x V p)).symm

end ConeQuotientComparison
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
