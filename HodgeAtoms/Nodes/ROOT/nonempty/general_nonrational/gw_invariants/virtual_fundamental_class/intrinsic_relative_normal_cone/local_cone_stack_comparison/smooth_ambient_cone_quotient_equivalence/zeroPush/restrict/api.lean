module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] instSheafifyCmp instLocallyBijectiveCmp instSheafifyCmpAll instLocallyBijectiveCmpAll

/-- Restricting the pushforward comparison at zero commutes with the
canonical pullback identifications, on the ambient quotient objects. -/
lemma zeroPushIso_restrict_raw {T₀ T'₀ : Over X} (fOver : T'₀ ⟶ T₀) :
    let J := Scheme.fppfTopology.over X
    let φ₀T := (J.overPullback AddCommGrpCat T₀).map D.φ₀
    let φ₁T := (J.overPullback AddCommGrpCat T₀).map D.φ₁
    let φ₀T' := (J.overPullback AddCommGrpCat T'₀).map D.φ₀
    let φ₁T' := (J.overPullback AddCommGrpCat T'₀).map D.φ₁
    have hcommT : ((J.overPullback AddCommGrpCat T₀).map S'.δ) ≫ φ₁T =
        φ₀T ≫ ((J.overPullback AddCommGrpCat T₀).map S.δ) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
    have hcommT' : ((J.overPullback AddCommGrpCat T'₀).map S'.δ) ≫ φ₁T' =
        φ₀T' ≫ ((J.overPullback AddCommGrpCat T'₀).map S.δ) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
    let pushT := QuotientObject.pushforward (J := J.over T₀) φ₀T φ₁T hcommT
    let pushT' := QuotientObject.pushforward (J := J.over T'₀) φ₀T' φ₁T' hcommT'
    have happT : (D.push.app ⟨op T₀⟩).toFunctor = pushT := D.push_app_eq_of_comm T₀ hcommT
    have happT' : (D.push.app ⟨op T'₀⟩).toFunctor = pushT' := D.push_app_eq_of_comm T'₀ hcommT'
    (eqToHom (show pushT'.obj (S'.zeroQuotObj T'₀).obj =
        ((D.F.app ⟨op T'₀⟩).toFunctor.obj (S'.zeroQuotObj T'₀)).obj by rw [← happT']; rfl) ≫
      (D.zeroPushIso T'₀).hom.hom) =
      pushT'.map (S'.zeroQuotObjPullIso fOver).inv.hom ≫
      (QuotientObject.restrictionComparisonComponent D.φ₀ D.φ₁ D.comm fOver (S'.zeroQuotObj T₀).obj).hom ≫
      (QuotientObject.pullbackFunctor J S.A S.B S.δ fOver).map
        (eqToHom (show pushT.obj (S'.zeroQuotObj T₀).obj =
          ((D.F.app ⟨op T₀⟩).toFunctor.obj (S'.zeroQuotObj T₀)).obj by rw [← happT]; rfl) ≫
          (D.zeroPushIso T₀).hom.hom) ≫
      (S.zeroQuotObjPullIso fOver).hom.hom := by
  intro J φ₀T φ₁T φ₀T' φ₁T' hcommT hcommT' pushT pushT' happT happT'
  apply QuotientIso.ext; apply Iso.ext; apply Sheaf.Torsor.map_hom_ext
  ext W p
  let grpT := (abelianSheafToGrpSheaf (J.over T₀)).map φ₀T
  let grpT' := (abelianSheafToGrpSheaf (J.over T'₀)).map φ₀T'
  let gW' := (S'.zeroQuotObjTriv T'₀).iso.inv.hom.hom.app W p
  obtain ⟨m, hm⟩ := (abelianSheafToGrpSheafObjEquiv (S'.A.over T'₀) W).surjective gW'
  have hp' : p = (S'.zeroQuotObjTriv T'₀).iso.hom.hom.hom.app W
      (abelianSheafToGrpSheafObjEquiv (S'.A.over T'₀) W m) := by
    rw [hm]
    exact (congrArg (fun k => k.hom.hom.app W p) (S'.zeroQuotObjTriv T'₀).iso.inv_hom_id).symm
  let pT' := (S'.zeroQuotObjTriv T'₀).iso.hom.hom.hom.app W
    (abelianSheafToGrpSheafObjEquiv (S'.A.over T'₀) W m)
  let pT := (S'.zeroQuotObjTriv T₀).iso.hom.hom.hom.app (op ((Over.map fOver).obj W.unop))
    (abelianSheafToGrpSheafObjEquiv (S'.A.over T₀) (op ((Over.map fOver).obj W.unop)) m)
  have hL := D.zeroPushIso_hom_gen T'₀ W.unop (abelianSheafToGrpSheafObjEquiv (S'.A.over T'₀) W m)
  have hR1 : (pushT'.map (S'.zeroQuotObjPullIso fOver).inv.hom).toIso.hom.hom.hom.app W
      (((S'.zeroQuotObj T'₀).obj.torsor.toMap grpT').hom.app W pT') =
      (((QuotientObject.pullbackFunctor J S'.A S'.B S'.δ fOver).obj (S'.zeroQuotObj T₀).obj).torsor.toMap grpT').hom.app W pT := by
    have hm1 := congrArg (fun k => k.hom.app W pT')
      (QuotientIso.pushforwardCarrierMap_toMap φ₀T' (S'.zeroQuotObjPullIso fOver).inv.hom)
    refine hm1.trans (congrArg
      ((((S'.Q.map fOver.op.toLoc).toFunctor.obj (S'.zeroQuotObj T₀)).obj.torsor.toMap grpT').hom.app W) ?_)
    have hzero_hom := zeroQuotObjPullIso_hom_gen S' fOver W.unop m
    exact (congrArg ((S'.zeroQuotObjPullIso fOver).inv.hom.toIso.hom.hom.hom.app W)
      hzero_hom.symm).trans
      (congrArg (fun k => k.hom.toIso.hom.hom.hom.app W pT) (S'.zeroQuotObjPullIso fOver).hom_inv_id)
  have hR2 := congrArg (fun k => k.hom.app W pT)
    (QuotientObject.restrictionComparisonComponent_toMap D.φ₀ D.φ₁ D.comm fOver (S'.zeroQuotObj T₀).obj)
  have hR3 := D.zeroPushIso_hom_gen T₀ ((Over.map fOver).obj W.unop)
    (abelianSheafToGrpSheafObjEquiv (S'.A.over T₀) (op ((Over.map fOver).obj W.unop)) m)
  have hR4 : (S.zeroQuotObjPullIso fOver).hom.hom.toIso.hom.hom.hom.app W
      ((S.zeroQuotObjTriv T₀).iso.hom.hom.hom.app (op ((Over.map fOver).obj W.unop))
        (grpT.hom.app (op ((Over.map fOver).obj W.unop))
          (abelianSheafToGrpSheafObjEquiv (S'.A.over T₀) (op ((Over.map fOver).obj W.unop)) m))) =
      (S.zeroQuotObjTriv T'₀).iso.hom.hom.hom.app W
        (grpT'.hom.app W (abelianSheafToGrpSheafObjEquiv (S'.A.over T'₀) W m)) := by
    have ha1 := abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv φ₀T
      (op ((Over.map fOver).obj W.unop)) m
    have ha2 := abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv φ₀T' W m
    have hpull := zeroQuotObjPullIso_hom_gen S fOver W.unop
      (Multiplicative.ofAdd (φ₀T'.hom.app W m.toAdd))
    refine (congrArg (fun z => (S.zeroQuotObjPullIso fOver).hom.hom.toIso.hom.hom.hom.app W
      ((S.zeroQuotObjTriv T₀).iso.hom.hom.hom.app (op ((Over.map fOver).obj W.unop)) z)) ha1).trans ?_
    exact hpull.trans (congrArg ((S.zeroQuotObjTriv T'₀).iso.hom.hom.hom.app W) ha2.symm)
  rw [hp']
  let u := (QuotientObject.restrictionComparisonComponent D.φ₀ D.φ₁ D.comm fOver (S'.zeroQuotObj T₀).obj).hom
  let v := eqToHom (show pushT.obj (S'.zeroQuotObj T₀).obj =
    ((D.F.app ⟨op T₀⟩).toFunctor.obj (S'.zeroQuotObj T₀)).obj by rw [← happT]; rfl) ≫
    (D.zeroPushIso T₀).hom.hom
  have e₁ := (congrArg (u.toIso.hom.hom.hom.app W) hR1).trans hR2
  have e₂ := (congrArg (v.toIso.hom.hom.hom.app (op ((Over.map fOver).obj W.unop))) e₁).trans hR3
  exact hL.trans ((congrArg ((S.zeroQuotObjPullIso fOver).hom.hom.toIso.hom.hom.hom.app W)
    e₂).trans hR4).symm

end ConeQuotientComparison
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
