module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.scale.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.scale.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data.eqToIso_pushforward_app_toMap
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] instSheafifyCmp instLocallyBijectiveCmp instSheafifyCmpAll instLocallyBijectiveCmpAll

lemma F_scaleCommIso_hom_gen (T : Over X) (r : Γ(T.left, ⊤)) (x : S'.Q.obj ⟨op T⟩)
    (W : Over T) (p : x.obj.torsor.sheaf.obj.obj (op W)) :
    let J := Scheme.fppfTopology.over X
    let φ₀T := (J.overPullback AddCommGrpCat T).map D.φ₀
    let φ₁T := (J.overPullback AddCommGrpCat T).map D.φ₁
    let hcommT : ((J.overPullback AddCommGrpCat T).map S'.δ) ≫ φ₁T =
        φ₀T ≫ ((J.overPullback AddCommGrpCat T).map S.δ) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
    let pushT := QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT
    let happ : (D.push.app ⟨op T⟩).toFunctor = pushT := D.push_app_eq_of_comm T hcommT
    let grp := abelianSheafToGrpSheaf (J.over T)
    let qHom : (S'.scalePush T r ⋙ pushT).obj x.obj ⟶ (pushT ⋙ S.scalePush T r).obj x.obj :=
      eqToHom (by rw [← happ]; rfl) ≫ ((D.F_scaleCommIso T r).hom.app x).hom ≫
        eqToHom (by rw [← happ]; rfl)
    qHom.toIso.hom.hom.hom.app (op W)
        ((((S'.scalePush T r).obj x.obj).torsor.toMap (grp.map φ₀T)).hom.app (op W)
          ((x.obj.torsor.toMap (grp.map (S'.scaleA T r))).hom.app (op W) p)) =
      ((pushT.obj x.obj).torsor.toMap (grp.map (S.scaleA T r))).hom.app (op W)
        ((x.obj.torsor.toMap (grp.map φ₀T)).hom.app (op W) p) := by
  intro J φ₀T φ₁T hcommT pushT happ grp qHom
  let coh := QuotientObject.pushforward_coherence (J := J.over T)
  have hc1 := coh.choose_spec.choose_spec.2.2.2.2.2
    (S'.scaleA T r) (S'.scaleB T r) (S'.scaleComm T r) φ₀T φ₁T hcommT x.obj W p 0 0
  have hc2 := coh.choose_spec.choose_spec.2.2.2.2.2
    φ₀T φ₁T hcommT (S.scaleA T r) (S.scaleB T r) (S.scaleComm T r) x.obj W p 0 0
  simp only [map_zero, add_zero, ofAdd_zero, map_one, one_smul] at hc1 hc2
  have hAcomm : φ₀T ≫ S.scaleA T r = S'.scaleA T r ≫ φ₀T :=
    linearFormsSliceScale_comm D.dq S'.eA S.eA S'.addA S.addA D.φ₀ D.dual_φ₀ T r
  have hBcomm : φ₁T ≫ S.scaleB T r = S'.scaleB T r ≫ φ₁T :=
    linearFormsSliceScale_comm D.f S'.eB S.eB S'.addB S.addB D.φ₁ D.dual_φ₁ T r
  have heq : QuotientObject.pushforward (J := J.over T) (S'.scaleA T r ≫ φ₀T) (S'.scaleB T r ≫ φ₁T)
        (by rw [← Category.assoc, S'.scaleComm T r, Category.assoc, hcommT, Category.assoc]) =
      QuotientObject.pushforward (J := J.over T) (φ₀T ≫ S.scaleA T r) (φ₁T ≫ S.scaleB T r)
        (by rw [← Category.assoc, hcommT, Category.assoc, S.scaleComm T r, Category.assoc]) :=
    QuotientObject.pushforward_congr hAcomm.symm hBcomm.symm _ _
  have hgen := eqToIso_pushforward_app_toMap hAcomm.symm hBcomm.symm _ _ heq x.obj W p
  let c1 := coh.choose_spec.choose (S'.scaleA T r) (S'.scaleB T r) (S'.scaleComm T r) φ₀T φ₁T hcommT
  let c2 := coh.choose_spec.choose φ₀T φ₁T hcommT (S.scaleA T r) (S.scaleB T r) (S.scaleComm T r)
  have hq : qHom = c1.inv.app x.obj ≫ (eqToIso heq).hom.app x.obj ≫ c2.hom.app x.obj := by
    have cancel {C E : Type 1} [Category.{1} C] [Category.{1} E]
        {L R L' R' : C ⥤ E} (l : L = L') (k : R = R') (m : L' ≅ R') (z : C) :
        eqToHom (Functor.congr_obj l.symm z) ≫
          ((eqToIso l ≪≫ m ≪≫ (eqToIso k).symm).hom.app z) ≫
          eqToHom (Functor.congr_obj k z) = m.hom.app z := by
      subst L R
      simp
    let I := (S'.incl.app ⟨op T⟩).toFunctor
    have l : (S'.scaleQ T r ⋙ (D.F.app ⟨op T⟩).toFunctor) ⋙ (S.incl.app ⟨op T⟩).toFunctor =
        I ⋙ (S'.scalePush T r ⋙ pushT) := by rw [← happ]; rfl
    have k : ((D.F.app ⟨op T⟩).toFunctor ⋙ S.scaleQ T r) ⋙ (S.incl.app ⟨op T⟩).toFunctor =
        I ⋙ (pushT ⋙ S.scalePush T r) := by rw [← happ]; rfl
    exact cancel l k (Functor.isoWhiskerLeft I (c1.symm ≪≫ eqToIso heq ≪≫ c2)) x
  rw [hq]
  let qTarget := ((pushT.obj x.obj).torsor.toMap (grp.map (S.scaleA T r))).hom.app (op W)
    ((x.obj.torsor.toMap (grp.map φ₀T)).hom.app (op W) p)
  change (c2.hom.app x.obj).toIso.hom.hom.hom.app (op W)
      (((eqToIso heq).hom.app x.obj).toIso.hom.hom.hom.app (op W)
        (((coh.choose_spec.choose (S'.scaleA T r) (S'.scaleB T r) (S'.scaleComm T r) φ₀T φ₁T hcommT).inv.app x.obj).toIso.hom.hom.hom.app (op W) _)) = qTarget
  exact (congrArg ((c2.hom.app x.obj).toIso.hom.hom.hom.app (op W))
      (((congrArg (((eqToIso heq).hom.app x.obj).toIso.hom.hom.hom.app (op W)) hc1).trans hgen).trans hc2.symm)).trans
    (congrArg (fun k => k.toIso.hom.hom.hom.app (op W) qTarget)
      (congrFun (congrArg NatTrans.app c2.inv_hom_id) x.obj))
end ConeQuotientComparison
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
