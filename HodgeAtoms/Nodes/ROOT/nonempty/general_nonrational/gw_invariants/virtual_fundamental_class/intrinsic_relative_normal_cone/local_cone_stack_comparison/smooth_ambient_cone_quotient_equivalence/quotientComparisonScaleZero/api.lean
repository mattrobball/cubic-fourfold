module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.scale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonScaleComm.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.pushforwardTwiceExt

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] instSheafifyCmp instLocallyBijectiveCmp instSheafifyCmpAll instLocallyBijectiveCmpAll

lemma F_scaleCommIso_zero (T : Over X) (x : S'.Q.obj ⟨op T⟩) :
    (D.F.app ⟨op T⟩).toFunctor.map ((S'.scaleQZeroIso T).hom.app x) ≫
        (D.trivialQuotObjPushIso T ((Over.mkIdTerminal (X := X)).from T ≫ S'.zero)).hom ≫
        eqToHom (by dsimp [ConeQuotientSetup.zeroQuotObj]; rw [Category.assoc, D.zero_comp_α]) =
      (D.F_scaleCommIso T 0).hom.app x ≫
        (S.scaleQZeroIso T).hom.app ((D.F.app ⟨op T⟩).toFunctor.obj x) := by
  let J := Scheme.fppfTopology.over X
  let φ₀T := (J.overPullback AddCommGrpCat T).map D.φ₀
  let φ₁T := (J.overPullback AddCommGrpCat T).map D.φ₁
  have hcommT : ((J.overPullback AddCommGrpCat T).map S'.δ) ≫ φ₁T =
      φ₀T ≫ ((J.overPullback AddCommGrpCat T).map S.δ) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
  let pushT := QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT
  have happ : (D.push.app ⟨op T⟩).toFunctor = pushT := D.push_app_eq_of_comm T hcommT
  let y := (D.F.app ⟨op T⟩).toFunctor.obj x
  let c := (Over.mkIdTerminal (X := X)).from T ≫ S'.zero
  have hc : c ≫ D.α = (Over.mkIdTerminal (X := X)).from T ≫ S.zero := by
    dsimp only [c]
    rw [Category.assoc, D.zero_comp_α]
  let u := ((S'.scaleQZeroIso T).hom.app x).hom
  let v := ((S.scaleQZeroIso T).hom.app y).hom
  let m := ((D.F_scaleCommIso T 0).hom.app x).hom
  let t := (D.trivialQuotObjPushIso T c).hom.hom
  let j := (eqToHom (congrArg (S.trivialQuotObj T) hc)).hom
  let L := S.scalePush T 0
  let P₀ := (D.push.app ⟨op T⟩).toFunctor
  let x₀ := (S'.scalePush T 0).obj x.obj
  let z₀ := (S'.zeroQuotObj T).obj
  have reduce (P : _ ⥤ _) (e : P₀ = P)
      (h : P.map u ≫ (eqToHom (Functor.congr_obj e.symm z₀) ≫ t) ≫ j =
        (eqToHom (Functor.congr_obj e.symm x₀) ≫ m ≫
          eqToHom (congrArg L.obj (Functor.congr_obj e x.obj))) ≫
        (eqToHom (congrArg L.obj (Functor.congr_obj e.symm x.obj)) ≫ v)) :
      P₀.map u ≫ t ≫ j = m ≫ v := by
    subst P
    have finish {C : Type 1} [Category.{1} C] {A B E F H : C}
        (f : A ⟶ B) (g : B ⟶ E) (k : E ⟶ F) (i : A ⟶ H) (l : H ⟶ F)
        (w : f ≫ (𝟙 _ ≫ g) ≫ k = (𝟙 _ ≫ i ≫ 𝟙 _) ≫ (𝟙 _ ≫ l)) :
        f ≫ g ≫ k = i ≫ l := by
      simpa only [Category.comp_id, Category.id_comp] using w
    exact finish (P₀.map u) t j m v h
  apply ObjectProperty.hom_ext
  refine reduce pushT happ ?_
  apply QuotientObject.pushforward_twice_hom_ext (S'.scaleA T 0) (S'.scaleB T 0)
    (S'.scaleComm T 0) φ₀T φ₁T hcommT x.obj
  intro W p
  let G := abelianSheafToGrpSheaf (J.over T)
  let q := (x.obj.torsor.toMap (G.map (S'.scaleA T 0))).hom.app (op W) p
  let a := (x.obj.torsor.toMap (G.map φ₀T)).hom.app (op W) p
  let k := eqToHom (Functor.congr_obj happ.symm z₀) ≫ t
  let l := eqToHom (congrArg L.obj (Functor.congr_obj happ.symm x.obj)) ≫ v
  have hv (z : QuotientObject (J.over T) (S.A.over T) (S.B.over T)
      ((J.overPullback AddCommGrpCat T).map S.δ)) (e : z = y.obj)
      (b : z.torsor.sheaf.obj.obj (op W)) :
      (eqToHom (congrArg L.obj e) ≫ v).toIso.hom.hom.hom.app (op W)
        ((z.torsor.toMap (G.map (S.scaleA T 0))).hom.app (op W) b) =
      (S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op W)
        (abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W) (Multiplicative.ofAdd 0)) := by
    subst z
    exact S.scaleQZeroIso_hom_gen T y W b
  have hu := congrArg (fun k => k.hom.app (op W) q)
    (QuotientIso.pushforwardCarrierMap_toMap φ₀T u)
  have hu' := congrArg ((z₀.torsor.toMap (G.map φ₀T)).hom.app (op W))
    (S'.scaleQZeroIso_hom_gen T x W p)
  have ht := D.trivialQuotObjPushIso_hom_gen T c W
    (abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op W) (Multiplicative.ofAdd 0))
  have hj : ∀ {c₁ c₂ : T ⟶ S.H} (e : c₁ = c₂) (b : _),
      (eqToHom (congrArg (S.trivialQuotObj T) e)).hom.toIso.hom.hom.hom.app (op W)
        ((S.trivialQuotObjTriv T c₁).iso.hom.hom.hom.app (op W) b) =
      (S.trivialQuotObjTriv T c₂).iso.hom.hom.hom.app (op W) b := by
    rintro c₁ _ rfl b
    rfl
  have h0 : (G.map φ₀T).hom.app (op W)
      (abelianSheafToGrpSheafObjEquiv (S'.A.over T) (op W) (Multiplicative.ofAdd 0)) =
      abelianSheafToGrpSheafObjEquiv (S.A.over T) (op W) (Multiplicative.ofAdd 0) := by
    simp only [ofAdd_zero, map_one]
  have hleft := (congrArg (j.toIso.hom.hom.hom.app (op W))
    ((congrArg (k.toIso.hom.hom.hom.app (op W)) (hu.trans hu')).trans ht)).trans
      ((hj hc _).trans (congrArg ((S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op W)) h0))
  have hright := (congrArg (l.toIso.hom.hom.hom.app (op W))
    (D.F_scaleCommIso_hom_gen T 0 x W p)).trans
      (hv (pushT.obj x.obj) (Functor.congr_obj happ.symm x.obj) a)
  exact hleft.trans hright.symm

end ConeQuotientComparison
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
