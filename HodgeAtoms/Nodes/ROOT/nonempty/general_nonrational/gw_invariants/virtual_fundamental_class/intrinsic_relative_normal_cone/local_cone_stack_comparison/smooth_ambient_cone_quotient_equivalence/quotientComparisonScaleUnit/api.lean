module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.scale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonScaleComm.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.pushforward_carrier_map.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] instSheafifyCmp instLocallyBijectiveCmp instSheafifyCmpAll instLocallyBijectiveCmpAll

lemma F_scaleCommIso_unit (T : Over X) (x : S'.Q.obj ⟨op T⟩) :
    (D.F.app ⟨op T⟩).toFunctor.map ((S'.scaleQUnitIso T).hom.app x) ≫
        (D.F_scaleCommIso T 1).hom.app x =
      (S.scaleQUnitIso T).hom.app ((D.F.app ⟨op T⟩).toFunctor.obj x) := by
  let J := Scheme.fppfTopology.over X
  let φ₀T := (J.overPullback AddCommGrpCat T).map D.φ₀
  let φ₁T := (J.overPullback AddCommGrpCat T).map D.φ₁
  have hcommT : ((J.overPullback AddCommGrpCat T).map S'.δ) ≫ φ₁T =
      φ₀T ≫ ((J.overPullback AddCommGrpCat T).map S.δ) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
  let pushT := QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT
  have happ : (D.push.app ⟨op T⟩).toFunctor = pushT := D.push_app_eq_of_comm T hcommT
  let y := (D.F.app ⟨op T⟩).toFunctor.obj x
  let u := ((S'.scaleQUnitIso T).hom.app x).hom
  let v := ((S.scaleQUnitIso T).hom.app y).hom
  let m := ((D.F_scaleCommIso T 1).hom.app x).hom
  let L := S.scalePush T 1
  let P₀ := (D.push.app ⟨op T⟩).toFunctor
  have reduce (P : _ ⥤ _) (e : P₀ = P)
      (h : P.map u ≫ (eqToHom (Functor.congr_obj e.symm ((S'.scalePush T 1).obj x.obj)) ≫
          m ≫ eqToHom (congrArg L.obj (Functor.congr_obj e x.obj))) =
        eqToHom (Functor.congr_obj e.symm x.obj) ≫ v ≫
          eqToHom (congrArg L.obj (Functor.congr_obj e x.obj))) :
      P₀.map u ≫ m = v := by
    subst P
    have finish {C : Type 1} [Category.{1} C] {A B E : C}
        (f : A ⟶ B) (g : B ⟶ E) (k : A ⟶ E)
        (w : f ≫ (𝟙 _ ≫ g ≫ 𝟙 _) = 𝟙 _ ≫ k ≫ 𝟙 _) : f ≫ g = k := by
      simpa only [Category.comp_id, Category.id_comp] using w
    exact finish (P₀.map u) m v h
  apply ObjectProperty.hom_ext
  refine reduce pushT happ ?_
  apply QuotientIso.ext
  apply Iso.ext
  apply Sheaf.Torsor.map_hom_ext
  ext ⟨W⟩ p
  let G := abelianSheafToGrpSheaf (J.over T)
  have hv (z : QuotientObject (J.over T) (S.A.over T) (S.B.over T)
      ((J.overPullback AddCommGrpCat T).map S.δ)) (e : z = y.obj)
      (a : z.torsor.sheaf.obj.obj (op W)) :
      (eqToHom e ≫ v ≫ eqToHom (congrArg L.obj e.symm)).toIso.hom.hom.hom.app (op W) a =
        (z.torsor.toMap (G.map (S.scaleA T 1))).hom.app (op W) a := by
    subst z
    exact S.scaleQUnitIso_hom_gen T y W a
  let a := (x.obj.torsor.toMap (G.map φ₀T)).hom.app (op W) p
  let k := eqToHom (Functor.congr_obj happ.symm ((S'.scalePush T 1).obj x.obj)) ≫
    m ≫ eqToHom (congrArg L.obj (Functor.congr_obj happ x.obj))
  have hu := congrArg (fun k => k.hom.app (op W) p)
    (QuotientIso.pushforwardCarrierMap_toMap φ₀T u)
  have hu' := congrArg ((((S'.scalePush T 1).obj x.obj).torsor.toMap (G.map φ₀T)).hom.app (op W))
    (S'.scaleQUnitIso_hom_gen T x W p)
  exact (congrArg (k.toIso.hom.hom.hom.app (op W)) (hu.trans hu')).trans
    ((D.F_scaleCommIso_hom_gen T 1 x W p).trans
      (hv (pushT.obj x.obj) (Functor.congr_obj happ.symm x.obj) a).symm)

end ConeQuotientComparison
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
