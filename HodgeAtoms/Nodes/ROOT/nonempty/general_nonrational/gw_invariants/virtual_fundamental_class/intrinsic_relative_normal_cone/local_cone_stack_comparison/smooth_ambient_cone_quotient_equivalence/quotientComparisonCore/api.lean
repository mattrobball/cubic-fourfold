module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] instSheafifyCmp instLocallyBijectiveCmp instSheafifyCmpAll instLocallyBijectiveCmpAll

/-- Generator evaluation formula for `trivialQuotObjPushIso`. -/
lemma trivialQuotObjPushIso_hom_gen (T : Over X) (c : T ⟶ S'.H) (W : Over T)
    (g : ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).obj (S'.A.over T)).obj.obj (op W)) :
    let J := Scheme.fppfTopology.over X
    let φ₀T := (J.overPullback AddCommGrpCat T).map D.φ₀
    let φ₁T := (J.overPullback AddCommGrpCat T).map D.φ₁
    let hcommT : ((J.overPullback AddCommGrpCat T).map S'.δ) ≫ φ₁T =
        φ₀T ≫ ((J.overPullback AddCommGrpCat T).map S.δ) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
    let pushT := QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT
    let happ : (D.push.app ⟨op T⟩).toFunctor = pushT := D.push_app_eq_of_comm T hcommT
    (eqToHom (show pushT.obj (S'.trivialQuotObj T c).obj =
        ((D.F.app ⟨op T⟩).toFunctor.obj (S'.trivialQuotObj T c)).obj from by
          rw [← happ]; rfl) ≫ (D.trivialQuotObjPushIso T c).hom.hom).toIso.hom.hom.hom.app (op W)
        (((show QuotientObject ((Scheme.fppfTopology.over X).over T) (S'.A.over T) (S'.B.over T)
            (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S'.δ) from
            (S'.trivialQuotObj T c).obj).torsor.toMap
          ((abelianSheafToGrpSheaf (J.over T)).map φ₀T)).hom.app (op W)
            ((S'.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op W) g)) =
      (S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.hom.hom.app (op W)
        (((abelianSheafToGrpSheaf (J.over T)).map φ₀T).hom.app (op W) g) := by
  intro J φ₀T φ₁T hcommT pushT happ
  let G' := (abelianSheafToGrpSheaf (J.over T)).obj (S'.A.over T)
  let G := (abelianSheafToGrpSheaf (J.over T)).obj (S.A.over T)
  let φGrp := (abelianSheafToGrpSheaf (J.over T)).map φ₀T
  let x : QuotientObject ((Scheme.fppfTopology.over X).over T) (S'.A.over T) (S'.B.over T)
      (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S'.δ) :=
    (S'.trivialQuotObj T c).obj
  let y : QuotientObject ((Scheme.fppfTopology.over X).over T) (S.A.over T) (S.B.over T)
      (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S.δ) :=
    (S.trivialQuotObj T (c ≫ D.α)).obj
  let uTriv : (Sheaf.Torsor.trivial G').sheaf ⟶ (Sheaf.Torsor.trivial G).sheaf :=
    ObjectProperty.homMk
      { app := fun V => ↾fun h => φGrp.hom.app V h
        naturality := fun {V₁ V₂} f => by ext h; exact NatTrans.naturality_apply φGrp.hom f h }
  let u : x.torsor.sheaf ⟶ y.torsor.sheaf :=
    (S'.trivialQuotObjTriv T c).iso.inv.hom ≫ uTriv ≫ (S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.hom
  have hu (V : (Over T)ᵒᵖ) (a : G'.obj.obj V) (p : x.torsor.sheaf.obj.obj V) :
      u.hom.app V (a • p) = φGrp.hom.app V a • u.hom.app V p := by
    have hsm := (S'.trivialQuotObjTriv T c).iso.inv.map_smul V a p
    refine (congrArg (fun z => (S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.hom.hom.app V
        (φGrp.hom.app V z)) hsm).trans ?_
    rw [Sheaf.Torsor.trivial_smul (G := G') a
      ((S'.trivialQuotObjTriv T c).iso.inv.hom.hom.app V p)]
    let q : G'.obj.obj V := (S'.trivialQuotObjTriv T c).iso.inv.hom.hom.app V p
    change (ConcreteCategory.hom ((S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.hom.hom.app V))
        ((ConcreteCategory.hom (φGrp.hom.app V)) (a * q)) =
      (ConcreteCategory.hom (φGrp.hom.app V)) a •
        (ConcreteCategory.hom ((S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.hom.hom.app V))
          ((ConcreteCategory.hom (φGrp.hom.app V)) q)
    have hmul : ∀ (x y : G'.obj.obj V),
        (ConcreteCategory.hom (φGrp.hom.app V)) (x * y) =
          (ConcreteCategory.hom (φGrp.hom.app V)) x *
            (ConcreteCategory.hom (φGrp.hom.app V)) y :=
      fun x y => map_mul (φGrp.hom.app V).hom x y
    rw [hmul a q]
    exact (S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.map_smul V (φGrp.hom.app V a)
      (φGrp.hom.app V q)
  have h1 : (eqToHom (show pushT.obj x =
        ((D.F.app ⟨op T⟩).toFunctor.obj (S'.trivialQuotObj T c)).obj from by
        rw [← happ]; rfl) ≫ (D.trivialQuotObjPushIso T c).hom.hom).toIso.hom.hom.hom.app (op W)
      ((x.torsor.toMap φGrp).hom.app (op W) ((S'.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op W) g)) =
      (x.torsor.mapLift (φ := φGrp) u hu).hom.hom.app (op W)
        ((x.torsor.toMap φGrp).hom.app (op W) ((S'.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op W) g)) := by
    dsimp only [trivialQuotObjPushIso, ObjectProperty.homMk, Iso.trans, eqToIso]
    erw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rfl
  exact h1.trans ((toMap_mapLift_app (P := x.torsor) (φ := φGrp) (R := y.torsor) u hu (op W)
      ((S'.trivialQuotObjTriv T c).iso.hom.hom.hom.app (op W) g)).trans
    (congrArg (fun z => (S.trivialQuotObjTriv T (c ≫ D.α)).iso.hom.hom.hom.app (op W) (φGrp.hom.app (op W) z))
      (congrArg (fun k => k.hom.hom.app (op W) g) (S'.trivialQuotObjTriv T c).iso.hom_inv_id)))

end ConeQuotientComparison

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
