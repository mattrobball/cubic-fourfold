module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.api

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] instSheafifyCmp instLocallyBijectiveCmp instSheafifyCmpAll instLocallyBijectiveCmpAll

/-- Generator evaluation formula for `zeroPushIso`. -/
lemma zeroPushIso_hom_gen (T : Over X) (W : Over T)
    (g : ((abelianSheafToGrpSheaf ((Scheme.fppfTopology.over X).over T)).obj (S'.A.over T)).obj.obj (op W)) :
    let J := Scheme.fppfTopology.over X
    let φ₀T := (J.overPullback AddCommGrpCat T).map D.φ₀
    let φ₁T := (J.overPullback AddCommGrpCat T).map D.φ₁
    let hcommT : ((J.overPullback AddCommGrpCat T).map S'.δ) ≫ φ₁T =
        φ₀T ≫ ((J.overPullback AddCommGrpCat T).map S.δ) := by
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
    let pushT := QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT
    let happ : (D.push.app ⟨op T⟩).toFunctor = pushT := D.push_app_eq_of_comm T hcommT
    (eqToHom (show pushT.obj (S'.zeroQuotObj T).obj =
        ((D.F.app ⟨op T⟩).toFunctor.obj (S'.zeroQuotObj T)).obj from by
          rw [← happ]; rfl) ≫ (D.zeroPushIso T).hom.hom).toIso.hom.hom.hom.app (op W)
        (((show QuotientObject ((Scheme.fppfTopology.over X).over T) (S'.A.over T) (S'.B.over T)
            (((Scheme.fppfTopology.over X).overPullback AddCommGrpCat T).map S'.δ) from
            (S'.zeroQuotObj T).obj).torsor.toMap
          ((abelianSheafToGrpSheaf (J.over T)).map φ₀T)).hom.app (op W)
            ((S'.zeroQuotObjTriv T).iso.hom.hom.hom.app (op W) g)) =
      (S.zeroQuotObjTriv T).iso.hom.hom.hom.app (op W)
        (((abelianSheafToGrpSheaf (J.over T)).map φ₀T).hom.app (op W) g) := by

  intro J φ₀T φ₁T hcommT pushT happ
  let c := (Over.mkIdTerminal (X := X)).from T ≫ S'.zero
  have e : c ≫ D.α = (Over.mkIdTerminal (X := X)).from T ≫ S.zero := by
    dsimp only [c]
    rw [Category.assoc, D.zero_comp_α]
  have cast_triv {a b : T ⟶ S.H} (h : a = b) (q : _) :
      (eqToHom (congrArg (S.trivialQuotObj T) h)).hom.toIso.hom.hom.hom.app (op W)
        ((S.trivialQuotObjTriv T a).iso.hom.hom.hom.app (op W) q) =
      (S.trivialQuotObjTriv T b).iso.hom.hom.hom.app (op W) q := by
    subst b
    rfl
  exact (congrArg ((eqToHom (congrArg (S.trivialQuotObj T) e)).hom.toIso.hom.hom.hom.app (op W))
    (D.trivialQuotObjPushIso_hom_gen T c W g)).trans (cast_triv e _)

end ConeQuotientComparison
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
