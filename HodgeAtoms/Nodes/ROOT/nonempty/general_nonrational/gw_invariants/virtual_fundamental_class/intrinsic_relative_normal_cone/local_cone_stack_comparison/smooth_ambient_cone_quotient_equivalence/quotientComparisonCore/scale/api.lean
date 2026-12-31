module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.module_scalar_data

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Cones
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

namespace ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] instSheafifyCmp instLocallyBijectiveCmp instSheafifyCmpAll instLocallyBijectiveCmpAll

/-- Intertwining isomorphism `S'.scaleQ T r ⋙ F_T ≅ F_T ⋙ S.scaleQ T r` on `S'.Q(T)`. -/
def F_scaleCommIso (T : Over X) (r : Γ(T.left, ⊤)) :
    S'.scaleQ T r ⋙ (D.F.app ⟨op T⟩).toFunctor ≅
      (D.F.app ⟨op T⟩).toFunctor ⋙ S.scaleQ T r := by
  let J := Scheme.fppfTopology.over X
  let φ₀T := (J.overPullback AddCommGrpCat T).map D.φ₀
  let φ₁T := (J.overPullback AddCommGrpCat T).map D.φ₁
  have hcommT : ((J.overPullback AddCommGrpCat T).map S'.δ) ≫ φ₁T =
      φ₀T ≫ ((J.overPullback AddCommGrpCat T).map S.δ) := by
    rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, D.comm]
  let pushT := QuotientObject.pushforward (J := J.over T) φ₀T φ₁T hcommT
  have happ : (D.push.app ⟨op T⟩).toFunctor = pushT := D.push_app_eq_of_comm T hcommT
  have hAcomm : φ₀T ≫ S.scaleA T r = S'.scaleA T r ≫ φ₀T :=
    linearFormsSliceScale_comm D.dq S'.eA S.eA S'.addA S.addA D.φ₀ D.dual_φ₀ T r
  have hBcomm : φ₁T ≫ S.scaleB T r = S'.scaleB T r ≫ φ₁T :=
    linearFormsSliceScale_comm D.f S'.eB S.eB S'.addB S.addB D.φ₁ D.dual_φ₁ T r
  let coh := QuotientObject.pushforward_coherence (J := J.over T)
  let c1 := coh.choose_spec.choose (S'.scaleA T r) (S'.scaleB T r) (S'.scaleComm T r) φ₀T φ₁T hcommT
  let c2 := coh.choose_spec.choose φ₀T φ₁T hcommT (S.scaleA T r) (S.scaleB T r) (S.scaleComm T r)
  have heq : QuotientObject.pushforward (J := J.over T) (S'.scaleA T r ≫ φ₀T) (S'.scaleB T r ≫ φ₁T)
        (by rw [← Category.assoc, S'.scaleComm T r, Category.assoc, hcommT, Category.assoc]) =
      QuotientObject.pushforward (J := J.over T) (φ₀T ≫ S.scaleA T r) (φ₁T ≫ S.scaleB T r)
        (by rw [← Category.assoc, hcommT, Category.assoc, S.scaleComm T r, Category.assoc]) :=
    QuotientObject.pushforward_congr hAcomm.symm hBcomm.symm _ _
  let ambIso : S'.scalePush T r ⋙ pushT ≅ pushT ⋙ S.scalePush T r :=
    c1.symm ≪≫ eqToIso heq ≪≫ c2
  refine S.liftNatIsoQ T ?_
  have hL : (S'.scaleQ T r ⋙ (D.F.app ⟨op T⟩).toFunctor) ⋙ (S.incl.app ⟨op T⟩).toFunctor =
      (S'.incl.app ⟨op T⟩).toFunctor ⋙ (S'.scalePush T r ⋙ pushT) := by
    change S'.scaleQ T r ⋙ (S'.incl.app ⟨op T⟩).toFunctor ⋙ (D.push.app ⟨op T⟩).toFunctor = _
    exact congrArg (fun P => (S'.incl.app ⟨op T⟩).toFunctor ⋙ (S'.scalePush T r ⋙ P)) happ
  have hR : ((D.F.app ⟨op T⟩).toFunctor ⋙ S.scaleQ T r) ⋙ (S.incl.app ⟨op T⟩).toFunctor =
      (S'.incl.app ⟨op T⟩).toFunctor ⋙ (pushT ⋙ S.scalePush T r) := by
    change ((S'.incl.app ⟨op T⟩).toFunctor ⋙ (D.push.app ⟨op T⟩).toFunctor) ⋙ S.scalePush T r = _
    exact congrArg (fun P => (S'.incl.app ⟨op T⟩).toFunctor ⋙ (P ⋙ S.scalePush T r)) happ
  exact eqToIso hL ≪≫ Functor.isoWhiskerLeft (S'.incl.app ⟨op T⟩).toFunctor ambIso ≪≫ (eqToIso hR).symm

end ConeQuotientComparison
end HodgeAtoms.Stack.SmoothAmbientConeQuotient
