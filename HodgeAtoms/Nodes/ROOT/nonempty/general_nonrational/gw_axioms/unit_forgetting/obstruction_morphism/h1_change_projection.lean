module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Change the chosen universal curve projections and the insertion by invertible
modifications. The contraction still projects to the marked point and its comparison
with the original contraction uses the canonical lifts of the modifications. -/
theorem forgettingChangeProjection
    {B C B' C' : SchPseudofunctor.{0}}
    {q q₀ : C ⟶ B} {i i₀ : C ⟶ B'} {q' q₀' : C' ⟶ B'}
    (eq : q ≅ q₀) (ei : i ≅ i₀) (eq' : q' ≅ q₀')
    (r : TauCeti.Stack.twoFiberProduct q₀' i₀ ⟶ TauCeti.Stack.twoFiberProduct q₀ q₀)
    (e : r ≫ TauCeti.Stack.twoFiberProduct.fst q₀ q₀ ≅
      TauCeti.Stack.twoFiberProduct.snd q₀' i₀) :
    let a := TauCeti.Stack.twoFiberProduct.fst q₀' i₀
    let b := TauCeti.Stack.twoFiberProduct.snd q₀' i₀
    let c := TauCeti.Stack.twoFiberProduct.fst q₀ q₀
    let d := TauCeti.Stack.twoFiberProduct.snd q₀ q₀
    let x := TauCeti.Stack.twoFiberProduct.lift q' i a b
      (whiskerLeftIso a eq' ≪≫ TauCeti.Stack.twoFiberProduct.iso q₀' i₀ ≪≫
        whiskerLeftIso b ei.symm)
    let y := TauCeti.Stack.twoFiberProduct.lift q q c d
      (whiskerLeftIso c eq ≪≫ TauCeti.Stack.twoFiberProduct.iso q₀ q₀ ≪≫
        whiskerLeftIso d eq.symm)
    ∃ R : TauCeti.Stack.twoFiberProduct q' i ⟶ TauCeti.Stack.twoFiberProduct q q,
      Nonempty (R ≫ TauCeti.Stack.twoFiberProduct.fst q q ≅
        TauCeti.Stack.twoFiberProduct.snd q' i) ∧
      Nonempty (x ≫ R ≅ r ≫ y) := by
  intro a b c d x y
  let hx : ∀ T, (x.app T).toFunctor.IsEquivalence :=
    twoFiberProduct_lift_app_isEquivalence_of_iso eq' ei
  let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence x
  let s := TauCeti.Stack.twoFiberProduct.snd q' i
  let t := TauCeti.Stack.twoFiberProduct.fst q q
  let f := r ≫ y
  let ha : x ≫ s ≅ b :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd q' i a b
      (whiskerLeftIso a eq' ≪≫ TauCeti.Stack.twoFiberProduct.iso q₀' i₀ ≪≫
        whiskerLeftIso b ei.symm)
  let hb : y ≫ t ≅ c :=
    TauCeti.Stack.twoFiberProduct.liftCompFst q q c d
      (whiskerLeftIso c eq ≪≫ TauCeti.Stack.twoFiberProduct.iso q₀ q₀ ≪≫
        whiskerLeftIso d eq.symm)
  let h : f ≫ t ≅ x ≫ s :=
    (α_ r y t) ≪≫ whiskerLeftIso r hb ≪≫ e ≪≫ ha.symm
  refine ⟨E.inv ≫ f, ⟨?_⟩, ⟨?_⟩⟩
  · exact (α_ E.inv f t) ≪≫ whiskerLeftIso E.inv h ≪≫
      (α_ E.inv x s).symm ≪≫ whiskerRightIso E.counit s ≪≫ (λ_ s)
  · exact (α_ x E.inv f).symm ≪≫ whiskerRightIso E.unit.symm f ≪≫ (λ_ f)

end HodgeAtoms.Stack
