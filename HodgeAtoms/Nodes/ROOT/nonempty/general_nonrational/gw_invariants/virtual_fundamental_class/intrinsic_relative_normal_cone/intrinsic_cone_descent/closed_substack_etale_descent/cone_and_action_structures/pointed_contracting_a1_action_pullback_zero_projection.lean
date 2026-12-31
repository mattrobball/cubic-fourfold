module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.two_fibre_product_universal_comm_app

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩

set_option backward.isDefEq.respectTransparency false in
/-- The base-changed zero map projects to the old zero section. -/
@[blueprint "pointed_contracting_a1_action_pullback_zero_projection"]
theorem PointedContractingA1Action.pullbackZeroProjectionComparison
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    ∃ (eProj : maps.1.1 ≫ first ≅ g ≫ A.zeroSection),
    ∀ (T : Scheme.{u}) (y : fibre(Y, T)),
      let e := atTest(maps.1.1, T).obj y
      let η := (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y
      atTest(q, T).map η ≫
        (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(g, T).obj y) =
      e.iso.hom ≫ atTest(g, T).map ((maps.1.2.hom.as.app ⟨op T⟩).toNatTrans.app y) := by
  let θ := α_ g A.zeroSection q ≪≫ whiskerLeftIso g A.zeroSection_over ≪≫ ρ_ g ≪≫ (λ_ g).symm
  let eProj : (A.pullbackMaps g pY gOver).1.1 ≫
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g ≅ g ≫ A.zeroSection :=
    twoFibreProductLift_fstIso.{u, u + 1} q g (g ≫ A.zeroSection) (𝟙 _) θ
  refine ⟨eProj, ?_⟩
  intro T y
  have hθ : (θ.hom.as.app ⟨op T⟩).toNatTrans.app y =
      (A.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app (atTest(g, T).obj y) := by
    simp [θ]
    erw [Category.comp_id]
  have h := twoFibreProduct_universal_comm_app.{u, u + 1} q g _ θ
    (twoFibreProductLift.{u, u + 1} q g (g ≫ A.zeroSection) (𝟙 _) θ)
    eProj
    (twoFibreProductLift_sndIso.{u, u + 1} q g (g ≫ A.zeroSection) (𝟙 _) θ)
    (twoFibreProductLift_comm.{u, u + 1} q g (g ≫ A.zeroSection) (𝟙 _) θ) ⟨op T⟩ y
  rw [hθ] at h
  exact h

end HodgeAtoms.Cones
