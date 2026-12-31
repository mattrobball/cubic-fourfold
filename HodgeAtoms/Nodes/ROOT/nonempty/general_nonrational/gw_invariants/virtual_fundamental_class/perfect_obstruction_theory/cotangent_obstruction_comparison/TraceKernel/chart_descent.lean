module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste

public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.descent_transport
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- The pullback of the universal differential, corrected by invertible base
change, descends on a test chart via the chart projection to the moduli stack. -/
theorem traceKernel_chart_descent
    {M N C T Z : StackInGroupoids.{u}}
    (p : M.toSchPseudofunctor ⟶ N.toSchPseudofunctor) (q : C.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    (c : T.toSchPseudofunctor ⟶ C.toSchPseudofunctor) (h : T.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    (δ : c ≫ q ≅ h)
    (l : Z.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (s : Z.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
    (σ : l ≫ p ≅ s ≫ h) :
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} p q
    let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} p q
    let θ : l ≫ p ≅ (s ≫ c) ≫ q :=
      σ ≪≫ Bicategory.whiskerLeftIso s δ.symm ≪≫ (α_ s c q).symm
    let m : Z.toSchPseudofunctor ⟶ U.toSchPseudofunctor := twoFibreProductLift.{u,u+1,u,u+1} p q l (s ≫ c) θ
    let ε : m ≫ π ≅ l := twoFibreProductLift_fstIso p q l (s ≫ c) θ
    let η : m ≫ ρ ≅ s ≫ c := twoFibreProductLift_sndIso p q l (s ≫ c) θ
    ∀ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U) (hZ : IsDeligneMumford Z)
      (hN : IsAlgebraicStack N) (hC : IsAlgebraicStack C) (hT : IsAlgebraicStack T)
      (I : RelativeDmCotangentPresentation p) (A : RelativeDmCotangentPresentation ρ)
      (D : RelativeDmCotangentPresentation s),
      let K := I.cotangentObject hM hN
      let L := dmStackDerivedPullback m hU hZ
      let bc := (RelativeDmCotangentDescent hM hU hN hC p ρ π q
        (twoFibreProductComm p q) I A).val
      ∀ [_hbc : IsIso bc] {V : DerivedCategory (DifferentialStackModules U)}
        (d : V ⟶ A.cotangentObject hU hC),
        L.map (d ≫ inv bc) ≫ (dmDerivedPullbackCompIso π m hM hU hZ).inv.app K ≫
          (dmEtaleDerivedTwoMorphism hM hZ ε).hom.app K ≫
          (RelativeDmCotangentDescent hM hZ hN hT p s l h σ I D).val =
        L.map d ≫ (RelativeDmCotangentDescent hU hZ hC hT ρ s m c η A D).val := by
  intro U π ρ θ m ε η hM hU hZ hN hC hT I A D K L bc hbc V d
  let e : (m ≫ π) ≫ p ≅ s ≫ (c ≫ q) :=
    (α_ m π p) ≪≫ Bicategory.whiskerLeftIso m (twoFibreProductComm p q) ≪≫
      (α_ m ρ q).symm ≪≫ Bicategory.whiskerRightIso η q ≪≫ (α_ s c q)
  have hc : Bicategory.whiskerRightIso ε p ≪≫ σ =
      e ≪≫ Bicategory.whiskerLeftIso s δ := by
    have hv := twoFibreProductLift_comm.{u,u+1,u,u+1} p q l (s ≫ c) θ
    apply Iso.ext
    simp only [e, Iso.trans_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Iso.symm_hom, Category.assoc]
    have ha := reassoc_of% hv
    simpa only [θ, Iso.trans_hom, Category.assoc,
      Bicategory.whiskerLeftIso_hom, Iso.symm_hom, Iso.inv_hom_id_assoc,
      ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.comp_id] using
      ha ((α_ s c q).hom ≫ s ◁ δ.hom)
  have H := cotangentDescentTwoCellTransport hM hZ hN hT ε δ e
    σ hc I D
  have H' := relativeDmCotangentDescent_comp hM hU hZ hN hC hT
    (e := twoFibreProductComm p q) (e' := η) I A D
  rw [H, Iso.hom_inv_id_app_assoc, H', Iso.inv_hom_id_app_assoc]
  rw [← Category.assoc, ← L.map_comp, Category.assoc d, IsIso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
