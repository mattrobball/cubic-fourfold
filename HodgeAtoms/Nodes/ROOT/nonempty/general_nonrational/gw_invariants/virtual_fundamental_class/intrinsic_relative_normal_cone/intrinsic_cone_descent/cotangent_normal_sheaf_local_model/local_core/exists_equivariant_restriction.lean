module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartEquiv

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.reduce
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.fibre_transition
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.action_morphism_over_pullback
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.action_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism_over_base
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (mapCompIso map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack
namespace CotangentLocal

attribute [local instance] HasDerivedCategory.standard
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max

open HodgeAtoms.Cones
open scoped Bicategory
set_option quotPrecheck false in
local notation "fstP" => TauCeti.Stack.twoFiberProduct.fst.{1,0}
set_option quotPrecheck false in
local notation "sndP" => TauCeti.Stack.twoFiberProduct.snd.{1,0}
set_option quotPrecheck false in
local notation "liftP" => TauCeti.Stack.twoFiberProduct.lift.{1,0}

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the lift of a cone glued using the change of base recovers the original cone. -/
theorem restriction_lift_iso
    {U V : Scheme.{0}} {X N W : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v : (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : V ⟶ U) (cell : v ≅ HodgeAtoms.schemeStackMap h ≫ u)
    (b : W.toSchPseudofunctor ⟶ (twoFibreProductStack π u).toSchPseudofunctor)
    (j : W.toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor)
    (s : b ≫ sndP π u ≅ j ≫ HodgeAtoms.schemeStackMap h)
    (θ : (b ≫ fstP π u) ≫ π ≅ j ≫ v)
    (ht : ∀ T (w : W.toSchPseudofunctor.obj T),
      (θ.hom.as.app T).toNatTrans.app w =
        (((b.app T).toFunctor.obj w).iso.hom ≫
          (u.app T).toFunctor.map ((s.hom.as.app T).toNatTrans.app w)) ≫
          (cell.inv.as.app T).toNatTrans.app ((j.app T).toFunctor.obj w)) :
    Nonempty (liftP π v (b ≫ fstP π u) j θ ≫ normalFibreRestriction π u v h cell.symm ≅ b) := by
  let L := liftP π v (b ≫ fstP π u) j θ
  let R := normalFibreRestriction π u v h cell.symm
  let H : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    HodgeAtoms.schemeStackMap h
  let e₁ : (L ≫ R) ≫ fstP π u ≅ b ≫ fstP π u :=
    α_ L R _ ≪≫ whiskerLeftIso L (TauCeti.Stack.twoFiberProduct.liftCompFst _ _ _ _ _) ≪≫
      TauCeti.Stack.twoFiberProduct.liftCompFst π v _ _ θ
  let e₂ : (L ≫ R) ≫ sndP π u ≅ j ≫ H :=
    α_ L R _ ≪≫ whiskerLeftIso L (TauCeti.Stack.twoFiberProduct.liftCompSnd _ _ _ _ _) ≪≫
      (α_ L (sndP π v) H).symm ≪≫
      whiskerRightIso (TauCeti.Stack.twoFiberProduct.liftCompSnd π v _ _ θ) H
  refine ⟨(TauCeti.Stack.twoFiberProduct.isoMk π u e₁.symm (s ≪≫ e₂.symm) ?_).symm⟩
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext w
  let y := (j.app T).toFunctor.obj w
  let z := (b.app T).toFunctor.obj w
  let t := (s.hom.as.app T).toNatTrans.app w
  let D := (θ.hom.as.app T).toNatTrans.app w
  let c := (cell.hom.as.app T).toNatTrans.app y
  have he₁ : (e₁.inv.as.app T).toNatTrans.app w = 𝟙 z.fst := by
    change (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 z.fst
    simp only [Category.id_comp]
  have he₂ : (e₂.inv.as.app T).toNatTrans.app w = 𝟙 ((H.app T).toFunctor.obj y) := by
    change (((H.app T).toFunctor.map (𝟙 y) ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    simp only [Category.comp_id]
    exact (H.app T).toFunctor.map_id y
  have hR : (((L ≫ R).app T).toFunctor.obj w).iso.hom = D ≫ c ≫ 𝟙 _ := by rfl
  change (π.app T).toFunctor.map ((e₁.inv.as.app T).toNatTrans.app w) ≫ 𝟙 _ ≫
    (((L ≫ R).app T).toFunctor.obj w).iso.hom ≫ 𝟙 _ =
      𝟙 _ ≫ z.iso.hom ≫ 𝟙 _ ≫ (u.app T).toFunctor.map
        (t ≫ (e₂.inv.as.app T).toNatTrans.app w)
  erw [he₁, he₂, hR]
  dsimp only [D, c]
  rw [ht]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]
  have hc := congrArg (fun m => (m.as.app T).toNatTrans.app y) cell.inv_hom_id
  change (cell.inv.as.app T).toNatTrans.app y ≫ (cell.hom.as.app T).toNatTrans.app y = 𝟙 _ at hc
  erw [(π.app T).toFunctor.map_id z.fst, Category.id_comp, hc, Category.comp_id, Category.comp_id t]

set_option backward.isDefEq.respectTransparency false in
theorem exists_equivariant_restriction
    {S U V : Scheme.{0}} {X N Z : StackInGroupoids.{0}}
    {π : N.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {u : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {v : (schemeStack V).toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (h : V ⟶ U) (cell : v ≅ HodgeAtoms.schemeStackMap h ≫ u)
    {q : Z.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {pu : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {pv : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (hu : u ≫ p ≅ pu) (hv : v ≫ p ≅ pv)
    (A : PointedContractingA1Action X N π p)
    (B : PointedContractingA1Action (schemeStack U) Z q pu)
    (a : EquivariantMorphism B (A.pullback u pu hu)) :
    let H : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor := HodgeAtoms.schemeStackMap h
    let base : H ≫ pu ≅ pv := (whiskerLeftIso H hu).symm ≪≫ (α_ H u p).symm ≪≫
      whiskerRightIso cell.symm p ≪≫ hv
    ∃ L : EquivariantMorphism (B.pullback H pv base) (A.pullback v pv hv),
      Nonempty (L.φ ≫ normalFibreRestriction π u v h cell.symm ≅
        TauCeti.Stack.twoFiberProduct.fst.{1,0} q H ≫ a.φ) := by
  intro H base
  obtain ⟨P,hP,_⟩ := B.exists_actionMorphismOver_pullback H pv base
  obtain ⟨E,hE,_⟩ := a.exists_actionMorphismOver (fun T => (a.zeroMod_actMod_over T).1)
    (fun T => (a.zeroMod_actMod_over T).2)
  obtain ⟨D,hD,_⟩ := E.exists_comp P
  obtain ⟨Q,hQ,_⟩ := D.exists_of_iso (ρ_ H)
  obtain ⟨G,hG,hGo⟩ := A.exists_actionMorphismOver_pullback u pu hu
  obtain ⟨M,hM,hMo⟩ := G.exists_comp Q
  obtain ⟨J,hJ,hJo⟩ := M.exists_of_iso cell.symm
  obtain ⟨K,hK,hKo⟩ := A.exists_actionMorphismOver_pullback v pv hv
  obtain ⟨L,hL⟩ := J.exists_equivariantMorphism_lift _ K hK hKo
  refine ⟨L, ?_⟩
  have eq : Q.q = fstP q H ≫ a.φ := by rw [hQ,hD,hE,hP]
  rw [← eq, hL]
  obtain ⟨g,og,zg,ag,g₁,g₂,g₃,g₄,g₅,g₆⟩ := G
  obtain ⟨m,om,zm,am,m₁,m₂,m₃,m₄,m₅,m₆⟩ := M
  obtain ⟨j,oj,zj,aj,j₁,j₂,j₃,j₄,j₅,j₆⟩ := J
  dsimp only at hG hM hJ hGo hMo hJo ⊢
  subst hJ hM hG
  refine restriction_lift_iso (W := twoFibreProductStack q H) h cell Q.q (sndP q H) Q.over oj ?_
  intro T w
  exact (hJo T.as.unop w).trans ((Category.id_comp _).trans
    (congrArg (· ≫ _) ((hMo T.as.unop w).trans ((Category.id_comp _).trans
      (congrArg (· ≫ _) ((hGo T.as.unop _).trans (Category.id_comp _)))))))

end CotangentLocal
end HodgeAtoms.Stack
