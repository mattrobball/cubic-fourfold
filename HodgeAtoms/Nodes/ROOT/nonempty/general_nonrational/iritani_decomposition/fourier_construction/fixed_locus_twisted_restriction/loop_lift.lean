module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.unit_cell
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_change_of_first_factor_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.cartesian_lift
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_square_cell
public section


namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

theorem bigJFixed_loop_lift {X X' S W : StackInGroupoids.{u}}
    (f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (f' : X'.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (v : W.toSchPseudofunctor ⟶ S.toSchPseudofunctor)
    (g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (e : g ≫ f ≅ f' ≫ 𝟙 S.toSchPseudofunctor)
    (b : W.toSchPseudofunctor ⟶ W.toSchPseudofunctor) (u : b ≅ 𝟙 _) :
    let h := 𝟙 S.toSchPseudofunctor
    let ep := Bicategory.whiskerRightIso u v ≪≫ (λ_ v) ≪≫ (ρ_ v).symm
    let Z : StackInGroupoids.{u} := twoFibreProductStack f' v
    let πX' : Z.toSchPseudofunctor ⟶ X'.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f' v
    let πW : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f' v
    let θZ : πX' ≫ f' ≅ πW ≫ v := twoFibreProductComm.{u, u + 1} f' v
    ∃ (φ1 : Z.toSchPseudofunctor ⟶ (twoFibreProductStack f v).toSchPseudofunctor)
      (e1 : φ1 ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v ≅ πX' ≫ g)
      (e2 : φ1 ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v ≅ πW ≫ b),
      (e1.hom ▷ f ≫
          ((α_ πX' g f).hom ≫ πX' ◁ e.hom ≫ (α_ πX' f' h).inv ≫
            θZ.hom ▷ h ≫ (α_ πW v h).hom ≫ πW ◁ ep.inv ≫
            (α_ πW (b) v).inv) =
        (α_ φ1 (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) f).hom ≫
          φ1 ◁ (twoFibreProductComm.{u, u + 1} f v).hom ≫
          (α_ φ1 (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v) v).inv ≫
          e2.hom ▷ v) ∧
      IsTwoCartesianWithCell (F := twoFibreProductStack f v) (X := X) (F' := Z) (X' := X')
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v) g φ1 πX' e1 := by
  intro h ep Z πX' πW θZ
  obtain ⟨φ1,e1,e2,hφ1_coh,-⟩ := cartesianLift_projection (X := X) (X' := X') (S := S)
    (W := W) f f' v g e b u
  let ρ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f v
  let σ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f v
  have hc := cartesianLift_unit_coherence πX' πW g f f' v (b) u φ1 ρ σ
    e θZ (twoFibreProductComm.{u, u + 1} f v) e1 e2 hφ1_coh
  have hcart := twoFibreProduct_changeOfFirstFactor_lift_isEquivalence
    (X := X') (Y := X) (Z := S) (B := W)
    f' f v g (e ≪≫ ρ_ f') φ1 e1
    (e2 ≪≫ Bicategory.whiskerLeftIso πW u ≪≫ ρ_ πW) hc
  refine ⟨φ1,e1,e2,hφ1_coh,?_⟩
  have hs : IsTwoCartesianWithCell (F := X') (X := X) (F' := Z) (X' := twoFibreProductStack f v)
      g ρ πX' φ1 e1.symm := by
    refine IsTwoCartesianWithCell.of_square
      ⟨X'.isGroupoid,X.isGroupoid,(twoFibreProductStack f v).isGroupoid,
       Z.toSchPseudofunctor,πX',φ1,e1.symm,?_⟩ rfl HEq.rfl HEq.rfl HEq.rfl
    intro T
    have hi : Pseudofunctor.StrongTrans.isoApp e1.symm ⟨T⟩ =
        Iso.mk (e1.inv.as.app ⟨T⟩) (e1.hom.as.app ⟨T⟩)
          (congrArg (fun m => m.as.app ⟨T⟩) e1.inv_hom_id)
          (congrArg (fun m => m.as.app ⟨T⟩) e1.hom_inv_id) := by
      apply Iso.ext
      exact Pseudofunctor.StrongTrans.isoApp_hom _ _
    rw [hi]
    exact hcart T
  obtain ⟨⟨_,_,_,Y,k,l,d,hd⟩,ha,hk,hl,he⟩ := hs.exists_square
  change Y = Z.toSchPseudofunctor at ha
  subst Y
  have hk₁ : k = πX' := eq_of_heq hk
  subst k
  have hl₁ : l = φ1 := eq_of_heq hl
  subst l
  have hd₁ : d = e1.symm := eq_of_heq he
  subst d
  obtain ⟨Y,hY,h₁,h₂,h₃⟩ := twoCartesianSquare_swap_exact
    (right := g) (bottom := ρ) (⟨X'.isGroupoid,X.isGroupoid,(twoFibreProductStack f v).isGroupoid,
       Z.toSchPseudofunctor,πX',φ1,e1.symm,hd⟩)
  exact IsTwoCartesianWithCell.of_square Y hY h₁ h₂ h₃

end HodgeAtoms.Stack
