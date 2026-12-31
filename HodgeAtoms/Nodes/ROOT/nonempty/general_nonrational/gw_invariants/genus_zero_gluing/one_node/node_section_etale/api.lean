module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_etale_lift.api
import all HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import all HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.corner
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Lift a cone through a presentation of a pullback, preserving the property
of its comparison map after the second base change. -/
theorem nodeSectionEtale {M B U C D Q : StackInGroupoids.{0}} {P : BaseHomProperty.{0}}
    (p : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (r : C.toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (l : U.toSchPseudofunctor ⟶ (twoFibreProductStack p r).toSchPseudofunctor)
    (hl : StackInGroupoids.Hom.IsFiberwiseEquiv (X := U) (Y := twoFibreProductStack p r) l)
    (n : D.toSchPseudofunctor ⟶ C.toSchPseudofunctor)
    {γ : D.toSchPseudofunctor ⟶ B.toSchPseudofunctor} (σ : n ≫ r ≅ γ)
    {g : Q.toSchPseudofunctor ⟶ M.toSchPseudofunctor}
    {q : Q.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (c : g ≫ p ≅ q ≫ γ)
    (he : IsRepresentableWith P (twoFibreProductLift.{0,1} p γ g q c)) :
    let a := l ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} p r
    let b := l ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} p r
    ∃ (ν : Q.toSchPseudofunctor ⟶ U.toSchPseudofunctor)
      (α : ν ≫ a ≅ g) (β : ν ≫ b ≅ q ≫ n),
      IsRepresentableWith P (twoFibreProductLift.{0,1} b n ν q β) ∧
      ∀ V x, (p.app V).toFunctor.map (cellAt α.hom V x) ≫ cellAt c.hom V x =
        cellAt (twoFibreProductComm p r).hom V ((l.app V).toFunctor.obj ((ν.app V).toFunctor.obj x)) ≫
        (r.app V).toFunctor.map (cellAt β.hom V x) ≫ cellAt σ.hom V ((q.app V).toFunctor.obj x) := by
  let a := l ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} p r
  let b := l ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} p r
  have h₀ := isTwoCartesianWithCell_of_isFiberwiseEquiv
    (i := TauCeti.Stack.twoFiberProduct.snd.{1,0} p r) (i' := b) (c := (ρ_ b).symm)
    hl (StackInGroupoids.Hom.isFiberwiseEquiv_id C)
  obtain ⟨δ,hd,hδ⟩ := withCell_paste_components (nodeProductCell p r) h₀
  let ε := δ ≪≫ Bicategory.whiskerLeftIso b (λ_ r)
  have hε := withCell_of_bottom hd ε (λ_ r) (fun _ _ => rfl)
  have hε' (V) (x : U.toSchPseudofunctor.obj V) :
      cellAt ε.hom V x = cellAt (twoFibreProductComm p r).hom V ((l.app V).toFunctor.obj x) := by
    change cellAt δ.hom V x ≫ 𝟙 _ = _
    rw [hδ]
    change (_ ≫ (r.app V).toFunctor.map (𝟙 _)) ≫ 𝟙 _ = _
    simp
  let θ := c ≪≫ Bicategory.whiskerLeftIso q σ.symm ≪≫ (α_ q n r).symm
  obtain ⟨ν,α,β,hν⟩ := exists_lift_of_withCell hε g (q ≫ n) θ
  have eq (V) (x : Q.toSchPseudofunctor.obj V) :
      (p.app V).toFunctor.map (cellAt α.hom V x) ≫ cellAt c.hom V x =
        cellAt ε.hom V ((ν.app V).toFunctor.obj x) ≫
        (r.app V).toFunctor.map (cellAt β.hom V x) ≫ cellAt σ.hom V ((q.app V).toFunctor.obj x) := by
    rw [← Category.assoc, ← hν, Category.assoc]
    have hi : cellAt σ.inv V ((q.app V).toFunctor.obj x) ≫
        cellAt σ.hom V ((q.app V).toFunctor.obj x) = 𝟙 _ :=
      congrArg (fun t => cellAt t V ((q.app V).toFunctor.obj x)) σ.inv_hom_id
    change _ = _ ≫ (cellAt c.hom V x ≫ cellAt σ.inv V ((q.app V).toFunctor.obj x) ≫ 𝟙 _) ≫ _
    rw [Category.comp_id, Category.assoc, hi]
    exact congrArg ((p.app V).toFunctor.map (cellAt α.hom V x) ≫ ·) (Category.comp_id (cellAt c.hom V x)).symm
  refine ⟨ν,α,β,?_,fun V x => by rw [eq, hε']⟩
  obtain ⟨τ,ht,hτ⟩ := withCell_paste_components hε (nodeProductCell b n)
  let s := TauCeti.Stack.twoFiberProduct.snd.{1,0} b n
  let t := TauCeti.Stack.twoFiberProduct.fst.{1,0} b n
  have hs := withCell_of_bottom ht (τ ≪≫ Bicategory.whiskerLeftIso s σ) σ (fun _ _ => rfl)
  let v := twoFibreProductLift.{0,1} b n ν q β
  let i := twoFibreProductLift_fstIso.{0,1} b n ν q β
  let j := twoFibreProductLift_sndIso.{0,1} b n ν q β
  refine nodeEtaleLift (Q := Q) hs v ((α_ v t a).symm ≪≫ Bicategory.whiskerRightIso i a ≪≫ α) j ?_ he
  intro V x
  change (p.app V).toFunctor.map (𝟙 _ ≫ (a.app V).toFunctor.map (𝟙 _) ≫ cellAt α.hom V x) ≫ _ =
    (cellAt τ.hom V ((v.app V).toFunctor.obj x) ≫ cellAt σ.hom V ((q.app V).toFunctor.obj x)) ≫
    (γ.app V).toFunctor.map (𝟙 _)
  rw [hτ]
  rw [(a.app V).toFunctor.map_id, (γ.app V).toFunctor.map_id, Category.id_comp, Category.id_comp,
    Category.comp_id, Category.assoc]
  exact eq V x

end HodgeAtoms.Stack
