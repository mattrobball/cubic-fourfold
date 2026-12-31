module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_pullback_cover
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.forgetting_piece_square_cell

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
set_option backward.isDefEq.respectTransparency false

/-- Lift a commuting square of charts to the Cartesian stack. Both
projections retain the specified chart comparison, with the same cell. -/
theorem bigJFixed_chart_lifts {P S D C V W : StackInGroupoids.{0}}
    {U T : Scheme.{0}}
    {w : St[P] ⟶ St[S]} {p : St[P] ⟶ St[D]} {γ : St[D] ⟶ St[C]} {h : St[S] ⟶ St[C]}
    {e : w ≫ h ≅ p ≫ γ} (hc : IsTwoCartesianWithCell h γ w p e)
    (a : St[V] ⟶ St[S]) (b : St[schemeStack U] ⟶ St[C]) (j : St[V] ⟶ St[schemeStack U])
    (c : j ≫ b ≅ a ≫ h)
    (d₀ : St[W] ⟶ St[D]) (k : St[W] ⟶ St[schemeStack U]) (g : d₀ ≫ γ ≅ k ≫ b)
    (l : St[schemeStack T] ⟶ St[V]) (r : St[schemeStack T] ⟶ St[W])
    (s : l ≫ j ≅ r ≫ k) (hs : IsTwoCartesian l r j k) :
    ∃ (u : St[schemeStack T] ⟶ St[P]) (f : u ≫ w ≅ l ≫ a) (t : u ≫ p ≅ r ≫ d₀),
      (∀ V z, (γ.app V).toFunctor.map (cellAt t.hom V z) ≫ cellAt g.hom V ((r.app V).toFunctor.obj z) =
        cellAt e.inv V ((u.app V).toFunctor.obj z) ≫ (h.app V).toFunctor.map (cellAt f.hom V z) ≫
        cellAt c.inv V ((l.app V).toFunctor.obj z) ≫ (b.app V).toFunctor.map (cellAt s.hom V z)) ∧
      (∀ {F : BaseHomProperty.{0}}, IsRepresentableWith F
        (TauCeti.Stack.twoFiberProduct.lift.{1,0} γ b d₀ k g) →
        IsRepresentableWith F (TauCeti.Stack.twoFiberProduct.lift.{1,0} w a u l f)) ∧
      (∀ {F : BaseHomProperty.{0}}, IsRepresentableWith F
        (TauCeti.Stack.twoFiberProduct.lift.{1,0} h b a j c.symm) →
        IsRepresentableWith F (TauCeti.Stack.twoFiberProduct.lift.{1,0} p d₀ u r t)) := by
  let θ : (l ≫ a) ≫ h ≅ (r ≫ d₀) ≫ γ :=
    (α_ l a h) ≪≫ whiskerLeftIso l c.symm ≪≫ (α_ l j b).symm ≪≫
      whiskerRightIso s b ≪≫ (α_ r k b) ≪≫ whiskerLeftIso r g.symm ≪≫ (α_ r d₀ γ).symm
  obtain ⟨u,f,t,H⟩ := exists_lift_of_withCell hc (l ≫ a) (r ≫ d₀) θ
  have he (V z) : (γ.app V).toFunctor.map (cellAt t.hom V z) ≫ cellAt g.hom V ((r.app V).toFunctor.obj z) =
      cellAt e.inv V ((u.app V).toFunctor.obj z) ≫ (h.app V).toFunctor.map (cellAt f.hom V z) ≫
      cellAt c.inv V ((l.app V).toFunctor.obj z) ≫ (b.app V).toFunctor.map (cellAt s.hom V z) := by
    have eq := H V z
    simp [θ,cellAt] at eq
    have E : cellAt e.inv V ((u.app V).toFunctor.obj z) ≫ cellAt e.hom V ((u.app V).toFunctor.obj z) = 𝟙 _ :=
      congrArg (fun m => cellAt m V ((u.app V).toFunctor.obj z)) e.inv_hom_id
    have G : cellAt g.inv V ((r.app V).toFunctor.obj z) ≫ cellAt g.hom V ((r.app V).toFunctor.obj z) = 𝟙 _ :=
      congrArg (fun m => cellAt m V ((r.app V).toFunctor.obj z)) g.inv_hom_id
    have eq₁ := congrArg (fun v => cellAt e.inv V ((u.app V).toFunctor.obj z) ≫ v ≫ cellAt g.hom V ((r.app V).toFunctor.obj z)) eq
    simp only [Category.assoc] at eq₁
    simp only [cellAt] at E G eq₁
    rw [← Category.assoc _ ((e.hom.as.app V).toNatTrans.app ((u.app V).toFunctor.obj z)), E, Category.id_comp, G] at eq₁
    erw [Category.comp_id] at eq₁
    exact eq₁.symm

  refine ⟨u,f,t,he,bigJFixed_chart_pullback_cover hc a b j c d₀ k g u l r f t s hs
    (he _ _),?_⟩
  obtain ⟨Q,hQ,hw,hp,hcomm⟩ := hc.exists_square
  obtain ⟨Z,hZ,hp',hw',hc'⟩ := twoCartesianSquare_swap_exact Q
  have hc₂ : IsTwoCartesianWithCell γ h p w e.symm := by
    refine IsTwoCartesianWithCell.of_square Z (hZ.trans hQ) (hp'.trans hp) (hw'.trans hw) ?_
    rcases Q with ⟨_,_,_,A,k₁,k₂,δ,_⟩
    change A = St[P] at hQ
    subst A
    have : k₁ = w := eq_of_heq hw
    subst k₁
    have : k₂ = p := eq_of_heq hp
    subst k₂
    have : δ = e := eq_of_heq hcomm
    subst δ
    exact hc'
  intro F hr
  refine bigJFixed_chart_pullback_cover hc₂ d₀ b k g.symm a j c.symm u r l t f s.symm
    (isTwoCartesian_swap hs) ?_ hr
  let o : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨Opposite.op T⟩
  let z : (St[schemeStack T]).obj o := ⟨⟨𝟙 T⟩⟩
  have H₀ := he o z
  have E : cellAt e.hom o ((u.app o).toFunctor.obj z) ≫ cellAt e.inv o ((u.app o).toFunctor.obj z) = 𝟙 _ :=
    congrArg (fun m => cellAt m o ((u.app o).toFunctor.obj z)) e.hom_inv_id
  have J : (b.app o).toFunctor.map (cellAt s.hom o z) ≫ (b.app o).toFunctor.map (cellAt s.inv o z) = 𝟙 _ := by
    rw [← Functor.map_comp, show cellAt s.hom o z ≫ cellAt s.inv o z = 𝟙 _ from
      congrArg (fun m => cellAt m o z) s.hom_inv_id]
    exact (b.app o).toFunctor.map_id _
  have H₁ := congrArg (fun v => cellAt e.hom o ((u.app o).toFunctor.obj z) ≫ v ≫
    (b.app o).toFunctor.map (cellAt s.inv o z)) H₀
  simp only [Category.assoc] at H₁
  rw [← Category.assoc _ (cellAt e.inv o ((u.app o).toFunctor.obj z)), E, Category.id_comp, J] at H₁
  erw [Category.comp_id] at H₁
  exact H₁.symm
end HodgeAtoms.Stack
