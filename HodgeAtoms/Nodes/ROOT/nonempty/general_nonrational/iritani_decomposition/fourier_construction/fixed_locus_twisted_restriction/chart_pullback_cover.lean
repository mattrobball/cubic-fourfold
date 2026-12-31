module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.middle_product
import HodgeAtoms.Nodes.def.chow.eg_triple_chow_pullbacks.scheme_quotient_open_yoneda
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
set_option backward.isDefEq.respectTransparency false

/-- The comparison to the chart of the base change inherits the cover
property of the original chart. The square of chart schemes must be
Cartesian and the four comparison cells must agree on the chart. -/
theorem bigJFixed_chart_pullback_cover {P S D C V W : StackInGroupoids.{0}}
    {U T : Scheme.{0}}
    {w : St[P] ⟶ St[S]} {p : St[P] ⟶ St[D]} {γ : St[D] ⟶ St[C]} {h : St[S] ⟶ St[C]}
    {e : w ≫ h ≅ p ≫ γ} (hc : IsTwoCartesianWithCell h γ w p e)
    (a : St[V] ⟶ St[S]) (b : St[schemeStack U] ⟶ St[C]) (j : St[V] ⟶ St[schemeStack U])
    (c : j ≫ b ≅ a ≫ h)
    (d₀ : St[W] ⟶ St[D]) (k : St[W] ⟶ St[schemeStack U]) (g : d₀ ≫ γ ≅ k ≫ b)
    (u : St[schemeStack T] ⟶ St[P]) (l : St[schemeStack T] ⟶ St[V])
    (r : St[schemeStack T] ⟶ St[W]) (f : u ≫ w ≅ l ≫ a) (t : u ≫ p ≅ r ≫ d₀)
    (s : l ≫ j ≅ r ≫ k) (hs : IsTwoCartesian l r j k) :
    let o : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨Opposite.op T⟩
    let z : (St[schemeStack T]).obj o := ⟨⟨𝟙 T⟩⟩
    (γ.app o).toFunctor.map ((t.hom.as.app o).toNatTrans.app z) ≫
      (g.hom.as.app o).toNatTrans.app ((r.app o).toFunctor.obj z) =
      (e.inv.as.app o).toNatTrans.app ((u.app o).toFunctor.obj z) ≫
      (h.app o).toFunctor.map ((f.hom.as.app o).toNatTrans.app z) ≫
      (c.inv.as.app o).toNatTrans.app ((l.app o).toFunctor.obj z) ≫
      (b.app o).toFunctor.map ((s.hom.as.app o).toNatTrans.app z) →
    ∀ {F : BaseHomProperty.{0}},
      IsRepresentableWith F (TauCeti.Stack.twoFiberProduct.lift.{1,0} γ b d₀ k g) →
      IsRepresentableWith F (TauCeti.Stack.twoFiberProduct.lift.{1,0} w a u l f) := by
  intro o z coh F hr
  let x := TauCeti.Stack.twoFiberProduct.fst.{1,0} w a
  let y := TauCeti.Stack.twoFiberProduct.snd.{1,0} w a
  let d := whiskerLeftIso y c ≪≫ (α_ y a h).symm ≪≫
    whiskerRightIso (twoFibreProductComm w a).symm h ≪≫ (α_ x w h) ≪≫
    whiskerLeftIso x e ≪≫ (α_ x p γ).symm
  let m : St[twoFibreProductStack w a] ⟶ St[twoFibreProductStack γ b] :=
    TauCeti.Stack.twoFiberProduct.lift.{1,0} γ b (x ≫ p) (y ≫ j) (d.symm ≪≫ (α_ y j b).symm)
  let L : St[schemeStack T] ⟶ St[twoFibreProductStack w a] :=
    TauCeti.Stack.twoFiberProduct.lift.{1,0} w a u l f
  let R : St[W] ⟶ St[twoFibreProductStack γ b] :=
    TauCeti.Stack.twoFiberProduct.lift.{1,0} γ b d₀ k g
  let q : St[twoFibreProductStack γ b] ⟶ St[schemeStack U] :=
    TauCeti.Stack.twoFiberProduct.snd.{1,0} γ b
  have sq : L ≫ m ≅ r ≫ R := by
    apply strongTrans_iso_of_schemeStack (Over.mk (𝟙 T))
    refine CategoricalPullback.mkIso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp t o)).app z)
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp s o)).app z) ?_
    change _ = ((d.symm ≪≫ (α_ y j b).symm).hom.as.app o).toNatTrans.app
      ((L.app o).toFunctor.obj z) ≫ _
    simp [d]
    exact coh
  let ex : L ≫ y ≅ l := TauCeti.Stack.twoFiberProduct.liftCompSnd.{1,0} w a u l f
  let ey : R ≫ q ≅ k := TauCeti.Stack.twoFiberProduct.liftCompSnd.{1,0} γ b d₀ k g
  have out : IsTwoCartesian (L ≫ y) r j (R ≫ q) :=
    isTwoCartesian_of_iso_top_bot ex.symm ey.symm hs
  have right : IsTwoCartesian y m j q := bigJFixed_chart_cartesian hc a b j c
  have left := isTwoCartesian_paste_cancel_scheme_cell U rfl rfl right out sq
  exact isRepresentableWith_fst_of_isTwoCartesian
    (isTwoCartesian_swap (isTwoCartesian_of_withCell left)) hr

end HodgeAtoms.Stack
