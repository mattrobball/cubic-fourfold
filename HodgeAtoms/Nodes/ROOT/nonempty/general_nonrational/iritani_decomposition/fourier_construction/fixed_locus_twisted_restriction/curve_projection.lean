module
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.transport
public import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_transport_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_path
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

set_option quotPrecheck false
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pr[" G "," M "]" => groupSchemeActionProjectionPseudofunctor G M

local notation "as₀" => Pseudofunctor.StrongTrans.associator
local notation "wl" => Bicategory.whiskerLeftIso (B := SchPseudofunctor)
local notation "wr" => Bicategory.whiskerRightIso (B := SchPseudofunctor)
local notation "atV(" e "," V ")" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e V)

/-- The projection of the ratio of the two marked paths to the prestable
base depends only on the action and projection cells at the source. -/
theorem bigJFixed_curve_projection {M B X Y T W Z : StackInGroupoids.{u}}
    (g : M.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (π : X.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (a b : T.toSchPseudofunctor ⟶ M.toSchPseudofunctor) (c : Cell[T,B;b.vcomp g,a.vcomp g])
    (m : Y.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
    (i : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) (j : W.toSchPseudofunctor ⟶ T.toSchPseudofunctor)
    (r : Z.toSchPseudofunctor ⟶ W.toSchPseudofunctor) (u : W.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (ζ : Cell[Z,T;i.vcomp m,r.vcomp j])
    (ep : Cell[W,M;j.vcomp b,u]) (ea : Cell[W,M;j.vcomp a,u])
    (hc : (as₀ j b g).inv ≫ ep.hom ▷ g = j ◁ c.hom ≫ (as₀ j a g).inv ≫ ea.hom ▷ g) :
    ∀ (k l : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      (α : Cell[Y,M;k.vcomp π,m.vcomp a]) (β : Cell[Y,M;l.vcomp π,m.vcomp b]),
      let A := (as₀ i k π ≪≫ wl i α ≪≫ (as₀ i m a).symm ≪≫ wr ζ a ≪≫ as₀ r j a) ≪≫ wl r ea
      let P := (as₀ i l π ≪≫ wl i β ≪≫ (as₀ i m b).symm ≪≫ wr ζ b ≪≫ as₀ r j b) ≪≫ wl r ep
      ∀ (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : Z.toSchPseudofunctor.obj V),
      let z := (i.app V).toFunctor.obj x
      (g.app V).toFunctor.map (cellAt (A ≪≫ P.symm).hom V x) =
        (g.app V).toFunctor.map (cellAt α.hom V z) ≫ cellAt c.inv V ((m.app V).toFunctor.obj z) ≫
          (g.app V).toFunctor.map (cellAt β.inv V z) := by
  intro k l α β A P V x z
  let E := A ≪≫ P.symm
  have hE : E.hom ≫ P.hom = A.hom := by
    rw [show E.hom = A.hom ≫ P.inv from rfl,Category.assoc,P.inv_hom_id,Category.comp_id]
  let y := (r.app V).toFunctor.obj x
  have h₁ := congrArg (fun m => cellAt m V y) hc
  change 𝟙 _ ≫ (g.app V).toFunctor.map (cellAt ep.hom V y) =
    cellAt c.hom V ((j.app V).toFunctor.obj y) ≫ 𝟙 _ ≫ (g.app V).toFunctor.map (cellAt ea.hom V y) at h₁
  erw [Category.id_comp,Category.id_comp] at h₁
  have h₂ := congrArg (fun m => cellAt m V x) hE
  change cellAt E.hom V x ≫ ((𝟙 _ ≫ cellAt β.hom V z ≫ 𝟙 _ ≫
    (b.app V).toFunctor.map (cellAt ζ.hom V x) ≫ 𝟙 _) ≫ cellAt ep.hom V y) =
    (𝟙 _ ≫ cellAt α.hom V z ≫ 𝟙 _ ≫ (a.app V).toFunctor.map (cellAt ζ.hom V x) ≫ 𝟙 _) ≫
      cellAt ea.hom V y at h₂
  simp only [Category.id_comp] at h₂
  erw [Category.comp_id ((b.app V).toFunctor.map (cellAt ζ.hom V x)),
    Category.comp_id ((a.app V).toFunctor.map (cellAt ζ.hom V x)),
    Category.assoc (cellAt β.hom V z) _ (cellAt ep.hom V y),
    Category.assoc (cellAt α.hom V z) _ (cellAt ea.hom V y)] at h₂
  have iz : IsIso (cellAt ζ.hom V x) := by
    have : cellAt ζ.hom V x = (atV(ζ,V)).hom.app x := by
      erw [Cat.Hom.toNatIso_hom,Pseudofunctor.StrongTrans.isoApp_hom]
    rw [this]
    infer_instance
  have h₃ := bigJFixed_curve_path (g.app V).toFunctor (a.app V).toFunctor (b.app V).toFunctor
    atV(c,V) (cellAt ζ.hom V x) (cellAt α.hom V z) ((atV(β,V)).app z)
    ((atV(ep,V)).app y) (cellAt ea.hom V y) (by
      erw [Iso.app_hom,Cat.Hom.toNatIso_hom,Pseudofunctor.StrongTrans.isoApp_hom,
        Cat.Hom.toNatIso_hom,Pseudofunctor.StrongTrans.isoApp_hom]
      exact h₁) (cellAt E.hom V x) (by
        repeat' erw [Iso.app_hom,Cat.Hom.toNatIso_hom,Pseudofunctor.StrongTrans.isoApp_hom]
        exact h₂)
  erw [Iso.app_inv, Cat.Hom.toNatIso_inv,Pseudofunctor.StrongTrans.isoApp_inv,
    Cat.Hom.toNatIso_inv,Pseudofunctor.StrongTrans.isoApp_inv] at h₃
  exact h₃

end HodgeAtoms
