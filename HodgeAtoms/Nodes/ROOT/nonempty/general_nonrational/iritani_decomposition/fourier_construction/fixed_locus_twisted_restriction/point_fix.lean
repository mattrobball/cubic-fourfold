module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_section
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.action_product_cell
public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- A point on the action product determines a fixing cell for translation
with the prescribed projection and action identifications. -/
theorem bigJFixed_point_fix {S : Scheme.{0}} (G : Over S) (M : StackOver S)
    {Q : StackInGroupoids.{0}}
    (a : St (groupSchemeActionProduct G M).X ⟶ St M.X)
    (σ : St M.X ⟶ St (groupSchemeActionProduct G M).X)
    (r : St Q ⟶ St M.X)
    (j : St Q ⟶ St (groupSchemeActionProduct G M).X)
    (hf : j.vcomp (actFst (G := G) M.toBase) = (r.vcomp σ).vcomp (actFst (G := G) M.toBase)) :
    let p := groupSchemeActionProjectionPseudofunctor G M
    ∀ (ep : (σ ≫ p : St M.X ⟶ St M.X) ≅ 𝟙 _)
      (jp : (j ≫ p : St Q ⟶ St M.X) ≅ r) (ja : (j ≫ a : St Q ⟶ St M.X) ≅ r),
    ∃ (α : (j : St Q ⟶ St (groupSchemeActionProduct G M).X) ≅ r ≫ σ)
      (b : (r ≫ σ ≫ a : St Q ⟶ St M.X) ≅ r),
      jp = whiskerRightIso α p ≪≫ (α_ r σ p) ≪≫ whiskerLeftIso r ep ≪≫ (ρ_ r) ∧
      ja = whiskerRightIso α a ≪≫ (α_ r σ a) ≪≫ whiskerLeftIso r (Iso.refl (σ ≫ a)) ≪≫ b := by
  intro p ep jp ja
  let c := (α_ r σ p) ≪≫ whiskerLeftIso r ep ≪≫ (ρ_ r)
  obtain ⟨α,hα⟩ := exists_actionProductCell G M j (r.vcomp σ) hf (jp ≪≫ c.symm)
  let e := whiskerRightIso α a ≪≫ (α_ r σ a) ≪≫ whiskerLeftIso r (Iso.refl (σ ≫ a))
  refine ⟨α, e.symm ≪≫ ja, ?_, ?_⟩
  · change jp = _ ≪≫ c
    erw [hα, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  · erw [← Iso.trans_assoc _ _ (e.symm ≪≫ ja), ← Iso.trans_assoc _ _ (e.symm ≪≫ ja)]
    change ja = e ≪≫ e.symm ≪≫ ja
    rw [Iso.self_symm_id_assoc]
end HodgeAtoms.Stack
