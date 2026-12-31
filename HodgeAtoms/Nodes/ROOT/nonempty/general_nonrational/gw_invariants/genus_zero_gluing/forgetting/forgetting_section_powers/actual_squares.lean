module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_marked_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power
public import HodgeAtoms.Nodes.def.chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.transport_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_retraction.api
public section
open CategoryTheory.Bicategory Opposite
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack




set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
theorem forgettingSection_contraction_squares (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hStable : β ≠ 0 ∨ 3 ≤ n)
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    {hN : IsDeligneMumford (stableMapDMRealization Y (n+1) β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM)
    (q : StableMapMarkedCotangentPresentation Y (n+1) β hN) (j : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    letI := degreeStableMapProperty_isClosed Y (n+1) β
    let d := (actualStabilizationStableRange Y n β hStable).2.val
    let A := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    let Q : (stableMapDMRealization Y (n+1) β).X.toSchPseudofunctor ⟶
      (stableMapDMRealization Y n β).X.toSchPseudofunctor := d.2.1.left
    ∀ (ρ : (tautologicalCurve Y (n+1) β).1 ⟶ (tautologicalCurve Y n β).1)
      (R : q.U.toSchPseudofunctor ⟶ p.U.toSchPseudofunctor),
      Nonempty ((q.iU ≫ A.whiskerLeft q.eU) ≫ A.whiskerLeft (liftStrongTrans.{1} R) ≅
        ρ ≫ (p.iU ≫ A.whiskerLeft p.eU)) →
      Nonempty (ρ ≫ (tautologicalCurve Y n β).2 ≅
        (tautologicalCurve Y (n+1) β).2 ≫ liftStrongTrans.{1} d.1) →
      Nonempty (universalSections Y (n+1) β j.succ ≫ ρ ≅
        liftStrongTrans.{1} d.1 ≫ universalSections Y n β j) →
      Nonempty (R ≫ p.π ≅ q.π ≫ Q) ∧ Nonempty (q.σ j.succ ≫ R ≅ Q ≫ p.σ j) := by
  let := degreeStableMapProperty_isClosed Y n β
  let := degreeStableMapProperty_isClosed Y (n+1) β
  intro d A Q ρ R hR ht hm
  have hQ := (actualStabilizationStableRange_theta_and_coherent Y n β hStable
    d.1 d.2.1 d.2.2.1 rfl rfl rfl).choose_spec
  obtain ⟨π,hπ,hp⟩ := p.exists_projection_iso
  obtain ⟨δ,hδ,hq⟩ := q.exists_projection_iso
  obtain ⟨a,ha,hs⟩ := p.exists_section_iso j
  obtain ⟨b,hb,ht'⟩ := q.exists_section_iso j.succ
  refine slicePresentation_transport_squares (degreeForgetfulMorphism_realization Y (n+1) β)
    (degreeForgetfulMorphism_realization Y n β) d.1 Q R p.π q.π (p.σ j) (q.σ j.succ)
    π δ a b hπ hδ ha hb hQ ?_
  exact fun Q' hc => markedCotangent_contraction_squares p q j d.1 Q' ρ R π δ a b
    hp hq hs ht' hc hR ht hm

end HodgeAtoms.Stack
