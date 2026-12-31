module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.node_local_equation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_universal_curve_projective.contraction_raw
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers

public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- When a rational component contracts to a node, the strict transform of the
chosen branch meets it at one attachment. The remaining attachment specializes
from a point above the generic point of the opposite branch. -/
@[blueprint "HodgeAtoms.Stack.existsLiftedBranchAttachment"]
theorem existsLiftedBranchAttachment {n m : ℕ}
    (P : PointedPrestableFamily (Spec (.of ℂ)) n)
    (Q : PointedPrestableFamily (Spec (.of ℂ)) m) (hP : GenusZero P.toBase)
    (r : P.total ⟶ Q.total) (hr : r ≫ Q.toBase = P.toBase)
    {E : Set P.total} (hE : E ∈ irreducibleComponents P.total)
    {p : Q.total} (hp : IsClosed ({p} : Set Q.total)) (hpre : r ⁻¹' {p} = E)
    (hiso : let U : Q.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩; IsIso (pullback.snd r U.ι))
    {v w : Set Q.total} (hv : v ∈ irreducibleComponents Q.total)
    (hw : w ∈ irreducibleComponents Q.total) (hne : v ≠ w) (hv' : p ∈ v) (hw' : p ∈ w) :
    let A := E ∩ ⋃ Z : {Z : Set P.total // Z ∈ irreducibleComponents P.total ∧ Z ≠ E}, Z.1
    A.ncard = 2 →
      ∃ (D : Set P.total) (q a t : P.total), D ∈ irreducibleComponents P.total ∧
        E ∩ D = {q} ∧ q ≠ a ∧ A = {q, a} ∧ t ⤳ a ∧ r t = hw.1.genericPoint ∧
        ∀ x : P.total, r x ∈ v → r x ≠ p → x ∈ D := by
  intro A hn
  let U : Q.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
  have hi : IsIso (r ∣_ U) := by
    have : IsIso ((pullbackRestrictIsoRestrict r U).hom ≫ (r ∣_ U)) := by
      rw [pullbackRestrictIsoRestrict_hom_morphismRestrict]
      exact hiso
    exact IsIso.of_isIso_comp_left (pullbackRestrictIsoRestrict r U).hom _
  have hs : Function.Surjective r := by
    intro y
    by_cases hy : y = p
    · subst y
      obtain ⟨x, hx⟩ := hE.1.nonempty
      exact ⟨x, show x ∈ r ⁻¹' ({p} : Set Q.total) by rwa [hpre]⟩
    · obtain ⟨z, hz⟩ := (r ∣_ U).surjective ⟨y, hy⟩
      have he := congrArg Subtype.val hz
      rw [morphismRestrict_base_coe] at he
      exact ⟨z.val, he⟩
  obtain ⟨D, hD, hDE, hd⟩ := raw_component_image_of_contraction r hr hE hp hpre hs hi hv
  obtain ⟨F, hF, hFE, hf⟩ := raw_component_image_of_contraction r hr hE hp hpre hs hi hw
  obtain ⟨q, hq, hqp⟩ := (show p ∈ r '' D by rwa [hd])
  obtain ⟨a, ha, hap⟩ := (show p ∈ r '' F by rwa [hf])
  have hqE : q ∈ E := by rw [← hpre]; exact hqp
  have haE : a ∈ E := by rw [← hpre]; exact hap
  have hqa : q ≠ a := by
    rintro rfl
    have hns : q ∉ P.toBase.smoothLocus := fun hsm ↦
      hDE (eq_of_mem_smoothLocus_irreducibleComponents P.toBase hsm hD hE hq hqE)
    obtain ⟨G, -, -, -, -, hall⟩ := node_irreducibleComponents_eq_pair P hP hE hqE hns
    have heq := ((hall D hD hq).resolve_left hDE).trans
      ((hall F hF ha).resolve_left hFE).symm
    exact hne (hd.symm.trans ((congrArg (Set.image r) heq).trans hf))
  have hsub : ({q, a} : Set P.total) ⊆ A := by
    rintro x (rfl | hx)
    · exact ⟨hqE, Set.mem_iUnion.mpr ⟨⟨D, hD, hDE⟩, hq⟩⟩
    · obtain rfl : x = a := hx
      exact ⟨haE, Set.mem_iUnion.mpr ⟨⟨F, hF, hFE⟩, ha⟩⟩
  have hA := Set.eq_of_subset_of_ncard_le hsub (by rw [hn, Set.ncard_pair hqa])
    (Set.finite_of_ncard_ne_zero (by omega))
  have hg := hF.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents F hF)
  have hgw := hg.image r.continuous
  rw [hf, (isClosed_of_mem_irreducibleComponents w hw).closure_eq] at hgw
  refine ⟨D, q, a, hF.1.genericPoint, hD, ?_, hqa, hA.symm, hg.specializes ha,
    hgw.eq (hw.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents w hw)), ?_⟩
  · exact Set.Subsingleton.eq_singleton_of_mem
      (A1_inter_irreducibleComponents_subsingleton hP hE hD hDE.symm) ⟨hqE, hq⟩
  · intro x hx hxne
    obtain ⟨y, hy, hyx⟩ := (show r x ∈ r '' D by rwa [hd])
    have hxE : x ∉ E := by rw [← hpre]; exact hxne
    exact (raw_injective_of_notMem_of_contraction r hE hp hpre hs hi hyx.symm hxE).symm ▸ hy

end HodgeAtoms.Stack
