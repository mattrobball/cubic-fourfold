module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkGeometricFiberDescription
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.projective_line_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_exceptional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_attachments

import TauCeti.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The geometric extra-mark description follows from the projective-line
fibres at special points and the isomorphism off the section. -/
theorem extraMarkGeometricFiberDescription_of_projectiveLine
    {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
    (X : PointedPrestableFamily (Spec (.of K)) (n+1))
    (Y : PointedPrestableFamily (Spec (.of K)) n)
    (hY : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit Y.total.ringCatSheaf) 1))
    (r : X.total ⟶ Y.total) (hr : r ≫ Y.toBase = X.toBase)
    (d : Spec (.of K) ⟶ Y.total) (hd : d ≫ Y.toBase = 𝟙 _)
    (h0 : X.marking 0 ≫ r = d)
    (hm : ∀ i : Fin n, X.marking i.succ ≫ r = Y.marking i)
    (hiso : let k := IsLocalRing.closedPoint K
            d k ∈ Y.toBase.smoothLocus ∧ (¬ ∃ i : Fin n, Y.marking i k = d k) → IsIso r)
    (hf : let k := IsLocalRing.closedPoint K
          d k ∉ Y.toBase.smoothLocus ∨ (∃ i : Fin n, Y.marking i k = d k) →
          ∃ (hp : IsClosed ({d k} : Set Y.total)) (l : projectiveLine K ⟶ X.total),
            IsPullback l (projectiveLine K ↘ Spec (.of K)) r d ∧
            IsIso (pullback.snd r (Scheme.Opens.ι (⟨{d k}ᶜ, hp.isOpen_compl⟩ : Y.total.Opens)))) :
    ExtraMarkGeometricFiberDescription X Y r d 0 Fin.succ
      (fun _ {_Z} e attachments =>
        e ≫ r = e ≫ X.toBase ≫ d ∧
        (d (IsLocalRing.closedPoint K) ∉ Y.toBase.smoothLocus →
          ∃ (a b : X.total), a ≠ b ∧ attachments = {a, b} ∧
            a ∉ X.toBase.smoothLocus ∧ b ∉ X.toBase.smoothLocus)) := by
  haveI hx : PrestableFamily X.toBase := X.prestableFamily
  haveI hy : PrestableFamily Y.toBase := Y.prestableFamily
  have : IsNoetherian X.total := isNoetherian_of_finiteType X.toBase
  have : IsReduced X.total := isReduced_of_prestableFamily_field K X.toBase
  have : IsClosedImmersion d := d.isClosedImmersion_of_comp_eq_id hd
  refine ⟨hiso, ?_⟩
  intro k p h
  obtain ⟨hp, l, hl, hi⟩ := hf h
  let E := r ⁻¹' ({p} : Set Y.total)
  obtain ⟨hE, hu, he⟩ := projectiveLine_fibre_component
    (topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily X.toBase).1
    r Y.toBase d hd l hl
  have hn := fun hns : p ∉ Y.toBase.smoothLocus =>
    attachments_pair_of_nonsmooth X.toBase Y.toBase hY r hr p hp hns hi hE rfl
  refine ⟨E, hE, hp, ?_, ?_, rfl, hi, ?_, ?_, ?_, hn⟩
  · obtain ⟨u, hu⟩ := hu
    exact ⟨u, by rw [← hr]; exact hu⟩
  · change r (X.marking 0 k) = d k
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun f => f k) h0)
  · intro i hi'
    refine ⟨?_, ?_⟩
    · change r (X.marking i.succ k) = p
      exact ((Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun f => f k) (hm i))).trans hi'
    · have hs : p ∈ Y.toBase.smoothLocus := Y.range_marking_subset_smoothLocus i ⟨k, hi'⟩
      obtain ⟨_, _, _, ha⟩ := marked_exceptional_component X.toBase Y.toBase r hr d hd l hl hs hp hi
      exact ha
  · intro hns
    obtain ⟨a, b, hab, heq, _, _⟩ := hn hns
    rw [heq]
    exact Set.ncard_pair hab
  · exact he.trans (congrArg (fun f => X.total.irreducibleComponentι E hE ≫ f)
      ((Category.assoc r Y.toBase d).symm.trans (congrArg (fun g => g ≫ d) hr)))

end HodgeAtoms.Stack
