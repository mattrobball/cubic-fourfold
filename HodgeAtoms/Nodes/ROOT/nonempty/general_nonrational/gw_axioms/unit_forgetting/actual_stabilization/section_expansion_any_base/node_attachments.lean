module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
import TauCeti.AlgebraicGeometry.Noetherian
import Mathlib.Topology.NoetherianSpace
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth_interior
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.nodal_bridge»
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.IntersectionDegreeComponents
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.node_attachment_unique

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- An exceptional component over a nonsmooth point of a genus-zero prestable
curve meets the other components at exactly two distinct nonsmooth points. -/
theorem attachments_pair_of_nonsmooth {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} (f : X ⟶ Spec (.of K)) [PrestableFamily f]
    (g : Y ⟶ Spec (.of K)) [PrestableFamily g]
    (hY : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit Y.ringCatSheaf) 1))
    (r : X ⟶ Y) (hr : r ≫ g = f) (p : Y) (hp : IsClosed ({p} : Set Y))
    (hs : p ∉ g.smoothLocus)
    (hi : IsIso (pullback.snd r (Scheme.Opens.ι (⟨{p}ᶜ, hp.isOpen_compl⟩ : Y.Opens))))
    {E : Set X} (hE : E ∈ irreducibleComponents X) (hf : r ⁻¹' {p} = E) :
    ∃ a b : X, a ≠ b ∧
      (E ∩ ⋃ Z : {Z : Set X // Z ∈ irreducibleComponents X ∧ Z ≠ E}, Z.1) = {a,b} ∧
      a ∉ f.smoothLocus ∧ b ∉ f.smoothLocus := by
  have : IsNoetherian Y := isNoetherian_of_finiteType g
  have : IsProper (r ≫ g) := by rw [hr]; infer_instance
  have : IsProper r := IsProper.of_comp r g
  have pair {T : Scheme.{u}} (t : T ⟶ Spec (.of K)) [PrestableFamily t]
      {z : T} {A B : Set T} (hA : A ∈ irreducibleComponents T)
      (hB : B ∈ irreducibleComponents T) (hne : A ≠ B) (ha : z ∈ A) (hb : z ∈ B) :
      {W ∈ irreducibleComponents T | z ∈ W} = {A, B} := by
    let : T.Over (Spec (.of K)) := ⟨t⟩
    have : LocallyOfFiniteType (T ↘ Spec (.of K)) := inferInstanceAs (LocallyOfFiniteType t)
    have hd := (topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily t).1
    have hn : Stacks.Curves.HasAtWorstNodalSingularities K T :=
      hasAtWorstNodalSingularities_of_tauCetiAtWorstNodal hd
        (inferInstance : PrestableFamily t).atWorstNodalOfRelativeDimensionOne
    exact Stacks.Curves.irreducibleComponentsThrough_eq_pair_of_hasAtWorstNodalSingularities
      hd hn hA hB hne ha hb
  let C := irreducibleComponent p
  have hC : C ∈ irreducibleComponents Y := irreducibleComponent_mem_irreducibleComponents p
  have hpC : p ∈ C := mem_irreducibleComponent
  -- Outside the other components, C is smooth.
  have other : ∃ D ∈ irreducibleComponents Y, C ≠ D ∧ p ∈ D := by
    let W := ⋃ Z ∈ irreducibleComponents Y \ {C}, Z
    have hc : IsClosed W :=
      ((TopologicalSpace.NoetherianSpace.finite_irreducibleComponents (α := Y)).subset
        Set.sdiff_subset).isClosed_biUnion fun Z hZ => isClosed_of_mem_irreducibleComponents Z hZ.1
    have hsub : Wᶜ ⊆ C := by
      intro y hy
      by_cases he : irreducibleComponent y = C
      · rw [← he]; exact mem_irreducibleComponent
      exact False.elim (hy (Set.mem_iUnion₂.mpr ⟨irreducibleComponent y,
        ⟨irreducibleComponent_mem_irreducibleComponents y, he⟩, mem_irreducibleComponent⟩))
    have hw : p ∈ W := by
      by_contra hn
      exact hs (interior_subset_smoothLocus_of_mem_irreducibleComponents K g hY hC
        (interior_maximal hsub hc.isOpen_compl hn))
    obtain ⟨D, hD, hpD⟩ := Set.mem_iUnion₂.mp hw
    exact ⟨D, hD.1, Ne.symm hD.2, hpD⟩
  obtain ⟨D, hD, hCD, hpD⟩ := other
  have hpair := pair g hC hD hCD hpC hpD
  have fiber (x : X) : x ∈ E ↔ r x = p := by rw [← hf]; rfl
  -- Lift each generic point away from p. Properness makes the image of
  -- the component containing the lift closed, hence the whole target component.
  have lift {Z W : Set Y} (hZ : Z ∈ irreducibleComponents Y) (hW : W ∈ irreducibleComponents Y)
      (hne : Z ≠ W) (hz : p ∈ Z) (hw : p ∈ W) :
      ∃ A ∈ irreducibleComponents X, A ≠ E ∧ r '' A = Z ∧ ∃ a ∈ A, r a = p := by
    have hg := hZ.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents Z hZ)
    let y := hZ.1.genericPoint
    have hy : y ≠ p := by
      intro he
      have hsub : Z ⊆ W := fun z h => (hg.specializes h).mem_closed
        (isClosed_of_mem_irreducibleComponents W hW) (show y ∈ W by rw [he]; exact hw)
      exact hne (Set.Subset.antisymm hsub (hZ.2 hW.1 hsub))
    let U : Y.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
    have : IsIso (pullback.snd r U.ι) := hi
    obtain ⟨s, hs'⟩ := (pullback.snd r U.ι).surjective ⟨y, hy⟩
    let x := pullback.fst r U.ι s
    have hx : r x = y := by
      dsimp only [x]
      rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply, hs']
      rfl
    let A := irreducibleComponent x
    have hA : A ∈ irreducibleComponents X := irreducibleComponent_mem_irreducibleComponents x
    have hxA : x ∈ A := mem_irreducibleComponent
    have him : Z ⊆ r '' A := fun z h => (hg.specializes h).mem_closed
      (r.isClosedMap A (isClosed_of_mem_irreducibleComponents A hA)) ⟨x, hxA, hx⟩
    refine ⟨A, hA, fun he => hy (hx.symm.trans ((fiber x).mp (he ▸ hxA))), ?_, him hz⟩
    exact Set.Subset.antisymm (hZ.2 (hA.1.image r r.continuous.continuousOn) him) him
  obtain ⟨A, hA, hAE, hAC, a, ha, hra⟩ := lift hC hD hCD hpC hpD
  obtain ⟨B, hB, hBE, hBD, b, hb, hrb⟩ := lift hD hC hCD.symm hpD hpC
  have haE := (fiber a).mpr hra
  have hbE := (fiber b).mpr hrb
  have hab : a ≠ b := by
    intro he
    have hm : B ∈ {W ∈ irreducibleComponents X | a ∈ W} := ⟨hB, he.symm ▸ hb⟩
    rw [pair f hE hA hAE.symm haE ha, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    have hBA := hm.resolve_left hBE
    exact hCD (hAC.symm.trans (by rw [← hBA, hBD]))
  refine ⟨a, b, hab, ?_, fun h => hAE (eq_of_mem_smoothLocus_irreducibleComponents f h hA hE ha haE),
    fun h => hBE (eq_of_mem_smoothLocus_irreducibleComponents f h hB hE hb hbE)⟩
  have gen {T : Set X} (hT : T ∈ irreducibleComponents X) (hne : T ≠ E)
      {z : X} (hz : z ∈ T) : ∃ x ∈ T, x ⤳ z ∧ r x ≠ p := by
    have hg := hT.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents T hT)
    refine ⟨_, hg.mem, hg.specializes hz, fun he => ?_⟩
    have hsub : T ⊆ E := fun t ht => (hg.specializes ht).mem_closed
      (isClosed_of_mem_irreducibleComponents E hE) ((fiber _).mpr he)
    exact hne (Set.Subset.antisymm hsub (hT.2 hE.1 hsub))
  apply Set.Subset.antisymm
  · rintro z ⟨hz, hz'⟩
    obtain ⟨⟨T, hT, hne⟩, ht⟩ := Set.mem_iUnion.mp hz'
    obtain ⟨x, hx, hxz, hnx⟩ := gen hT hne ht
    obtain ⟨Z, hZ, hsub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (hT.1.image r r.continuous.continuousOn)
    have hm : Z ∈ {W ∈ irreducibleComponents Y | p ∈ W} :=
      ⟨hZ, hsub ⟨z, ht, (fiber z).mp hz⟩⟩
    have hxZ := hsub (Set.mem_image_of_mem r hx)
    rw [hpair, Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rw [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hm with hc | hd
    · obtain ⟨s, hsA, hsa, hns⟩ := gen hA hAE ha
      exact Or.inl (eq_attachment_over_component g hY r p hp hi hC hpC ((fiber z).mp hz)
        hra hxz hsa (hc ▸ hxZ) (hAC ▸ Set.mem_image_of_mem r hsA) hnx hns)
    · obtain ⟨s, hsB, hsb, hns⟩ := gen hB hBE hb
      exact Or.inr (eq_attachment_over_component g hY r p hp hi hD hpD ((fiber z).mp hz)
        hrb hxz hsb (hd ▸ hxZ) (hBD ▸ Set.mem_image_of_mem r hsB) hnx hns)
  · exact Set.pair_subset ⟨haE, Set.mem_iUnion.mpr ⟨⟨A, hA, hAE⟩, ha⟩⟩
      ⟨hbE, Set.mem_iUnion.mpr ⟨⟨B, hB, hBE⟩, hb⟩⟩

end HodgeAtoms.Stack
