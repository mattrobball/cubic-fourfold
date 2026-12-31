module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.finite_complement
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.GeneralizationOverDvr

public section
open CategoryTheory Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry (ConnectedAlongSection)
namespace HodgeAtoms

/-- Sections meeting every component of a punctured fibre continue to
meet all components nearby if every component is infinite. -/
theorem bigJFixed_spread_labels {D C S : Scheme.{0}} (π : C ⟶ S) [IsProper π]
    (σ : S ⟶ C) (hs : σ ≫ π = 𝟙 S) (j : D ⟶ C) [IsOpenImmersion j]
    (hj : Set.range j = (Set.range σ)ᶜ) (f : D ⟶ S) (hf : j ≫ π = f)
    (hfp : Stacks.AlgebraicGeometry.FinitePresentation f) [Flat f] [GeometricallyReduced f]
    {I : Type} (r : I → (S ⟶ D)) (hr : ∀ i, r i ≫ f = 𝟙 S)
    (inf : ∀ y : S, ∀ x : f.fiber y, (connectedComponent x).Infinite) (s : S)
    (lab : Function.Surjective (β := _root_.ConnectedComponents (f.fiber s)) fun i =>
      ((ConnectedAlongSection.mk D S f (r i) (hr i)).sectionPoint s : _root_.ConnectedComponents (f.fiber s))) :
    ∃ V : S.Opens, s ∈ V ∧ ∀ y ∈ V, Function.Surjective
      (β := _root_.ConnectedComponents (f.fiber y)) fun i =>
        ((ConnectedAlongSection.mk D S f (r i) (hr i)).sectionPoint y : _root_.ConnectedComponents (f.fiber y)) := by
  let E (i : I) : ConnectedAlongSection := ⟨D,S,f,r i,hr i⟩
  let W (i : I) : Set D := (E i).locus
  let U : Set D := ⋃ i, W i
  have ho : IsOpen U := isOpen_iUnion fun i => @ConnectedAlongSection.isOpen_locus (E i)
    hfp (inferInstanceAs (Flat f)) (inferInstanceAs (GeometricallyReduced f))
  have mem (y : S) (x : f.fiber y) :
      f.fiberι y x ∈ U ↔ ∃ i, ((E i).sectionPoint y : _root_.ConnectedComponents (f.fiber y)) = x := by
    unfold U
    rw [Set.mem_iUnion]
    apply exists_congr
    intro i
    rw [eq_comm,ConnectedComponents.coe_eq_coe']
    change _ ↔ x ∈ (E i).fiberComponent y
    rw [← (E i).fiberι_preimage_locus]
    rfl
  have fin : (π ⁻¹' {s} \ j '' U).Finite := by
    apply (Set.finite_singleton (σ s)).subset
    rintro z ⟨(hz : π z = s),out⟩
    by_cases h : z ∈ Set.range σ
    · obtain ⟨t,rfl⟩ := h
      rw [← Scheme.Hom.comp_apply,hs] at hz
      exact congrArg σ (show t = s from hz)
    · obtain ⟨t,rfl⟩ := show z ∈ Set.range j from hj.symm ▸ h
      rw [← Scheme.Hom.comp_apply,hf] at hz
      obtain ⟨x,rfl⟩ := show t ∈ Set.range (f.fiberι s) by rw [f.range_fiberι]; exact hz
      exact False.elim (out ⟨_,(mem s x).mpr (lab x),rfl⟩)
  obtain ⟨V,hV,finite⟩ := bigJFixed_finite_complement π (j.isOpenEmbedding.isOpenMap _ ho) s fin
  refine ⟨V,hV,?_⟩
  intro y hy c
  obtain ⟨x,rfl⟩ := ConnectedComponents.surjective_coe c
  by_contra miss
  apply inf y x
  have inj := j.isOpenEmbedding.injective.comp
    (Stacks.AlgebraicGeometry.Scheme.Hom.fiberι_injective f y)
  apply Set.Finite.of_finite_image (f := j ∘ f.fiberι y) _ inj.injOn
  apply (finite y hy).subset
  rintro _ ⟨z,hz,rfl⟩
  constructor
  · change π (j (f.fiberι y z)) = y
    rw [← Scheme.Hom.comp_apply,hf]
    exact (show f.fiberι y z ∈ f ⁻¹' {y} by rw [← f.range_fiberι]; exact Set.mem_range_self _)
  · rintro ⟨t,ht,eq⟩
    have ez : t = f.fiberι y z := j.isOpenEmbedding.injective eq
    obtain ⟨i,hi⟩ := (mem y z).mp (ez ▸ ht)
    exact miss ⟨i,hi.trans (ConnectedComponents.coe_eq_coe'.mpr hz)⟩

end HodgeAtoms
