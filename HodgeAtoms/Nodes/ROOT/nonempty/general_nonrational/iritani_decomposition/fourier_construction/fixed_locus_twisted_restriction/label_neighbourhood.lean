module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.puncture_disconnected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spread_labels
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.punctured_infinite
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.SourceMap
import TauCeti.AlgebraicGeometry.Pullback.Carrier

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry (ConnectedAlongSection)
namespace HodgeAtoms

/-- Two sections labelling the components of one fibre after removing
a singular section label all punctured fibres over a neighbourhood. -/
theorem bigJFixed_label_neighbourhood {D C S : Scheme.{0}}
    (π : C ⟶ S) [PrestableFamily π] (hg : Stack.GenusZero π)
    (σ : S ⟶ C) (hs : σ ≫ π = 𝟙 S) (sing : ∀ y : S, σ y ∉ π.smoothLocus)
    (j : D ⟶ C) [IsOpenImmersion j] (hj : Set.range j = (Set.range σ)ᶜ)
    (hfp : Stacks.AlgebraicGeometry.FinitePresentation (j ≫ π)) [GeometricallyReduced (j ≫ π)]
    (r : Fin 2 → (S ⟶ D)) (hr : ∀ i, r i ≫ j ≫ π = 𝟙 S) (s : S)
    (lab : Function.Surjective (β := _root_.ConnectedComponents ((j ≫ π).fiber s)) fun i =>
      ((ConnectedAlongSection.mk D S (j ≫ π) (r i) (hr i)).sectionPoint s :
        _root_.ConnectedComponents ((j ≫ π).fiber s))) :
    ∃ V : S.Opens, s ∈ V ∧ ∀ y ∈ V, Function.Bijective
      (β := _root_.ConnectedComponents ((j ≫ π).fiber y)) fun i =>
        ((ConnectedAlongSection.mk D S (j ≫ π) (r i) (hr i)).sectionPoint y :
          _root_.ConnectedComponents ((j ≫ π).fiber y)) := by
  have inf (y : S) (x : (j ≫ π).fiber y) : (connectedComponent x).Infinite := by
    let b := Stacks.AlgebraicGeometry.Scheme.Hom.fiberMap π j y
    have pb := Stacks.AlgebraicGeometry.Scheme.Hom.isPullback_fiberMap π j y
    have : IsOpenImmersion b := MorphismProperty.of_isPullback (P := @IsOpenImmersion) pb.flip inferInstance
    have hpre : PrestableFamily (π.fiberToSpecResidueField y) :=
      MorphismProperty.of_isPullback (P := @PrestableFamily)
        (IsPullback.of_hasPullback π (S.fromSpecResidueField y)) inferInstance
    refine @bigJFixed_punctured_infinite (S.residueField y) _ _ _ (π.fiberToSpecResidueField y) hpre b _ ?_ x
    have ran : Set.range b = π.fiberι y ⁻¹' Set.range j :=
      Scheme.Pullback.range_fst_of_isPullback pb
    rw [ran,hj,Set.preimage_compl,compl_compl]
    apply Set.Finite.of_finite_image (f := π.fiberι y) _ (π.fiberι y).isEmbedding.injective.injOn
    apply (Set.finite_singleton (σ y)).subset
    rintro _ ⟨t,⟨z,hz⟩,rfl⟩
    have e : π (π.fiberι y t) = y :=
      show π.fiberι y t ∈ π ⁻¹' {y} by rw [← π.range_fiberι]; exact Set.mem_range_self _
    rw [← hz,← Scheme.Hom.comp_apply,hs] at e
    exact hz.symm.trans (congrArg σ (show z = y from e))
  obtain ⟨V,hV,cover⟩ := bigJFixed_spread_labels π σ hs j hj (j ≫ π) rfl hfp r hr inf s lab
  refine ⟨V,hV,?_⟩
  intro y hy
  let F : Fin 2 → _root_.ConnectedComponents ((j ≫ π).fiber y) :=
    fun i => (ConnectedAlongSection.mk D S (j ≫ π) (r i) (hr i)).sectionPoint y
  have sur : Function.Surjective F := cover y hy
  have ne : F 0 ≠ F 1 := by
    intro eq
    apply bigJFixed_puncture_disconnected π hg σ hs sing j hj (r 0) (hr 0) y
    constructor
    intro a b
    obtain ⟨i,rfl⟩ := sur a
    obtain ⟨l,rfl⟩ := sur b
    fin_cases i <;> fin_cases l
    · rfl
    · exact eq
    · exact eq.symm
    · rfl
  refine ⟨?_,sur⟩
  change Function.Injective F
  intro i l e
  fin_cases i <;> fin_cases l
  · rfl
  · exact (ne e).elim
  · exact (ne e.symm).elim
  · rfl

end HodgeAtoms
