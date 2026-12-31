module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import StacksFrontier.Topology.Connected.ContractedLocus
import StacksFrontier.AlgebraicGeometry.SchemeTheoreticImage.Reduced
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.generic_fibre_universally_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.flat_generic_injective

set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
# The unique dominant component of a curve-like proper map is injective

Let `r : W ⟶ E` be proper and surjective, with geometrically connected fibres, `W` Noetherian of
dimension at most one, and `E` a smooth integral curve over a field whose generic point is not
closed. Exactly one irreducible component of `W` dominates `E`, and `r` is injective on it.
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

/-- There is a unique irreducible component of `W` mapped onto the smooth curve `E`, and `r` is
injective on its points. -/
@[blueprint "def.stack_layer.users.dm_realization.valuative_uniqueness.dominant_component_injective"]
theorem exists_unique_dominant_irreducibleComponent_injective
    {K : Type u} [Field K] {W E : Scheme.{u}} {r : W ⟶ E}
    (g : E ⟶ Spec (.of K))
    [IsProper r] [Surjective r] [GeometricallyConnected r]
    [AlgebraicGeometry.IsNoetherian W] (hdim : topologicalKrullDim ↥W ≤ 1)
    [Smooth g] [TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 g]
    [AlgebraicGeometry.IsIntegral E]
    (hη : ¬ IsClosed ({genericPoint ↥E} : Set ↥E)) :
    ∃ T : Set ↥W, T ∈ irreducibleComponents ↥W ∧
      r '' T = Set.univ ∧
      Set.InjOn r T ∧
      ∀ T' : Set ↥W, T' ∈ irreducibleComponents ↥W →
        Dense (r '' T') → T' = T := by
  classical
  set η : ↥E := genericPoint ↥E
  haveI : UniversallyInjective (pullback.snd r (E.fromSpecResidueField η)) :=
    universallyInjective_pullback_snd_of_isProper_of_nonclosed hdim hη
  haveI : UniversallyInjective (r.fiberToSpecResidueField η) :=
    universallyInjective_pullback_snd_of_isProper_of_nonclosed hdim hη
  have hsub : Subsingleton ↥(r.fiber η) := by
    refine ⟨fun x y ↦ ?_⟩
    exact (r.fiberToSpecResidueField η).injective
      ((r.fiberToSpecResidueField_apply η x).trans (r.fiberToSpecResidueField_apply η y).symm)
  obtain ⟨b, hb⟩ := (inferInstance : Surjective r).surj η
  have hne : Nonempty ↥(r.fiber η) := by
    rw [← hb]
    exact ⟨r.asFiber b⟩
  let p : ↥(r.fiber η) := Classical.choice hne
  let a : ↥W := r.fiberι η p
  have ha : r a = η := by
    simpa [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using
      congr_arg (fun f : r.fiber η ⟶ E ↦ f p) (r.fiber_fac η)
  have ha_unique : ∀ x : ↥W, r x = η → x = a := by
    intro x hx
    have hpt : (r.fiberHomeo η).symm ⟨x, by simp [hx]⟩ = p := Subsingleton.elim _ _
    have hι := r.fiberι_fiberHomeo_symm η ⟨x, by simp [hx]⟩
    rw [hpt] at hι
    exact hι.symm
  have ha_not_closed : ¬ IsClosed ({a} : Set ↥W) := by
    intro hclosed
    apply hη
    have himg : IsClosed (r '' ({a} : Set ↥W)) := r.isClosedMap _ hclosed
    rw [Set.image_singleton, ha] at himg
    exact himg
  have hT : closure ({a} : Set ↥W) ∈ irreducibleComponents ↥W := by
    rcases Stacks.isClosed_singleton_or_closure_mem_irreducibleComponents hdim a with h | h
    · exact absurd h ha_not_closed
    · exact h
  set T : Set ↥W := closure ({a} : Set ↥W)
  have hclosed_image (S : Set ↥W) (hS : S ∈ irreducibleComponents ↥W) :
      IsClosed (r '' S) :=
    r.isClosedMap S (isClosed_of_mem_irreducibleComponents S hS)
  have himg_univ : r '' T = Set.univ := by
    have ha_mem : a ∈ T := subset_closure (Set.mem_singleton a)
    have hη_mem : η ∈ r '' T := ⟨a, ha_mem, ha⟩
    have hclosure : closure ({η} : Set ↥E) ⊆ r '' T :=
      closure_minimal (Set.singleton_subset_iff.mpr hη_mem) (hclosed_image T hT)
    rw [genericPoint_spec (α := ↥E)] at hclosure
    exact le_antisymm (Set.subset_univ _) hclosure
  -- Scheme-theoretic image of the residue field at `a`: reduced, supported on `T`.
  let φ : Spec (W.residueField a) ⟶ W := W.fromSpecResidueField a
  have hrange : Set.range φ.imageι = T := by
    rw [AlgebraicGeometry.Scheme.Hom.range_imageι, Scheme.range_fromSpecResidueField]
  haveI : AlgebraicGeometry.IsReduced φ.image := inferInstance
  haveI : IrreducibleSpace φ.image := by
    let e : φ.image ≃ₜ Set.range φ.imageι := φ.imageι.isClosedEmbedding.toIsEmbedding.toHomeomorph
    have eT : Set.range φ.imageι ≃ₜ T := Homeomorph.setCongr hrange
    have : IrreducibleSpace T := Subtype.irreducibleSpace hT.1
    exact (Homeomorph.irreducibleSpace_iff (e.trans eT)).mpr this
  haveI : AlgebraicGeometry.IsIntegral φ.image := isIntegral_of_irreducibleSpace_of_isReduced _
  haveI : IsDominant (φ.imageι ≫ r) := by
    refine ⟨?_⟩
    have hrg : Set.range (φ.imageι ≫ r) = Set.univ := by
      ext z
      refine ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ?_⟩
      have hz : z ∈ r '' T := by rw [himg_univ]; exact Set.mem_univ _
      obtain ⟨y, hy, rfl⟩ := hz
      have hyR : y ∈ Set.range φ.imageι := by rwa [hrange]
      obtain ⟨x, rfl⟩ := hyR
      exact ⟨x, rfl⟩
    unfold DenseRange
    rw [hrg]
    exact dense_univ
  haveI : IsSeparated (φ.imageι ≫ r) := inferInstance
  have hUI : UniversallyInjective
      (pullback.snd (φ.imageι ≫ r) (E.fromSpecResidueField η)) := by
    let s : Spec (E.residueField η) ⟶ E := E.fromSpecResidueField η
    let iso := pullbackRightPullbackFstIso r s φ.imageι
    have h1 : UniversallyInjective (pullback.snd φ.imageι (pullback.fst r s)) := inferInstance
    have h2 : UniversallyInjective (pullback.snd r s) :=
      universallyInjective_pullback_snd_of_isProper_of_nonclosed hdim hη
    have hcomp : UniversallyInjective
        (pullback.snd φ.imageι (pullback.fst r s) ≫ pullback.snd r s) :=
      MorphismProperty.comp_mem (@UniversallyInjective) _ _ h1 h2
    have hinv : UniversallyInjective iso.inv := inferInstance
    have htriple : UniversallyInjective
        (iso.inv ≫ (pullback.snd φ.imageι (pullback.fst r s) ≫ pullback.snd r s)) :=
      MorphismProperty.comp_mem (@UniversallyInjective) _ _ hinv hcomp
    rw [← Iso.inv_hom_id_assoc iso (pullback.snd (φ.imageι ≫ r) s),
      pullbackRightPullbackFstIso_hom_snd]
    exact htriple
  have hinj : Function.Injective (φ.imageι ≫ r) :=
    injective_of_dominant_of_smooth_of_universallyInjective_generic_fibre g hUI
  have hinjOn : Set.InjOn r T := by
    intro x hx y hy hxy
    have hxR : x ∈ Set.range φ.imageι := by rwa [hrange]
    have hyR : y ∈ Set.range φ.imageι := by rwa [hrange]
    obtain ⟨x', rfl⟩ := hxR
    obtain ⟨y', rfl⟩ := hyR
    have hxy' : (φ.imageι ≫ r) x' = (φ.imageι ≫ r) y' := by
      simpa [Scheme.Hom.comp_apply] using hxy
    simp [hinj hxy']
  refine ⟨T, hT, himg_univ, hinjOn, ?_⟩
  intro T' hT' hden
  have himg' : r '' T' = Set.univ := by
    rw [← (hclosed_image T' hT').closure_eq, hden.closure_eq]
  have hη_mem' : η ∈ r '' T' := by simp [himg']
  obtain ⟨b', hb'T, hb'⟩ := hη_mem'
  have haT' : a ∈ T' := ha_unique b' hb' ▸ hb'T
  have hsub : T ⊆ T' :=
    closure_minimal (Set.singleton_subset_iff.mpr haT')
      (isClosed_of_mem_irreducibleComponents T' hT')
  exact le_antisymm (hT.2 hT'.1 hsub) hsub

end HodgeAtoms.Stack
