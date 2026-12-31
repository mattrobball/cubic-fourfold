module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ShrinkingConsequences
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.BaseChange
import StacksFrontier.AlgebraicGeometry.Picard.HilbertFunctorDisjointUnion

public section
open CategoryTheory Limits AlgebraicGeometry
open Stacks.AlgebraicGeometry (ConnectedAlongSection)
namespace HodgeAtoms

/-- On the complement of the labelled nodes, sections indexing the fibre components
select disjoint quasi-compact opens of the original curve. They commute with base change. -/
theorem bigJFixed_cut_opens {X C S : Scheme.{0}} (j : X ⟶ C) [IsOpenImmersion j]
    [QuasiCompact j] (f : X ⟶ S) (hfp : Stacks.AlgebraicGeometry.FinitePresentation f) [Flat f] [GeometricallyReduced f]
    {I : Type} (s : I → (S ⟶ X)) (hs : ∀ i, s i ≫ f = 𝟙 S)
    (lab : ∀ y : S, Function.Bijective (β := _root_.ConnectedComponents (f.fiber y)) fun i =>
      ((ConnectedAlongSection.mk X S f (s i) (hs i)).sectionPoint y : _root_.ConnectedComponents (f.fiber y))) :
    ∃ U : I → C.Opens, (∀ i, QuasiCompact (U i).ι) ∧
      Pairwise (fun i l => Disjoint (U i : Set C) (U l : Set C)) ∧
      (⋃ i, (U i : Set C)) = Set.range j ∧
      (∀ i y, j (s i y) ∈ U i) ∧
      (∀ i (y : S), (f.fiberι y ≫ j) ⁻¹' (U i : Set C) =
        (ConnectedAlongSection.mk X S f (s i) (hs i)).fiberComponent y) ∧
      (∀ i (D : ConnectedAlongSection.{0}) (r : D.X ⟶ X) (g : D.Y ⟶ S),
        IsPullback r D.f f g → D.s ≫ r = g ≫ s i → D.locus = (r ≫ j) ⁻¹' (U i : Set C)) := by
  let D (i : I) : ConnectedAlongSection := ⟨X,S,f,s i,hs i⟩
  let W (i : I) : X.Opens := ⟨(D i).locus,
    @ConnectedAlongSection.isOpen_locus (D i) hfp (inferInstanceAs (Flat f)) (inferInstanceAs (GeometricallyReduced f))⟩
  have trace (i) (y : S) : f.fiberι y ⁻¹' (W i : Set X) = (D i).fiberComponent y :=
    (D i).fiberι_preimage_locus y
  have unique (x : X) : ∃! i, x ∈ W i := by
    let y := f x
    let z := (f.fiberHomeo y).symm ⟨x, rfl⟩
    have hz : f.fiberι y z = x := f.fiberι_fiberHomeo_symm y _
    have mem (i) : x ∈ W i ↔ ((D i).sectionPoint y : _root_.ConnectedComponents (f.fiber y)) = z := by
      rw [eq_comm, ConnectedComponents.coe_eq_coe']
      change _ ↔ z ∈ (D i).fiberComponent y
      rw [← trace, Set.mem_preimage, hz]
      rfl
    obtain ⟨i, hi⟩ := (lab y).2 z
    exact ⟨i, (mem i).mpr hi, fun l hl => (lab y).1 (((mem l).mp hl).trans hi.symm)⟩
  have cl (i : I) : IsClosed (W i : Set X) := by
    have eq : (W i : Set X)ᶜ = ⋃ l : {l // l ≠ i}, (W l.val : Set X) := by
      ext x
      rw [Set.mem_compl_iff, Set.mem_iUnion]
      constructor
      · intro hx
        obtain ⟨l, hl, _⟩ := unique x
        exact ⟨⟨l, fun e => hx (e ▸ hl)⟩, hl⟩
      · rintro ⟨l, hl⟩ hi
        exact l.property ((unique x).unique hl hi)
    rw [← isOpen_compl_iff, eq]
    exact isOpen_iUnion fun l => (W l.val).isOpen
  let U (i : I) : C.Opens := ⟨j '' (W i : Set X), j.isOpenEmbedding.isOpenMap _ (W i).isOpen⟩
  have pre (i) : j ⁻¹' (U i : Set C) = (W i : Set X) :=
    Set.preimage_image_eq _ j.isOpenEmbedding.injective
  refine ⟨U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have : IsClosedImmersion (W i).ι := Stacks.Hilbert.isClosedImmersion_of_isOpenImmersion _
      (by rw [Scheme.Opens.range_ι]; exact cl i)
    have eq : Set.range (U i).ι = Set.range ((W i).ι ≫ j) := by
      rw [Scheme.Opens.range_ι, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
        Scheme.Opens.range_ι]
      rfl
    rw [← IsOpenImmersion.isoOfRangeEq_hom_fac _ _ eq]
    infer_instance
  · intro i l h
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨z, hz, e⟩
    obtain rfl := j.isOpenEmbedding.injective e
    exact h ((unique z).unique hx hz)
  · ext t
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, x, _, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨i, hi, _⟩ := unique x
      exact ⟨i, x, hi, rfl⟩
  · intro i y
    exact ⟨s i y, ((D i).mem_locus _).mpr ⟨y, _, (D i).sectionPoint_mem_fiberComponent y,
      (D i).fiberι_sectionPoint y⟩, rfl⟩
  · intro i y
    change f.fiberι y ⁻¹' (j ⁻¹' (U i : Set C)) = _
    rw [pre, trace]
  · intro i E r g hr he
    change _ = r ⁻¹' (j ⁻¹' (U i : Set C))
    rw [pre]
    exact (D i).locus_eq_preimage_of_isPullback E r g hr he

end HodgeAtoms
