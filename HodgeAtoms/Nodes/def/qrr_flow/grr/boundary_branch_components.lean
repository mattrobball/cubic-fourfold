module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Irreducible
public import Mathlib.Topology.Sober
public section
namespace HodgeAtoms

/-- The irreducible components of `X` map to distinct irreducible components of
`Y` under a closed embedding whose range together with a closed set `R` covers
`Y`, provided the part of the range outside `R` is dense in the range. -/
theorem qrrBranchComponents {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [QuasiSober X] [QuasiSober Y] [T0Space Y] [Finite (irreducibleComponents X)]
    (i : X → Y) (hi : Topology.IsClosedEmbedding i) (R : Set Y) (hr : IsClosed R)
    (h : Set.range i ∪ R = Set.univ) (hd : closure (Set.range i \ R) = Set.range i) :
    let C := fun v : irreducibleComponents X => i '' v.val
    Function.Injective C ∧ Set.range i = ⋃ v, C v ∧
    ∀ v, ∃ a : C v ∈ irreducibleComponents Y, a.1.genericPoint = i v.property.1.genericPoint := by
  have hinj : Function.Injective i := hi.isEmbedding.injective
  have hfin : (irreducibleComponents X).Finite := Set.finite_coe_iff.mp inferInstance
  have hex : ∀ x : X, ∃ v : irreducibleComponents X, x ∈ v.val := by
    intro x
    have hx : x ∈ ⋃₀ irreducibleComponents X := by
      rw [sUnion_irreducibleComponents]
      exact Set.mem_univ x
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
    exact ⟨⟨s, hs⟩, hxs⟩
  have hpre : ∀ t : Set Y, IsIrreducible t → IsClosed t → t ⊆ Set.range i →
      IsIrreducible (i ⁻¹' t) := by
    intro t ht htclosed htrange
    obtain ⟨x, hx⟩ := htrange (ht.isGenericPoint_genericPoint htclosed).mem
    have he : closure ({x} : Set X) = i ⁻¹' t := by
      rw [hi.isEmbedding.closure_eq_preimage_closure_image, Set.image_singleton, hx,
        (ht.isGenericPoint_genericPoint htclosed).def]
    exact he ▸ isIrreducible_singleton.closure
  have hnotR : ∀ v : irreducibleComponents X, ¬ (i '' v.val ⊆ R) := by
    intro v hvR
    have hclosed : IsClosed (⋃ w ∈ ({v} : Set (irreducibleComponents X))ᶜ, i '' w.val) := by
      refine Set.Finite.isClosed_biUnion (Set.toFinite _) fun w _ => ?_
      exact hi.isClosed_iff_image_isClosed.mp
        (isClosed_of_mem_irreducibleComponents _ w.property)
    have hsubset : Set.range i \ R ⊆
        ⋃ w ∈ ({v} : Set (irreducibleComponents X))ᶜ, i '' w.val := by
      rintro y ⟨hy, hyR⟩
      obtain ⟨x, rfl⟩ := hy
      obtain ⟨w, hxw⟩ := hex x
      refine Set.mem_iUnion₂.mpr ⟨w, ?_, ⟨x, hxw, rfl⟩⟩
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro hwv
      exact hyR (hvR ⟨x, hwv ▸ hxw, rfl⟩)
    have hrange : Set.range i ⊆
        ⋃ w ∈ ({v} : Set (irreducibleComponents X))ᶜ, i '' w.val := by
      rw [← hd]
      exact hclosed.closure_subset_iff.mpr hsubset
    have hvsub : v.val ⊆ ⋃₀ (irreducibleComponents X \ {v.val}) := by
      intro x hx
      have hix := hrange ⟨x, rfl⟩
      obtain ⟨w, hw, z, hzw, hzx⟩ := Set.mem_iUnion₂.mp hix
      have hzx' : z = x := hinj hzx
      subst hzx'
      refine Set.mem_sUnion_of_mem hzw ⟨w.property, ?_⟩
      simp only [Set.mem_singleton_iff]
      intro hval
      exact (Set.mem_compl_singleton_iff.mp hw) (Subtype.ext hval)
    have hmem := mem_of_subset_sUnion_irreducibleComponents v.val v.property _
      hfin.sdiff Set.sdiff_subset hvsub
    exact hmem.2 (Set.mem_singleton_iff.mpr rfl)
  have hcomp : ∀ v : irreducibleComponents X, i '' v.val ∈ irreducibleComponents Y := by
    intro v
    refine ⟨v.property.1.image i hi.continuous.continuousOn, fun t ht hsub => ?_⟩
    have hsub' : i '' v.val ⊆ t := hsub
    have hTsub : i '' v.val ⊆ closure t := hsub'.trans subset_closure
    have htirr : IsIrreducible (closure t) := ht.closure
    have hcover : closure t ⊆ Set.range i ∪ R := by
      rw [h]
      exact Set.subset_univ _
    rcases (isPreirreducible_iff_isClosed_union_isClosed.mp htirr.isPreirreducible
      _ _ hi.isClosed_range hr hcover) with hTrange | hTR
    · have hw_irr : IsIrreducible (i ⁻¹' closure t) :=
        hpre _ htirr isClosed_closure hTrange
      have hvsubw : v.val ⊆ i ⁻¹' closure t := Set.image_subset_iff.mp hTsub
      have hwsubv : i ⁻¹' closure t ⊆ v.val := v.property.2 hw_irr hvsubw
      have hclosure_eq : closure t = i '' v.val := by
        rw [← Set.image_preimage_eq_of_subset hTrange]
        congr 1
        exact Set.Subset.antisymm hwsubv hvsubw
      exact hclosure_eq ▸ subset_closure
    · exact absurd (hTsub.trans hTR) (hnotR v)
  refine ⟨?_, ?_, ?_⟩
  · intro v w hvw
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have hvw' : i '' v.val = i '' w.val := hvw
      have hmem : i x ∈ i '' w.val := hvw' ▸ ⟨x, hx, rfl⟩
      obtain ⟨z, hzw, hzx⟩ := hmem
      have hzx' : z = x := hinj hzx
      subst hzx'
      exact hzw
    · intro hx
      have hvw' : i '' v.val = i '' w.val := hvw
      have hmem : i x ∈ i '' v.val := hvw'.symm ▸ ⟨x, hx, rfl⟩
      obtain ⟨z, hzv, hzx⟩ := hmem
      have hzx' : z = x := hinj hzx
      subst hzx'
      exact hzv
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨v, hx⟩ := hex x
      exact Set.mem_iUnion.mpr ⟨v, ⟨x, hx, rfl⟩⟩
    · intro hy
      obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hy
      obtain ⟨x, -, rfl⟩ := hv
      exact ⟨x, rfl⟩
  · intro v
    refine ⟨hcomp v, ?_⟩
    have hclosed : IsClosed (i '' v.val) := isClosed_of_mem_irreducibleComponents _ (hcomp v)
    have h1 : IsGenericPoint (hcomp v).1.genericPoint (i '' v.val) :=
      (hcomp v).1.isGenericPoint_genericPoint hclosed
    have h2 : IsGenericPoint (i v.property.1.genericPoint) (closure (i '' v.val)) :=
      (v.property.1.isGenericPoint_genericPoint
        (isClosed_of_mem_irreducibleComponents _ v.property)).image hi.continuous
    rw [hclosed.closure_eq] at h2
    exact h1.eq h2
end HodgeAtoms
