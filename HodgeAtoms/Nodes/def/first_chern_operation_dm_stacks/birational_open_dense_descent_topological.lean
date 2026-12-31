module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Constructions

public section

namespace HodgeAtoms.Stack

/-- Dense open subsets descend across a homeomorphism between open subspaces. -/
@[blueprint "birational_open_dense_descent_topological"]
theorem birationalOpenDenseDescent_topological
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X → Y) (R : Set Y) (hROpen : IsOpen R) (hRDense : Dense R)
    (O : Set X) (hOOpen : IsOpen O) (hO : O = f ⁻¹' R)
    (e : O ≃ₜ R) (he : ∀ x : O, (e x).val = f x.1)
    (B' : Set X) (hB'Open : IsOpen B') (hB'Dense : Dense B') :
    ∃ B : Set Y, IsOpen B ∧ Dense B ∧ B ⊆ R ∧ f ⁻¹' B ⊆ B' := by
  classical
  let W : Set O := {x | x.1 ∈ B'}
  have hWOpen : IsOpen W := by
    change IsOpen ((Subtype.val : O → X) ⁻¹' B')
    exact hB'Open.preimage continuous_subtypeVal
  have hWDense : Dense W := by
    rw [dense_iff_inter_open]
    intro U hUOpen hUNonempty
    have hUOpen' : ∃ U' : Set X, IsOpen U' ∧ Subtype.val ⁻¹' U' = U :=
      isOpen_induced_iff.mp hUOpen
    obtain ⟨U', hU'Open, hUEq⟩ := hUOpen'
    obtain ⟨x, hxU⟩ := hUNonempty
    have hxU' : x.1 ∈ U' := by
      have hxPre : x ∈ (Subtype.val : O → X) ⁻¹' U' := by rw [hUEq]; exact hxU
      exact hxPre
    have hUO : (U' ∩ O).Nonempty := ⟨x.1, hxU', x.2⟩
    have hUOOpen : IsOpen (U' ∩ O) := hU'Open.inter hOOpen
    obtain ⟨y, hyU', hyB'⟩ :=
      (dense_iff_inter_open.mp hB'Dense) (U' ∩ O) hUOOpen hUO
    rcases hyU' with ⟨hyU', hyO⟩
    have hyU : (⟨y, hyO⟩ : O) ∈ U := by
      rw [← hUEq]
      exact hyU'
    exact ⟨⟨y, hyO⟩, hyU, hyB'⟩
  have hImageOpen : IsOpen (e '' W) := (Homeomorph.isOpen_image e).2 hWOpen
  have hImageDense : Dense (e '' W) := by
    rw [dense_iff_inter_open]
    intro U hUOpen hUNonempty
    have hPreOpen : IsOpen (e ⁻¹' U) := hUOpen.preimage e.continuous
    have hPreNonempty : (e ⁻¹' U).Nonempty := by
      obtain ⟨y, hy⟩ := hUNonempty
      exact ⟨e.symm y, by simpa using hy⟩
    obtain ⟨x, hxU, hxW⟩ :=
      (dense_iff_inter_open.mp hWDense) (e ⁻¹' U) hPreOpen hPreNonempty
    exact ⟨e x, hxU, ⟨x, hxW, rfl⟩⟩
  obtain ⟨C, hCOpen, hCDense, hCEq⟩ :=
    exists_open_dense_of_open_dense_subtype hRDense hImageOpen hImageDense
  let B : Set Y := C ∩ R
  have hBDense : Dense B := by
    rw [dense_iff_inter_open]
    intro U hUOpen hUNonempty
    obtain ⟨y, hyU, hyR⟩ := (dense_iff_inter_open.mp hRDense) U hUOpen hUNonempty
    have hURNonempty : (U ∩ R).Nonempty := ⟨y, hyU, hyR⟩
    have hUROpen : IsOpen (U ∩ R) := hUOpen.inter hROpen
    obtain ⟨z, ⟨hzU, hzR⟩, hzC⟩ :=
      (dense_iff_inter_open.mp hCDense) (U ∩ R) hUROpen hURNonempty
    exact ⟨z, hzU, ⟨hzC, hzR⟩⟩
  have hPreimage : f ⁻¹' B ⊆ B' := by
    intro x hx
    have hxC : f x ∈ C := hx.1
    have hxR : f x ∈ R := hx.2
    have hxO : x ∈ O := by rw [hO]; exact hxR
    let xo : O := ⟨x, hxO⟩
    have hxSubtype : (⟨f x, hxR⟩ : R) ∈ (Subtype.val : R → Y) ⁻¹' C := hxC
    rw [hCEq] at hxSubtype
    obtain ⟨a, haW, haEq⟩ := hxSubtype
    have hxoEq : e xo = (⟨f x, hxR⟩ : R) := by
      apply Subtype.ext
      exact he xo
    have hax : a = xo := e.injective (haEq.trans hxoEq.symm)
    subst a
    exact haW
  refine ⟨B, hCOpen.inter hROpen, hBDense, Set.inter_subset_right, hPreimage⟩

end HodgeAtoms.Stack
