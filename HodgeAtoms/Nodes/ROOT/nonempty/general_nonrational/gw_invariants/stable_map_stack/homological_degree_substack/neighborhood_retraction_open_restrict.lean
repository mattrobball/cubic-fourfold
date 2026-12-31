module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.neighborhood_deformation_retraction_public.NeighborhoodDeformationRetractionData
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Maps.Basic
public section
open TopologicalSpace Topology
namespace HodgeAtoms

/-- A neighbourhood deformation retraction in an ambient space restricts along an open
embedding: the subset of the neighbourhood whose deformation stays in the image of the
open subspace is open by compactness of the interval (the tube lemma), contains the
subspace because the deformation is relative to it, and the retraction and homotopy lift
through the embedding. -/
theorem exists_open_retraction_homotopy_of_isOpenEmbedding
    {X Xbar : Type*} [TopologicalSpace X] [TopologicalSpace Xbar]
    {j : X → Xbar} (hj : IsOpenEmbedding j) {N : Set X}
    (D : NeighborhoodDeformationRetractionData Xbar (j '' N)) :
    ∃ (U : Set X) (_ : IsOpen U) (_ : N ⊆ U) (r : C(↥U, ↥N)),
      ContinuousMap.Homotopic (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥U, X))
        ((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, X)).comp r) := by
  classical
  set H : C(unitInterval × ↥D.U, ↥D.U) := D.H_rel.toHomotopy.toContinuousMap with hHdef
  have hH0 : ∀ y : ↥D.U, H (0, y) = (D.i.comp D.r) y :=
    fun y => D.H_rel.toHomotopy.apply_zero y
  have hH1 : ∀ y : ↥D.U, H (1, y) = y :=
    fun y => D.H_rel.toHomotopy.apply_one y
  have hHrel : ∀ (t : unitInterval) (y : ↥D.U), (y : Xbar) ∈ j '' N → H (t, y) = y := by
    intro t y hy
    rw [hHdef]
    simpa using D.H_rel.eq_snd t hy
  set W' : Set ↥D.U := {y | ∀ t, ((H (t, y) : ↥D.U) : Xbar) ∈ Set.range j} with hW'def
  have hW'open : IsOpen W' := by
    have hclosed : IsClosed (Prod.snd ''
        ((fun p : unitInterval × ↥D.U => ((H p : ↥D.U) : Xbar)) ⁻¹' (Set.range j)ᶜ)) :=
      isClosedMap_snd_of_compactSpace _
        ((isClosed_compl_iff.mpr hj.isOpen_range).preimage
          (continuous_subtypeVal.comp H.continuous))
    have hW'eq : W' = (Prod.snd ''
        ((fun p : unitInterval × ↥D.U => ((H p : ↥D.U) : Xbar)) ⁻¹' (Set.range j)ᶜ))ᶜ := by
      ext y
      simp only [hW'def, Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_image, Set.mem_preimage,
        Set.mem_compl_iff]
      constructor
      · intro hy hmem
        obtain ⟨p, hp, hpy⟩ := hmem
        have hpEq : p = (p.1, y) := Prod.ext rfl hpy
        rw [hpEq] at hp
        exact hp (hy p.1)
      · intro hy t
        by_contra ht
        exact hy ⟨(t, y), ht, rfl⟩
    rw [hW'eq]
    exact isOpen_compl_iff.mpr hclosed
  set Wbar : Set Xbar := Subtype.val '' W' with hWbardef
  have hWbaropen : IsOpen Wbar := by
    obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp hW'open
    have hWbarEq : Wbar = D.U ∩ V := by
      rw [hWbardef, ← hVeq, Set.image_preimage_eq_inter_range, Subtype.range_coe, Set.inter_comm]
    rw [hWbarEq]
    exact D.hU_open.inter hVopen
  set U : Set X := j ⁻¹' Wbar with hUdef
  have hUopen : IsOpen U := hWbaropen.preimage hj.continuous
  have hWbarD : Wbar ⊆ D.U := by
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hyx : ∀ x : ↥U, ∃ hy : j x.1 ∈ D.U,
      ∀ t, ((H (t, ⟨j x.1, hy⟩) : ↥D.U) : Xbar) ∈ Set.range j := by
    intro x
    obtain ⟨y, hyW', hyval⟩ := x.2
    refine ⟨hWbarD x.2, ?_⟩
    have hyEq : y = ⟨j x.1, hWbarD x.2⟩ := Subtype.ext hyval
    rw [← hyEq]
    exact hyW'
  set yx : ↥U → ↥D.U := fun x => ⟨j x.1, (hyx x).choose⟩ with hyxdef
  have hyx_cont : Continuous yx := by
    apply Continuous.subtype_mk
    exact hj.continuous.comp continuous_subtypeVal
  have hex : ∀ (t : unitInterval) (x : ↥U), ∃ n : X,
      j n = ((H (t, yx x) : ↥D.U) : Xbar) :=
    fun t x => (hyx x).choose_spec t
  set rfun : ↥U → X := fun x => Classical.choose (hex 0 x) with hrdef
  have hr_spec : ∀ x, j (rfun x) = ((H (0, yx x) : ↥D.U) : Xbar) :=
    fun x => Classical.choose_spec (hex 0 x)
  have hr_mem : ∀ x, rfun x ∈ N := by
    intro x
    have h0mem : ((H (0, yx x) : ↥D.U) : Xbar) ∈ j '' N := by
      rw [hH0 (yx x)]
      rw [show (((D.i.comp D.r) (yx x) : ↥D.U) : Xbar) =
          ((D.r (yx x) : ↥(j '' N)) : Xbar) from D.hi_inclusion (D.r (yx x))]
      exact (D.r (yx x)).2
    rw [← hr_spec x] at h0mem
    obtain ⟨n, hnN, hn⟩ := h0mem
    have hEq : rfun x = n := hj.injective hn.symm
    exact hEq.symm ▸ hnN
  set rmap : ↥U → ↥N := fun x => ⟨rfun x, hr_mem x⟩ with hrmapdef
  have hrfun_cont : Continuous rfun := by
    apply hj.isEmbedding.continuous_iff.mpr
    have hcomp : (j ∘ rfun) = fun x => ((H (0, yx x) : ↥D.U) : Xbar) :=
      funext fun x => hr_spec x
    rw [hcomp]
    exact continuous_subtypeVal.comp
      (H.continuous.comp (continuous_const.prodMk hyx_cont))
  have hrmap_cont : Continuous rmap := hrfun_cont.subtype_mk _
  set r : C(↥U, ↥N) := ⟨rmap, hrmap_cont⟩ with hrdef2
  set Hfun : unitInterval × ↥U → X := fun p => Classical.choose (hex p.1 p.2) with hHfundef
  have hHfun_spec : ∀ p, j (Hfun p) = ((H (p.1, yx p.2) : ↥D.U) : Xbar) :=
    fun p => Classical.choose_spec (hex p.1 p.2)
  have hHfun_cont : Continuous Hfun := by
    apply hj.isEmbedding.continuous_iff.mpr
    have hcomp : (j ∘ Hfun) = fun p => ((H (p.1, yx p.2) : ↥D.U) : Xbar) :=
      funext fun p => hHfun_spec p
    rw [hcomp]
    exact continuous_subtypeVal.comp
      (H.continuous.comp (continuous_fst.prodMk (hyx_cont.comp continuous_snd)))
  refine ⟨U, hUopen, ?_, r, ?_⟩
  · intro x hxN
    have hjxU : j x ∈ D.U := D.hNU ⟨x, hxN, rfl⟩
    have hmem : (⟨j x, hjxU⟩ : ↥D.U) ∈ W' := by
      intro t
      rw [hHrel t ⟨j x, hjxU⟩ ⟨x, hxN, rfl⟩]
      exact ⟨x, rfl⟩
    exact ⟨⟨j x, hjxU⟩, hmem, rfl⟩
  · have hhom : ContinuousMap.Homotopy
        ((⟨Subtype.val, continuous_subtypeVal⟩ : C(↥N, X)).comp r)
        (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥U, X)) :=
      { toFun := Hfun
        continuous_toFun := hHfun_cont
        map_zero_left := by
          intro x
          show Hfun (0, x) = (r x : X)
          apply hj.injective
          show j (Hfun (0, x)) = j (rfun x)
          exact Eq.trans (hHfun_spec (0, x)) (hr_spec x).symm
        map_one_left := by
          intro x
          show Hfun (1, x) = x.1
          apply hj.injective
          rw [hHfun_spec, hH1 (yx x)] }
    exact ⟨hhom.symm⟩
end HodgeAtoms
