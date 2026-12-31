module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_opens
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.punctured_components
import StacksFrontier.AlgebraicGeometry.DerivedVarieties.NoDeformations.LocalTriviality
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import Hironaka.Algebra.Util.JacobsonCover
import StacksFrontier.Topology.Dimension.MaximalPointDrop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.component_smooth_opens

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry (ConnectedAlongSection)
namespace HodgeAtoms

/-- Two smooth geometric points suffice to meet all components of a geometric fibre punctured at a singular section. -/
theorem bigJFixed_puncture_points {K : Type} [Field K] [IsAlgClosed K] {D C S : Scheme.{0}}
    (π : C ⟶ S) [PrestableFamily π] (hg : Stack.GenusZero π)
    (σ : S ⟶ C) (hs : σ ≫ π = 𝟙 S) (sing : ∀ y : S, σ y ∉ π.smoothLocus)
    (j : D ⟶ C) [IsOpenImmersion j] (hj : Set.range j = (Set.range σ)ᶜ)
    (a : Spec (.of K) ⟶ S) :
    let f := j ≫ π
    ∃ (x : Fin 2 → (Spec (.of K) ⟶ D)) (hx : ∀ i, x i ≫ f = a),
      (∀ i, Set.range (x i) ⊆ f.smoothLocus) ∧
      ∀ z : (Limits.pullback f a : Scheme.{0}), ∃ i, z ∈ connectedComponent
        ((pullback.lift (x i) (𝟙 _) ((hx i).trans (Category.id_comp a).symm)) (IsLocalRing.closedPoint K)) := by
  intro f
  have htcomp : (a ≫ σ) ≫ π = 𝟙 _ ≫ a := by
    rw [Category.id_comp, Category.assoc, hs, Category.comp_id]
  let t : Spec (.of K) ⟶ (pullback π a : Scheme.{0}) := pullback.lift (a ≫ σ) (𝟙 _) htcomp
  have htfst : t ≫ pullback.fst π a = a ≫ σ := pullback.lift_fst ..
  have htsnd : t ≫ pullback.snd π a = 𝟙 _ := pullback.lift_snd ..
  set tpt : (pullback π a : Scheme.{0}) := t (IsLocalRing.closedPoint K) with htptdef
  obtain ⟨φ, hφfst, hφsnd, hφopen⟩ : ∃ φ : pullback f a ⟶ pullback π a,
      φ ≫ pullback.fst π a = pullback.fst f a ≫ j ∧
      φ ≫ pullback.snd π a = pullback.snd f a ∧ IsOpenImmersion φ :=
    ⟨pullback.map f a π a j (𝟙 _) (𝟙 S) (by simp only [Category.comp_id]; rfl) (by simp),
      by simp, by simp, inferInstance⟩
  haveI := hφopen
  have hs_sq : IsPullback (φ ≫ pullback.snd π a) (pullback.fst f a) a (j ≫ π) := by
    rw [hφsnd]
    exact (IsPullback.of_hasPullback f a).flip
  have hL : IsPullback φ (pullback.fst f a) (pullback.fst π a) j :=
    IsPullback.of_right hs_sq hφfst (IsPullback.of_hasPullback π a).flip
  have htrange : Set.range t = (pullback.fst π a) ⁻¹' Set.range σ := by
    have hsec_sq : IsPullback (Stacks.AlgebraicGeometry.sectionLift a π σ hs) a
        (pullback.snd a π) σ :=
      Stacks.AlgebraicGeometry.isPullback_sectionLift a π σ hs
    have hsec_range : Set.range (Stacks.AlgebraicGeometry.sectionLift a π σ hs) =
        (pullback.snd a π) ⁻¹' Set.range σ :=
      Scheme.Pullback.range_fst_of_isPullback hsec_sq
    have ht_eq : t = Stacks.AlgebraicGeometry.sectionLift a π σ hs ≫
        (pullbackSymmetry a π).hom := by
      apply pullback.hom_ext
      · rw [htfst, Category.assoc, pullbackSymmetry_hom_comp_fst,
          Stacks.AlgebraicGeometry.sectionLift_snd]
      · rw [htsnd, Category.assoc, pullbackSymmetry_hom_comp_snd,
          Stacks.AlgebraicGeometry.sectionLift_fst]
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      have e1 : pullback.fst π a (t s) =
          pullback.snd a π (Stacks.AlgebraicGeometry.sectionLift a π σ hs s) := by
        rw [← Scheme.Hom.comp_apply, ht_eq, Category.assoc,
          pullbackSymmetry_hom_comp_fst, Scheme.Hom.comp_apply]
      rw [Set.mem_preimage, e1]
      have hmem : Stacks.AlgebraicGeometry.sectionLift a π σ hs s ∈
          Set.range (Stacks.AlgebraicGeometry.sectionLift a π σ hs) := ⟨s, rfl⟩
      rw [hsec_range] at hmem
      exact hmem
    · intro hx
      rw [Set.mem_preimage] at hx
      set y := (pullbackSymmetry a π).inv x with hydef
      have hxy : (pullbackSymmetry a π).hom y = x := by
        simp [hydef, ← Scheme.Hom.comp_apply]
      have hy : y ∈ Set.range (Stacks.AlgebraicGeometry.sectionLift a π σ hs) := by
        rw [hsec_range, Set.mem_preimage]
        have e2 : pullback.snd a π y = pullback.fst π a x := by
          calc pullback.snd a π y = pullback.fst π a ((pullbackSymmetry a π).hom y) := by
                simp [← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_fst]
            _ = pullback.fst π a x := by rw [hxy]
        rw [e2]; exact hx
      obtain ⟨s, hsx⟩ := hy
      refine ⟨s, ?_⟩
      have ets : t s = (pullbackSymmetry a π).hom y := by
        simp [ht_eq, hsx]
      rw [ets, hxy]
  have htrange_single : Set.range t = {tpt} := by
    ext x
    constructor
    · rintro ⟨s, rfl⟩
      have hseq : s = IsLocalRing.closedPoint K := Subsingleton.elim s _
      rw [Set.mem_singleton_iff, hseq, ← htptdef]
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      exact ⟨IsLocalRing.closedPoint K, htptdef.symm.trans hx.symm⟩
  have hrφ : Set.range φ = {tpt}ᶜ := by
    rw [Scheme.Pullback.range_fst_of_isPullback hL, hj, Set.preimage_compl,
      ← htrange, htrange_single]
  have htclosed : IsClosed {tpt} := by
    have hci : IsClosedImmersion t := by
      have hcomp : IsClosedImmersion (t ≫ pullback.snd π a) := by
        rw [htsnd]; infer_instance
      exact IsClosedImmersion.of_comp t (pullback.snd π a)
    haveI := hci
    rw [← htrange_single]
    exact t.isClosedEmbedding.isClosed_range
  have hπflat : Flat π := inferInstance
  have hsm : (pullback.snd π a).smoothLocus =
      (pullback.fst π a) ⁻¹ᵁ π.smoothLocus :=
    Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
      (IsPullback.of_hasPullback π a) (Or.inl hπflat)
  have htptfst : pullback.fst π a tpt = σ (a (IsLocalRing.closedPoint K)) := by
    calc pullback.fst π a tpt = (t ≫ pullback.fst π a) (IsLocalRing.closedPoint K) :=
          (Scheme.Hom.comp_apply ..).symm
      _ = (a ≫ σ) (IsLocalRing.closedPoint K) := by rw [htfst]
      _ = σ (a (IsLocalRing.closedPoint K)) := Scheme.Hom.comp_apply ..
  have hz : tpt ∉ (pullback.snd π a).smoothLocus := by
    rw [hsm]
    show pullback.fst π a tpt ∉ π.smoothLocus
    rw [htptfst]; exact sing _
  have hg' : Stack.GenusZero (pullback.snd π a) :=
    Stack.GenusZero.of_isPullback (IsPullback.of_hasPullback π a) hg
  let 𝒞 : PointedPrestableFamily (Spec (.of K)) 0 :=
    { total := pullback π a
      toBase := pullback.snd π a
      marking := fun i => i.elim0
      marking_comp_toBase := fun i => i.elim0
      pairwise_disjoint_range := fun i => i.elim0
      range_marking_subset_smoothLocus := fun i => i.elim0 }
  obtain ⟨p0, p1, hp0, hp1, -, hcov⟩ := bigJFixed_punctured_components 𝒞 hg' hz
  have choose : ∀ p : (pullback π a : Scheme.{0}), p ≠ tpt → ∃ η : Spec (.of K) ⟶ pullback f a,
      η ≫ pullback.snd f a = 𝟙 _ ∧
      (∀ s, (η ≫ pullback.fst f a) s ∈ f.smoothLocus) ∧
      φ (η (IsLocalRing.closedPoint K)) ∈
        connectedComponentIn ({tpt}ᶜ : Set (pullback π a : Scheme.{0})) p := by
    intro p hp
    set E := irreducibleComponent p with hEdef
    have hE : E ∈ irreducibleComponents (pullback π a : Scheme.{0}) :=
      irreducibleComponent_mem_irreducibleComponents p
    have hpE : p ∈ E := mem_irreducibleComponent
    obtain ⟨U, hUopen, hUinf, hUsm, hUE, hUdisj⟩ :=
      Stack.exists_infinite_open_subset_irreducibleComponent (pullback.snd π a) hE
        htclosed (Set.finite_singleton tpt)
    obtain ⟨u0, hu0U⟩ := hUinf.nonempty
    let Uo : (pullback π a).Opens := ⟨U, hUopen⟩
    haveI : JacobsonSpace Uo.toScheme :=
      LocallyOfFiniteType.jacobsonSpace (Uo.ι ≫ pullback.snd π a)
    have hqexists := @exists_isClosed_singleton_mem_specializes ↥Uo.toScheme _ _ Set.univ
      isClosed_univ (⟨u0, hu0U⟩ : Uo.toScheme) (Set.mem_univ _)
    obtain ⟨qW, hqWclosed, -, -⟩ := hqexists
    obtain ⟨ξ, hξsnd, hξpt⟩ : ∃ ξ : Spec (.of K) ⟶ pullback π a,
        ξ ≫ pullback.snd π a = 𝟙 _ ∧ ξ (IsLocalRing.closedPoint K) = Uo.ι qW :=
      ⟨pointOfClosedPoint (Uo.ι ≫ pullback.snd π a) qW hqWclosed ≫ Uo.ι,
        by rw [Category.assoc, pointOfClosedPoint_comp],
        by
          calc (pointOfClosedPoint (Uo.ι ≫ pullback.snd π a) qW hqWclosed ≫ Uo.ι)
                (IsLocalRing.closedPoint K)
              = Uo.ι (pointOfClosedPoint (Uo.ι ≫ pullback.snd π a) qW hqWclosed
                  (IsLocalRing.closedPoint K)) := Scheme.Hom.comp_apply ..
            _ = Uo.ι qW := congrArg Uo.ι (pointOfClosedPoint_apply (Uo.ι ≫ pullback.snd π a) qW hqWclosed (IsLocalRing.closedPoint K))⟩
    have hqWmem : Uo.ι qW ∈ Uo := qW.2
    have hqU : Uo.ι qW ∈ U := hqWmem
    have hqE : Uo.ι qW ∈ E := hUE hqU
    have hqne : Uo.ι qW ≠ tpt := by
      have h := Set.disjoint_left.mp hUdisj hqU
      simpa using h
    have hξrange : Set.range ξ ⊆ Set.range φ := by
      rw [hrφ]
      rintro y ⟨s, rfl⟩
      have hseq : s = IsLocalRing.closedPoint K := Subsingleton.elim s _
      rw [Set.mem_compl_iff, Set.mem_singleton_iff, hseq, hξpt]
      exact hqne
    let η : Spec (.of K) ⟶ pullback f a := IsOpenImmersion.lift φ ξ hξrange
    have hηφ : η ≫ φ = ξ := IsOpenImmersion.lift_fac ..
    have hηsnd : η ≫ pullback.snd f a = 𝟙 _ := by
      calc η ≫ pullback.snd f a = η ≫ (φ ≫ pullback.snd π a) := by rw [hφsnd]
        _ = (η ≫ φ) ≫ pullback.snd π a := (Category.assoc ..).symm
        _ = ξ ≫ pullback.snd π a := by rw [hηφ]
        _ = 𝟙 _ := hξsnd
    have hφq : φ (η (IsLocalRing.closedPoint K)) = Uo.ι qW := by
      calc φ (η (IsLocalRing.closedPoint K)) = (η ≫ φ) (IsLocalRing.closedPoint K) :=
            (Scheme.Hom.comp_apply ..).symm
        _ = ξ (IsLocalRing.closedPoint K) := by rw [hηφ]
        _ = Uo.ι qW := hξpt
    have hsmη : ∀ s, (η ≫ pullback.fst f a) s ∈ f.smoothLocus := by
      intro s
      have hseq : s = IsLocalRing.closedPoint K := Subsingleton.elim s _
      rw [hseq]
      have h1 : Uo.ι qW ∈ (pullback.snd π a).smoothLocus := hUsm hqU
      rw [hsm] at h1
      have h2 : pullback.fst π a (Uo.ι qW) ∈ π.smoothLocus := h1
      have h2' : (π.stalkMap (j ((η ≫ pullback.fst f a)
          (IsLocalRing.closedPoint K)))).hom.FormallySmooth := by
        rw [← Scheme.Hom.mem_smoothLocus]
        have e : j ((η ≫ pullback.fst f a) (IsLocalRing.closedPoint K)) =
            pullback.fst π a (Uo.ι qW) := by
          calc j ((η ≫ pullback.fst f a) (IsLocalRing.closedPoint K))
              = ((η ≫ pullback.fst f a) ≫ j) (IsLocalRing.closedPoint K) :=
                (Scheme.Hom.comp_apply ..).symm
            _ = (η ≫ (pullback.fst f a ≫ j)) (IsLocalRing.closedPoint K) := by
                rw [Category.assoc]
            _ = (η ≫ (φ ≫ pullback.fst π a)) (IsLocalRing.closedPoint K) := by
                rw [hφfst]
            _ = ((η ≫ φ) ≫ pullback.fst π a) (IsLocalRing.closedPoint K) := by
                rw [Category.assoc]
            _ = (ξ ≫ pullback.fst π a) (IsLocalRing.closedPoint K) := by rw [hηφ]
            _ = pullback.fst π a (ξ (IsLocalRing.closedPoint K)) :=
                Scheme.Hom.comp_apply ..
            _ = pullback.fst π a (Uo.ι qW) := by rw [hξpt]
        rw [e]; exact h2
      haveI : IsIso (j.stalkMap ((η ≫ pullback.fst f a)
          (IsLocalRing.closedPoint K))) :=
        (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
      have hjstalk : (j.stalkMap ((η ≫ pullback.fst f a)
          (IsLocalRing.closedPoint K))).hom.FormallySmooth :=
        RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
      have h3 : (η ≫ pullback.fst f a) (IsLocalRing.closedPoint K) ∈
          (j ≫ π).smoothLocus := by
        rw [Scheme.Hom.mem_smoothLocus, Scheme.Hom.stalkMap_comp]
        exact RingHom.FormallySmooth.comp h2' hjstalk
      exact h3
    have hcc : φ (η (IsLocalRing.closedPoint K)) ∈
        connectedComponentIn ({tpt}ᶜ : Set (pullback π a : Scheme.{0})) p := by
      rw [hφq]
      have pc := (Stacks.IsPreirreducible.inter_of_isOpen hE.1.2
        htclosed.isOpen_compl).isPreconnected
      exact pc.subset_connectedComponentIn ⟨hpE, hp⟩ Set.inter_subset_right ⟨hqE, hqne⟩
    exact ⟨η, hηsnd, hsmη, hcc⟩
  obtain ⟨η0, hη0snd, hη0sm, hη0cc⟩ := choose p0 hp0
  obtain ⟨η1, hη1snd, hη1sm, hη1cc⟩ := choose p1 hp1
  have hx0 : (η0 ≫ pullback.fst f a) ≫ f = a := by
    calc (η0 ≫ pullback.fst f a) ≫ f = η0 ≫ (pullback.fst f a ≫ f) := Category.assoc ..
      _ = η0 ≫ (pullback.snd f a ≫ a) := by rw [pullback.condition]
      _ = (η0 ≫ pullback.snd f a) ≫ a := (Category.assoc ..).symm
      _ = a := by rw [hη0snd, Category.id_comp]
  have hx1 : (η1 ≫ pullback.fst f a) ≫ f = a := by
    calc (η1 ≫ pullback.fst f a) ≫ f = η1 ≫ (pullback.fst f a ≫ f) := Category.assoc ..
      _ = η1 ≫ (pullback.snd f a ≫ a) := by rw [pullback.condition]
      _ = (η1 ≫ pullback.snd f a) ≫ a := (Category.assoc ..).symm
      _ = a := by rw [hη1snd, Category.id_comp]
  have hx : ∀ i, ![η0 ≫ pullback.fst f a, η1 ≫ pullback.fst f a] i ≫ f = a := by
    intro i
    fin_cases i
    · exact hx0
    · exact hx1
  have hsmrange : ∀ i, Set.range (![η0 ≫ pullback.fst f a,
      η1 ≫ pullback.fst f a] i) ⊆ f.smoothLocus := by
    intro i
    fin_cases i
    · rintro y ⟨s, rfl⟩; exact hη0sm s
    · simp only [Matrix.cons_val_one, Matrix.head_cons]
      rintro y ⟨s, rfl⟩; exact hη1sm s
  refine ⟨![η0 ≫ pullback.fst f a, η1 ≫ pullback.fst f a], hx, hsmrange, ?_⟩
  intro z
  have transport : ∀ η : Spec (.of K) ⟶ pullback f a,
      φ z ∈ connectedComponentIn ({tpt}ᶜ : Set (pullback π a : Scheme.{0}))
        (φ (η (IsLocalRing.closedPoint K))) →
      φ (η (IsLocalRing.closedPoint K)) ∈ ({tpt}ᶜ : Set (pullback π a : Scheme.{0})) →
      z ∈ connectedComponent (η (IsLocalRing.closedPoint K)) := by
    intro η hφz hηne
    have hApre : _root_.IsPreconnected (connectedComponentIn ({tpt}ᶜ : Set (pullback π a : Scheme.{0}))
        (φ (η (IsLocalRing.closedPoint K)))) := isPreconnected_connectedComponentIn
    have hAsub : connectedComponentIn ({tpt}ᶜ : Set (pullback π a : Scheme.{0}))
        (φ (η (IsLocalRing.closedPoint K))) ⊆ Set.range φ := by
      rw [hrφ]; exact connectedComponentIn_subset _ _
    have hpre : _root_.IsPreconnected (φ ⁻¹' connectedComponentIn ({tpt}ᶜ : Set (pullback π a : Scheme.{0}))
        (φ (η (IsLocalRing.closedPoint K)))) := by
      apply (φ.isOpenEmbedding.isInducing.isPreconnected_image).mp
      rw [Set.image_preimage_eq_inter_range, Set.inter_eq_left.mpr hAsub]
      exact hApre
    have hzmem : z ∈ φ ⁻¹' connectedComponentIn ({tpt}ᶜ : Set (pullback π a : Scheme.{0}))
        (φ (η (IsLocalRing.closedPoint K))) := hφz
    have hymem : η (IsLocalRing.closedPoint K) ∈ φ ⁻¹'
        connectedComponentIn ({tpt}ᶜ : Set (pullback π a : Scheme.{0}))
        (φ (η (IsLocalRing.closedPoint K))) :=
      mem_connectedComponentIn hηne
    have hfin := hpre.subset_connectedComponentIn hymem (Set.subset_univ _) hzmem
    rwa [connectedComponentIn_univ] at hfin
  have hzφne : φ z ≠ tpt := by
    have hmem : φ z ∈ Set.range φ := ⟨z, rfl⟩
    rw [hrφ] at hmem
    exact hmem
  have hφz0ne : φ (η0 (IsLocalRing.closedPoint K)) ∈
      ({tpt}ᶜ : Set (pullback π a : Scheme.{0})) := connectedComponentIn_subset _ _ hη0cc
  have hφz1ne : φ (η1 (IsLocalRing.closedPoint K)) ∈
      ({tpt}ᶜ : Set (pullback π a : Scheme.{0})) := connectedComponentIn_subset _ _ hη1cc
  rcases hcov (φ z) hzφne with h0 | h1
  · refine ⟨0, ?_⟩
    have hlift0 : pullback.lift (![η0 ≫ pullback.fst f a,
        η1 ≫ pullback.fst f a] 0) (𝟙 _)
        ((hx 0).trans (Category.id_comp a).symm) = η0 := by
      simp only [Matrix.cons_val_zero]
      apply pullback.hom_ext <;> simp [hη0snd]
    rw [hlift0]
    apply transport η0
    · rwa [← connectedComponentIn_eq hη0cc]
    · exact hφz0ne
  · refine ⟨1, ?_⟩
    have hlift1 : pullback.lift (![η0 ≫ pullback.fst f a,
        η1 ≫ pullback.fst f a] 1) (𝟙 _)
        ((hx 1).trans (Category.id_comp a).symm) = η1 := by
      simp only [Matrix.cons_val_one, Matrix.head_cons]
      apply pullback.hom_ext <;> simp [hη1snd]
    rw [hlift1]
    apply transport η1
    · rwa [← connectedComponentIn_eq hη1cc]
    · exact hφz1ne

end HodgeAtoms
