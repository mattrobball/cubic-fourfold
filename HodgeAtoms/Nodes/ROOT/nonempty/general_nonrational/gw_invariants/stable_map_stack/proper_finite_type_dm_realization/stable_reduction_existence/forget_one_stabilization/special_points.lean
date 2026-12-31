module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Category
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_inter_connected_union
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.component_smooth_interior
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.valuative_uniqueness.contracted_component_fibre_special_points
import HodgeAtoms.Nodes.«def».concept.gw.stable_map_family_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.special_point_sum_eq_two_mul_card_edge_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.stable_on_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.constant_map_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.component_smooth_opens
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.SmoothAtIso
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BaseChangeTower
import StacksFrontier.AlgebraicGeometry.Spaces.AffineOfFiniteSurjection
import StacksFrontier.AlgebraicGeometry.SchemeIsoStructureSheafCohomology
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic

public section

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation3 "Sp(" C ", " E ")" =>
  {y : (PointedPrestableFamily.total C) |
    y ∈ E ∧ (y ∉ (PointedPrestableFamily.toBase C).smoothLocus ∨
      ∃ i, y ∈ Set.range (PointedPrestableFamily.marking C i))}

variable {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ} {V : Scheme.{u}} {qK : V ⟶ Spec (.of K)}

/-- Smoothness is local on the target along a morphism that is an isomorphism over an open
subset of the target. -/
theorem B1 {X Y S : Scheme.{u}} (r : X ⟶ Y) (f : X ⟶ S) (g : Y ⟶ S)
    [LocallyOfFinitePresentation f] [LocallyOfFinitePresentation g] (h : r ≫ g = f) (U : Y.Opens)
    [IsIso (r ∣_ U)] {x : X} (hx : r x ∈ U) :
    x ∈ f.smoothLocus ↔ r x ∈ g.smoothLocus := by
  have e : ((r ∣_ U) ≫ U.ι) ≫ g = (r ⁻¹ᵁ U).ι ≫ f := by
    rw [morphismRestrict_ι, Category.assoc, h]
  have h1 := Scheme.Hom.preimage_smoothLocus_eq ((r ∣_ U) ≫ U.ι) g
  have h2 := Scheme.Hom.preimage_smoothLocus_eq (r ⁻¹ᵁ U).ι f
  have h3 : ((r ∣_ U) ≫ U.ι) ⁻¹ᵁ g.smoothLocus = (r ⁻¹ᵁ U).ι ⁻¹ᵁ f.smoothLocus := by
    rw [h1, h2]; congr 1
  have h4 := congrArg (fun W : (r ⁻¹ᵁ U).toScheme.Opens =>
    (⟨x, hx⟩ : (r ⁻¹ᵁ U).toScheme) ∈ W) h3
  have h5 : ((r ∣_ U) ≫ U.ι) (⟨x, hx⟩ : (r ⁻¹ᵁ U).toScheme) = r x := by
    rw [morphismRestrict_ι]; rfl
  have h6 : (((r ∣_ U) ≫ U.ι) (⟨x, hx⟩ : (r ⁻¹ᵁ U).toScheme) ∈ g.smoothLocus) =
      (x ∈ f.smoothLocus) := h4
  rw [← h6, h5]

/-- On a proper scheme with genus zero over an algebraically closed field, the first cohomology
of the structure sheaf vanishes. -/
theorem A0 {X : Scheme.{u}} (f : X ⟶ Spec (.of K)) (h : GenusZero f) :
    Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) := by
  have hf : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit (pullback f (𝟙 (Spec (.of K)))).ringCatSheaf) 1) := h K (𝟙 _)
  have hIso : IsIso (pullback.fst f (𝟙 (Spec (.of K)))) :=
    Stacks.CategoryTheory.Limits.isIso_pullback_fst_id f
  let v : pullback f (𝟙 (Spec (.of K))) ≅ X := asIso (pullback.fst f (𝟙 (Spec (.of K))))
  have hzero : ∀ z : CategoryTheory.Sheaf.H.{u}
      ((SheafOfModules.toSheaf X.ringCatSheaf).obj (SheafOfModules.unit X.ringCatSheaf)) 1,
      z = 0 := fun z =>
    Stacks.Cohomology.SchemeIso.eq_zero_sheafH_of_iso v 1
      (fun a => Subsingleton.elim a 0) z
  exact ⟨fun a b => by rw [hzero a, hzero b]⟩

/-- Two distinct irreducible components of a genus-zero prestable curve over an algebraically
closed field meet in at most one point. -/
theorem A1_inter_irreducibleComponents_subsingleton {C : PointedPrestableFamily (Spec (.of K)) n} (h : GenusZero C.toBase)
    {E D : Set C.total} (hE : E ∈ irreducibleComponents C.total)
    (hD : D ∈ irreducibleComponents C.total) (hne : E ≠ D) :
    (E ∩ D).Subsingleton := by
  have hdim : topologicalKrullDim C.total ≤ 1 := by
    have h := (TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field (d := 1)
      C.toBase).mp inferInstance
    exact_mod_cast h
  have := subsingleton_inter_sUnion_irreducibleComponents_of_isPreconnected C.toBase hdim
    (A0 C.toBase h) hE (S := {D}) (by rintro _ rfl; exact hD) hne
    (by simpa using hD.1.isConnected.isPreconnected) (by simpa using hD.1.nonempty)
    (by simpa using isClosed_of_mem_irreducibleComponents D hD)
  simpa using this

/-- A nonsmooth point of an irreducible component of a genus-zero prestable curve over an
algebraically closed field lies on another irreducible component. -/
theorem A2_exists_other_irreducibleComponent {C : PointedPrestableFamily (Spec (.of K)) n} (h : GenusZero C.toBase)
    {E : Set C.total} (hE : E ∈ irreducibleComponents C.total) {y : C.total}
    (hy : y ∈ E) (hns : y ∉ C.toBase.smoothLocus) :
    ∃ D ∈ irreducibleComponents C.total, D ≠ E ∧ y ∈ D := by
  by_contra hno
  have hno' : ∀ D ∈ irreducibleComponents C.total, D ≠ E → y ∉ D := by
    intro D hD hDE hyD
    exact hno ⟨D, hD, hDE, hyD⟩
  have hNoeth : AlgebraicGeometry.IsNoetherian C.total :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper K C.toBase
  have hfin : (irreducibleComponents C.total).Finite :=
    TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
  set S : Set (Set C.total) := irreducibleComponents C.total \ {E} with hS
  set T : Set C.total := ⋃₀ S with hT
  have hTclosed : IsClosed T :=
    (hfin.subset Set.sdiff_subset).isClosed_sUnion
      fun D hD => isClosed_of_mem_irreducibleComponents D hD.1
  have hyT : y ∉ T := by
    rintro hmem
    obtain ⟨D, ⟨hD, hDE⟩, hyD⟩ := Set.mem_sUnion.mp hmem
    exact hno' D hD (fun h => hDE (Set.mem_singleton_iff.mpr h)) hyD
  have hcompl_sub : Tᶜ ⊆ E := by
    rw [hT, ← closure_sUnion_irreducibleComponents_sdiff_singleton hfin E hE]
    exact subset_closure
  have hint : Tᶜ ⊆ interior E := interior_maximal hcompl_sub hTclosed.isOpen_compl
  exact hns (interior_subset_smoothLocus_of_mem_irreducibleComponents K C.toBase
    (A0 C.toBase h) hE (hint hyT))

/-- The number of special points of a blowup component of a pointed prestable curve over an
algebraically closed field is at most the valence plus the number of markings of the
corresponding dual-graph vertex. -/
theorem A3_specialPoints_blowupComponent_le (C : PointedPrestableFamily (Spec (.of K)) n) (v : C.dualGraph.Vertex) :
    Sp(C, (C.total.singularLocus K).blowupToBase ''
      (C.total.dualGraphVertexEquiv C.markingPoint v : Set _)).ncard ≤
      C.dualGraph.valence v + C.dualGraph.numMarkings v := by
  classical
  set ν := (C.total.singularLocus K).blowupToBase with hν
  set w := C.total.dualGraphVertexEquiv C.markingPoint v with hw
  set f : C.dualGraph.Edge × Fin 2 → C.total := fun h =>
    (C.total.dualGraphEdgeEquiv C.markingPoint h.1 : C.total) with hf
  set g : Fin n → C.total := fun i => (C.markingPoint i : C.total) with hg
  have hrange : ∀ i : Fin n, Set.range (C.marking i) = {(C.markingPoint i : C.total)} := by
    intro i
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      rw [Subsingleton.elim t default, C.coe_markingPoint]
      exact Set.mem_singleton _
    · rintro rfl
      exact ⟨default, (C.coe_markingPoint i).symm⟩
  have hsub : Sp(C, ν '' (w : Set _)) ⊆
      f '' {h : C.dualGraph.Edge × Fin 2 | C.dualGraph.endpoint h.1 h.2 = v} ∪
        g '' {i : Fin n | C.dualGraph.marking i = v} := by
    rintro y ⟨hy, hspec⟩
    obtain ⟨b, hb, rfl⟩ := hy
    rcases hspec with hns | ⟨i, hi⟩
    · left
      let x : ↥(((C.toBase).smoothLocus : Set C.total)ᶜ) := ⟨ν b, hns⟩
      obtain ⟨e, he⟩ := (C.total.dualGraphEdgeEquiv C.markingPoint).surjective x
      obtain ⟨j, hj⟩ := (C.total.branchPointEquiv
        (C.total.dualGraphEdgeEquiv C.markingPoint e)).surjective ⟨b, by rw [he]; rfl⟩
      have hβ : (C.total.branchPointEquiv (C.total.dualGraphEdgeEquiv C.markingPoint e) j :
          (C.total.singularLocus K).blowup) = b := congrArg Subtype.val hj
      refine ⟨(e, j), ?_, ?_⟩
      · apply (C.total.dualGraphVertexEquiv C.markingPoint).injective
        exact (C.total.dualGraphVertexEquiv_endpoint_eq_iff C.markingPoint e j w).2
          (by rw [hβ]; exact hb)
      · show f (e, j) = ν b
        rw [hf]
        exact congrArg Subtype.val he
    · right
      rw [hrange] at hi
      refine ⟨i, ?_, ?_⟩
      · apply (C.total.dualGraphVertexEquiv C.markingPoint).injective
        exact (C.total.dualGraphVertexEquiv_marking_eq_iff C.markingPoint i hi w).2 hb
      · show g i = ν b
        rw [hg]
        exact hi.symm
  have hfin : (f '' {h : C.dualGraph.Edge × Fin 2 | C.dualGraph.endpoint h.1 h.2 = v} ∪
      g '' {i : Fin n | C.dualGraph.marking i = v}).Finite :=
    (Set.toFinite _).union (Set.toFinite _)
  have hle := Set.ncard_le_ncard hsub hfin
  refine hle.trans ?_
  have h1 : (f '' {h : C.dualGraph.Edge × Fin 2 | C.dualGraph.endpoint h.1 h.2 = v} ∪
      g '' {i : Fin n | C.dualGraph.marking i = v}).ncard ≤
      (f '' {h : C.dualGraph.Edge × Fin 2 | C.dualGraph.endpoint h.1 h.2 = v}).ncard +
        (g '' {i : Fin n | C.dualGraph.marking i = v}).ncard :=
    Set.ncard_union_le _ _
  have h2 : (f '' {h : C.dualGraph.Edge × Fin 2 | C.dualGraph.endpoint h.1 h.2 = v}).ncard ≤
      ({h : C.dualGraph.Edge × Fin 2 | C.dualGraph.endpoint h.1 h.2 = v} : Set _).ncard :=
    Set.ncard_image_le (s := {h : C.dualGraph.Edge × Fin 2 |
      C.dualGraph.endpoint h.1 h.2 = v}) (f := f) (Set.toFinite _)
  have h3 : (g '' {i : Fin n | C.dualGraph.marking i = v}).ncard ≤
      ({i : Fin n | C.dualGraph.marking i = v} : Set _).ncard :=
    Set.ncard_image_le (s := {i : Fin n | C.dualGraph.marking i = v}) (f := g)
      (Set.toFinite _)
  have h4 : ({h : C.dualGraph.Edge × Fin 2 | C.dualGraph.endpoint h.1 h.2 = v} : Set _).ncard =
      C.dualGraph.valence v := by
    rw [TauCeti.DualGraph.valence_def, ← Set.ncard_coe_finset]
    congr 1
    ext h
    simp
  have h5 : ({i : Fin n | C.dualGraph.marking i = v} : Set _).ncard =
      C.dualGraph.numMarkings v := by
    rw [TauCeti.DualGraph.numMarkings_def, ← Set.ncard_coe_finset]
    congr 1
    ext i
    simp
  calc _ ≤ _ := h1
    _ ≤ ({h : C.dualGraph.Edge × Fin 2 | C.dualGraph.endpoint h.1 h.2 = v} : Set _).ncard +
        ({i : Fin n | C.dualGraph.marking i = v} : Set _).ncard := add_le_add h2 h3
    _ = C.dualGraph.valence v + C.dualGraph.numMarkings v := by rw [h4, h5]

/-- A pointed prestable curve over an algebraically closed field is a stable fibre if every
contracted component has at least three special points. -/
theorem A4 (F : PrestableMap qK n)
    (h : ∀ E, F.IsContractedComponent E → 3 ≤ Sp(F.curve, E).ncard) : F.IsStableFiber := by
  rw [PrestableMap.isStableFiber_iff]
  intro v hv
  obtain ⟨e, he, -⟩ := exists_dualGraphVertex_equiv_irreducibleComponents K n F.curve
  have h1 := h (e v) ((PrestableMap.isContractedComponent_iff F).2
    ⟨(e v).2, by rw [he v]; exact (F.isContractedVertex_iff_image v).1 hv⟩)
  rw [he v] at h1
  have h2 := A3_specialPoints_blowupComponent_le F.curve v
  rw [TauCeti.DualGraph.logCanonicalDegree_def]; omega

/-- A stable fibre over an algebraically closed field has at least three special points on every
contracted component. -/
theorem A5 [LocallyOfFiniteType qK] (F : PrestableMap qK n) (hg : GenusZero F.curve.toBase)
    (hF : F.IsStableFiber) {E : Set F.curve.total} (hE : F.IsContractedComponent E) :
    3 ≤ Sp(F.curve, E).ncard := by
  let π : (F.pullback (𝟙 (Spec (.of K)))).curve.total ⟶ F.curve.total :=
    pullback.fst F.curve.toBase (𝟙 (Spec (.of K)))
  have hπ : IsIso π := Stacks.CategoryTheory.Limits.isIso_pullback_fst_id F.curve.toBase
  let E' : Set (F.pullback (𝟙 (Spec (.of K)))).curve.total := π ⁻¹' E
  have himage : ∀ {A B : Scheme.{u}} (f : A ⟶ B) [IsIso f],
      Function.Injective (⇑f) := by
    intro A B f _
    intro a b hab
    have ha : (CategoryTheory.inv f) (f a) = a := by
      have h := congrArg (fun φ : A ⟶ A => φ a) (CategoryTheory.IsIso.hom_inv_id f)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
      simpa using h
    have hb : (CategoryTheory.inv f) (f b) = b := by
      have h := congrArg (fun φ : A ⟶ A => φ b) (CategoryTheory.IsIso.hom_inv_id f)
      rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
      simpa using h
    exact ha.symm.trans ((congrArg (fun z => (CategoryTheory.inv f) z) hab).trans hb)
  have hinjπ : Function.Injective (⇑π) := himage π
  have hE'mem : E' ∈ irreducibleComponents (F.pullback (𝟙 (Spec (.of K)))).curve.total := by
    have hmem := Stacks.AlgebraicGeometry.preimage_mem_irreducibleComponents_of_iso
      (CategoryTheory.asIso π) hE.mem_irreducibleComponents
    have hhom : (CategoryTheory.asIso π).hom = π := CategoryTheory.asIso_hom π
    rw [hhom] at hmem
    exact hmem
  have hinjV : Function.Injective (⇑(pullback.fst qK (𝟙 (Spec (.of K))))) :=
    himage (pullback.fst qK (𝟙 (Spec (.of K))))
  have hE' : (F.pullback (𝟙 (Spec (.of K)))).IsContractedComponent E' := by
    refine (PrestableMap.isContractedComponent_iff _).2 ⟨hE'mem, ?_⟩
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    have hmap : ∀ z : (F.pullback (𝟙 (Spec (.of K)))).curve.total,
        pullback.fst qK (𝟙 (Spec (.of K))) ((F.pullback (𝟙 (Spec (.of K)))).map z) =
          F.map (π z) := by
      intro z
      have h := congrArg (fun φ : (F.pullback (𝟙 (Spec (.of K)))).curve.total ⟶ V => φ z)
        (F.pullback_map_fst (𝟙 (Spec (.of K))))
      have hL : ((F.pullback (𝟙 (Spec (.of K)))).map ≫
          pullback.fst qK (𝟙 (Spec (.of K)))) z =
          pullback.fst qK (𝟙 (Spec (.of K))) ((F.pullback (𝟙 (Spec (.of K)))).map z) := by
        rw [Scheme.Hom.comp_apply]
      have hR : (pullback.fst F.curve.toBase (𝟙 (Spec (.of K))) ≫ F.map) z =
          F.map (π z) := by
        change F.map (pullback.fst F.curve.toBase (𝟙 (Spec (.of K))) z) = F.map (π z)
        rfl
      exact hL.symm.trans (h.trans hR)
    have hFmaps : F.map (π z₁) = F.map (π z₂) := hE.subsingleton_image
      ⟨π z₁, hz₁, rfl⟩ ⟨π z₂, hz₂, rfl⟩
    exact hinjV ((hmap z₁).trans (hFmaps.trans (hmap z₂).symm))
  have h3 : 3 ≤ Sp((F.pullback (𝟙 (Spec (.of K)))).curve, E').ncard :=
    contractedComponent_fibre_specialPoint_ncard_ge_three F hg
      (isStableMap_of_isStableFiber F hF) K (𝟙 (Spec (.of K))) hE'
  have hπbase : π ≫ F.curve.toBase = (F.pullback (𝟙 (Spec (.of K)))).curve.toBase := by
    change pullback.fst F.curve.toBase (𝟙 (Spec (.of K))) ≫ F.curve.toBase =
      pullback.snd F.curve.toBase (𝟙 (Spec (.of K)))
    exact (pullback.condition (f := F.curve.toBase) (g := 𝟙 (Spec (.of K)))).trans
      (Category.comp_id _)
  have hsmooth : (F.pullback (𝟙 (Spec (.of K)))).curve.toBase.smoothLocus =
      π ⁻¹ᵁ F.curve.toBase.smoothLocus := by
    have h := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso
      (CategoryTheory.asIso π) (Iso.refl (Spec (.of K)))
      (F.pullback (𝟙 (Spec (.of K)))).curve.toBase F.curve.toBase
      (by simpa using hπbase)
    simpa using h
  have hsub : ∀ z : (F.pullback (𝟙 (Spec (.of K)))).curve.total,
      z ∈ Sp((F.pullback (𝟙 (Spec (.of K)))).curve, E') → π z ∈ Sp(F.curve, E) := by
    intro z hz
    obtain ⟨hzE, hspec⟩ := hz
    refine ⟨hzE, ?_⟩
    rcases hspec with hns | ⟨i, hi⟩
    · left
      intro hsm
      apply hns
      have hmem : z ∈ π ⁻¹ᵁ F.curve.toBase.smoothLocus := hsm
      rwa [← hsmooth] at hmem
    · right
      refine ⟨i, ?_⟩
      obtain ⟨t, rfl⟩ := hi
      refine ⟨t, ?_⟩
      have h := congrArg (fun φ : Spec (.of K) ⟶ F.curve.total => φ t)
        (PointedPrestableFamily.pullback_marking_fst (F.curve) (g := 𝟙 (Spec (.of K))) i)
      change π ((F.curve.pullback (𝟙 (Spec (.of K)))).marking i t) =
        F.curve.marking i t at h
      exact h.symm
  have hfin : Sp(F.curve, E).Finite := finite_specialSet_of_component hE.mem_irreducibleComponents
  have hinjOn : Set.InjOn (⇑π) (Sp((F.pullback (𝟙 (Spec (.of K)))).curve, E')) := by
    intro a _ b _ hab
    exact hinjπ hab
  have hcard : Sp((F.pullback (𝟙 (Spec (.of K)))).curve, E').ncard ≤ Sp(F.curve, E).ncard :=
    Set.ncard_le_ncard_of_injOn (⇑π) (fun z hz => hsub z hz) hinjOn hfin
  exact h3.trans hcard

/-- Forgetting the last marking changes the special points of a component only by the point
carried by the last marking. -/
theorem D1 (G : PointedPrestableFamily (Spec (.of K)) (n + 1)) (E : Set G.total) :
    Sp(G, E) = Sp(G.reindex Fin.castSuccEmb, E) ∪
      (E ∩ {G.marking (Fin.last n) (IsLocalRing.closedPoint K)}) ∧
    G.marking (Fin.last n) (IsLocalRing.closedPoint K) ∉
      Sp(G.reindex Fin.castSuccEmb, E) := by
  have hrange : ∀ i : Fin (n + 1), Set.range (G.marking i) =
      {G.marking i (IsLocalRing.closedPoint K)} := by
    intro i
    ext y
    constructor
    · rintro ⟨t, rfl⟩
      exact Set.mem_singleton_iff.mpr
        (by rw [Subsingleton.elim t (IsLocalRing.closedPoint K)])
    · intro hy
      rw [Set.mem_singleton_iff] at hy
      exact ⟨IsLocalRing.closedPoint K, hy.symm⟩
  constructor
  · ext y
    constructor
    · intro hy
      obtain ⟨hyE, hspec⟩ := hy
      rcases hspec with hns | ⟨i, hi⟩
      · left
        exact ⟨hyE, Or.inl hns⟩
      · have hcases := (Fin.exists_fin_succ'
          (P := fun i : Fin (n + 1) => y ∈ Set.range (G.marking i))).mp ⟨i, hi⟩
        rcases hcases with ⟨j, hj⟩ | hlast
        · left
          exact ⟨hyE, Or.inr ⟨j, hj⟩⟩
        · right
          have hyEq : y = G.marking (Fin.last n) (IsLocalRing.closedPoint K) := by
            rw [hrange] at hlast
            exact Set.mem_singleton_iff.mp hlast
          exact ⟨hyE, hyEq⟩
    · intro hy
      rcases hy with hySp | hyInt
      · obtain ⟨hyE, hspec⟩ := hySp
        refine ⟨hyE, ?_⟩
        rcases hspec with hns | ⟨j, hj⟩
        · left
          exact hns
        · right
          exact ⟨j.castSucc, hj⟩
      · obtain ⟨hyE, hym⟩ := hyInt
        refine ⟨hyE, Or.inr ⟨Fin.last n, ?_⟩⟩
        rw [hrange, Set.mem_singleton_iff]
        exact Set.mem_singleton_iff.mp hym
  · rintro ⟨hyE, hspec⟩
    rcases hspec with hns | ⟨j, hj⟩
    · exact hns (G.range_marking_subset_smoothLocus (Fin.last n)
        ⟨IsLocalRing.closedPoint K, rfl⟩)
    · exact Set.disjoint_left.mp (G.pairwise_disjoint_range (Fin.castSucc_ne_last j))
        hj ⟨IsLocalRing.closedPoint K, rfl⟩

/-- An isomorphism of pointed prestable families over an algebraically closed field carries
special points of a preimage component bijectively to special points of the component. -/
theorem I1 {A B : PointedPrestableFamily (Spec (.of K)) n} (g : A ⟶ B) (hg : IsIso g.hom)
    (W : Set B.total) :
    Sp(A, g.hom ⁻¹' W) = g.hom ⁻¹' Sp(B, W) ∧
      Sp(A, g.hom ⁻¹' W).ncard = Sp(B, W).ncard := by
  have hgi : IsIso g.hom := hg
  have hinv : ∀ x : A.total, (CategoryTheory.inv g.hom) (g.hom x) = x := by
    intro x
    have h := congrArg (fun φ : A.total ⟶ A.total => φ x)
      (CategoryTheory.IsIso.hom_inv_id g.hom)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
    simpa using h
  have happ : ∀ y : B.total, g.hom ((CategoryTheory.inv g.hom) y) = y := by
    intro y
    have h := congrArg (fun φ : B.total ⟶ B.total => φ y)
      (CategoryTheory.IsIso.inv_hom_id g.hom)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
    simpa using h
  have hinj : Function.Injective (⇑g.hom) := by
    intro x y hxy
    exact (hinv x).symm.trans ((congrArg (fun z => (CategoryTheory.inv g.hom) z) hxy).trans (hinv y))
  have hsmooth : A.toBase.smoothLocus = g.hom ⁻¹ᵁ B.toBase.smoothLocus := by
    have h := Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_iso
      (CategoryTheory.asIso g.hom) (Iso.refl (Spec (.of K))) A.toBase B.toBase
      (by simpa using g.hom_comp_toBase)
    simpa using h
  have hmarkEq : ∀ i, Set.range (A.marking i) = g.hom ⁻¹' Set.range (B.marking i) := by
    intro i
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, ?_⟩
      have hcomp := congrArg (fun φ : Spec (.of K) ⟶ B.total => φ t) (g.marking_comp_hom i)
      simp only [Scheme.Hom.comp_apply] at hcomp
      exact hcomp.symm
    · rintro ⟨t, ht⟩
      have hcomp := congrArg (fun φ : Spec (.of K) ⟶ B.total => φ t) (g.marking_comp_hom i)
      simp only [Scheme.Hom.comp_apply] at hcomp
      have hAx : A.marking i t = x := hinj (hcomp.trans ht)
      exact ⟨t, hAx⟩
  have hEq : Sp(A, g.hom ⁻¹' W) = g.hom ⁻¹' Sp(B, W) := by
    ext x
    constructor
    · rintro ⟨hxW, hspec⟩
      refine ⟨hxW, ?_⟩
      rcases hspec with hns | ⟨i, hi⟩
      · left
        intro hsm
        apply hns
        have hmem : x ∈ g.hom ⁻¹ᵁ B.toBase.smoothLocus := hsm
        rwa [← hsmooth] at hmem
      · right
        refine ⟨i, ?_⟩
        exact (Set.ext_iff.mp (hmarkEq i) x).mp hi
    · rintro ⟨hxW, hspec⟩
      refine ⟨hxW, ?_⟩
      rcases hspec with hns | ⟨i, hi⟩
      · left
        intro hsm
        apply hns
        have hmem : x ∈ g.hom ⁻¹ᵁ B.toBase.smoothLocus := by rwa [hsmooth] at hsm
        exact hmem
      · right
        refine ⟨i, ?_⟩
        exact (Set.ext_iff.mp (hmarkEq i) x).mpr hi
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact Set.ncard_preimage_of_injective_subset_range (f := ⇑g.hom) hinj
    (fun y _ => ⟨(CategoryTheory.inv g.hom) y, happ y⟩)

/-- An isomorphism of prestable maps carries contracted components to contracted components. -/
theorem I2 {F G : PrestableMap qK n} (g : F ⟶ G) (hg : IsIso g.curve.hom)
    (W : Set G.curve.total) :
    G.IsContractedComponent W ↔ F.IsContractedComponent (g.curve.hom ⁻¹' W) := by
  have hgi : IsIso g.curve.hom := hg
  have hinv : ∀ x : F.curve.total, (CategoryTheory.inv g.curve.hom) (g.curve.hom x) = x := by
    intro x
    have h := congrArg (fun φ : F.curve.total ⟶ F.curve.total => φ x)
      (CategoryTheory.IsIso.hom_inv_id g.curve.hom)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
    simpa using h
  have happ : ∀ y : G.curve.total, g.curve.hom ((CategoryTheory.inv g.curve.hom) y) = y := by
    intro y
    have h := congrArg (fun φ : G.curve.total ⟶ G.curve.total => φ y)
      (CategoryTheory.IsIso.inv_hom_id g.curve.hom)
    rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
    simpa using h
  have hinj : Function.Injective (⇑g.curve.hom) := by
    intro x y hxy
    exact (hinv x).symm.trans
      ((congrArg (fun z => (CategoryTheory.inv g.curve.hom) z) hxy).trans (hinv y))
  have hsurj : Function.Surjective (⇑g.curve.hom) := fun y =>
    ⟨(CategoryTheory.inv g.curve.hom) y, happ y⟩
  have hmap : ∀ z : F.curve.total,
      G.map (g.curve.hom z) = F.map z := by
    intro z
    have h := congrArg (fun φ : F.curve.total ⟶ V => φ z) g.hom_comp_map
    simpa only [Scheme.Hom.comp_apply] using h
  constructor
  · intro hW
    refine (PrestableMap.isContractedComponent_iff F).2 ⟨?_, ?_⟩
    · have hmem := Stacks.AlgebraicGeometry.preimage_mem_irreducibleComponents_of_iso
        (CategoryTheory.asIso g.curve.hom) hW.mem_irreducibleComponents
      simpa using hmem
    · rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
      exact hW.subsingleton_image ⟨g.curve.hom z₁, hz₁, hmap z₁⟩
        ⟨g.curve.hom z₂, hz₂, hmap z₂⟩
  · intro hE
    refine (PrestableMap.isContractedComponent_iff G).2 ⟨?_, ?_⟩
    · have hEq : g.curve.hom '' (g.curve.hom ⁻¹' W) = W := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩; exact hx
        · intro hy
          obtain ⟨x, hx⟩ := hsurj y
          exact ⟨x, by show g.curve.hom x ∈ W; rw [hx]; exact hy, hx⟩
      have hmem := Stacks.AlgebraicGeometry.image_mem_irreducibleComponents_of_iso
        (CategoryTheory.asIso g.curve.hom) hE.mem_irreducibleComponents
      simpa [hEq] using hmem
    · rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩
      obtain ⟨z₁, hz₁⟩ := hsurj w₁
      obtain ⟨z₂, hz₂⟩ := hsurj w₂
      have hz₁E : z₁ ∈ g.curve.hom ⁻¹' W := by
        show g.curve.hom z₁ ∈ W; rw [hz₁]; exact hw₁
      have hz₂E : z₂ ∈ g.curve.hom ⁻¹' W := by
        show g.curve.hom z₂ ∈ W; rw [hz₂]; exact hw₂
      have hmaps : F.map z₁ = F.map z₂ :=
        hE.subsingleton_image ⟨z₁, hz₁E, rfl⟩ ⟨z₂, hz₂E, rfl⟩
      calc G.map w₁ = G.map (g.curve.hom z₁) := by rw [hz₁]
        _ = F.map z₁ := hmap z₁
        _ = F.map z₂ := hmaps
        _ = G.map (g.curve.hom z₂) := (hmap z₂).symm
        _ = G.map w₂ := by rw [hz₂]

end HodgeAtoms.Stack
