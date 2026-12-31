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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization.special_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.special_point_sum_eq_two_mul_card_edge_add
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.component_smooth_opens

public section

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation3 "Sp(" C ", " E ")" =>
  {y : (PointedPrestableFamily.total C) |
    y ∈ E ∧ (y ∉ (PointedPrestableFamily.toBase C).smoothLocus ∨
      ∃ i, y ∈ Set.range (PointedPrestableFamily.marking C i))}

variable {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ} {V : Scheme.{u}} {qK : V ⟶ Spec (.of K)}

/-- Outside the exceptional component, a contraction is injective on points. -/
theorem B2 {A B : PointedPrestableFamily (Spec (.of K)) n} (d : A ⟶ B)
    {Z : Set A.total} (hZ : Z ∈ irreducibleComponents A.total)
    {p : B.total} (hp : IsClosed ({p} : Set B.total)) (hpre : d.hom ⁻¹' {p} = Z)
    (hsurj : Function.Surjective d.hom)
    (hiso : IsIso (d.hom ∣_ (⟨{p}ᶜ, hp.isOpen_compl⟩ : B.total.Opens)))
    {x y : A.total} (hxy : d.hom x = d.hom y) (hxZ : x ∉ Z) : x = y := by
  let U : B.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
  have hxU : d.hom x ∈ U := by
    show d.hom x ∈ ({p}ᶜ : Set B.total)
    rw [Set.mem_compl_singleton_iff]
    intro hxp
    apply hxZ
    have hmem : x ∈ d.hom ⁻¹' ({p} : Set B.total) := by
      show d.hom x = p
      exact hxp
    rwa [hpre] at hmem
  have hyU : d.hom y ∈ U := by
    rw [← hxy]
    exact hxU
  have hxU' : x ∈ (d.hom ⁻¹ᵁ U : Set A.total) := by
    change d.hom x ∈ (U : Set B.total)
    exact hxU
  have hyU' : y ∈ (d.hom ⁻¹ᵁ U : Set A.total) := by
    change d.hom y ∈ (U : Set B.total)
    exact hyU
  have hinj : Function.Injective (⇑(d.hom ∣_ U)) := by
    haveI hU : IsIso (d.hom ∣_ U) := hiso
    intro a b hab
    have ha : (CategoryTheory.inv (d.hom ∣_ U)) ((d.hom ∣_ U) a) = a := by
      have h := congrArg (fun φ : (d.hom ⁻¹ᵁ U).toScheme ⟶ (d.hom ⁻¹ᵁ U).toScheme => φ a)
        (CategoryTheory.IsIso.hom_inv_id (d.hom ∣_ U))
      rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
      simpa using h
    have hb : (CategoryTheory.inv (d.hom ∣_ U)) ((d.hom ∣_ U) b) = b := by
      have h := congrArg (fun φ : (d.hom ⁻¹ᵁ U).toScheme ⟶ (d.hom ⁻¹ᵁ U).toScheme => φ b)
        (CategoryTheory.IsIso.hom_inv_id (d.hom ∣_ U))
      rw [Scheme.Hom.comp_apply, Scheme.Hom.id_base] at h
      simpa using h
    exact ha.symm.trans ((congrArg (fun z => (CategoryTheory.inv (d.hom ∣_ U)) z) hab).trans hb)
  let a : ↥((d.hom ⁻¹ᵁ U : Set A.total)) := ⟨x, hxU'⟩
  let b : ↥((d.hom ⁻¹ᵁ U : Set A.total)) := ⟨y, hyU'⟩
  have himg : (d.hom ∣_ U) a = (d.hom ∣_ U) b := by
    apply Subtype.ext
    exact (morphismRestrict_base_coe d.hom U a).trans
      (hxy.trans (morphismRestrict_base_coe d.hom U b).symm)
  have hsub : a = b := hinj himg
  exact congrArg Subtype.val hsub

/-- Every irreducible component of the target of a contraction comes from an irreducible
component of the source different from the exceptional component. -/
theorem B3 {A B : PointedPrestableFamily (Spec (.of K)) n} (d : A ⟶ B)
    {Z : Set A.total} (hZ : Z ∈ irreducibleComponents A.total)
    {p : B.total} (hp : IsClosed ({p} : Set B.total)) (hpre : d.hom ⁻¹' {p} = Z)
    (hsurj : Function.Surjective d.hom)
    (hiso : IsIso (d.hom ∣_ (⟨{p}ᶜ, hp.isOpen_compl⟩ : B.total.Opens)))
    {C' : Set B.total} (hC' : C' ∈ irreducibleComponents B.total) :
    ∃ C ∈ irreducibleComponents A.total, C ≠ Z ∧ d.hom '' C = C' := by
  classical
  obtain ⟨U, hUopen, hUinf, -, hUC', -⟩ :=
    exists_infinite_open_subset_irreducibleComponent B.toBase hC'
      (T := (∅ : Set B.total)) isClosed_empty Set.finite_empty
  have hC'inf : C'.Infinite := hUinf.mono hUC'
  have hC'closed : IsClosed C' := isClosed_of_mem_irreducibleComponents C' hC'
  have hgen : IsGenericPoint hC'.1.genericPoint C' :=
    hC'.1.isGenericPoint_genericPoint hC'closed
  have hC'closure : closure ({hC'.1.genericPoint} : Set B.total) = C' :=
    hC'.1.closure_genericPoint hC'closed
  have hη'ne : hC'.1.genericPoint ≠ p := by
    intro hEq
    have hC'eq : C' = {p} := by
      rw [← hC'closure]
      rw [hEq]
      exact hp.closure_eq
    have hfin : C'.Finite := by
      rw [hC'eq]
      exact Set.finite_singleton p
    exact hC'inf hfin
  obtain ⟨η, hη⟩ := hsurj hC'.1.genericPoint
  have hηZ : η ∉ Z := by
    intro hηmem
    have hηp : η ∈ d.hom ⁻¹' ({p} : Set B.total) := by rwa [hpre]
    have hdη : d.hom η = p := hηp
    exact hη'ne (hη.symm.trans hdη)
  let C : Set A.total := irreducibleComponent η
  have hC : C ∈ irreducibleComponents A.total := irreducibleComponent_mem_irreducibleComponents η
  have hηC : η ∈ C := mem_irreducibleComponent
  have hCclosed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
  have hCclosure : closure ({hC.1.genericPoint} : Set A.total) = C :=
    hC.1.closure_genericPoint hCclosed
  let ζ : A.total := hC.1.genericPoint
  have hζC : ζ ∈ C := by
    rw [← hCclosure]
    exact subset_closure (Set.mem_singleton ζ)
  have hspecζη : ζ ⤳ η := (hC.1.isGenericPoint_genericPoint hCclosed).specializes hηC
  have hspecmap : d.hom ζ ⤳ hC'.1.genericPoint := by
    have h := hspecζη.map d.hom.continuous
    rw [hη] at h
    exact h
  haveI : IsProper d.hom := by
    haveI : IsProper (d.hom ≫ B.toBase) := by
      rw [d.hom_comp_toBase]
      infer_instance
    exact IsProper.of_comp d.hom B.toBase
  have hclosed : IsClosedMap (⇑d.hom) := Scheme.Hom.isClosedMap d.hom
  have hη'mem : hC'.1.genericPoint ∈ closure ({d.hom ζ} : Set B.total) := by
    rw [← specializes_iff_mem_closure]
    exact hspecmap
  have hC'sub : C' ⊆ closure ({d.hom ζ} : Set B.total) := by
    rw [← hC'closure]
    exact closure_minimal (Set.singleton_subset_iff.mpr hη'mem) isClosed_closure
  have hcl_irr : IsIrreducible (closure ({d.hom ζ} : Set B.total)) :=
    isIrreducible_singleton.closure
  obtain ⟨D, hD, hcl_sub_D⟩ :=
    exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure ({d.hom ζ} : Set B.total)) hcl_irr
  have hDclosed : IsClosed D := isClosed_of_mem_irreducibleComponents D hD
  have hη'D : hC'.1.genericPoint ∈ D := by
    have : hC'.1.genericPoint ∈ closure ({d.hom ζ} : Set B.total) := hη'mem
    exact hcl_sub_D this
  have hC'subD : C' ⊆ D := by
    rw [← hC'closure]
    exact closure_minimal (Set.singleton_subset_iff.mpr hη'D) hDclosed
  have hDC : D = C' := Set.Subset.antisymm (hC'.2 hD.1 hC'subD) hC'subD
  have hcl_sub : closure ({d.hom ζ} : Set B.total) ⊆ C' := by
    rw [hDC] at hcl_sub_D
    exact hcl_sub_D
  have hcl_eq : closure ({d.hom ζ} : Set B.total) = C' :=
    Set.Subset.antisymm hcl_sub hC'sub
  have hdζmem : d.hom ζ ∈ C' := by
    rw [← hcl_eq]
    exact subset_closure (Set.mem_singleton (d.hom ζ))
  have hspecback : hC'.1.genericPoint ⤳ d.hom ζ := hgen.specializes hdζmem
  have hT0 : T0Space B.total := inferInstance
  have hdζ : d.hom ζ = hC'.1.genericPoint :=
    (Specializes.antisymm hspecmap hspecback).eq
  have hCZ : C ≠ Z := by
    intro hCeq
    exact hηZ (hCeq ▸ hηC)
  refine ⟨C, hC, hCZ, ?_⟩
  calc d.hom '' C = d.hom '' closure ({ζ} : Set A.total) := by rw [hCclosure]
    _ = closure (d.hom '' ({ζ} : Set A.total)) :=
        (IsClosedMap.closure_image_eq_of_continuous hclosed d.hom.continuous _).symm
    _ = closure ({d.hom ζ} : Set B.total) := by rw [Set.image_singleton]
    _ = C' := hcl_eq

/-- The point obtained by contracting the exceptional component is a special point of the
target curve. -/
theorem B4 {A B : PointedPrestableFamily (Spec (.of K)) n} (d : A ⟶ B)
    {Z : Set A.total} (hZ : Z ∈ irreducibleComponents A.total)
    {p : B.total} (hp : IsClosed ({p} : Set B.total)) (hpre : d.hom ⁻¹' {p} = Z)
    (hsurj : Function.Surjective d.hom)
    (hiso : IsIso (d.hom ∣_ (⟨{p}ᶜ, hp.isOpen_compl⟩ : B.total.Opens)))
    (h : GenusZero A.toBase) (h2 : 2 ≤ Sp(A, Z).ncard) :
    p ∉ B.toBase.smoothLocus ∨ ∃ i, p ∈ Set.range (B.marking i) := by
  classical
  by_contra hno
  push_neg at hno
  obtain ⟨hp_smooth, hp_not_mark⟩ := hno
  have hdZ : ∀ y ∈ Z, d.hom y = p := by
    intro y hy
    have hmem : y ∈ d.hom ⁻¹' ({p} : Set B.total) := by rwa [hpre]
    exact hmem
  have hmarkIf : ∀ y ∈ Sp(A, Z), ∀ i, y ∈ Set.range (A.marking i) →
      p ∈ Set.range (B.marking i) := by
    intro y hy i ⟨t, ht⟩
    refine ⟨t, ?_⟩
    have hcomp := congrArg (fun φ : Spec (.of K) ⟶ B.total => φ t) (d.marking_comp_hom i)
    simp only [Scheme.Hom.comp_apply] at hcomp
    rw [← hcomp, ht]
    exact hdZ y hy.1
  have hns : ∀ y ∈ Sp(A, Z), y ∉ A.toBase.smoothLocus := by
    intro y hy
    rcases hy.2 with hns | ⟨i, hi⟩
    · exact hns
    · exact absurd (hmarkIf y hy i hi) (hp_not_mark i)
  have hfin : (Sp(A, Z)).Finite := finite_specialSet_of_component hZ
  obtain ⟨y1, y2, hy1, hy2, hy12⟩ :=
    (Set.one_lt_ncard_iff hfin).mp (by omega : 1 < Sp(A, Z).ncard)
  have hy1Z : y1 ∈ Z := hy1.1
  have hy2Z : y2 ∈ Z := hy2.1
  obtain ⟨D1, hD1, hD1ne, hy1D1⟩ :=
    A2_exists_other_irreducibleComponent h hZ hy1Z (hns y1 hy1)
  obtain ⟨D2, hD2, hD2ne, hy2D2⟩ :=
    A2_exists_other_irreducibleComponent h hZ hy2Z (hns y2 hy2)
  let D : Set B.total := irreducibleComponent p
  have hD : D ∈ irreducibleComponents B.total := irreducibleComponent_mem_irreducibleComponents p
  have hpD : p ∈ D := mem_irreducibleComponent
  obtain ⟨C, hC, hCZ, hCC'⟩ := B3 d hZ hp hpre hsurj hiso hD
  have hDclosed : IsClosed D := isClosed_of_mem_irreducibleComponents D hD
  have hcomp_eq : ∀ {D0 : Set A.total} (hD0 : D0 ∈ irreducibleComponents A.total),
      D0 ≠ Z → ∀ y : A.total, y ∈ Sp(A, Z) → y ∈ D0 → D0 = C := by
    intro D0 hD0 hD0ne y hy hyD0
    have himg_irr : IsIrreducible (d.hom '' D0) :=
      hD0.1.image d.hom d.hom.continuous.continuousOn
    obtain ⟨E, hE, hsubE⟩ :=
      exists_mem_irreducibleComponents_subset_of_isIrreducible (d.hom '' D0) himg_irr
    have hpE : p ∈ E := hsubE ⟨y, hyD0, hdZ y hy.1⟩
    have hED : E = D :=
      eq_of_mem_smoothLocus_irreducibleComponents B.toBase hp_smooth hE hD hpE hpD
    have hsubD0D : d.hom '' D0 ⊆ D := hsubE.trans (le_of_eq hED)
    have hD0closed : IsClosed D0 := isClosed_of_mem_irreducibleComponents D0 hD0
    let η : A.total := hD0.1.genericPoint
    have hD0closure : closure ({η} : Set A.total) = D0 :=
      hD0.1.closure_genericPoint hD0closed
    have hηD0 : η ∈ D0 := by
      rw [← hD0closure]
      exact subset_closure (Set.mem_singleton η)
    have hηnotZ : η ∉ Z := by
      intro hηZ
      have hD0Z : D0 ⊆ Z := by
        rw [← hD0closure]
        exact closure_minimal (Set.singleton_subset_iff.mpr hηZ)
          (isClosed_of_mem_irreducibleComponents Z hZ)
      exact hD0ne (Set.Subset.antisymm hD0Z (hD0.2 hZ.1 hD0Z))
    have hdηD : d.hom η ∈ D := hsubD0D ⟨η, hηD0, rfl⟩
    have hdηimg : d.hom η ∈ d.hom '' C := by
      rw [hCC']
      exact hdηD
    obtain ⟨c, hcC, hdc⟩ := hdηimg
    have hηc : η = c :=
      B2 d hZ hp hpre hsurj hiso (x := η) (y := c) hdc.symm hηnotZ
    have hηC : η ∈ C := hηc ▸ hcC
    have hD0C : D0 ⊆ C := by
      rw [← hD0closure]
      exact closure_minimal (Set.singleton_subset_iff.mpr hηC)
        (isClosed_of_mem_irreducibleComponents C hC)
    exact Set.Subset.antisymm hD0C (hD0.2 hC.1 hD0C)
  have hD1C : D1 = C := hcomp_eq hD1 hD1ne y1 hy1 hy1D1
  have hD2C : D2 = C := hcomp_eq hD2 hD2ne y2 hy2 hy2D2
  have hy1C : y1 ∈ C := hD1C ▸ hy1D1
  have hy2C : y2 ∈ C := hD2C ▸ hy2D2
  have hsub := A1_inter_irreducibleComponents_subsingleton h hZ hC (Ne.symm hCZ)
  exact hy12 (hsub ⟨hy1Z, hy1C⟩ ⟨hy2Z, hy2C⟩)

/-- Along a contraction, every component other than the exceptional one keeps at least as many
special points. -/
theorem B5 {A B : PointedPrestableFamily (Spec (.of K)) n} (d : A ⟶ B)
    {Z : Set A.total} (hZ : Z ∈ irreducibleComponents A.total)
    {p : B.total} (hp : IsClosed ({p} : Set B.total)) (hpre : d.hom ⁻¹' {p} = Z)
    (hsurj : Function.Surjective d.hom)
    (hiso : IsIso (d.hom ∣_ (⟨{p}ᶜ, hp.isOpen_compl⟩ : B.total.Opens)))
    (h : GenusZero A.toBase)
    (hps : p ∉ B.toBase.smoothLocus ∨ ∃ i, p ∈ Set.range (B.marking i))
    {C : Set A.total} (hC : C ∈ irreducibleComponents A.total) (hCZ : C ≠ Z)
    {C' : Set B.total} (hC' : C' ∈ irreducibleComponents B.total)
    (hCC' : d.hom '' C = C') :
    Sp(A, C).ncard ≤ Sp(B, C').ncard := by
  classical
  have hdZ : ∀ y ∈ Z, d.hom y = p := by
    intro y hy
    have hmem : y ∈ d.hom ⁻¹' ({p} : Set B.total) := by rwa [hpre]
    exact hmem
  let U : B.total.Opens := ⟨{p}ᶜ, hp.isOpen_compl⟩
  have hsub : ∀ x ∈ Sp(A, C), d.hom x ∈ Sp(B, C') := by
    intro x hx
    have hxC' : d.hom x ∈ C' := by
      rw [← hCC']
      exact ⟨x, hx.1, rfl⟩
    refine ⟨hxC', ?_⟩
    by_cases hxZ : x ∈ Z
    · have hdxp : d.hom x = p := hdZ x hxZ
      simpa only [hdxp] using hps
    · have hxU : d.hom x ∈ U := by
        show d.hom x ∈ ({p}ᶜ : Set B.total)
        rw [Set.mem_compl_singleton_iff]
        intro hxp
        apply hxZ
        have hmem : x ∈ d.hom ⁻¹' ({p} : Set B.total) := hxp
        rwa [hpre] at hmem
      rcases hx.2 with hns | ⟨i, hi⟩
      · left
        intro hsm
        haveI hU : IsIso (d.hom ∣_ U) := hiso
        have hiff := B1 d.hom A.toBase B.toBase d.hom_comp_toBase U hxU
        exact hns (hiff.mpr hsm)
      · right
        refine ⟨i, ?_⟩
        obtain ⟨t, rfl⟩ := hi
        refine ⟨t, ?_⟩
        have hcomp := congrArg (fun φ : Spec (.of K) ⟶ B.total => φ t) (d.marking_comp_hom i)
        simp only [Scheme.Hom.comp_apply] at hcomp
        exact hcomp.symm
  have hinjOn : Set.InjOn (⇑d.hom) (Sp(A, C)) := by
    intro x hx y hy hxy
    by_cases hxZ : x ∈ Z
    · have hdxp : d.hom x = p := hdZ x hxZ
      have hyd : d.hom y = p := by
        rw [← hxy]
        exact hdxp
      have hyZ : y ∈ Z := by
        have hmem : y ∈ d.hom ⁻¹' ({p} : Set B.total) := by
          show d.hom y = p
          exact hyd
        rwa [hpre] at hmem
      have hsub := A1_inter_irreducibleComponents_subsingleton h hZ hC (Ne.symm hCZ)
      exact hsub ⟨hxZ, hx.1⟩ ⟨hyZ, hy.1⟩
    · exact B2 d hZ hp hpre hsurj hiso hxy hxZ
  exact Set.ncard_le_ncard_of_injOn (⇑d.hom) hsub hinjOn
    (finite_specialSet_of_component hC')

/-- One contraction step: contracting exactly one component of two special points produces a
stable fibre, and the contraction is an isomorphism away from the image of that component. -/
theorem STEP [LocallyOfFiniteType qK] {X Y : PrestableMap qK n}
    (d : X ⟶ Y) (hg : GenusZero X.curve.toBase)
    {Z : Set X.curve.total} (hZ : X.IsContractedComponent Z)
    (h2 : Sp(X.curve, Z).ncard = 2)
    (hothers : ∀ W, X.IsContractedComponent W → W ≠ Z → 3 ≤ Sp(X.curve, W).ncard)
    (hstep : Function.Surjective d.curve.hom ∧
      let E : Set (Set X.curve.total) := {W | ∃ v : X.curve.dualGraph.Vertex,
        X.IsContractedVertex v ∧ X.curve.dualGraph.logCanonicalDegree v ≤ 0 ∧
        let C := X.curve; W = (C.total.singularLocus K).blowupToBase ''
          (C.total.dualGraphVertexEquiv C.markingPoint v : Set _)}
      (∀ W ∈ E, (d.curve.hom '' W).Subsingleton) ∧
      d.curve.hom ⁻¹' (d.curve.hom '' ⋃₀ E) = ⋃₀ E ∧
      ∀ U : Y.curve.total.Opens, Disjoint (U : Set Y.curve.total) (d.curve.hom '' ⋃₀ E) →
        IsIso (d.curve.hom ∣_ U)) :
    Y.IsStableFiber ∧ ∃ (p : Y.curve.total) (hp : IsClosed ({p} : Set Y.curve.total)),
      d.curve.hom ⁻¹' {p} = Z ∧
      IsIso (d.curve.hom ∣_ (⟨{p}ᶜ, hp.isOpen_compl⟩ : Y.curve.total.Opens)) ∧
      ∀ U : Y.curve.total.Opens, p ∉ (U : Set Y.curve.total) →
        IsIso (d.curve.hom ∣_ U) := by
  classical
  let E : Set (Set X.curve.total) := {W | ∃ v : X.curve.dualGraph.Vertex,
    X.IsContractedVertex v ∧ X.curve.dualGraph.logCanonicalDegree v ≤ 0 ∧
    let C := X.curve; W = (C.total.singularLocus K).blowupToBase ''
      (C.total.dualGraphVertexEquiv C.markingPoint v : Set _)}
  have hstep' : Function.Surjective d.curve.hom ∧
      (∀ W ∈ E, (d.curve.hom '' W).Subsingleton) ∧
      d.curve.hom ⁻¹' (d.curve.hom '' ⋃₀ E) = ⋃₀ E ∧
      ∀ U : Y.curve.total.Opens, Disjoint (U : Set Y.curve.total) (d.curve.hom '' ⋃₀ E) →
        IsIso (d.curve.hom ∣_ U) := by
    simpa only [E] using hstep
  obtain ⟨hsurj, hEsub, hEpre, hEiso⟩ := hstep'
  have hEcard : ∀ W ∈ E, X.IsContractedComponent W ∧ Sp(X.curve, W).ncard ≤ 2 := by
    intro W hW
    obtain ⟨v, hv, hle, hWeq⟩ := hW
    obtain ⟨e, he, -⟩ := exists_dualGraphVertex_equiv_irreducibleComponents K n X.curve
    have hWmem : W ∈ irreducibleComponents X.curve.total := by
      rw [hWeq]
      have : (X.curve.total.singularLocus K).blowupToBase ''
          (X.curve.total.dualGraphVertexEquiv X.curve.markingPoint v : Set _) =
          (e v : Set X.curve.total) := (he v).symm
      rw [this]
      exact (e v).2
    have hWsub : (X.map '' W).Subsingleton := by
      rw [hWeq]
      exact (X.isContractedVertex_iff_image v).1 hv
    have hWcontr : X.IsContractedComponent W :=
      (PrestableMap.isContractedComponent_iff X).2 ⟨hWmem, hWsub⟩
    refine ⟨hWcontr, ?_⟩
    have hA3 := A3_specialPoints_blowupComponent_le X.curve v
    rw [hWeq]
    rw [TauCeti.DualGraph.logCanonicalDegree_def] at hle
    have hg0 : (0 : ℤ) ≤ (X.curve.dualGraph.genus v : ℤ) := by exact_mod_cast Nat.zero_le _
    have hval : X.curve.dualGraph.valence v + X.curve.dualGraph.numMarkings v ≤ 2 := by
      have hcast : ((X.curve.dualGraph.valence v + X.curve.dualGraph.numMarkings v : ℕ) : ℤ) ≤ 2 := by
        omega
      exact_mod_cast hcast
    exact hA3.trans hval
  have hE_subset : ∀ W ∈ E, W = Z := by
    intro W hW
    obtain ⟨hWcontr, hWcard⟩ := hEcard W hW
    by_contra hne
    have h3 := hothers W hWcontr hne
    omega
  have hZmem : Z ∈ E := by
    by_contra hZnot
    have hEempty : E = ∅ := by
      ext W
      constructor
      · intro hW
        exact absurd (hE_subset W hW ▸ hW) hZnot
      · intro h; exact h.elim
    have hXstab : X.IsStableFiber := by
      rw [PrestableMap.isStableFiber_iff]
      intro v hv
      by_contra hnot
      have hle : X.curve.dualGraph.logCanonicalDegree v ≤ 0 := le_of_not_gt hnot
      let W : Set X.curve.total := (X.curve.total.singularLocus K).blowupToBase ''
        (X.curve.total.dualGraphVertexEquiv X.curve.markingPoint v : Set _)
      have hWE : W ∈ E := by
        refine ⟨v, hv, hle, ?_⟩
        simp [W]
      have hmem : W ∈ (∅ : Set (Set X.curve.total)) := hEempty ▸ hWE
      exact hmem
    have h3 := A5 X hg hXstab hZ
    omega
  have hEeq : E = {Z} := by
    ext W
    constructor
    · intro hW
      exact Set.mem_singleton_iff.mpr (hE_subset W hW)
    · intro hW
      rw [Set.mem_singleton_iff] at hW
      rwa [hW]
  have hsubZ : (d.curve.hom '' Z).Subsingleton := hEsub Z hZmem
  obtain ⟨x0, hx0Z⟩ := hZ.mem_irreducibleComponents.1.nonempty
  let p : Y.curve.total := d.curve.hom x0
  have himageZ : d.curve.hom '' Z = {p} := by
    ext q
    constructor
    · rintro ⟨x, hxZ, rfl⟩
      exact Set.mem_singleton_iff.mpr
        (hsubZ ⟨x0, hx0Z, rfl⟩ ⟨x, hxZ, rfl⟩).symm
    · intro hq
      rw [Set.mem_singleton_iff] at hq
      exact ⟨x0, hx0Z, by rw [hq]⟩
  haveI : IsProper d.curve.hom := by
    haveI : IsProper (d.curve.hom ≫ Y.curve.toBase) := by
      rw [d.curve.hom_comp_toBase]
      infer_instance
    exact IsProper.of_comp d.curve.hom Y.curve.toBase
  have hclosed : IsClosedMap (⇑d.curve.hom) := Scheme.Hom.isClosedMap d.curve.hom
  have hZclosed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ.mem_irreducibleComponents
  have hpclosed : IsClosed ({p} : Set Y.curve.total) := by
    rw [← himageZ]
    exact hclosed Z hZclosed
  have hpreZ : d.curve.hom ⁻¹' {p} = Z := by
    have h := hEpre
    rw [hEeq] at h
    simpa [himageZ] using h
  have hEimg : d.curve.hom '' ⋃₀ E = {p} := by
    rw [hEeq]
    simp [himageZ]
  have hisoZ : IsIso (d.curve.hom ∣_
      (⟨{p}ᶜ, hpclosed.isOpen_compl⟩ : Y.curve.total.Opens)) := by
    apply hEiso
    rw [hEimg, Set.disjoint_left]
    intro q hqU hq
    rw [Set.mem_singleton_iff] at hq
    change q ∈ ({p}ᶜ : Set Y.curve.total) at hqU
    rw [Set.mem_compl_singleton_iff] at hqU
    exact hqU hq
  have hiso_not_mem : ∀ U : Y.curve.total.Opens, p ∉ (U : Set Y.curve.total) →
      IsIso (d.curve.hom ∣_ U) := by
    intro U hpU
    apply hEiso
    rw [hEimg, Set.disjoint_left]
    intro q hqU hq
    rw [Set.mem_singleton_iff] at hq
    subst hq
    exact hpU hqU
  have hYstab : Y.IsStableFiber := by
    apply A4 Y
    intro C' hC'contr
    have hC'mem : C' ∈ irreducibleComponents Y.curve.total := hC'contr.mem_irreducibleComponents
    obtain ⟨C, hC, hCZ, hCC'⟩ :=
      B3 d.curve hZ.mem_irreducibleComponents hpclosed hpreZ hsurj hisoZ hC'mem
    have hCcontr : X.IsContractedComponent C := by
      refine (PrestableMap.isContractedComponent_iff X).2 ⟨hC, ?_⟩
      have hmap : ∀ x : X.curve.total, Y.map (d.curve.hom x) = X.map x := by
        intro x
        have h := congrArg (fun φ : X.curve.total ⟶ V => φ x) d.hom_comp_map
        simpa only [Scheme.Hom.comp_apply] using h
      rintro _ ⟨x1, hx1, rfl⟩ _ ⟨x2, hx2, rfl⟩
      have hmem1 : d.curve.hom x1 ∈ C' := by
        rw [← hCC']
        exact ⟨x1, hx1, rfl⟩
      have hmem2 : d.curve.hom x2 ∈ C' := by
        rw [← hCC']
        exact ⟨x2, hx2, rfl⟩
      have hsub := hC'contr.subsingleton_image
        ⟨d.curve.hom x1, hmem1, rfl⟩ ⟨d.curve.hom x2, hmem2, rfl⟩
      calc X.map x1 = Y.map (d.curve.hom x1) := (hmap x1).symm
        _ = Y.map (d.curve.hom x2) := hsub
        _ = X.map x2 := hmap x2
    have h3 := hothers C hCcontr hCZ
    have hps : p ∉ Y.curve.toBase.smoothLocus ∨
        ∃ i, p ∈ Set.range (Y.curve.marking i) :=
      B4 d.curve hZ.mem_irreducibleComponents hpclosed hpreZ hsurj hisoZ hg
        (by omega : 2 ≤ Sp(X.curve, Z).ncard)
    have hle := B5 d.curve hZ.mem_irreducibleComponents hpclosed hpreZ hsurj hisoZ hg hps
      hC hCZ hC'mem hCC'
    exact h3.trans hle
  exact ⟨hYstab, p, hpclosed, hpreZ, hisoZ, hiso_not_mem⟩

end HodgeAtoms.Stack
