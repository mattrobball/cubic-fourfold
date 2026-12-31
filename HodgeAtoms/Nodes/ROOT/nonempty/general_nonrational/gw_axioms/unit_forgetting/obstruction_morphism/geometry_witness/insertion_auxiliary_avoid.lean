module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Blowup
import TauCeti.AlgebraicGeometry.Blowup.Modification
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every `r`-pointed prestable curve over an algebraically closed field `K` admits `m` extra
distinct smooth markings avoiding any prescribed finite subset (with `3 ≤ r + m`) extending the original markings so that the resulting
`(r + m)`-pointed prestable curve is stable. -/
@[blueprint "HodgeAtoms.Stack.insertion_auxiliary_avoid"]
theorem insertion_auxiliary_avoid
    (K : Type u) [Field K] [IsAlgClosed K] (r : ℕ)
    (P : PointedPrestableFamily (Spec (CommRingCat.of K)) r) (D : Set P.total) (hD : D.Finite) :
    ∃ (m : ℕ) (_ : 3 ≤ r + m)
      (P' : PointedPrestableFamily (Spec (CommRingCat.of K)) (r + m)),
      ∃ e : P'.reindex (Fin.castAddEmb m) ≅ P,
      (∀ j : Fin m, e.hom.hom (P'.marking (Fin.natAdd r j) default) ∉ D) ∧
      PrestableMap.IsStableMap (q := 𝟙 (Spec (CommRingCat.of K)))
        ⟨P', P'.toBase, Category.comp_id _⟩ := by
  revert P
  generalize r = n
  intro P D hD
  have hnodal : AtWorstNodalOfRelativeDimensionOne (P.total ↘ Spec (.of K)) :=
    PrestableFamily.atWorstNodalOfRelativeDimensionOne
  have : SyntomicOfRelativeDimension 1 (P.total ↘ Spec (.of K)) :=
    PrestableFamily.syntomic (P.total ↘ Spec (.of K))
  let Bl := (P.total.singularLocus K).blowup
  let ν : Bl ⟶ P.total := (P.total.singularLocus K).blowupToBase
  have : IsFinite ν := P.total.isFinite_blowupToBase_singularLocus hnodal
  let : Fintype P.dualGraph.Vertex := P.dualGraph.vertexFintype
  have : Nonempty P.dualGraph.Vertex := P.dualGraph.vertexNonempty
  let k : ℕ := Fintype.card P.dualGraph.Vertex
  have hk_pos : 1 ≤ k := Fintype.card_pos
  let m : ℕ := 3 * k
  let badX : Set P.total :=
    ((P.total ↘ Spec (.of K)).smoothLocus : Set P.total)ᶜ ∪
      (Set.range (fun i : Fin n => P.marking i default) ∪ D)
  have hbadX : badX.Finite :=
    (P.total.finite_compl_smoothLocus hnodal).union ((Set.finite_range _).union hD)
  let bad : Set Bl := ν ⁻¹' badX
  have hbad : bad.Finite := by
    have hfib : ∀ x ∈ badX, (ν ⁻¹' {x}).Finite := by
      intro x _
      by_cases hx : x ∈ (P.total ↘ Spec (.of K)).smoothLocus
      · exact Set.Subsingleton.finite fun b₁ hb₁ b₂ hb₂ => by
          have hb₁' : (P.total.singularLocus K).blowupToBase b₁ = x := hb₁
          have hb₂' : (P.total.singularLocus K).blowupToBase b₂ = x := hb₂
          exact P.total.eq_of_blowupToBase_singularLocus_eq_of_mem_smoothLocus
            (hb₁'.trans hb₂'.symm) (hb₁'.symm ▸ hx)
      · have : Finite (ν ⁻¹' {x}) := Finite.of_equiv (Fin 2) (P.total.branchPointEquiv ⟨x, hx⟩)
        exact Set.toFinite _
    have hunion : bad = ⋃ x ∈ badX, ν ⁻¹' {x} := by
      ext b; simp [bad]
    rw [hunion]
    exact hbadX.biUnion hfib
  have hinf_comp : ∀ v : irreducibleComponents Bl,
      (closedPoints (P.total.blowupComponent v).toScheme).Infinite := by
    intro v hfin
    let Y := (P.total.blowupComponent v).toScheme
    have : IrreducibleSpace Y :=
      Subtype.irreducibleSpace (by rw [P.total.coe_blowupComponent]; exact v.property.1)
    have : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace (Y ↘ Spec (.of K))
    have hclosed_cp : IsClosed (closedPoints Y) := by
      rw [← Set.biUnion_of_singleton (closedPoints Y)]
      exact hfin.isClosed_biUnion fun y hy => hy
    have huniv : closedPoints Y = Set.univ := by
      have := closure_closedPoints (X := Y)
      rwa [hclosed_cp.closure_eq] at this
    have hη : IsClosed ({genericPoint Y} : Set Y) :=
      (huniv ▸ Set.mem_univ _ : genericPoint Y ∈ closedPoints Y)
    have hsub : Subsingleton Y := by
      have hmem (y : Y) : y ∈ ({genericPoint Y} : Set Y) := by
        rw [← hη.closure_eq, (genericPoint_spec Y).def]; exact Set.mem_univ y
      exact ⟨fun y₁ y₂ => (hmem y₁).trans (hmem y₂).symm⟩
    have hdense : Dense (ν ⁻¹' ((P.total ↘ Spec (.of K)).smoothLocus : Set P.total)) := by
      have hEq : ν ⁻¹' ((P.total ↘ Spec (.of K)).smoothLocus : Set P.total) =
          (((P.total.singularLocus K).comap ν).support : Set Bl)ᶜ := by
        ext b
        simp only [Set.mem_preimage, Set.mem_compl_iff, SetLike.mem_coe,
          Scheme.IdealSheafData.support_comap]
        change ν b ∈ (P.total ↘ Spec (.of K)).smoothLocus ↔
          ν b ∉ (P.total.singularLocus K).support
        rw [P.total.mem_support_singularLocus_iff_notMem_smoothLocus, not_not]
      rw [hEq]
      exact (P.total.singularLocus K).isEffectiveCartier_comap_blowupToBase.dense_support_compl
    have hv_ne : (P.total.blowupComponent v : Set Bl).Nonempty := by
      rw [P.total.coe_blowupComponent]; exact v.property.1.1
    obtain ⟨b, hbv, hbsm⟩ := hdense.inter_open_nonempty
      (P.total.blowupComponent v : Set Bl) (P.total.blowupComponent v).isOpen hv_ne
    have hvb_eq : (P.total.blowupComponent v : Set Bl) = {b} := by
      ext b'
      constructor
      · intro hb'
        have : (⟨b', hb'⟩ : Y) = ⟨b, hbv⟩ := hsub.elim _ _
        exact congrArg Subtype.val this
      · rintro rfl; exact hbv
    have hb_open : IsOpen ({b} : Set Bl) := hvb_eq ▸ (P.total.blowupComponent v).isOpen
    have : IsIso (ν ∣_ (P.total ↘ Spec (.of K)).smoothLocus) :=
      P.total.isIso_blowupToBase_singularLocus_restrict_smoothLocus
    let Usm := (P.total ↘ Spec (.of K)).smoothLocus
    have hbsm' : b ∈ ν ⁻¹ᵁ Usm := hbsm
    have hopen_pre : IsOpen ({⟨b, hbsm'⟩} : Set (ν ⁻¹ᵁ Usm)) := by
      have hpre : ({⟨b, hbsm'⟩} : Set (ν ⁻¹ᵁ Usm)) =
          (Subtype.val : (ν ⁻¹ᵁ Usm) → Bl) ⁻¹' ({b} : Set Bl) := by
        ext ⟨y, _⟩
        exact Subtype.mk_eq_mk
      rw [hpre]
      exact hb_open.preimage continuous_subtypeVal
    have hopen_sm : IsOpen ({⟨ν b, hbsm⟩} : Set Usm) := by
      have himg : ((ν ∣_ Usm).homeomorph : (ν ⁻¹ᵁ Usm) → Usm) '' ({⟨b, hbsm'⟩} : Set (ν ⁻¹ᵁ Usm)) =
          ({⟨ν b, hbsm⟩} : Set Usm) := by
        refine (Set.image_singleton (f := ((ν ∣_ Usm).homeomorph : (ν ⁻¹ᵁ Usm) → Usm))
          (a := ⟨b, hbsm'⟩)).trans ?_
        congr 1
        apply Subtype.ext
        exact AlgebraicGeometry.morphismRestrict_base_coe ν Usm ⟨b, hbsm'⟩
      rw [← himg]
      exact (ν ∣_ Usm).homeomorph.isOpenMap _ hopen_pre
    have hopen_X : IsOpen ({ν b} : Set P.total) := by
      have himg : (Subtype.val : Usm → P.total) '' ({⟨ν b, hbsm⟩} : Set Usm) = {ν b} :=
        Set.image_singleton
      rw [← himg]
      exact Usm.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ hopen_sm
    have : JacobsonSpace P.total := LocallyOfFiniteType.jacobsonSpace (P.total ↘ Spec (.of K))
    obtain ⟨z, hz1, hz2⟩ := nonempty_inter_closedPoints (X := P.total) (Z := {ν b})
      ⟨ν b, rfl⟩ hopen_X.isLocallyClosed
    have hclosed_X : IsClosed ({ν b} : Set P.total) := by
      rw [Set.mem_singleton_iff] at hz1
      rwa [← hz1]
    have hirr_comp : ({ν b} : Set P.total) ∈ irreducibleComponents P.total := by
      refine ⟨isIrreducible_singleton, fun Z hZ hsubZ => ?_⟩
      intro z hzZ
      by_contra hz_ne
      have h1 : (Z ∩ ({ν b} : Set P.total)).Nonempty := ⟨ν b, hsubZ rfl, rfl⟩
      have h2 : (Z ∩ ({ν b} : Set P.total)ᶜ).Nonempty := ⟨z, hzZ, hz_ne⟩
      obtain ⟨w, -, hw1, hw2⟩ := hZ.2 {ν b} ({ν b}ᶜ) hopen_X hclosed_X.isOpen_compl h1 h2
      exact hw2 hw1
    have hpure : TauCeti.IsPureDimensional 1 P.total :=
      (PureRelativeDimension.isPureDimensional_preimage (f := P.total ↘ Spec (.of K)) default).homeomorph
        ((Homeomorph.setCongr (Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _)).trans
          (Homeomorph.Set.univ P.total))
    have hdim1 : topologicalKrullDim ({ν b} : Set P.total) = 1 :=
      (TauCeti.isPureDimensional_iff.mp hpure) _ hirr_comp
    have : Subsingleton ({ν b} : Set P.total) := inferInstance
    have : Nonempty ({ν b} : Set P.total) := ⟨⟨ν b, rfl⟩⟩
    have : IrreducibleSpace ({ν b} : Set P.total) :=
      Subtype.irreducibleSpace isIrreducible_singleton
    have : Subsingleton (TopologicalSpace.IrreducibleCloseds ({ν b} : Set P.total)) :=
      ⟨fun A B => by
        obtain ⟨a, ha⟩ := A.isIrreducible.nonempty
        obtain ⟨c, hc⟩ := B.isIrreducible.nonempty
        ext y
        exact ⟨fun _ => Subsingleton.elim c y ▸ hc, fun _ => Subsingleton.elim a y ▸ ha⟩⟩
    have : Nonempty (TopologicalSpace.IrreducibleCloseds ({ν b} : Set P.total)) :=
      ⟨⟨Set.univ, IrreducibleSpace.isIrreducible_univ _, isClosed_univ⟩⟩
    have hdim0 : topologicalKrullDim ({ν b} : Set P.total) = 0 := Order.krullDim_eq_zero
    exact zero_ne_one (hdim0.symm.trans hdim1)
  have hpick : ∀ v : P.dualGraph.Vertex,
      ∃ pts : Fin 3 → Bl, Function.Injective pts ∧
        ∀ j : Fin 3, pts j ∈ (P.total.dualGraphVertexEquiv P.markingPoint v : Set Bl) ∧
          IsClosed ({pts j} : Set Bl) ∧ pts j ∉ bad := by
    intro v
    let vC : irreducibleComponents Bl := P.total.dualGraphVertexEquiv P.markingPoint v
    let Y := (P.total.blowupComponent vC).toScheme
    have hbadY : (Subtype.val ⁻¹' bad : Set Y).Finite :=
      hbad.preimage Subtype.val_injective.injOn
    have hinf_good : (closedPoints Y \ (Subtype.val ⁻¹' bad : Set Y)).Infinite :=
      (hinf_comp vC).sdiff hbadY
    obtain ⟨S3, hS3_sub, hS3_card⟩ := hinf_good.exists_subset_card_eq 3
    let e3 : Fin 3 ≃ S3 := (Fintype.equivFinOfCardEq (by simp [hS3_card])).symm
    refine ⟨fun j => (e3 j).val.val, ?_, fun j => ?_⟩
    · intro j₁ j₂ h
      exact e3.injective (Subtype.ext (Subtype.ext h))
    · have hmem := hS3_sub (e3 j).property
      refine ⟨(P.total.coe_blowupComponent vC) ▸ (e3 j).val.property, ?_, hmem.2⟩
      have hcl_Y : IsClosed ({(e3 j).val} : Set Y) := hmem.1
      have hcl_v : IsClosed (P.total.blowupComponent vC : Set Bl) := by
        rw [P.total.coe_blowupComponent]
        exact isClosed_of_mem_irreducibleComponents _ vC.property
      have himg : (Subtype.val : Y → Bl) '' ({(e3 j).val} : Set Y) = {(e3 j).val.val} :=
        Set.image_singleton
      rw [← himg]
      exact hcl_v.isClosedEmbedding_subtypeVal.isClosedMap _ hcl_Y
  choose pts hpts_inj hpts_prop using hpick
  let eIdx : Fin (3 * k) ≃ P.dualGraph.Vertex × Fin 3 :=
    (finCongr (Nat.mul_comm 3 k)).trans
      (finProdFinEquiv.symm.trans (Equiv.prodCongr (Fintype.equivFin P.dualGraph.Vertex).symm
        (Equiv.refl _)))
  let bPts : Fin (3 * k) → Bl := fun r => pts (eIdx r).1 (eIdx r).2
  have hb_sm : ∀ r : Fin (3 * k), ν (bPts r) ∈ P.toBase.smoothLocus := by
    intro r
    have hnot := (hpts_prop (eIdx r).1 (eIdx r).2).2.2
    by_contra h
    exact hnot (Or.inl h)
  have hb_not_old : ∀ (r : Fin (3 * k)) (i : Fin n), ν (bPts r) ≠ P.marking i default := by
    intro r i hEq
    have hnot := (hpts_prop (eIdx r).1 (eIdx r).2).2.2
    exact hnot (Or.inr (Or.inl ⟨i, hEq.symm⟩))
  have hb_closed_X : ∀ r : Fin (3 * k), IsClosed ({ν (bPts r)} : Set P.total) := by
    intro r
    have hclB : IsClosed ({bPts r} : Set Bl) := (hpts_prop (eIdx r).1 (eIdx r).2).2.1
    have himg : ν '' ({bPts r} : Set Bl) = {ν (bPts r)} := Set.image_singleton
    rw [← himg]
    exact ν.isClosedMap _ hclB
  have hb_inj_X : Function.Injective (fun r : Fin (3 * k) => ν (bPts r)) := by
    intro r₁ r₂ hEq
    have hbEq : bPts r₁ = bPts r₂ :=
      P.total.eq_of_blowupToBase_singularLocus_eq_of_mem_smoothLocus hEq (hb_sm r₁)
    have hvEq : (eIdx r₁).1 = (eIdx r₂).1 := by
      have h1 : bPts r₁ ∈ (P.total.dualGraphVertexEquiv P.markingPoint (eIdx r₁).1 : Set Bl) :=
        (hpts_prop (eIdx r₁).1 (eIdx r₁).2).1
      have h2 : bPts r₁ ∈ (P.total.dualGraphVertexEquiv P.markingPoint (eIdx r₂).1 : Set Bl) :=
        hbEq ▸ (hpts_prop (eIdx r₂).1 (eIdx r₂).2).1
      have heq1 := (TauCeti.AlgebraicGeometry.irreducibleComponentOf_eq_iff).mpr h1
      have heq2 := (TauCeti.AlgebraicGeometry.irreducibleComponentOf_eq_iff).mpr h2
      exact (P.total.dualGraphVertexEquiv P.markingPoint).injective (heq1.symm.trans heq2)
    have hjEq : (eIdx r₁).2 = (eIdx r₂).2 := by
      apply hpts_inj (eIdx r₁).1
      simpa [bPts, hvEq] using hbEq
    exact eIdx.injective (Prod.ext hvEq hjEq)
  let extra : Fin (3 * k) → (Spec (.of K) ⟶ P.total) :=
    fun r => pointOfClosedPoint P.toBase (ν (bPts r)) (hb_closed_X r)
  let P' : PointedPrestableFamily (Spec (.of K)) (n + m) :=
    { total := P.total
      toBase := P.toBase
      prestableFamily := P.prestableFamily
      marking := Fin.append P.marking extra
      marking_comp_toBase := by
        intro idx
        refine Fin.addCases (fun i => ?_) (fun r => ?_) idx
        · simp [Fin.append_left]
        · simp [Fin.append_right, extra, pointOfClosedPoint_comp]
      pairwise_disjoint_range := by
        intro idx₁ idx₂ hne
        rw [Set.disjoint_left]
        rintro _ ⟨t₁, rfl⟩ ⟨t₂, ht⟩
        have htEq : t₁ = default := Subsingleton.elim _ _
        have htEq2 : t₂ = default := Subsingleton.elim _ _
        subst htEq; subst htEq2
        revert hne ht
        refine Fin.addCases (fun i₁ => ?_) (fun r₁ => ?_) idx₁
        · refine Fin.addCases (fun i₂ => ?_) (fun r₂ => ?_) idx₂
          · intro hne ht
            simp only [Fin.append_left] at ht
            exact P.marking_apply_ne (fun h => hne (congrArg _ h)) default ht.symm
          · intro _ ht
            simp only [Fin.append_left, Fin.append_right, extra,
              pointOfClosedPoint_apply] at ht
            exact hb_not_old r₂ i₁ ht
        · refine Fin.addCases (fun i₂ => ?_) (fun r₂ => ?_) idx₂
          · intro _ ht
            simp only [Fin.append_left, Fin.append_right, extra,
              pointOfClosedPoint_apply] at ht
            exact hb_not_old r₁ i₂ ht.symm
          · intro hne ht
            simp only [Fin.append_right, extra, pointOfClosedPoint_apply] at ht
            exact hne (congrArg _ (hb_inj_X ht.symm))
      range_marking_subset_smoothLocus := by
        intro idx
        refine Fin.addCases (fun i => ?_) (fun r => ?_) idx
        · simpa [Fin.append_left] using P.range_marking_subset_smoothLocus i
        · rintro _ ⟨t, rfl⟩
          simpa [Fin.append_right, extra, pointOfClosedPoint_apply] using hb_sm r }
  refine ⟨m, by omega, P', PointedPrestableFamily.isoMk (Iso.refl P.total)
    (Category.id_comp _) (fun i => ?_), ?_, ?_⟩
  · exact (Category.comp_id _).trans (Fin.append_left P.marking extra i)
  · intro j
    erw [PointedPrestableFamily.isoMk_hom_hom, Iso.refl_hom]
    change Fin.append P.marking extra (Fin.natAdd n j) default ∉ D
    rw [Fin.append_right]
    simp only [extra, pointOfClosedPoint_apply]
    exact fun h => (hpts_prop (eIdx j).1 (eIdx j).2).2.2 (Or.inr (Or.inr h))
  · rw [PrestableMap.isStableMap_iff]
    intro Ω _ _ s
    let : Algebra K Ω := (Spec.preimage s).hom.toAlgebra
    have hs : s = Spec.map (CommRingCat.ofHom (algebraMap K Ω)) := by
      have hhom : CommRingCat.ofHom (algebraMap K Ω) = Spec.preimage s := by
        ext x; rfl
      rw [hhom, Spec.map_preimage]
    rw [hs, PrestableMap.isStableFiber_pullback_iff]
    have hconst : (⟨P', P'.toBase, Category.comp_id _⟩ :
        PrestableMap (𝟙 (Spec (.of K))) (n + m)) =
        PrestableMap.const P' (𝟙 _) (Category.id_comp _) := by
      cases P'; simp [PrestableMap.const]
    rw [hconst, PrestableMap.isStableFiber_const_iff, TauCeti.DualGraph.isStable_iff]
    intro v
    rw [TauCeti.DualGraph.logCanonicalDegree_def]
    have hnum : 3 ≤ P'.dualGraph.numMarkings v := by
      rw [TauCeti.DualGraph.numMarkings_def]
      let vP : P.dualGraph.Vertex :=
        (P.total.dualGraphVertexEquiv P.markingPoint).symm
          (P.total.dualGraphVertexEquiv P'.markingPoint v)
      let f3 : Fin 3 → Fin (n + m) :=
        fun j => Fin.natAdd n (eIdx.symm (vP, j))
      have hf3_inj : Function.Injective f3 := fun j₁ j₂ h => by
        have := eIdx.symm.injective (Fin.natAdd_injective _ _ h)
        exact congrArg Prod.snd this
      have hf3_mem : ∀ j : Fin 3,
          f3 j ∈ Finset.univ.filter (fun idx => P'.dualGraph.marking idx = v) := by
        intro j
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        let r := eIdx.symm (vP, j)
        have hbr : ν (bPts r) = (P'.markingPoint (f3 j) : P.total) := by
          simp [f3, r, P', PointedPrestableFamily.coe_markingPoint, Fin.append_right, extra,
            pointOfClosedPoint_apply]
        have hmem1 : bPts r ∈
            (P.total.dualGraphVertexEquiv P'.markingPoint (P'.dualGraph.marking (f3 j)) : Set Bl) :=
          P.total.mem_dualGraph_marking P'.markingPoint (f3 j) hbr
        have hmem2 : bPts r ∈ (P.total.dualGraphVertexEquiv P'.markingPoint v : Set Bl) := by
          have h1 : bPts r ∈
              (P.total.dualGraphVertexEquiv P.markingPoint (eIdx r).1 : Set Bl) :=
            (hpts_prop (eIdx r).1 (eIdx r).2).1
          have h2 : (eIdx r).1 = vP := by simp [r]
          rw [h2] at h1
          simpa [vP] using h1
        have heq1 := (TauCeti.AlgebraicGeometry.irreducibleComponentOf_eq_iff).mpr hmem1
        have heq2 := (TauCeti.AlgebraicGeometry.irreducibleComponentOf_eq_iff).mpr hmem2
        exact (P.total.dualGraphVertexEquiv P'.markingPoint).injective (heq1.symm.trans heq2)
      calc
        3 = (Finset.univ.image f3).card := by
          rw [Finset.card_image_of_injective _ hf3_inj, Finset.card_fin]
        _ ≤ (Finset.univ.filter (fun idx => P'.dualGraph.marking idx = v)).card := by
          refine Finset.card_le_card fun idx hidx => ?_
          obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hidx
          exact hf3_mem j
    omega

end HodgeAtoms.Stack
