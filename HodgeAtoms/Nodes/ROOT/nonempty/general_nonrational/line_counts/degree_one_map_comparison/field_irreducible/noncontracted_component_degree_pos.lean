module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.LineBundle.SectionDegree
import TauCeti.AlgebraicGeometry.CartierDivisor.Effective.Degree
import TauCeti.AlgebraicGeometry.Curves.Normalization
import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.pullback_nonvanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.coefficient_rings.ample_restriction_positive_euler_degree.torsion_class_not_ample.ample_torsion_quasi_affine
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Oka.AlgebraicGeometry.ProjectiveSpace.Basic

public section

open CategoryTheory AlgebraicGeometry Limits Opposite

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A non-contracted one-dimensional irreducible component of a prestable map over an algebraically
closed field into a projective complex variety has positive hyperplane degree. -/
@[blueprint "degree_one_stable_map_field_irreducible_component_pos"]
theorem noncontractedComponentDegreePos
    (N : ℕ) (V : Over (Spec (CommRingCat.of ℂ)))
    (i : V ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion i.left]
    (Ω : Type) [Field Ω] [IsAlgClosed Ω]
    (baseΩ : Spec (CommRingCat.of Ω) ⟶ Spec (CommRingCat.of ℂ))
    {n : ℕ} (FΩ : TauCeti.AlgebraicGeometry.PrestableMap (pullback.snd V.hom baseΩ) n)
    (E : TopologicalSpace.Closeds FΩ.curve.total)
    (hEirr : (E : Set FΩ.curve.total) ∈ irreducibleComponents FΩ.curve.total)
    (hEdim : topologicalKrullDim {x : FΩ.curve.total // x ∈ (E : Set FΩ.curve.total)} = 1)
    (hEnc : ¬ FΩ.IsContractedComponent (E : Set FΩ.curve.total)) :
    1 ≤ FΩ.componentDegree Ω E
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        (pullback.fst V.hom baseΩ ≫ i.left)
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk (standardProjectiveO1 N).2)) := by
  classical
  let CE := (Scheme.IdealSheafData.vanishingIdeal E).subscheme
  let ιE : CE ⟶ FΩ.curve.total := (Scheme.IdealSheafData.vanishingIdeal E).subschemeι
  let _ : CE.Over (Spec (CommRingCat.of Ω)) := ⟨ιE ≫ FΩ.curve.toBase⟩
  have hRange : Set.range ιE = (E : Set FΩ.curve.total) := by
    rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  have hIrrCE : IrreducibleSpace CE := by
    have hsub : IsIrreducible (Set.range ιE) := by
      rw [hRange]; exact hEirr.1
    have hEquiv : CE ≃ₜ Set.range ιE := ιE.isClosedEmbedding.isEmbedding.toHomeomorph
    have : IrreducibleSpace (Set.range ιE) := Subtype.irreducibleSpace hsub
    exact hEquiv.irreducibleSpace_iff.mpr inferInstance
  have hIntCE : IsIntegral CE := isIntegral_of_irreducibleSpace_of_isReduced CE
  have hProperCE : IsProper (CE ↘ Spec (CommRingCat.of Ω)) := by
    change IsProper (ιE ≫ FΩ.curve.toBase)
    infer_instance
  have hDimCE : topologicalKrullDim CE = 1 := by
    have hEquiv : CE ≃ₜ (E : Set FΩ.curve.total) :=
      ιE.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)
    rw [hEquiv.isHomeomorph.topologicalKrullDim_eq]
    exact hEdim
  have : CE.IsCurveOver Ω := Scheme.isCurveOver_iff.mpr ⟨hIntCE, hProperCE, hDimCE⟩
  have : CompactSpace CE := QuasiCompact.compactSpace_of_compactSpace (CE ↘ Spec (CommRingCat.of Ω))
  have : TauCeti.AlgebraicGeometry.RelativeDimensionLE 1 (CE ↘ Spec (CommRingCat.of Ω)) :=
    ⟨fun y => by
      have h := (Scheme.Hom.fiberHomeo (CE ↘ Spec (CommRingCat.of Ω)) y).isHomeomorph.topologicalKrullDim_eq
      rw [h]
      exact le_trans (Topology.IsInducing.topologicalKrullDim_le Topology.IsInducing.subtypeVal)
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := CE) Ω).le⟩
  let Pℂ := (standardProjectiveO1 N).1
  let PΩ : Scheme.{0} := pullback Pℂ.hom baseΩ
  let toP : CE ⟶ Pℂ.left := ιE ≫ FΩ.map ≫ pullback.fst V.hom baseΩ ≫ i.left
  have hiw : i.left ≫ Pℂ.hom = V.hom := Over.w i
  have htoP_comm : toP ≫ Pℂ.hom = (CE ↘ Spec (CommRingCat.of Ω)) ≫ baseΩ := by
    calc toP ≫ Pℂ.hom
        = ιE ≫ FΩ.map ≫ pullback.fst V.hom baseΩ ≫ (i.left ≫ Pℂ.hom) := by
          simp only [toP, Category.assoc]
      _ = ιE ≫ FΩ.map ≫ (pullback.fst V.hom baseΩ ≫ V.hom) := by rw [hiw]
      _ = ιE ≫ (FΩ.map ≫ pullback.snd V.hom baseΩ) ≫ baseΩ := by
          rw [pullback.condition, Category.assoc]
      _ = (CE ↘ Spec (CommRingCat.of Ω)) ≫ baseΩ := by
          rw [FΩ.w]; rfl
  let φ : CE ⟶ PΩ := pullback.lift toP (CE ↘ Spec (CommRingCat.of Ω)) htoP_comm
  let iΩ : pullback V.hom baseΩ ⟶ PΩ :=
    pullback.lift (pullback.fst V.hom baseΩ ≫ i.left) (pullback.snd V.hom baseΩ)
      (by rw [Category.assoc, hiw, pullback.condition])
  have hφ_fac : φ = ιE ≫ FΩ.map ≫ iΩ := by
    apply pullback.hom_ext
    · simp [φ, iΩ, toP]
    · simp only [φ, iΩ, Category.assoc, pullback.lift_snd]
      rw [FΩ.w]; rfl
  have hiΩ_pb : IsPullback (pullback.fst V.hom baseΩ) iΩ i.left (pullback.fst Pℂ.hom baseΩ) := by
    have hBig : IsPullback (pullback.fst V.hom baseΩ) (pullback.snd V.hom baseΩ) V.hom baseΩ :=
      IsPullback.of_hasPullback V.hom baseΩ
    have hBot : IsPullback (pullback.fst Pℂ.hom baseΩ) (pullback.snd Pℂ.hom baseΩ) Pℂ.hom baseΩ :=
      IsPullback.of_hasPullback Pℂ.hom baseΩ
    have hComm : pullback.fst V.hom baseΩ ≫ i.left = iΩ ≫ pullback.fst Pℂ.hom baseΩ :=
      (pullback.lift_fst _ _ _).symm
    have hSnd : iΩ ≫ pullback.snd Pℂ.hom baseΩ = pullback.snd V.hom baseΩ :=
      pullback.lift_snd _ _ _
    exact (IsPullback.paste_vert_iff hBot hComm).mp (by
      simpa only [hSnd, hiw] using hBig)
  have hiΩ_closed : IsClosedImmersion iΩ :=
    MorphismProperty.of_isPullback hiΩ_pb (inferInstance : IsClosedImmersion i.left)
  have hφ_nonconst : ¬ (Set.range φ).Subsingleton := by
    intro hsub
    apply hEnc
    rw [FΩ.isContractedComponent_iff]
    refine ⟨hEirr, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    obtain ⟨x', rfl⟩ := hRange.ge hx
    obtain ⟨y', rfl⟩ := hRange.ge hy
    have h1 : iΩ (FΩ.map (ιE x')) = iΩ (FΩ.map (ιE y')) := by
      have hxφ : φ x' = iΩ (FΩ.map (ιE x')) := by rw [hφ_fac]; rfl
      have hyφ : φ y' = iΩ (FΩ.map (ιE y')) := by rw [hφ_fac]; rfl
      rw [← hxφ, ← hyφ]
      exact hsub ⟨x', rfl⟩ ⟨y', rfl⟩
    exact hiΩ_closed.isClosedEmbedding.injective h1
  have : IsProper Pℂ.hom := by
    change IsProper (Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    rw [Proj.toSpecCoeff_def]
    exact inferInstanceAs (IsProper (AlgebraicGeometry.ProjectiveSpace.toSpec N ℂ))
  have hφ_proper : IsProper φ := by
    have : IsProper (φ ≫ pullback.snd Pℂ.hom baseΩ) := by
      rw [pullback.lift_snd]
      infer_instance
    exact IsProper.of_comp φ (pullback.snd Pℂ.hom baseΩ)
  have hgen_spec : ∀ x : CE, genericPoint CE ⤳ x := fun x =>
    (genericPoint_spec CE).specializes (Set.mem_univ x)
  have h_closed_of_ne_generic : ∀ x : CE, x ≠ genericPoint CE → IsClosed ({x} : Set CE) := by
    intro x hxne
    rw [← closure_eq_iff_isClosed]
    apply Set.Subset.antisymm _ subset_closure
    intro y hy
    by_contra hynx
    let c0 : TopologicalSpace.IrreducibleCloseds CE :=
      ⟨closure {y}, isIrreducible_singleton.closure, isClosed_closure⟩
    let c1 : TopologicalSpace.IrreducibleCloseds CE :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    let c2 : TopologicalSpace.IrreducibleCloseds CE :=
      ⟨Set.univ, IrreducibleSpace.isIrreducible_univ CE, isClosed_univ⟩
    have h01 : c0 < c1 := by
      refine lt_of_le_not_ge (closure_minimal (Set.singleton_subset_iff.mpr hy) isClosed_closure) ?_
      intro hge
      have hxy : x ∈ closure {y} := hge (subset_closure (Set.mem_singleton x))
      have hinsep : Inseparable y x :=
        (specializes_iff_mem_closure.mpr hxy).antisymm (specializes_iff_mem_closure.mpr hy)
      exact hynx (Set.mem_singleton_iff.mpr hinsep.eq)
    have h12 : c1 < c2 := by
      refine lt_of_le_not_ge (Set.subset_univ _) ?_
      intro hge
      have hgx : genericPoint CE ∈ closure {x} := hge (Set.mem_univ _)
      have hinsep : Inseparable x (genericPoint CE) :=
        (specializes_iff_mem_closure.mpr hgx).antisymm (hgen_spec x)
      exact hxne hinsep.eq
    let series : LTSeries (TopologicalSpace.IrreducibleCloseds CE) :=
      { length := 2
        toFun := ![c0, c1, c2]
        step := fun j => by fin_cases j <;> assumption }
    have hle : (2 : WithBot ℕ∞) ≤ topologicalKrullDim CE :=
      Order.LTSeries.length_le_krullDim series
    rw [hDimCE] at hle
    exact absurd hle (by decide)
  have hφ_lqf : LocallyQuasiFinite φ := by
    apply LocallyQuasiFinite.of_finite_preimage_singleton
    intro y
    by_cases hy : IsClosed ({y} : Set PΩ)
    · have hcl : IsClosed (φ ⁻¹' {y}) := hy.preimage φ.continuous
      have hne_univ : φ ⁻¹' {y} ≠ Set.univ := by
        intro heq
        apply hφ_nonconst
        rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
        have ha : a ∈ φ ⁻¹' {y} := by rw [heq]; trivial
        have hb : b ∈ φ ⁻¹' {y} := by rw [heq]; trivial
        rw [Set.mem_preimage, Set.mem_singleton_iff] at ha hb
        rw [ha, hb]
      have hgen_not : genericPoint CE ∉ φ ⁻¹' {y} := by
        intro hmem
        apply hne_univ
        apply Set.eq_univ_of_forall
        intro a
        exact (hgen_spec a).mem_closed hcl hmem
      have : IsNoetherian CE := Scheme.IsCurveOver.isNoetherian Ω CE
      have hcomp_fin : (irreducibleComponents (φ ⁻¹' {y})).Finite :=
        TopologicalSpace.NoetherianSpace.finite_irreducibleComponents
      have hsub_union : (Set.univ : Set (φ ⁻¹' {y})) =
          ⋃ Z ∈ irreducibleComponents (φ ⁻¹' {y}), Z := by
        ext a
        simp only [Set.mem_univ, Set.mem_iUnion, true_iff]
        exact ⟨irreducibleComponent a, irreducibleComponent_mem_irreducibleComponents a,
          mem_irreducibleComponent⟩
      have hsing : ∀ Z ∈ irreducibleComponents (φ ⁻¹' {y}), Z.Finite := by
        intro Z hZ
        have hZ_img_cl : IsClosed ((Subtype.val : (φ ⁻¹' {y}) → CE) '' Z) :=
          hcl.isClosedEmbedding_subtypeVal.isClosedMap Z
            (isClosed_of_mem_irreducibleComponents Z hZ)
        have hZ_img_irr : IsIrreducible ((Subtype.val : (φ ⁻¹' {y}) → CE) '' Z) :=
          hZ.1.image _ continuous_subtypeVal.continuousOn
        let w := hZ_img_irr.genericPoint
        have hw_spec : IsGenericPoint w ((Subtype.val : (φ ⁻¹' {y}) → CE) '' Z) :=
          hZ_img_irr.isGenericPoint_genericPoint hZ_img_cl
        have hw_mem : w ∈ (Subtype.val : (φ ⁻¹' {y}) → CE) '' Z := hw_spec.mem
        have hw_ne : w ≠ genericPoint CE := by
          intro hEq
          rcases hw_mem with ⟨⟨a, ha⟩, _, rfl⟩
          exact hgen_not (hEq ▸ ha)
        have hw_cl : IsClosed ({w} : Set CE) := h_closed_of_ne_generic w hw_ne
        have hZ_eq : (Subtype.val : (φ ⁻¹' {y}) → CE) '' Z = {w} := by
          rw [← hw_cl.closure_eq]
          exact hw_spec.symm
        have hZ_sub : Z.Subsingleton := by
          intro a ha b hb
          apply Subtype.ext
          have ha' : (a : CE) = w := Set.mem_singleton_iff.mp (hZ_eq ▸ ⟨a, ha, rfl⟩)
          have hb' : (b : CE) = w := Set.mem_singleton_iff.mp (hZ_eq ▸ ⟨b, hb, rfl⟩)
          rw [ha', hb']
        exact hZ_sub.finite
      have hfin_univ : (Set.univ : Set (φ ⁻¹' {y})).Finite := by
        rw [hsub_union]
        exact hcomp_fin.biUnion hsing
      exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp hfin_univ)
    · have hsub : φ ⁻¹' {y} ⊆ {genericPoint CE} := by
        intro x hx
        by_contra hxne
        have hxcl : IsClosed ({x} : Set CE) := h_closed_of_ne_generic x hxne
        have hycl : IsClosed ({y} : Set PΩ) := by
          have := φ.isClosedMap {x} hxcl
          rw [Set.image_singleton, Set.mem_singleton_iff.mp hx] at this
          exact this
        exact hy hycl
      exact (Set.finite_singleton (genericPoint CE)).subset hsub
  have : IsFinite φ := IsFinite.of_isProper_of_locallyQuasiFinite φ
  have : IsAffineHom toP := by
    have : toP = φ ≫ pullback.fst Pℂ.hom baseΩ := (pullback.lift_fst _ _ _).symm
    rw [this]
    have : IsAffineHom baseΩ := inferInstance
    have : IsAffineHom (pullback.fst Pℂ.hom baseΩ) :=
      MorphismProperty.of_isPullback (IsPullback.of_hasPullback Pℂ.hom baseΩ).flip
        (inferInstance : IsAffineHom baseΩ)
    infer_instance
  have hO1_ample : (TauCeti.AlgebraicGeometry.LineBundleClass.mk (standardProjectiveO1 N).2).IsAmple := by
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    have : CompactSpace (Proj 𝒜) :=
      (quasiCompact_iff_compactSpace Pℂ.hom).mp inferInstance
    have hcov : ⨆ k : Fin (N + 1), Proj.basicOpen 𝒜 (MvPolynomial.X k) = ⊤ := by
      apply top_unique
      intro x _
      by_contra hx
      have hX : ∀ k : Fin (N + 1), MvPolynomial.X k ∈ x.asHomogeneousIdeal := by
        intro k
        by_contra hnk
        exact hx (TopologicalSpace.Opens.mem_iSup.mpr ⟨k, hnk⟩)
      apply x.not_irrelevant_le
      intro p hp
      rw [p.as_sum]
      refine Ideal.sum_mem _ fun d hd => ?_
      have hdne : d ≠ 0 := by
        intro hd0
        subst hd0
        have h0 : GradedRing.proj 𝒜 0 p = 0 :=
          (HomogeneousIdeal.mem_irrelevant_iff 𝒜 p).mp hp
        have hc0 : p.coeff 0 = 0 := by
          have h0' : MvPolynomial.homogeneousComponent 0 p = 0 := by
            rw [← MvPolynomial.decomposition.decompose'_apply p 0]
            exact h0
          have := congrArg (fun q : MvPolynomial (Fin (N + 1)) ℂ => q.coeff 0) h0'
          simpa [MvPolynomial.coeff_homogeneousComponent] using this
        exact (MvPolynomial.mem_support_iff.mp hd) hc0
      obtain ⟨k, hk⟩ : ∃ k : Fin (N + 1), d k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hdne (Finsupp.ext hall)
      have hfac : MvPolynomial.monomial d (p.coeff d) =
          MvPolynomial.X k * MvPolynomial.monomial (d - Finsupp.single k 1) (p.coeff d) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
        refine congrArg (fun e => MvPolynomial.monomial e (p.coeff d)) ?_
        ext j
        by_cases hjk : j = k
        · subst hjk
          simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_eq_same]
          omega
        · simp [Ne.symm hjk]
      rw [hfac]
      exact Ideal.mul_mem_right _ _ (hX k)
    have hamp := AlgebraicGeometry.Proj.isAmple_twistingSheaf
      (𝒜 := 𝒜) (f := fun k : Fin (N + 1) => MvPolynomial.X k)
      (fun k => MvPolynomial.isHomogeneous_X ℂ k) hcov Nat.one_pos
    dsimp only [standardProjectiveO1]
    exact hamp
  let M : TauCeti.AlgebraicGeometry.InvertibleSheaf CE :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback toP).obj (standardProjectiveO1 N).2
  have hM_ample : (TauCeti.AlgebraicGeometry.LineBundleClass.mk M).IsAmple := by
    refine ⟨inferInstance, fun x => ?_⟩
    obtain ⟨m, hm, L, hL, sec, hx, hs⟩ := hO1_ample.exists_isAffineOpen_nonvanishingLocus (toP x)
    let L' : TauCeti.AlgebraicGeometry.InvertibleSheaf CE :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback toP).obj L
    have hL' : TauCeti.AlgebraicGeometry.LineBundleClass.mk L' =
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk M) ^ m := by
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk, hL,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_pow,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
    let sec' : Γ(L'.obj, ⊤) :=
      (((Scheme.Modules.pullbackPushforwardAdjunction toP).unit.app L.obj).app ⊤ sec)
    have hloc : L'.obj.nonvanishingLocus sec' = toP ⁻¹ᵁ L.obj.nonvanishingLocus sec :=
      le_antisymm (HodgeAtoms.nonvanishingLocus_pullback_unit_le toP L.obj sec)
        (HodgeAtoms.le_nonvanishingLocus_pullback_unit toP L.obj sec)
    exact ⟨m, hm, L', hL', sec', hloc ▸ hx, hloc ▸ hs.preimage toP⟩
  have hM_pos : 0 < M.eulerDegree Ω := by
    obtain ⟨x⟩ : Nonempty CE := inferInstance
    obtain ⟨m, hm, J, hJ, t, htx, _⟩ := hM_ample.exists_isAffineOpen_nonvanishingLocus x
    have ht : t ≠ 0 := by
      intro h0
      rw [h0, Scheme.Modules.nonvanishingLocus_zero] at htx
      exact htx
    have hJnonneg : 0 ≤ J.eulerDegree Ω :=
      TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_nonneg_of_ne_zero Ω J t ht
    have hpow : ∀ k : ℕ, TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree Ω
        ((TauCeti.AlgebraicGeometry.LineBundleClass.mk M) ^ k) =
        (k : ℤ) * TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree Ω
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk M) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mul_of_isIntegral, ih]
        push_cast; ring
    have hJdeg : J.eulerDegree Ω = (m : ℤ) * M.eulerDegree Ω := by
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk Ω J, hJ, hpow,
        TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk]
    have hge : 0 ≤ M.eulerDegree Ω := by
      have hm' : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm
      rw [hJdeg] at hJnonneg
      nlinarith
    by_contra hle0
    have hM0 : M.eulerDegree Ω = 0 := le_antisymm (le_of_not_gt hle0) hge
    have hJ0 : J.eulerDegree Ω = 0 := by rw [hJdeg, hM0, mul_zero]
    have hJ1 : TauCeti.AlgebraicGeometry.LineBundleClass.mk J = 1 :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_eq_zero_iff_of_ne_zero Ω J t ht).mp hJ0
    have hqa : CE.IsQuasiAffine :=
      HodgeAtoms.ample_torsion_quasi_affine CE
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk M) m hm hM_ample (hJ.symm.trans hJ1)
    let _ : Algebra Ω Γ(CE, ⊤) := (Scheme.Modules.baseRingToGlobalSections Ω CE).toAlgebra
    let _ : Module Ω (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (SheafOfModules.unit CE.ringCatSheaf) 0) :=
      Scheme.Modules.cohomologyBaseModule Ω CE (SheafOfModules.unit CE.ringCatSheaf) 0
    let e0 := Scheme.Modules.cohomologyZeroBaseLinearEquiv Ω CE (SheafOfModules.unit CE.ringCatSheaf)
    have : Module.Finite Ω (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (SheafOfModules.unit CE.ringCatSheaf) 0) :=
      Module.Finite.equiv (Scheme.Modules.trivialCohomologyBaseLinearEquiv Ω CE 0)
    let eΓ : TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
        (SheafOfModules.unit CE.ringCatSheaf) 0 ≃ₗ[Ω] Γ(CE, ⊤) :=
      { toFun := fun v => e0 v
        invFun := fun r => e0.symm r
        left_inv := fun v => e0.toEquiv.left_inv v
        right_inv := fun r => e0.toEquiv.right_inv r
        map_add' := fun u v => e0.map_add u v
        map_smul' := fun r v => e0.map_smul r v }
    have hFinΓ : Module.Finite Ω Γ(CE, ⊤) := Module.Finite.equiv eΓ
    have : IsArtinianRing Γ(CE, ⊤) := isArtinian_of_tower Ω (inferInstance : IsArtinian Ω Γ(CE, ⊤))
    have hdimΓ : topologicalKrullDim (Spec Γ(CE, ⊤)) ≤ 0 := by
      have hring : Ring.KrullDimLE 0 Γ(CE, ⊤) := inferInstance
      change topologicalKrullDim (PrimeSpectrum Γ(CE, ⊤)) ≤ 0
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
      exact hring.krullDim_le
    have hdimCE : topologicalKrullDim CE ≤ 0 :=
      (Topology.IsInducing.topologicalKrullDim_le hqa.toIsImmersion.isEmbedding.isInducing).trans hdimΓ
    rw [hDimCE] at hdimCE
    exact absurd hdimCE (by decide)
  have heq : FΩ.componentDegree Ω E
      (TauCeti.AlgebraicGeometry.LineBundleClass.pullback
        (pullback.fst V.hom baseΩ ≫ i.left)
        (TauCeti.AlgebraicGeometry.LineBundleClass.mk (standardProjectiveO1 N).2)) =
      M.eulerDegree Ω := by
    rw [TauCeti.AlgebraicGeometry.PrestableMap.componentDegree_def,
      TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_def,
      TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
      ← TauCeti.AlgebraicGeometry.LineBundleClass.eulerDegree_mk Ω M,
      ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
    congr 2
  omega

end HodgeAtoms
