module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
import HodgeAtoms.Nodes.def.stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.def.geometry.ample_embedding_forward.generating_sections_projective_map
import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.ResidueField
import TauCeti.AlgebraicGeometry.Curves.Degree.Pullback
import TauCeti.AlgebraicGeometry.Curves.Degree.Ample
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.DifferentialsAndValuative.AffineDifferentialOperators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.normalization_component_degree_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.projective_curve_pullback_o1_degree

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

namespace HodgeAtoms

/-- A very ample target sheaf has degree zero on a contracted component and positive degree on a
component that the map does not contract. -/
@[blueprint "very_ample_component_map_degree_dichotomy"]
theorem veryAmple_componentMap_degree_dichotomy
    {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (n : ℕ)
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (f : P.total ⟶ Y)
    (hf : f ≫ (Y ↘ Spec (.of K)) = P.toBase)
    (H : InvertibleSheaf Y) (hH : IsVeryAmple K Y H)
    (v : Set P.total) (hv : v ∈ irreducibleComponents P.total) :
    let F : PrestableMap (Y ↘ Spec (.of K)) n := ⟨P, f, hf⟩
    let g := P.total.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ P.toBase⟩
    let d_v := InvertibleSheaf.eulerDegree K
      ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
    (F.IsContractedComponent v ∧ d_v = 0) ∨
      (¬ F.IsContractedComponent v ∧ 1 ≤ d_v) := by
  classical
  dsimp only
  let η := hv.1.genericPoint
  let g := P.total.fromSpecResidueField η
  let ν := g.fromNormalization
  letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ P.toBase⟩
  obtain ⟨r, s, j, hjclosed, hjover, hchart⟩ := hH
  haveI : IsClosedImmersion j := hjclosed
  haveI : LocallyOfFiniteType (Y ↘ Spec (.of K)) := by
    rw [← hjover]
    infer_instance
  let F : PrestableMap (Y ↘ Spec (.of K)) n := ⟨P, f, hf⟩
  let E : TopologicalSpace.Closeds P.total :=
    ⟨v, isClosed_of_mem_irreducibleComponents v hv⟩
  have hηgen : IsGenericPoint η v :=
    hv.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents v hv)
  let C' : TopologicalSpace.Closeds P.total := TopologicalSpace.Closeds.closure {η}
  have hC'E : C' = E := TopologicalSpace.Closeds.ext hηgen
  let CE := (Scheme.IdealSheafData.vanishingIdeal C').subscheme
  let ιE : CE ⟶ P.total := (Scheme.IdealSheafData.vanishingIdeal C').subschemeι
  have hRange : Set.range ιE = v := by
    have h1 : Set.range ιE = (C' : Set P.total) := by
      rw [Scheme.IdealSheafData.range_subschemeι,
        Scheme.IdealSheafData.coe_support_vanishingIdeal]
    rw [hC'E] at h1
    exact h1
  have hIrrCE : IrreducibleSpace CE := by
    have hsub : IsIrreducible (Set.range ιE) := by
      rw [hRange]; exact hv.1
    have hEquiv : CE ≃ₜ Set.range ιE := ιE.isClosedEmbedding.isEmbedding.toHomeomorph
    have : IrreducibleSpace (Set.range ιE) := Subtype.irreducibleSpace hsub
    exact hEquiv.irreducibleSpace_iff.mpr inferInstance
  haveI : AlgebraicGeometry.IsIntegral CE := isIntegral_of_irreducibleSpace_of_isReduced CE
  have hProperCE : IsProper (CE ↘ Spec (.of K)) := by
    have hCEover : (CE ↘ Spec (.of K)) = ιE ≫ (P.total ↘ Spec (.of K)) := rfl
    rw [hCEover]
    infer_instance
  haveI : IsProper (CE ↘ Spec (.of K)) := hProperCE
  have hDimCE : topologicalKrullDim CE = 1 := by
    have hEquiv : CE ≃ₜ (v : Set P.total) :=
      ιE.isClosedEmbedding.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hRange)
    rw [hEquiv.isHomeomorph.topologicalKrullDim_eq]
    have hpure : TauCeti.IsPureDimensional 1 P.total :=
      ((TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field P.toBase).mp
        (TauCeti.AlgebraicGeometry.PureRelativeDimension.of_syntomicOfRelativeDimension
          P.toBase)).2
    exact TauCeti.isPureDimensional_iff.mp hpure v hv
  haveI : CE.IsCurveOver K := Scheme.isCurveOver_iff.mpr ⟨inferInstance, hProperCE, hDimCE⟩
  haveI : CompactSpace CE := QuasiCompact.compactSpace_of_compactSpace (CE ↘ Spec (.of K))
  haveI : RelativeDimensionLE 1 (CE ↘ Spec (.of K)) :=
    ⟨fun y => by
      have h := (Scheme.Hom.fiberHomeo (CE ↘ Spec (.of K)) y).isHomeomorph.topologicalKrullDim_eq
      rw [h]
      exact le_trans (Topology.IsInducing.topologicalKrullDim_le Topology.IsInducing.subtypeVal)
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := CE) K).le⟩
  have hcomp : InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
      = F.componentDegree K E (LineBundleClass.mk H) :=
    normalization_eulerDegree_eq_componentDegree P f hf H v hv
  have hpos : ¬ F.IsContractedComponent v →
      1 ≤ InvertibleSheaf.eulerDegree K ((InvertibleSheaf.pullback (ν ≫ f)).obj H) := by
    intro hc
    have hge : ∀ i : Fin (r + 1), (j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i))
        ≤ H.obj.nonvanishingLocus (s i) := by
      intro i
      obtain ⟨t, ht, -⟩ := hchart i
      have h := Scheme.Modules.nonvanishingLocus_map (M := H.obj) (U := ⊤)
        ((j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i)).leTop) (s i)
      rw [ht, Scheme.Modules.nonvanishingLocus_trivializationGenerator] at h
      exact inf_eq_left.mp h.symm
    have hcoverU : ∀ y : Y, ∃ a : Fin (r + 1),
        y ∈ j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X a) := by
      intro y
      have htop : (⨆ i, Proj.basicOpen _ (MvPolynomial.X i)) = ⊤ :=
        Proj.iSup_basicOpen_eq_top _ MvPolynomial.X
          (MvPolynomial.irrelevant_eq_span_X (Fin (r + 1)) K).le
      have hmem : j y ∈ ⨆ i, Proj.basicOpen _ (MvPolynomial.X i) := by
        rw [htop]
        exact TopologicalSpace.Opens.mem_top _
      obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
      exact ⟨a, (Scheme.Hom.mem_preimage j).mpr ha⟩
    have hlocus : ∀ i : Fin (r + 1), H.obj.nonvanishingLocus (s i)
        = j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i) := by
      intro i
      apply le_antisymm _ (hge i)
      intro x hx
      obtain ⟨a, ha⟩ := hcoverU x
      obtain ⟨ta, hta, hratioa⟩ := hchart a
      have he : (j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X a)) ≤
          H.obj.nonvanishingLocus
            (H.obj.presheaf.map
              (j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X a)).leTop.op (s a)) := by
        rw [hta, Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      have key := Scheme.Modules.basicOpen_eq_inf_nonvanishingLocus (M := H.obj)
        (U := ⊤) (V := j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X a))
        ((j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X a)).leTop) (s i) he (hratioa i).symm
      have hxmem := key.ge ⟨ha, hx⟩
      have hbasic : Y.basicOpen (j.app (Proj.basicOpen _ (MvPolynomial.X a))
            (Proj.awayToSection _ (MvPolynomial.X a)
              (HomogeneousLocalization.Away.mk _ (MvPolynomial.isHomogeneous_X K a) 1
                (MvPolynomial.X i) (by simpa using MvPolynomial.isHomogeneous_X K i))))
          = (j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X a))
            ⊓ (j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i)) := by
        rw [← Scheme.preimage_basicOpen]
        have hmk : (Proj.awayToSection _ (MvPolynomial.X a)
            (HomogeneousLocalization.Away.mk _ (MvPolynomial.isHomogeneous_X K a) 1
              (MvPolynomial.X i) (by simpa using MvPolynomial.isHomogeneous_X K i)))
            = Proj.awayToSection _ (MvPolynomial.X a)
            (HomogeneousLocalization.Away.mk _
              (MvPolynomial.X_mem_homogeneousSubmodule_one a) 1
              (MvPolynomial.X i) (MvPolynomial.X_mem_homogeneousSubmodule_one i)) := rfl
        rw [hmk, Proj.basicOpen_awayToSection_mk, Proj.basicOpen_mul]
        ext z
        simp [Scheme.Hom.mem_preimage]
      rw [hbasic] at hxmem
      exact hxmem.2
    have hcover : ∀ y : Y, ∃ i : Fin (r + 1), y ∈ H.obj.nonvanishingLocus (s i) :=
      fun y => by
        obtain ⟨a, ha⟩ := hcoverU y
        exact ⟨a, hge a ha⟩
    obtain ⟨j2, hj2over, ⟨e2⟩, hj2chart⟩ :=
      generatingSectionsProjectiveMap K Y H r (fun i => s i) hcover
    have hjj2 : j = j2 := by
      have htoSpec : ProjectiveSpace.toSpec r K = Proj.toSpecCoeff _ := by
        simp only [AlgebraicGeometry.ProjectiveSpace.toSpec, Proj.toSpecCoeff_def]
      have hbase : j ≫ Proj.toSpecCoeff _ = j2 ≫ Proj.toSpecCoeff _ := by
        have hj1 : j ≫ ProjectiveSpace.toSpec r K = Y ↘ Spec (.of K) := by
          simp only [AlgebraicGeometry.ProjectiveSpace.toSpec]
          exact hjover
        rw [← htoSpec, hj1, hj2over]
      have hf : ∀ i : Fin (r + 1), H.obj.nonvanishingLocus (s i)
          ≤ j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i) :=
        fun i => le_of_eq (hlocus i)
      have hg : ∀ i : Fin (r + 1), H.obj.nonvanishingLocus (s i)
          ≤ j2 ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i) :=
        fun i => le_of_eq (hj2chart i).1.symm
      have hratio_eq : ∀ i a : Fin (r + 1),
          j.appLE (Proj.basicOpen _ (MvPolynomial.X i)) (H.obj.nonvanishingLocus (s i)) (hf i)
              (Proj.awayToSection _ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i a))
            = j2.appLE (Proj.basicOpen _ (MvPolynomial.X i)) (H.obj.nonvanishingLocus (s i))
              (hg i)
              (Proj.awayToSection _ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i a)) := by
        intro i a
        obtain ⟨ti, hti, hratioi⟩ := hchart i
        have hinj : Function.Injective
            (fun x : Γ(Y, H.obj.nonvanishingLocus (s i)) =>
              x • H.obj.presheaf.map (H.obj.nonvanishingLocus (s i)).leTop.op (s i)) := by
          apply Scheme.Modules.injective_smul_of_le_nonvanishingLocus
          rw [Scheme.Modules.nonvanishingLocus_map]
          exact le_inf le_rfl le_rfl
        apply hinj
        have keyj : (j.appLE (Proj.basicOpen _ (MvPolynomial.X i))
              (H.obj.nonvanishingLocus (s i)) (hf i)
              (Proj.awayToSection _ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i a)))
            • H.obj.presheaf.map (H.obj.nonvanishingLocus (s i)).leTop.op (s i)
            = H.obj.presheaf.map (H.obj.nonvanishingLocus (s i)).leTop.op (s a) := by
          have hmap : ∀ x : Γ(H.obj, ⊤),
              H.obj.presheaf.map
                ((j ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i)).leTop.op ≫ (homOfLE (hf i)).op) x
              = H.obj.presheaf.map (H.obj.nonvanishingLocus (s i)).leTop.op x := by
            intro x
            congr 1
          have h := congrArg (H.obj.presheaf.map (homOfLE (hf i)).op) (hratioi a)
          simp only [Stacks.AlgebraicGeometry.AffineDiffOp.modules_presheaf_map_smul,
            ← Functor.map_comp_apply] at h
          rw [hmap, hmap] at h
          simpa only [Scheme.Hom.appLE, ConcreteCategory.comp_apply,
            TauCeti.MvPolynomial.awayXRatio_def] using h.symm
        have key2 : (j2.appLE (Proj.basicOpen _ (MvPolynomial.X i))
              (H.obj.nonvanishingLocus (s i)) (hg i)
              (Proj.awayToSection _ (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i a)))
            • H.obj.presheaf.map (H.obj.nonvanishingLocus (s i)).leTop.op (s i)
            = H.obj.presheaf.map (H.obj.nonvanishingLocus (s i)).leTop.op (s a) := by
          have hgW : H.obj.nonvanishingLocus (s i)
              ≤ j2 ⁻¹ᵁ ProjectiveSpace.U r K i :=
            le_of_eq (hj2chart i).1.symm
          have hmap2 : ∀ x : Γ(H.obj, ⊤),
              H.obj.presheaf.map
                ((j2 ⁻¹ᵁ ProjectiveSpace.U r K i).leTop.op ≫ (homOfLE hgW).op) x
              = H.obj.presheaf.map (H.obj.nonvanishingLocus (s i)).leTop.op x := by
            intro x
            congr 1
          have h := congrArg (H.obj.presheaf.map (homOfLE hgW).op) ((hj2chart i).2 a)
          simp only [Stacks.AlgebraicGeometry.AffineDiffOp.modules_presheaf_map_smul,
            ← Functor.map_comp_apply, AlgebraicGeometry.ProjectiveSpace.xDiv,
            MvPolynomial.awayXDiv] at h
          rw [hmap2, hmap2] at h
          simp only [Scheme.Hom.appLE, ConcreteCategory.comp_apply,
            TauCeti.MvPolynomial.awayXRatio_def, AlgebraicGeometry.ProjectiveSpace.U] at h ⊢
          convert h.symm using 1
        exact keyj.trans key2.symm
      have hV : ⨆ i, H.obj.nonvanishingLocus (s i) = ⊤ := by
        apply eq_top_iff.mpr
        intro y _
        obtain ⟨i, hi⟩ := hcover y
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
      refine (Y.openCoverOfIsOpenCover _ (TopologicalSpace.IsOpenCover.mk hV)).hom_ext j j2
        fun index => ?_
      let i : Fin (r + 1) := index
      let rr (k : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K))
          (hk : H.obj.nonvanishingLocus (s i) ≤ k ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i)) :
          CommRingCat.of (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) (MvPolynomial.X i))
            ⟶ Γ(Y, H.obj.nonvanishingLocus (s i)) :=
        Proj.awayToSection _ (MvPolynomial.X i) ≫ k.appLE _ _ hk
      have hr (k : Y ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K))
          (hk : H.obj.nonvanishingLocus (s i) ≤ k ⁻¹ᵁ Proj.basicOpen _ (MvPolynomial.X i)) :
          (H.obj.nonvanishingLocus (s i)).toSpecΓ ≫ Spec.map (rr k hk)
            ≫ Proj.awayι _ (MvPolynomial.X i) (MvPolynomial.X_mem_homogeneousSubmodule i)
              one_pos
            = (H.obj.nonvanishingLocus (s i)).ι ≫ k :=
        Proj.toSpecΓ_SpecMap_awayToSection_appLE_awayι k
          (MvPolynomial.X_mem_homogeneousSubmodule i) one_pos hk
      let c : CommRingCat.of K ⟶ .of (HomogeneousLocalization.Away
          (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) (MvPolynomial.X i)) :=
        CommRingCat.ofHom (algebraMap K _)
      have ha : Proj.awayι _ (MvPolynomial.X i) (MvPolynomial.X_mem_homogeneousSubmodule i)
            one_pos ≫ Proj.toSpecCoeff _ = Spec.map c :=
        Proj.awayι_toSpecCoeff _ (MvPolynomial.X_mem_homogeneousSubmodule i) one_pos
      have hc : c ≫ rr j (hf i) = c ≫ rr j2 (hg i) := by
        have htopiso : IsIso (H.obj.nonvanishingLocus (s i)).toSpecΓ.appTop := by
          rw [Scheme.Opens.toSpecΓ_appTop]
          infer_instance
        refine Spec.map_injective
          ((H.obj.nonvanishingLocus (s i)).toSpecΓ.eq_of_comp_eq_of_mono_appTop ?_)
        simp only [Spec.map_comp, ← ha, reassoc_of% (hr j (hf i)), reassoc_of% (hr j2 (hg i)),
          hbase]
      let : Algebra K Γ(Y, H.obj.nonvanishingLocus (s i)) := (c ≫ rr j (hf i)).hom.toAlgebra
      let f' : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
            (MvPolynomial.X i) →ₐ[K] Γ(Y, H.obj.nonvanishingLocus (s i)) :=
        { toRingHom := (rr j (hf i)).hom, commutes' := fun _ => rfl }
      let g' : HomogeneousLocalization.Away (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
            (MvPolynomial.X i) →ₐ[K] Γ(Y, H.obj.nonvanishingLocus (s i)) :=
        { toRingHom := (rr j2 (hg i)).hom, commutes' := fun x =>
            (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hc) x).symm }
      have hratio' (a : Fin (r + 1)) : f' (TauCeti.MvPolynomial.awayXRatio i a)
          = g' (TauCeti.MvPolynomial.awayXRatio i a) := by
        rw [AlgHom.coe_mk, AlgHom.coe_mk, CommRingCat.comp_apply, CommRingCat.comp_apply]
        exact hratio_eq i a
      have he : f' = g' := AlgHom.ext_of_adjoin_eq_top
        (TauCeti.MvPolynomial.adjoin_range_awayXRatio i) (Set.eqOn_range.mpr (funext hratio'))
      have he' : rr j (hf i) = rr j2 (hg i) :=
        CommRingCat.hom_ext (congrArg AlgHom.toRingHom he)
      exact (hr j (hf i)).symm.trans (he' ▸ hr j2 (hg i))
    let O1 : InvertibleSheaf (Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)) :=
      ⟨Proj.twistingSheaf _ 1, by
        have hcoverU : (⨆ i : ULift (Fin (r + 1)),
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K)
              (MvPolynomial.X i.down)) = ⊤ := by
          rw [iSup_ulift]
          exact Proj.iSup_basicOpen_eq_top
            (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) MvPolynomial.X
            (MvPolynomial.irrelevant_eq_span_X (Fin (r + 1)) K).le
        exact Proj.isInvertible_twistingSheaf_of_iSup_eq_top
          (fun i : ULift (Fin (r + 1)) =>
            (MvPolynomial.X i.down : MvPolynomial (Fin (r + 1)) K))
          (fun i => MvPolynomial.X_mem_homogeneousSubmodule_one i.down)
          hcoverU 1⟩
    have hO1obj : O1.obj = Proj.twistingSheaf _ 1 := rfl
    have eJ : (InvertibleSheaf.pullback j).obj O1 ≅ H := by
      have emod : ((InvertibleSheaf.pullback j).obj O1).obj ≅ H.obj := by
        rw [InvertibleSheaf.pullback_obj_obj, hO1obj, hjj2]
        exact e2.symm
      exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Y).ι.preimageIso emod
    let pN : Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) ⟶ Spec (.of K) :=
      Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom
        (algebraMap K ((MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) 0)))
    have hcomm : ((ιE ≫ f) ≫ j) ≫ pN = (CE ↘ Spec (.of K)) ≫ 𝟙 (Spec (.of K)) := by
      have hjp : j ≫ pN = Y ↘ Spec (.of K) := hjover
      calc ((ιE ≫ f) ≫ j) ≫ pN = (ιE ≫ f) ≫ (j ≫ pN) := by rw [Category.assoc]
        _ = (ιE ≫ f) ≫ (Y ↘ Spec (.of K)) := by rw [hjp]
        _ = ιE ≫ (f ≫ (Y ↘ Spec (.of K))) := by rw [Category.assoc]
        _ = ιE ≫ P.toBase := by rw [hf]
        _ = (CE ↘ Spec (.of K)) ≫ 𝟙 (Spec (.of K)) := by
            rw [Category.comp_id]
            rfl
    have hproj := projective_curve_pullback_o1_degree (𝟙 (Spec (.of K))) r CE pN
      ((ιE ≫ f) ≫ j) hcomm O1 rfl
    have hnc : ¬ (Set.range (CategoryTheory.Limits.pullback.lift ((ιE ≫ f) ≫ j)
        (CE ↘ Spec (.of K)) hcomm)).Subsingleton := by
      intro hsub
      apply hc
      refine (PrestableMap.isContractedComponent_iff F).mpr ⟨hv, ?_⟩
      have hφeq : ∀ x y : CE, ((ιE ≫ f) ≫ j) x = ((ιE ≫ f) ≫ j) y := by
        intro x y
        have h1 : ∀ z : CE, ((ιE ≫ f) ≫ j) z
            = CategoryTheory.Limits.pullback.fst pN (𝟙 (Spec (.of K)))
              (CategoryTheory.Limits.pullback.lift ((ιE ≫ f) ≫ j) (CE ↘ Spec (.of K)) hcomm z) := by
          intro z
          have hl := congrFun (congrArg
            (fun k : CE ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) K) => ⇑k)
            (CategoryTheory.Limits.pullback.lift_fst ((ιE ≫ f) ≫ j) (CE ↘ Spec (.of K)) hcomm)) z
          simpa only [Scheme.Hom.comp_apply] using hl.symm
        rw [h1 x, h1 y, hsub (Set.mem_range_self x) (Set.mem_range_self y)]
      have hinj : Function.Injective (⇑j) :=
        hjclosed.isClosedEmbedding.isEmbedding.injective
      have hfEeq : ∀ x y : CE, (ιE ≫ f) x = (ιE ≫ f) y := by
        intro x y
        apply hinj
        simpa only [Scheme.Hom.comp_apply] using hφeq x y
      intro a ha b hb
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      rw [← hRange] at hx hy
      obtain ⟨x', rfl⟩ := hx
      obtain ⟨y', rfl⟩ := hy
      simpa only [Scheme.Hom.comp_apply] using hfEeq x' y'
    have hdeg1 : 1 ≤ ((InvertibleSheaf.pullback ((ιE ≫ f) ≫ j)).obj O1).eulerDegree K :=
      hproj.2 hnc
    have heq : ((InvertibleSheaf.pullback ((ιE ≫ f) ≫ j)).obj O1).eulerDegree K
        = F.componentDegree K E (LineBundleClass.mk H) := by
      have ephi : (InvertibleSheaf.pullback ((ιE ≫ f) ≫ j)).obj O1
          ≅ (InvertibleSheaf.pullback (ιE ≫ f)).obj H :=
        ((InvertibleSheaf.pullbackComp (ιE ≫ f) j).app O1).symm.trans
          ((InvertibleSheaf.pullback (ιE ≫ f)).mapIso eJ)
      have hcomp2 : F.componentDegree K C' (LineBundleClass.mk H)
          = ((InvertibleSheaf.pullback (ιE ≫ f)).obj H).eulerDegree K := by
        have hFmap : F.map = f := rfl
        rw [PrestableMap.componentDegree_def, LineBundleClass.intersectionNumber_def, hFmap,
          LineBundleClass.pullback_mk, LineBundleClass.eulerDegree_mk]
      have hcomp2E : F.componentDegree K E (LineBundleClass.mk H)
          = ((InvertibleSheaf.pullback (ιE ≫ f)).obj H).eulerDegree K := by
        have hEq : F.componentDegree K E (LineBundleClass.mk H)
            = F.componentDegree K C' (LineBundleClass.mk H) := by rw [hC'E]
        rw [hEq, hcomp2]
      rw [InvertibleSheaf.eulerDegree_congr K
        ((TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible CE).ι.mapIso ephi), hcomp2E]
    rw [hcomp, ← heq]
    exact hdeg1
  by_cases hc : F.IsContractedComponent v
  · refine Or.inl ⟨hc, ?_⟩
    rw [hcomp]
    exact PrestableMap.IsContractedComponent.componentDegree_eq_zero (F := F) K hc
      (LineBundleClass.mk H)
  · exact Or.inr ⟨hc, hpos hc⟩

end HodgeAtoms
