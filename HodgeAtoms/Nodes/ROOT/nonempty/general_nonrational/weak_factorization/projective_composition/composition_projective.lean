module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_serre_generation_on_projective_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.relative_segre_embedding_for_projective_bundles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.projectiveBundleIsoRelativeProj_toBase
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.reduced_dimension_one_affine_section_basis.stacks_ampleness_step.ample_has_affine_section_basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.ample_pullback_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective.structure_sheaf_projective_bundle_is_iso.structure_sheaf_projective_bundle_projection_is_iso.affine_free_rank_one_projection_is_iso
import Hironaka.Scheme.ProjectiveBundle.Proper
import TauCeti.AlgebraicGeometry.Modules.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.RelativeProj.ClosedImmersion
import TauCeti.AlgebraicGeometry.RelativeProj.TwistingSheaf
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Ample
import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicTopology.SimplicialSet.Finite
import Mathlib.CategoryTheory.Monoidal.Ring
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import TauCeti.CategoryTheory.EquivalenceRelation
import TauCeti.CategoryTheory.Sites.CommRingCat
import TauCeti.CategoryTheory.Sites.Continuous

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective"]
theorem projective_bundle_comp_projective (Y S : Scheme.{u}) [AlgebraicGeometry.IsNoetherian S]
    (E : Y.Modules) (hE : E.IsQuasicoherent) (hEft : SheafOfModules.IsFiniteType.{u} E)
    (g : Y ⟶ S) [IsGrothendieckProjective g] :
    IsGrothendieckProjective (@Scheme.Modules.projectiveBundleπ Y E hE ≫ g) := by
  have : E.IsQuasicoherent := hE
  have : E.IsFiniteType := hEft
  obtain ⟨G, hG, hGft, j, hj, hjπ⟩ := (inferInstance : IsGrothendieckProjective g).exists_isClosedImmersion
  have : G.IsQuasicoherent := hG
  have : G.IsFiniteType := hGft
  have : IsClosedImmersion j := hj
  have hL_exists :
      ∃ L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y,
        ∀ U : S.Opens, AlgebraicGeometry.IsAffineOpen U →
          HodgeAtoms.HasAffineSectionBasis (g ⁻¹ᵁ U).toScheme
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (Scheme.Opens.ι (g ⁻¹ᵁ U))).obj L) := by
    let D : TauCeti.AlgebraicGeometry.QuasicoherentSheaf S := ⟨G, hG⟩
    let A := ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra S).obj D).obj
    let eG : G.projectiveBundle ≅ A.relativeProj :=
      HodgeAtoms.Stack.projectiveBundleIsoRelativeProj D
    let f : Y ⟶ A.relativeProj := j ≫ eG.hom
    have hf_closed : IsClosedImmersion f :=
      @IsClosedImmersion.comp _ _ _ j eG.hom hj inferInstance
    have hf_base : f ≫ A.relativeProjToBase = g := by
      dsimp only [f]
      rw [Category.assoc, HodgeAtoms.Stack.projectiveBundleIsoRelativeProj_toBase D, hjπ]
    have hA_proper : IsProper A.relativeProjToBase := by
      have hG_proper : IsProper G.projectiveBundleπ :=
        Scheme.Modules.isProper_projectiveBundleπ G
      have hA_eq : A.relativeProjToBase = eG.inv ≫ G.projectiveBundleπ := by
        rw [← HodgeAtoms.Stack.projectiveBundleIsoRelativeProj_toBase D, Iso.inv_hom_id_assoc]
      rw [hA_eq]
      infer_instance
    let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf A.relativeProj :=
      ⟨A.relativeProjTwistingSheaf 1,
        TauCeti.AlgebraicGeometry.isInvertible_relativeProjTwistingSheaf_gradedSymmetricAlgebra D 1⟩
    let L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f).obj O1
    refine ⟨L, fun U hU => ?_⟩
    apply HodgeAtoms.isAmple_hasAffineSectionBasis
    let V : S.AffineZariskiSite := ⟨U, hU⟩
    let cV : Proj (A.gradedSectionsGrading U) ⟶ A.relativeProj := A.relativeProjCover.f V
    have hcV_open : IsOpenImmersion cV := A.isOpenImmersion_relativeProjCover_f V
    have hcV_range : cV.opensRange = A.relativeProjToBase ⁻¹ᵁ U :=
      (A.relativeProjToBase_preimage V).symm
    have hchart_compact : CompactSpace (Proj (A.gradedSectionsGrading U)) := by
      have hpre_compact : IsCompact ((A.relativeProjToBase ⁻¹ᵁ U : Set A.relativeProj)) :=
        QuasiCompact.isCompact_preimage (f := A.relativeProjToBase) (U : Set S) U.isOpen hU.isCompact
      have hpre_cs : CompactSpace (A.relativeProjToBase ⁻¹ᵁ U).toScheme :=
        isCompact_iff_compactSpace.mp hpre_compact
      have heq_range : cV.opensRange.toScheme ≅ (A.relativeProjToBase ⁻¹ᵁ U).toScheme :=
        eqToIso (congrArg Scheme.Opens.toScheme hcV_range)
      have hhomeo : Proj (A.gradedSectionsGrading U) ≃ₜ (A.relativeProjToBase ⁻¹ᵁ U).toScheme :=
        TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (cV.isoOpensRange ≪≫ heq_range))
      exact hhomeo.symm.compactSpace
    have hcover_U :
        ⨆ s : A.gradedSectionsGrading U 1,
          Proj.basicOpen (A.gradedSectionsGrading U) (s : DirectSum ℕ fun n => Γ(A.X n, U)) = ⊤ :=
      Proj.iSup_basicOpen_eq_top_of_adjoin_eq_top _
        (CommMon.isGeneratedInDegreeOne_iff.mp
          (TauCeti.AlgebraicGeometry.isGeneratedInDegreeOne_gradedSymmetricAlgebra D) U hU)
    have hchart_ample :
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback cV
          (TauCeti.AlgebraicGeometry.LineBundleClass.mk O1)).IsAmple := by
      let O1_chart : TauCeti.AlgebraicGeometry.InvertibleSheaf (Proj (A.gradedSectionsGrading U)) :=
        ⟨Proj.twistingSheaf (A.gradedSectionsGrading U) (1 : ℕ),
          Proj.isInvertible_twistingSheaf_of_iSup_eq_top
            (fun s : A.gradedSectionsGrading U 1 => (s : DirectSum ℕ fun n => Γ(A.X n, U)))
            (fun s => s.property) hcover_U 1⟩
      have hO1_iso : ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback cV).obj O1).obj ≅
          O1_chart.obj :=
        ((Scheme.Modules.restrictFunctorIsoPullback cV).app O1.obj).symm ≪≫
          A.restrictRelativeProjTwistingSheafIso 1 V
      have hclass_eq :
          TauCeti.AlgebraicGeometry.LineBundleClass.pullback cV
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk O1) =
            TauCeti.AlgebraicGeometry.LineBundleClass.mk O1_chart := by
        rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
          TauCeti.AlgebraicGeometry.LineBundleClass.mk_eq_mk_iff]
        exact ⟨hO1_iso⟩
      rw [hclass_eq]
      exact Proj.isAmple_twistingSheaf
        (fun s : A.gradedSectionsGrading U 1 => (s : DirectSum ℕ fun n => Γ(A.X n, U)))
        (fun s => s.property) hcover_U Nat.one_pos
    have hf_range : Set.range ((g ⁻¹ᵁ U).ι ≫ f) ⊆ Set.range cV := by
      rintro _ ⟨x, rfl⟩
      have hx : f.base x.1 ∈ A.relativeProjToBase ⁻¹ᵁ U := by
        change A.relativeProjToBase.base (f.base x.1) ∈ U
        have : A.relativeProjToBase.base (f.base x.1) = g.base x.1 := by
          rw [← Scheme.Hom.comp_apply, hf_base]
        rw [this]
        exact x.2
      rw [← hcV_range] at hx
      exact hx
    let fU : (g ⁻¹ᵁ U).toScheme ⟶ Proj (A.gradedSectionsGrading U) :=
      IsOpenImmersion.lift cV ((g ⁻¹ᵁ U).ι ≫ f) hf_range
    have hfU_comp : fU ≫ cV = (g ⁻¹ᵁ U).ι ≫ f :=
      IsOpenImmersion.lift_fac cV ((g ⁻¹ᵁ U).ι ≫ f) hf_range
    have hfU_pb : IsPullback fU (g ⁻¹ᵁ U).ι cV f := by
      have hpre : f ⁻¹ᵁ cV.opensRange = g ⁻¹ᵁ U := by
        ext x
        simp only [hcV_range]
        change A.relativeProjToBase.base (f.base x) ∈ U ↔ g.base x ∈ U
        rw [← Scheme.Hom.comp_apply, hf_base]
      let ePre : (f ⁻¹ᵁ cV.opensRange).toScheme ≅ (g ⁻¹ᵁ U).toScheme :=
        { hom := Y.homOfLE hpre.le
          inv := Y.homOfLE hpre.ge
          hom_inv_id := by
            apply (cancel_mono (f ⁻¹ᵁ cV.opensRange).ι).mp
            simp
          inv_hom_id := by
            apply (cancel_mono (g ⁻¹ᵁ U).ι).mp
            simp }
      refine IsPullback.of_iso
        (isPullback_morphismRestrict f cV.opensRange)
        ePre cV.isoOpensRange.symm
        (Iso.refl _) (Iso.refl _)
        ?_ ?_ ?_ ?_
      · apply (cancel_mono cV).mp
        simp only [Iso.symm_hom, Category.assoc, cV.isoOpensRange_inv_comp, hfU_comp]
        have h1 : f ∣_ cV.opensRange ≫ cV.opensRange.ι = (f ⁻¹ᵁ cV.opensRange).ι ≫ f :=
          morphismRestrict_ι f cV.opensRange
        have h2 : ePre.hom ≫ (g ⁻¹ᵁ U).ι = (f ⁻¹ᵁ cV.opensRange).ι := by
          simp [ePre]
        rw [h1, ← h2, Category.assoc]
      · simp [ePre]
      · simp
      · simp
    have hfU_closed : IsClosedImmersion fU :=
      IsClosedImmersion.isStableUnderBaseChange.of_isPullback hfU_pb.flip hf_closed
    have : IsClosedImmersion fU := hfU_closed
    have hchart_ample' : HodgeAtoms.IsAmple _
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback cV).obj O1) := by
      rw [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk] at hchart_ample
      exact hchart_ample
    have hfinal_ample :
        (TauCeti.AlgebraicGeometry.LineBundleClass.pullback fU
          (TauCeti.AlgebraicGeometry.LineBundleClass.pullback cV
            (TauCeti.AlgebraicGeometry.LineBundleClass.mk O1))).IsAmple := by
      simp only [TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk]
      exact HodgeAtoms.amplePullbackClosedImmersion fU _ hchart_ample'
    have hclass_final :
        TauCeti.AlgebraicGeometry.LineBundleClass.mk
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g ⁻¹ᵁ U).ι).obj L) =
          TauCeti.AlgebraicGeometry.LineBundleClass.pullback fU
            (TauCeti.AlgebraicGeometry.LineBundleClass.pullback cV
              (TauCeti.AlgebraicGeometry.LineBundleClass.mk O1)) := by
      dsimp only [L]
      rw [← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        ← TauCeti.AlgebraicGeometry.LineBundleClass.pullback_mk,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
        TauCeti.AlgebraicGeometry.LineBundleClass.pullback_comp,
        hfU_comp]
    rw [hclass_final]
    exact hfinal_ample
  obtain ⟨L, hL⟩ := hL_exists
  obtain ⟨n₀, hn₀⟩ :=
    HodgeAtoms.relative_serre_generation_on_projective_morphism S Y g L hL E
  obtain ⟨K, hK⟩ :=
    TauCeti.AlgebraicGeometry.LineBundleClass.mk_surjective
      ((TauCeti.AlgebraicGeometry.LineBundleClass.mk L) ^ n₀)
  obtain ⟨F, hF, hFft, φ, hφ⟩ := hn₀ n₀ le_rfl K hK
  have : F.IsQuasicoherent := hF
  have : F.IsFiniteType := hFft
  have : Epi φ := hφ
  have : K.obj.IsQuasicoherent := inferInstance
  let EK : Y.Modules := E ⊗ K.obj
  have hEK : EK.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_tensorObj Y E K.obj
  -- On an affine trivializing open of K, the projection is the rank-one affine projection.
  have hKπ : IsIso K.obj.projectiveBundleπ := by
    change MorphismProperty.isomorphisms Scheme K.obj.projectiveBundleπ
    have hcover (x : Y) : ∃ U V : Y.Opens, IsAffineOpen U ∧ x ∈ U ∧
        U ≤ V ∧ Nonempty
          (SheafOfModules.free (R := Y.ringCatSheaf.over V) PUnit ≅ K.obj.over V) := by
      obtain ⟨V, e, hxV⟩ := K.obj.exists_mem_trivialization x
      obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hxV
      exact ⟨U, V, hU, hxU, hUV, ⟨e⟩⟩
    choose U V hU hxU hUV e using hcover
    refine IsZariskiLocalAtTarget.of_iSup_eq_top U
      (eq_top_iff.mpr fun x _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hxU x⟩) fun x => ?_
    let W : Y.affineOpens := ⟨U x, hU x⟩
    let D := projectiveBundleGluingData K.obj
    have hp := D.isPullback_natTrans_ι_toBase W
    have hr := isPullback_morphismRestrict K.obj.projectiveBundleπ (U x)
    have hchart : IsIso (D.natTrans.app W) := by
      change IsIso (affineProjectiveBundle.π Γ(Y, U x) Γ(K.obj, U x) ≫ (hU x).isoSpec.inv)
      let R := Γ(Y, U x)
      let M := Γ(K.obj, U x)
      let coord : M ≃ₗ[R] R :=
        K.obj.trivializationCoordinate (e x).some (homOfLE (hUV x))
      let m := affineProjectiveBundle.map (RingHom.id R) coord.symm.toLinearMap
        (by
          change Submodule.span R (Set.range coord.symm) = ⊤
          rw [Set.range_eq_univ.mpr coord.symm.surjective, Submodule.span_univ])
      let n := affineProjectiveBundle.map (RingHom.id R) coord.toLinearMap
        (by
          change Submodule.span R (Set.range coord) = ⊤
          rw [Set.range_eq_univ.mpr coord.surjective, Submodule.span_univ])
      have hm : IsIso m := by
        refine ⟨⟨n, ?_, ?_⟩⟩
        · dsimp only [m, n]
          rw [← affineProjectiveBundle.map_eq_comp (χ := RingHom.id R) rfl
            _ _ (LinearMap.id : M →ₗ[R] M) (fun x => (coord.symm_apply_apply x).symm)
            (hk' := by
              change Submodule.span R (Set.range (id : M → M)) = ⊤
              rw [Set.range_id, Submodule.span_univ])]
          exact affineProjectiveBundle.map_eq_id rfl _ (fun _ => rfl) _
        · dsimp only [m, n]
          rw [← affineProjectiveBundle.map_eq_comp (χ := RingHom.id R) rfl
            _ _ (LinearMap.id : R →ₗ[R] R) (fun x => (coord.apply_symm_apply x).symm)
            (hk' := by
              change Submodule.span R (Set.range (id : R → R)) = ⊤
              rw [Set.range_id, Submodule.span_univ])]
          exact affineProjectiveBundle.map_eq_id rfl _ (fun _ => rfl) _
      have hπ : m ≫ affineProjectiveBundle.π R R = affineProjectiveBundle.π R M := by
        dsimp only [m]
        rw [affineProjectiveBundle.map_π, show CommRingCat.ofHom (RingHom.id R) =
          𝟙 (CommRingCat.of R) from rfl, AlgebraicGeometry.Spec.map_id, Category.comp_id]
      have : IsIso (affineProjectiveBundle.π R R) := affine_free_rank_one_projection_is_iso R
      rw [← hπ]
      infer_instance
    exact (MorphismProperty.arrow_mk_iso_iff (MorphismProperty.isomorphisms Scheme)
      (Arrow.isoMk (hp.flip.isoIsPullback _ _ hr.flip) (Iso.refl _)
        ((hp.flip.isoIsPullback_hom_snd _ _ hr.flip).trans (Category.comp_id _).symm))).mp hchart
  -- Use Segre over Y with the projective bundle of K identified with Y.
  let p := pullback.fst E.projectiveBundleπ K.obj.projectiveBundleπ
  have : IsIso p := by
    dsimp only [p]
    infer_instance
  let twistImm := inv p ≫ (HodgeAtoms.relativeSegreEmbedding Y E K.obj).val
  have htwistClosed : IsClosedImmersion twistImm :=
    @IsClosedImmersion.comp _ _ _ (inv p) _
      inferInstance (HodgeAtoms.relativeSegreEmbedding_isClosedImmersion Y E K.obj)
  have htwistπ : twistImm ≫ EK.projectiveBundleπ = E.projectiveBundleπ := by
    dsimp only [twistImm]
    rw [Category.assoc, (HodgeAtoms.relativeSegreEmbedding Y E K.obj).2.2]
    change inv p ≫ p ≫ E.projectiveBundleπ = _
    rw [IsIso.inv_hom_id_assoc]
  let gF : Y.Modules := (Scheme.Modules.pullback g).obj F
  have hgF : gF.IsQuasicoherent := inferInstance
  have hφ_tens_exists : ∃ ψ : gF ⟶ EK, Epi ψ := by
    let eEK : (TauCeti.SheafOfModules.tensorProduct Y.sheaf E K.obj : Y.Modules) ≅ EK :=
      (TauCeti.SheafOfModules.tensorProductIso Y.sheaf E K.obj) ≪≫
        (SheafOfModules.tensorUnderlyingIso E K.obj).symm
    have heEK_epi : Epi eEK.hom :=
      ⟨fun _ _ h => (Iso.cancel_iso_hom_left eEK _ _).mp h⟩
    exact ⟨φ ≫ eEK.hom, @epi_comp Y.Modules _ _ _ _ φ hφ eEK.hom heEK_epi⟩
  obtain ⟨φ_tens, hφ_tens⟩ := hφ_tens_exists
  have hi₁_exists : ∃ i₁ : EK.projectiveBundle ⟶ gF.projectiveBundle,
      IsClosedImmersion i₁ ∧ i₁ ≫ gF.projectiveBundleπ = EK.projectiveBundleπ := by
    let qgF : TauCeti.AlgebraicGeometry.QuasicoherentSheaf Y := ⟨gF, hgF⟩
    let qEK : TauCeti.AlgebraicGeometry.QuasicoherentSheaf Y := ⟨EK, hEK⟩
    let ψ_qc : qgF ⟶ qEK := ObjectProperty.homMk φ_tens
    let ψ_alg : ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj qgF).obj ⟶
        ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj qEK).obj :=
      ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).map ψ_qc).hom
    have hψ_epi1 : Epi (ψ_alg.hom.hom 1) := by
      refine TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.epi_hom_hom_of_epi_degree_map
        ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).map ψ_qc) 1 ?_
      have hnat := (TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso Y).hom.naturality ψ_qc
      let isoF : ((TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.degree (X := Y) 1).obj
          ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj qgF)).obj ≅ gF :=
        (ObjectProperty.ι _).mapIso
          ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso Y).app qgF)
      let isoE : ((TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.degree (X := Y) 1).obj
          ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj qEK)).obj ≅ EK :=
        (ObjectProperty.ι _).mapIso
          ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso Y).app qEK)
      have hnat_hom :
          ((TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.degree (X := Y) 1).map
              ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).map ψ_qc)).hom ≫ isoE.hom =
            isoF.hom ≫ φ_tens :=
        congrArg (fun m => m.hom) hnat
      have heq :
          ((TauCeti.AlgebraicGeometry.GradedQuasicoherentAlgebra.degree (X := Y) 1).map
              ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).map ψ_qc)).hom =
            (isoF.hom ≫ φ_tens) ≫ isoE.inv := by
        rw [← hnat_hom, Category.assoc, isoE.hom_inv_id, Category.comp_id]
      rw [heq]
      have h1 : Epi isoF.hom := ⟨fun _ _ h => (Iso.cancel_iso_hom_left isoF _ _).mp h⟩
      have h2 : Epi isoE.inv := ⟨fun _ _ h => (Iso.cancel_iso_inv_left isoE _ _).mp h⟩
      have h3 : Epi (isoF.hom ≫ φ_tens) := @epi_comp Y.Modules _ _ _ _ isoF.hom h1 φ_tens hφ_tens
      exact @epi_comp Y.Modules _ _ _ _ (isoF.hom ≫ φ_tens) h3 isoE.inv h2
    have hgen : ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj qEK).obj.IsGeneratedInDegreeOne :=
      TauCeti.AlgebraicGeometry.isGeneratedInDegreeOne_gradedSymmetricAlgebra qEK
    let m_rel :=
      CommMon.relativeProjMap ψ_alg (CommMon.irrelevant_le_map_of_epi_one ψ_alg hgen)
    have hm_rel : IsClosedImmersion m_rel :=
      CommMon.isClosedImmersion_relativeProjMap_of_epi_one ψ_alg hgen
    let eE := HodgeAtoms.Stack.projectiveBundleIsoRelativeProj qEK
    let eF := HodgeAtoms.Stack.projectiveBundleIsoRelativeProj qgF
    refine ⟨eE.hom ≫ m_rel ≫ eF.inv, ?_, ?_⟩
    · have h1 : IsClosedImmersion (m_rel ≫ eF.inv) :=
        @IsClosedImmersion.comp _ _ _ m_rel eF.inv hm_rel inferInstance
      exact @IsClosedImmersion.comp _ _ _ eE.hom (m_rel ≫ eF.inv) inferInstance h1
    · calc
        (eE.hom ≫ m_rel ≫ eF.inv) ≫ gF.projectiveBundleπ
          = eE.hom ≫ m_rel ≫ (eF.inv ≫ gF.projectiveBundleπ) := by
              simp only [Category.assoc]
        _ = eE.hom ≫ (m_rel ≫ ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj qgF).obj.relativeProjToBase) := by
              have hFπ : eF.inv ≫ gF.projectiveBundleπ =
                  ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj qgF).obj.relativeProjToBase := by
                rw [← HodgeAtoms.Stack.projectiveBundleIsoRelativeProj_toBase qgF,
                  Iso.inv_hom_id_assoc]
              rw [hFπ]
        _ = eE.hom ≫ ((TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra Y).obj qEK).obj.relativeProjToBase := by
              rw [CommMon.relativeProjMap_relativeProjToBase]
        _ = EK.projectiveBundleπ :=
              HodgeAtoms.Stack.projectiveBundleIsoRelativeProj_toBase qEK
  obtain ⟨i₁, hi₁, hi₁π⟩ := hi₁_exists
  obtain ⟨hgF', eBC, heBC⟩ :=
    HodgeAtoms.projective_bundle_base_change g F gF (Iso.refl gF)
  have heBC' : eBC.hom ≫ pullback.snd F.projectiveBundleπ g = gF.projectiveBundleπ := heBC
  have hjPB_exists : ∃ jPB : pullback F.projectiveBundleπ g ⟶
      pullback F.projectiveBundleπ G.projectiveBundleπ,
      IsClosedImmersion jPB ∧
        jPB ≫ pullback.fst F.projectiveBundleπ G.projectiveBundleπ =
          pullback.fst F.projectiveBundleπ g := by
    let jPB : pullback F.projectiveBundleπ g ⟶
        pullback F.projectiveBundleπ G.projectiveBundleπ :=
      pullback.lift (pullback.fst F.projectiveBundleπ g)
        (pullback.snd F.projectiveBundleπ g ≫ j)
        (by rw [Category.assoc, hjπ, pullback.condition])
    have hcomp : jPB ≫ pullback.fst F.projectiveBundleπ G.projectiveBundleπ =
        pullback.fst F.projectiveBundleπ g := pullback.lift_fst _ _ _
    have hjPB_isPullback :
        IsPullback jPB (pullback.snd F.projectiveBundleπ g)
          (pullback.snd F.projectiveBundleπ G.projectiveBundleπ) j := by
      have houter : IsPullback (jPB ≫ pullback.fst F.projectiveBundleπ G.projectiveBundleπ)
          (pullback.snd F.projectiveBundleπ g) F.projectiveBundleπ (j ≫ G.projectiveBundleπ) := by
        rw [hcomp, hjπ]
        exact IsPullback.of_hasPullback F.projectiveBundleπ g
      exact IsPullback.of_right houter (pullback.lift_snd _ _ _)
        (IsPullback.of_hasPullback F.projectiveBundleπ G.projectiveBundleπ)
    exact ⟨jPB, IsClosedImmersion.isStableUnderBaseChange.of_isPullback hjPB_isPullback.flip hj, hcomp⟩
  obtain ⟨jPB, hjPB, hjPB_fst⟩ := hjPB_exists
  have hFG_qc : (F ⊗ G).IsQuasicoherent := Scheme.Modules.isQuasicoherent_tensorObj S F G
  have hFG_ft : SheafOfModules.IsFiniteType.{u} (F ⊗ G) :=
    Scheme.Modules.isFiniteType_tensorObj F G
  have hsegre_exists : ∃ segreMap : pullback F.projectiveBundleπ G.projectiveBundleπ ⟶
      (F ⊗ G).projectiveBundle,
      IsClosedImmersion segreMap ∧
        segreMap ≫ (F ⊗ G).projectiveBundleπ =
          pullback.fst F.projectiveBundleπ G.projectiveBundleπ ≫ F.projectiveBundleπ :=
    ⟨(HodgeAtoms.relativeSegreEmbedding S F G).val,
      HodgeAtoms.relativeSegreEmbedding_isClosedImmersion S F G,
      (HodgeAtoms.relativeSegreEmbedding S F G).2.2⟩
  obtain ⟨segreMap, hsegre, hsegreπ⟩ := hsegre_exists
  let emb : E.projectiveBundle ⟶ (F ⊗ G).projectiveBundle :=
    twistImm ≫ i₁ ≫ eBC.hom ≫ jPB ≫ segreMap
  have hemb : IsClosedImmersion emb := by
    have h1 : IsClosedImmersion (jPB ≫ segreMap) :=
      @IsClosedImmersion.comp _ _ _ jPB segreMap hjPB hsegre
    have h2 : IsClosedImmersion (eBC.hom ≫ jPB ≫ segreMap) :=
      @IsClosedImmersion.comp _ _ _ eBC.hom (jPB ≫ segreMap) inferInstance h1
    have h3 : IsClosedImmersion (i₁ ≫ eBC.hom ≫ jPB ≫ segreMap) :=
      @IsClosedImmersion.comp _ _ _ i₁ (eBC.hom ≫ jPB ≫ segreMap) hi₁ h2
    exact @IsClosedImmersion.comp _ _ _ twistImm (i₁ ≫ eBC.hom ≫ jPB ≫ segreMap)
      htwistClosed h3
  have hembπ : emb ≫ (F ⊗ G).projectiveBundleπ = @Scheme.Modules.projectiveBundleπ Y E hE ≫ g := by
    calc
      emb ≫ (F ⊗ G).projectiveBundleπ
        = twistImm ≫ i₁ ≫ eBC.hom ≫ jPB ≫ (segreMap ≫ (F ⊗ G).projectiveBundleπ) := by
            simp only [emb, Category.assoc]
      _ = twistImm ≫ i₁ ≫ eBC.hom ≫ (jPB ≫ pullback.fst F.projectiveBundleπ G.projectiveBundleπ) ≫
            F.projectiveBundleπ := by
            rw [hsegreπ]
            simp only [Category.assoc]
      _ = twistImm ≫ i₁ ≫ eBC.hom ≫ (pullback.fst F.projectiveBundleπ g ≫ F.projectiveBundleπ) := by
            rw [hjPB_fst]
      _ = twistImm ≫ i₁ ≫ (eBC.hom ≫ pullback.snd F.projectiveBundleπ g) ≫ g := by
            rw [pullback.condition]
            simp only [Category.assoc]
      _ = twistImm ≫ (i₁ ≫ gF.projectiveBundleπ) ≫ g := by
            rw [heBC']
            simp only [Category.assoc]
      _ = (twistImm ≫ EK.projectiveBundleπ) ≫ g := by
            rw [hi₁π]
            simp only [Category.assoc]
      _ = E.projectiveBundleπ ≫ g := by
            rw [htwistπ]
  exact ⟨F ⊗ G, hFG_qc, hFG_ft, emb, hemb, hembπ⟩

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective"]
theorem composition_projective (X Y S : Scheme.{u}) [AlgebraicGeometry.IsNoetherian S]
    (f : X ⟶ Y) (g : Y ⟶ S) [IsGrothendieckProjective f] [IsGrothendieckProjective g] :
    IsGrothendieckProjective (f ≫ g) := by
  obtain ⟨E, hE, hEft, i, hi, hf⟩ := (inferInstance : IsGrothendieckProjective f).exists_isClosedImmersion
  obtain ⟨F, hF, hFft, j, hj, hjπ⟩ :=
    (projective_bundle_comp_projective Y S E hE hEft g).exists_isClosedImmersion
  have hij : IsClosedImmersion (i ≫ j) :=
    @IsClosedImmersion.comp X E.projectiveBundle F.projectiveBundle i j hi hj
  exact ⟨F, hF, hFft, i ≫ j, hij, by
    calc
      i ≫ j ≫ F.projectiveBundleπ = i ≫ (j ≫ F.projectiveBundleπ) := by rfl
      _ = i ≫ (@Scheme.Modules.projectiveBundleπ Y E hE ≫ g) := by rw [hjπ]
      _ = f ≫ g := by
        calc
          i ≫ @Scheme.Modules.projectiveBundleπ Y E hE ≫ g =
              (i ≫ @Scheme.Modules.projectiveBundleπ Y E hE) ≫ g := by
                simp only [Category.assoc]
          _ = f ≫ g := congrArg (fun k => k ≫ g) hf
  ⟩
