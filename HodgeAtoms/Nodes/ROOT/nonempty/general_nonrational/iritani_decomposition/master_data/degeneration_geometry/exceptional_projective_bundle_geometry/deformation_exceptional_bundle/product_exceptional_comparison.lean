module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle
public import Hironaka.Scheme.BlowUp.Transform.StrictTransform
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.ProjectiveBundle.Affine.Map
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import TauCeti.CategoryTheory.Sites.CommRingCat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.boundary_map_cartier_global_dual_biprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.center_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.strict_transform_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.exceptional_bundle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.conormal_sheaf_ideal_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso_api2.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection.smooth_pair_etale_coordinates.smooth_closed_pair_regular_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.smooth_zero_locus_regular_section.dimension_drop
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineSpaceSmooth
import Hironaka.Scheme.Modules.IdealSheafFinite
import StacksFrontier.AlgebraicGeometry.Properties.Specialization
import TauCeti.RingTheory.Regular.RegularSequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.product_exceptional_comparison_module_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.product_exceptional_comparison_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.canonical_projective_basechange

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- Product exceptional comparison for the deformation to the normal cone.

Given the centre identification `eZ : K.subscheme ≅ I.subscheme` over `X` and the canonical
boundary closed immersion `j : P(F) ⟶ P(G)` over `Z` with its affine chart description, the
exceptional divisor `E = K.exceptionalDivisor` of the large blow-up is isomorphic to `P(G)`
over `eZ`, and the kernel of `j` is the inverse image of the strict transform `S` of the zero
slice along the inclusion of `E` transported through that isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.product_exceptional_comparison"]
theorem HodgeAtoms.deformation_exceptional_bundle_product_exceptional_comparison
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (fX : X ⟶ Spec (.of ℂ))
    (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral I.subscheme]
    [Smooth fX] [IsProjective fX] [Smooth fZ]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (zero : Spec (.of ℂ) ⟶ ProjectiveSpace (Fin 2) (Spec (.of ℂ)))
    [IsClosedImmersion zero]
    (hzero : zero ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) = 𝟙 _) :
    let p := ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
    let slice : X ⟶ pullback fX p :=
      pullback.lift (𝟙 X) (fX ≫ zero) (by
        change 𝟙 X ≫ fX = (fX ≫ zero) ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
        rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    let J := slice.ker
    let K := I.comap (pullback.fst fX p) ⊔ J
    let N : Scheme.Modules _ := SheafOfModules.dual (Scheme.Hom.conormal I.subschemeι).obj
    let O := 𝟙_ I.subscheme.Modules
    let F : Scheme.Modules _ := SheafOfModules.dual N
    let G : Scheme.Modules _ := SheafOfModules.dual (N ⊞ O)
    ∀ (hF : F.IsQuasicoherent) (hG : G.IsQuasicoherent),
      letI := hF
      letI := hG
      ∀ (eZ : K.subscheme ≅ I.subscheme),
        eZ.hom ≫ I.subschemeι = K.subschemeι ≫ pullback.fst fX p →
      ∀ (j : F.projectiveBundle ⟶ G.projectiveBundle),
        IsClosedImmersion j →
        j ≫ G.projectiveBundleπ = F.projectiveBundleπ →
        (∀ U : I.subscheme.affineOpens,
          let q := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O)).app O
          let qU : Γ(G, U.1) →ₗ[Γ(I.subscheme, U.1)] Γ(F, U.1) :=
            (q.val.app (Opposite.op U.1)).hom
          ∃ hq : Submodule.span Γ(I.subscheme, U) (Set.range qU) = ⊤,
            colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
              affineProjectiveBundle.map (RingHom.id Γ(I.subscheme, U)) qU hq ≫
                colimit.ι (projectiveBundleGluingData G).functor U) →
        ∃ eHat : K.exceptionalDivisor.subscheme ≅ G.projectiveBundle,
          eHat.hom ≫ G.projectiveBundleπ =
            (K.comapIso K.blowUpπ).hom ≫ pullback.snd K.blowUpπ K.subschemeι ≫ eZ.hom ∧
          j.ker = (J.strictTransform K).comap
            (eHat.inv ≫ K.exceptionalDivisor.subschemeι) := by
  extract_lets p slice J K N O F G
  intro hF hG eZ heZ j hj hπ haffine
  letI := hF
  letI := hG
  have hKfY : K.subschemeι ≫ (pullback.fst fX p ≫ fX) = eZ.hom ≫ fZ := by
    calc K.subschemeι ≫ (pullback.fst fX p ≫ fX)
        = (K.subschemeι ≫ pullback.fst fX p) ≫ fX :=
          (Category.assoc _ _ _).symm
      _ = (eZ.hom ≫ I.subschemeι) ≫ fX := by rw [heZ]
      _ = eZ.hom ≫ fZ := by rw [Category.assoc, hcompat]
  haveI : SmoothOfRelativeDimension 1 p :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  haveI : SmoothOfRelativeDimension 1 (pullback.fst fX p) := inferInstance
  haveI : Smooth (pullback.fst fX p) := SmoothOfRelativeDimension.smooth 1 _
  haveI : Smooth (pullback.fst fX p ≫ fX) := inferInstance
  haveI : IsIso eZ.hom := ⟨eZ.inv, eZ.hom_inv_id, eZ.inv_hom_id⟩
  haveI : Smooth (K.subschemeι ≫ (pullback.fst fX p ≫ fX)) := by
    rw [hKfY]; infer_instance
  haveI : QuasiCompact (pullback.fst fX p ≫ fX) := inferInstance
  haveI : QuasiCompact fZ := by rw [← hcompat]; infer_instance
  haveI : QuasiCompact (K.subschemeι ≫ (pullback.fst fX p ≫ fX)) := by
    rw [hKfY]; infer_instance
  obtain ⟨dX, hdX⟩ := Smooth.exists_smoothOfRelativeDimension fX
  obtain ⟨dZ, hdZ⟩ := Smooth.exists_smoothOfRelativeDimension fZ
  have hdrel : dX = dZ + r := by
    obtain ⟨z0⟩ := (inferInstance : Nonempty I.subscheme)
    obtain ⟨m, hm1, hm2⟩ := hcodim z0
    haveI : SmoothOfRelativeDimension dZ (I.subschemeι ≫ fX) := by
      rw [hcompat]; exact hdZ
    set x : X := I.subschemeι z0 with hxdef
    letI := fX.stalkAlgebra x
    letI := (I.subschemeι ≫ fX).stalkAlgebra z0
    have hcomp := Scheme.Hom.stalkMap_comp_algebraMap_stalkAlgebra fX I.subschemeι z0
    let ψ : IsLocalRing.ResidueField (X.presheaf.stalk x) →ₐ[ℂ]
        IsLocalRing.ResidueField (I.subscheme.presheaf.stalk z0) :=
      AlgHom.mk' (IsLocalRing.ResidueField.map (I.subschemeι.stalkMap z0).hom) fun c y => by
        rw [Algebra.smul_def, Algebra.smul_def, map_mul]
        congr 1
        have hinner :
            (I.subschemeι.stalkMap z0).hom (algebraMap ℂ (X.presheaf.stalk x) c) =
              algebraMap ℂ (I.subscheme.presheaf.stalk z0) c := by
          simpa [x, RingHom.comp_apply] using RingHom.congr_fun hcomp c
        rw [IsScalarTower.algebraMap_apply ℂ (X.presheaf.stalk x)
            (IsLocalRing.ResidueField (X.presheaf.stalk x)) c,
          IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.ResidueField.map_residue,
          hinner,
          IsScalarTower.algebraMap_apply ℂ (I.subscheme.presheaf.stalk z0)
            (IsLocalRing.ResidueField (I.subscheme.presheaf.stalk z0)) c,
          IsLocalRing.ResidueField.algebraMap_eq]
    have hbij : Function.Bijective ψ := by
      refine ⟨RingHom.injective _, ?_⟩
      intro y
      obtain ⟨r', rfl⟩ := IsLocalRing.residue_surjective
        (R := I.subscheme.presheaf.stalk z0) y
      obtain ⟨s, hs⟩ := I.subschemeι.stalkMap_surjective z0 r'
      refine ⟨IsLocalRing.residue (X.presheaf.stalk x) s, ?_⟩
      rw [show ψ = AlgHom.mk' (IsLocalRing.ResidueField.map
          (I.subschemeι.stalkMap z0).hom) _ from rfl,
        AlgHom.coe_mk', IsLocalRing.ResidueField.map_residue]
      exact congrArg (IsLocalRing.residue (I.subscheme.presheaf.stalk z0)) hs
    let eRes : IsLocalRing.ResidueField (X.presheaf.stalk x) ≃ₐ[ℂ]
        IsLocalRing.ResidueField (I.subscheme.presheaf.stalk z0) :=
      AlgEquiv.ofBijective ψ hbij
    have ht : Algebra.trdeg ℂ (IsLocalRing.ResidueField (X.presheaf.stalk x)) =
        Algebra.trdeg ℂ (IsLocalRing.ResidueField (I.subscheme.presheaf.stalk z0)) :=
      eRes.trdeg_eq
    have hX := Scheme.ringKrullDim_stalk_add_trdeg_residueField_of_smoothOfRelativeDimension
      fX dX x
    have hZ := Scheme.ringKrullDim_stalk_add_trdeg_residueField_of_smoothOfRelativeDimension
      (I.subschemeι ≫ fX) dZ z0
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, ← hm2] at hX
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, ← hm1] at hZ
    rw [ht] at hX
    -- Both equations now read `↑(m + r) + t = ↑dX` and `↑m + t = ↑dZ` in `WithBot ℕ∞`.
    have htfin : Cardinal.toENat
        (Algebra.trdeg ℂ (IsLocalRing.ResidueField (I.subscheme.presheaf.stalk z0))) ≠ ⊤ := by
      intro htop
      rw [htop] at hZ
      simp at hZ
      have h2 : ((⊤ : ℕ∞) : WithBot ℕ∞) = (((dZ : ℕ∞)) : WithBot ℕ∞) := hZ
      exact ENat.natCast_ne_top dZ (WithBot.coe_injective h2).symm
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htfin
    rw [← hn] at hX hZ
    rw [WithBot.coe_natCast, WithBot.coe_natCast, ← Nat.cast_add] at hZ
    have hXZ : m + n = dZ := by exact_mod_cast hZ
    rw [WithBot.coe_natCast, WithBot.coe_natCast, ← Nat.cast_add] at hX
    have hXX : m + r + n = dX := by exact_mod_cast hX
    omega
  haveI : SmoothOfRelativeDimension (1 + dX) (pullback.fst fX p ≫ fX) := inferInstance
  haveI : SmoothOfRelativeDimension (1 + dX - (r + 1))
      (K.subschemeι ≫ (pullback.fst fX p ≫ fX)) := by
    have h1 : 1 + dX - (r + 1) = dZ := by omega
    rw [h1, hKfY]
    haveI := hdZ
    haveI : Etale eZ.hom := inferInstance
    exact Stacks.AlgebraicGeometry.SmoothOfRelativeDimension.etale_comp dZ eZ.hom fZ
  haveI : IsLocallyNoetherian (pullback fX p) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst fX p ≫ fX)
  have hcodimK : ∀ w : K.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight w ∧
      ((m + (r + 1) : ℕ) : ℕ∞) = Order.coheight (K.subschemeι w) := by
    intro w
    have hdim := HodgeAtoms.ringKrullDim_stalk_add_of_smooth_closedImmersion
      (1 + dX) (r + 1) (by omega) K.subschemeι (pullback.fst fX p ≫ fX) w
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight,
      AlgebraicGeometry.ringKrullDim_stalk_eq_coheight] at hdim
    have hfinY := Stacks.AlgebraicGeometry.coheight_lt_top_of_isLocallyNoetherian
      (pullback fX p) (K.subschemeι w)
    obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp
      (fun htop : Order.coheight w = ⊤ => by
      rw [htop] at hdim
      simp at hdim
      exact hfinY.ne hdim.symm)
    rw [← hm] at hdim
    rw [WithBot.coe_natCast, ← Nat.cast_add, ← WithBot.coe_natCast] at hdim
    exact ⟨m, hm, WithBot.coe_eq_coe.mp hdim⟩
  have hregK : HodgeAtoms.IsRegularClosedImmersion K.subschemeι := by
    refine ⟨inferInstance, fun w => ?_⟩
    obtain ⟨U, hU, hmem, s, hseq, hspan⟩ :=
      smooth_closed_pair_regular_immersion (pullback fX p) K.subscheme
        K.subschemeι (r + 1) (pullback.fst fX p ≫ fX)
        (K.subschemeι ≫ (pullback.fst fX p ≫ fX)) rfl hcodimK w
    refine ⟨⟨U, hU⟩, hmem, List.ofFn s, hseq, ?_⟩
    exact (Ideal.ofList_ofFn s).trans hspan
  haveI : K.toModules.IsQuasicoherent := by
    obtain ⟨σ, -⟩ := K.isFinitePresentation_toModules.exists_quasicoherentData
    exact σ.isQuasicoherent
  have hcmpK : ∀ U : (pullback fX p).affineOpens,
      HodgeAtoms.ConormalComparisonIso (K.ideal U) := by
    intro U
    have h := HodgeAtoms.regular_immersion_conormal_algebra
      (K.subschemeι ≫ (pullback.fst fX p ≫ fX)) (pullback.fst fX p ≫ fX)
      K.subschemeι rfl hregK U
    rwa [Scheme.IdealSheafData.ker_subschemeι] at h
  have hKiso : IsIso (pullback.map K.blowUpπ K.subschemeι
      K.toModules.projectiveBundleπ K.subschemeι
      K.blowUpToProjectiveBundle (𝟙 _) (𝟙 _)
      (by rw [Scheme.IdealSheafData.blowUpToProjectiveBundle_π, Category.comp_id])
      (by rw [Category.comp_id, Category.id_comp])) :=
    HodgeAtoms.exceptional_bundle_comparison K hcmpK
  have hιZ : eZ.inv ≫ K.subschemeι = I.subschemeι ≫ slice :=
    HodgeAtoms.deformation_exceptional_bundle_product_exceptional_comparison_center_inclusion
      I fX zero hzero eZ heZ
  -- The module identification `pullback α K.toModules ≅ F ⊞ O`, normalised
  -- by the `I`- and `J`-summand inclusions.
  obtain ⟨ebA, hebA, eJ, Ψ2, hΨA, hΨJ⟩ :=
    HodgeAtoms.deformation_exceptional_bundle_product_exceptional_comparison_module_iso
      I fX fZ hcompat r hr hcodim zero hzero eZ heZ hιZ
  obtain ⟨θ, hθ⟩ :=
    HodgeAtoms.deformation_exceptional_bundle_boundary_map_cartier_global_dual_biprod N
  obtain ⟨hG', e₁, ⟨he₁, hchart⟩, -⟩ :=
    HodgeAtoms.existsUnique_projectiveBundleBaseChange_chartCanonical
      (eZ.inv ≫ K.subschemeι) K.toModules G (θ ≪≫ Ψ2.symm)
  have h34 : ∃ a34 : pullback K.toModules.projectiveBundleπ K.subschemeι ≅
        pullback K.toModules.projectiveBundleπ (eZ.inv ≫ K.subschemeι),
      a34.hom ≫ pullback.snd K.toModules.projectiveBundleπ (eZ.inv ≫ K.subschemeι) =
        pullback.snd K.toModules.projectiveBundleπ K.subschemeι ≫ eZ.hom ∧
      a34.hom ≫ pullback.fst K.toModules.projectiveBundleπ (eZ.inv ≫ K.subschemeι) =
        pullback.fst K.toModules.projectiveBundleπ K.subschemeι := by
    let hom34 : pullback K.toModules.projectiveBundleπ K.subschemeι ⟶
        pullback K.toModules.projectiveBundleπ (eZ.inv ≫ K.subschemeι) :=
      pullback.lift (pullback.fst K.toModules.projectiveBundleπ K.subschemeι)
        (pullback.snd K.toModules.projectiveBundleπ K.subschemeι ≫ eZ.hom) (by
          calc pullback.fst K.toModules.projectiveBundleπ K.subschemeι ≫
                K.toModules.projectiveBundleπ
              = pullback.snd K.toModules.projectiveBundleπ K.subschemeι ≫
                  K.subschemeι := pullback.condition
            _ = (pullback.snd K.toModules.projectiveBundleπ K.subschemeι ≫
                  eZ.hom) ≫ (eZ.inv ≫ K.subschemeι) := by simp)
    let inv34 : pullback K.toModules.projectiveBundleπ (eZ.inv ≫ K.subschemeι) ⟶
        pullback K.toModules.projectiveBundleπ K.subschemeι :=
      pullback.lift (pullback.fst K.toModules.projectiveBundleπ
          (eZ.inv ≫ K.subschemeι))
        (pullback.snd K.toModules.projectiveBundleπ
          (eZ.inv ≫ K.subschemeι) ≫ eZ.inv) (by
          calc pullback.fst K.toModules.projectiveBundleπ
                (eZ.inv ≫ K.subschemeι) ≫ K.toModules.projectiveBundleπ
              = pullback.snd K.toModules.projectiveBundleπ
                  (eZ.inv ≫ K.subschemeι) ≫ (eZ.inv ≫ K.subschemeι) :=
                pullback.condition
            _ = (pullback.snd K.toModules.projectiveBundleπ
                  (eZ.inv ≫ K.subschemeι) ≫ eZ.inv) ≫ K.subschemeι := by
                rw [Category.assoc])
    refine ⟨⟨hom34, inv34, ?_, ?_⟩, pullback.lift_snd _ _ _, pullback.lift_fst _ _ _⟩
    · apply pullback.hom_ext
      · simp only [hom34, inv34, Category.assoc, pullback.lift_fst,
          Category.id_comp]
      · calc (hom34 ≫ inv34) ≫
              pullback.snd K.toModules.projectiveBundleπ K.subschemeι
            = hom34 ≫ (pullback.snd K.toModules.projectiveBundleπ
                (eZ.inv ≫ K.subschemeι) ≫ eZ.inv) := by
              simp only [inv34, pullback.lift_snd, Category.assoc]
          _ = pullback.snd K.toModules.projectiveBundleπ K.subschemeι := by
              rw [← Category.assoc, pullback.lift_snd, Category.assoc,
                eZ.hom_inv_id, Category.comp_id]
          _ = (𝟙 _) ≫ pullback.snd K.toModules.projectiveBundleπ
                K.subschemeι := (Category.id_comp _).symm
    · apply pullback.hom_ext
      · simp only [hom34, inv34, Category.assoc, pullback.lift_fst,
          Category.id_comp]
      · calc (inv34 ≫ hom34) ≫
              pullback.snd K.toModules.projectiveBundleπ
                (eZ.inv ≫ K.subschemeι)
            = inv34 ≫ (pullback.snd K.toModules.projectiveBundleπ
                K.subschemeι ≫ eZ.hom) := by
              simp only [hom34, pullback.lift_snd, Category.assoc]
          _ = pullback.snd K.toModules.projectiveBundleπ
                (eZ.inv ≫ K.subschemeι) := by
              rw [← Category.assoc, show inv34 ≫
                  pullback.snd K.toModules.projectiveBundleπ K.subschemeι =
                pullback.snd K.toModules.projectiveBundleπ
                  (eZ.inv ≫ K.subschemeι) ≫ eZ.inv from pullback.lift_snd _ _ _,
                Category.assoc, eZ.inv_hom_id, Category.comp_id]
          _ = (𝟙 _) ≫ pullback.snd K.toModules.projectiveBundleπ
                (eZ.inv ≫ K.subschemeι) := (Category.id_comp _).symm
  obtain ⟨a34, ha34, ha34fst⟩ := h34
  let e₂ : pullback K.blowUpπ K.subschemeι ≅
      pullback K.toModules.projectiveBundleπ K.subschemeι :=
    @asIso _ _ _ _ _ hKiso
  have h₂ : e₂.hom ≫ pullback.snd K.toModules.projectiveBundleπ K.subschemeι =
      pullback.snd K.blowUpπ K.subschemeι := by
    simp only [e₂, asIso_hom, pullback.lift_snd, Category.comp_id]
  have h₁ : e₁.inv ≫ G.projectiveBundleπ =
      pullback.snd K.toModules.projectiveBundleπ (eZ.inv ≫ K.subschemeι) := by
    rw [← he₁, Iso.inv_hom_id_assoc]
  let eHat : K.exceptionalDivisor.subscheme ≅ G.projectiveBundle :=
    (K.comapIso K.blowUpπ) ≪≫ e₂ ≪≫ a34 ≪≫ e₁.symm
  have heHatπ : eHat.hom ≫ G.projectiveBundleπ =
      (K.comapIso K.blowUpπ).hom ≫
        pullback.snd K.blowUpπ K.subschemeι ≫ eZ.hom := by
    show (((K.comapIso K.blowUpπ) ≪≫ e₂ ≪≫ a34 ≪≫ e₁.symm).hom ≫
        G.projectiveBundleπ) = _
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [h₁, ha34, ← Category.assoc e₂.hom
      (pullback.snd K.toModules.projectiveBundleπ K.subschemeι) eZ.hom, h₂]
  have hker : j.ker = (J.strictTransform K).comap
      (eHat.inv ≫ K.exceptionalDivisor.subschemeι) :=
    HodgeAtoms.deformation_exceptional_bundle_product_exceptional_comparison_kernel
      I fX fZ hcompat r hr hcodim zero hzero hF hG eZ heZ hιZ ebA hebA eJ Ψ2 hΨA hΨJ
      θ hθ j hj hπ haffine a34 ha34 ha34fst hcmpK hG' e₁ he₁ hchart
  exact ⟨eHat, heHatπ, hker⟩
