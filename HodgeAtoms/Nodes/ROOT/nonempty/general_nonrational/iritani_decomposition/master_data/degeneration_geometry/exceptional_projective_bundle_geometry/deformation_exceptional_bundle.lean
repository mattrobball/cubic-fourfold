module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.Glue.Global
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Hironaka.Scheme.ProjectiveBundle.Affine.Map
public import Hironaka.Scheme.BlowUp.BlowUpAlong.Defs
public import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
public import TauCeti.CategoryTheory.Sites.CommRingCat
import Hironaka.Scheme.BlowUp.Transform.StrictTransform
import Hironaka.Scheme.BlowUp.ProductCenter
import Hironaka.Scheme.BlowUpSequence.Restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.center_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.boundary_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.boundary_map_cartier_global
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.product_exceptional_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle.intersection_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.transverse_exceptional_intersection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry MonoidalCategory

/-- Deformation to the normal cone, with the projective boundary specified on affine charts.
`zero` is the chosen complex rational point denoted `0` on the genuine projective line.
The center is the sum of the inverse-image ideal of `Z` and the kernel ideal of the slice.
`N` is the internal dual of the genuine conormal module. Hironaka uses the quotient convention:
its projective bundle of `dual (N ⊞ O)` is the space of lines in `N ⊞ O`.
The boundary map is induced on every affine chart by the transpose of `N → N ⊞ O`.
All projective identifications and their compatibility with the actual strict transform are
conclusions. The proof remains an explicit obligation. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.deformation_exceptional_bundle"]
theorem HodgeAtoms.deformation_exceptional_bundle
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
    ∃ hF : F.IsQuasicoherent, ∃ hG : G.IsQuasicoherent,
      letI := hF
      letI := hG
      ∃ eZ : K.subscheme ≅ I.subscheme,
        eZ.hom ≫ I.subschemeι = K.subschemeι ≫ pullback.fst fX p ∧
      ∃ eS : I.blowUp ≅ (J.strictTransform K).subscheme,
        eS.hom ≫ (J.strictTransform K).subschemeι ≫ K.blowUpπ = I.blowUpπ ≫ slice ∧
      ∃ eD : I.exceptionalDivisor.subscheme ≅ F.projectiveBundle,
      ∃ eHat : K.exceptionalDivisor.subscheme ≅ G.projectiveBundle,
      ∃ j : F.projectiveBundle ⟶ G.projectiveBundle,
      ∃ d : I.exceptionalDivisor.subscheme ⟶ K.exceptionalDivisor.subscheme,
        IsClosedImmersion j ∧ j.ker.IsEffectiveCartierIdeal ∧ IsClosedImmersion d ∧
        eD.hom ≫ F.projectiveBundleπ =
          (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι ∧
        eHat.hom ≫ G.projectiveBundleπ =
          (K.comapIso K.blowUpπ).hom ≫ pullback.snd K.blowUpπ K.subschemeι ≫ eZ.hom ∧
        j ≫ G.projectiveBundleπ = F.projectiveBundleπ ∧
        d ≫ K.exceptionalDivisor.subschemeι =
          I.exceptionalDivisor.subschemeι ≫ eS.hom ≫ (J.strictTransform K).subschemeι ∧
        d ≫ eHat.hom = eD.hom ≫ j ∧
        (∀ U : I.subscheme.affineOpens,
          let q := (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O)).app O
          let qU : Γ(G, U.1) →ₗ[Γ(I.subscheme, U.1)] Γ(F, U.1) :=
            (q.val.app (Opposite.op U.1)).hom
          ∃ hq : Submodule.span Γ(I.subscheme, U) (Set.range qU) = ⊤,
            colimit.ι (projectiveBundleGluingData F).functor U ≫ j =
              affineProjectiveBundle.map (RingHom.id Γ(I.subscheme, U)) qU hq ≫
                colimit.ι (projectiveBundleGluingData G).functor U) := by
  extract_lets p slice J K N O F G
  -- Quasi-coherence of the dual bundles from finite local freeness of the conormal.
  obtain ⟨hC, -⟩ :=
    HodgeAtoms.finite_locally_free_conormal_bidualevaluation_iso
      X I.subscheme I.subschemeι r fX fZ hcompat hr hcodim
  have hN : Scheme.Modules.isFiniteLocallyFree I.subscheme N := by
    have hfree : SheafOfModules.IsLocallyFree (Scheme.Hom.conormal I.subschemeι).obj := hC.1
    have hpres : SheafOfModules.IsFinitePresentation (Scheme.Hom.conormal I.subschemeι).obj :=
      hC.2
    have : SheafOfModules.IsFiniteType (Scheme.Hom.conormal I.subschemeι).obj :=
      @SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _
        (Scheme.Hom.conormal I.subschemeι).obj hpres
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := I.subscheme.sheaf)
      (Scheme.Hom.conormal I.subschemeι).obj
  have hFflf : Scheme.Modules.isFiniteLocallyFree I.subscheme F := by
    have hfree : SheafOfModules.IsLocallyFree N := hN.1
    have hpres : SheafOfModules.IsFinitePresentation N := hN.2
    have : SheafOfModules.IsFiniteType N :=
      @SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _ N hpres
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := I.subscheme.sheaf) N
  have hF : F.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree F hFflf
  have hO : Scheme.Modules.isFiniteLocallyFree I.subscheme O :=
    ObjectProperty.prop_unit (Scheme.Modules.isFiniteLocallyFree I.subscheme)
  have hProd : Scheme.Modules.isFiniteLocallyFree I.subscheme (N ⨯ O) :=
    ObjectProperty.prop_prod (Scheme.Modules.isFiniteLocallyFree I.subscheme) N O hN hO
  have hSum : Scheme.Modules.isFiniteLocallyFree I.subscheme (N ⊞ O) :=
    (Scheme.Modules.isFiniteLocallyFree I.subscheme).prop_of_iso
      (biprod.isoProd N O).symm hProd
  have hGflf : Scheme.Modules.isFiniteLocallyFree I.subscheme G := by
    have hfree : SheafOfModules.IsLocallyFree (N ⊞ O) := hSum.1
    have hpres : SheafOfModules.IsFinitePresentation (N ⊞ O) := hSum.2
    have : SheafOfModules.IsFiniteType (N ⊞ O) :=
      @SheafOfModules.instIsFiniteTypeOfIsFinitePresentation _ _ _ _ _ _ (N ⊞ O) hpres
    exact SheafOfModules.isFiniteLocallyFree_ihom_unit (R := I.subscheme.sheaf) (N ⊞ O)
  have hG : G.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree G hGflf
  letI := hF
  letI := hG
  haveI : (SheafOfModules.dual N).IsQuasicoherent := hF
  haveI : (SheafOfModules.dual (N ⊞ 𝟙_ I.subscheme.Modules)).IsQuasicoherent := hG
  -- The split epimorphism `q = pre biprod.inl` and the canonical boundary map.
  let q : G ⟶ F :=
    (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O)).app O
  let s : F ⟶ G :=
    (MonoidalClosed.pre (biprod.fst : N ⊞ O ⟶ N)).app O
  have hsq : s ≫ q = 𝟙 F := by
    have h : MonoidalClosed.pre (biprod.fst : N ⊞ O ⟶ N) ≫
        MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ O) = 𝟙 (ihom N) := by
      rw [← MonoidalClosed.pre_map, biprod.inl_fst, MonoidalClosed.pre_id]
    exact NatTrans.congr_app h O
  haveI : Epi q := SplitEpi.epi ⟨s, hsq⟩
  haveI : Epi ((Scheme.Modules.pullbackId I.subscheme).hom.app
      (SheafOfModules.dual ((N ⊞ 𝟙_ I.subscheme.Modules : I.subscheme.Modules))) ≫
    (MonoidalClosed.pre (biprod.inl : N ⟶ N ⊞ 𝟙_ I.subscheme.Modules)).app
      (𝟙_ I.subscheme.Modules)) :=
    inferInstanceAs (Epi ((Scheme.Modules.pullbackId I.subscheme).hom.app G ≫ q))
  obtain ⟨j, hj, hπ, _, haffine⟩ :=
    HodgeAtoms.deformation_exceptional_bundle_boundary_map_canonical N hF hG
  haveI : IsClosedImmersion j := hj
  -- The global Cartier child.
  have hj_cart : j.ker.IsEffectiveCartierIdeal :=
    @HodgeAtoms.deformation_exceptional_bundle_boundary_map_cartier_global
      I.subscheme N hN hF hG j hj hπ haffine
  -- Center comparison gives `eZ`, and the transverse intersection gives `eS` and
  -- the pullback equality of exceptional divisors.
  obtain ⟨-, -, eZ, heZ⟩ :=
    HodgeAtoms.deformation_exceptional_bundle_center_comparison I fX zero hzero
  obtain ⟨-, eS, heS, hEcomap, -⟩ :=
    HodgeAtoms.transverse_exceptional_intersection I fX fZ hcompat zero hzero
  -- The product exceptional comparison child gives `eHat` and the kernel equality.
  obtain ⟨eHat, heHat, hker⟩ :=
    HodgeAtoms.deformation_exceptional_bundle_product_exceptional_comparison
      I fX fZ hcompat r hr hcodim zero hzero hF hG eZ heZ j hj hπ haffine
  haveI : IsClosedImmersion eS.hom := inferInstance
  haveI : IsClosedImmersion (eS.hom ≫ (J.strictTransform K).subschemeι) := inferInstance
  haveI : IsClosedImmersion (J.strictTransform K).subschemeι := inferInstance
  haveI : IsClosedImmersion K.exceptionalDivisor.subschemeι := inferInstance
  haveI : IsClosedImmersion I.exceptionalDivisor.subschemeι := inferInstance
  -- The two closed immersions into the blow-up of the deformation center.
  let a : I.blowUp ⟶ K.blowUp := eS.hom ≫ (J.strictTransform K).subschemeι
  let b : G.projectiveBundle ⟶ K.blowUp :=
    eHat.inv ≫ K.exceptionalDivisor.subschemeι
  haveI : IsClosedImmersion a := inferInstance
  haveI : IsClosedImmersion b := inferInstance
  have ha : a.ker = J.strictTransform K := by
    show (eS.hom ≫ (J.strictTransform K).subschemeι).ker = J.strictTransform K
    rw [Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]
  have hb : b.ker = K.exceptionalDivisor := by
    show (eHat.inv ≫ K.exceptionalDivisor.subschemeι).ker = K.exceptionalDivisor
    rw [Scheme.Hom.ker_comp_of_isIso, Scheme.IdealSheafData.ker_subschemeι]
  -- The kernel equality transported to the pulled-back ideal.
  have hker' : j.ker = (J.strictTransform K).comap b := hker
  -- Intersection comparison, rewritten so the pulled-back ideal is `I.exceptionalDivisor`.
  have hEa : K.exceptionalDivisor.comap a = I.exceptionalDivisor := by
    show K.exceptionalDivisor.comap (eS.hom ≫ (J.strictTransform K).subschemeι) =
      I.exceptionalDivisor
    rw [Scheme.IdealSheafData.comap_comp]
    exact hEcomap
  have hres :=
    @HodgeAtoms.deformation_exceptional_bundle_intersection_comparison
      K.blowUp I.blowUp G.projectiveBundle F.projectiveBundle a b
      (inferInstance : IsClosedImmersion a)
      (inferInstance : IsClosedImmersion b)
      (J.strictTransform K) K.exceptionalDivisor ha hb j hj hker'
  rw [hEa] at hres
  obtain ⟨-, eD, heD⟩ := hres
  -- The boundary inclusion `d` and its properties.
  haveI h_eD_iso : IsIso eD.hom :=
    ⟨eD.inv, eD.hom_inv_id, eD.inv_hom_id⟩
  haveI h_eHat_inv_iso : IsIso eHat.inv :=
    ⟨eHat.hom, eHat.inv_hom_id, eHat.hom_inv_id⟩
  let d : I.exceptionalDivisor.subscheme ⟶ K.exceptionalDivisor.subscheme :=
    eD.hom ≫ j ≫ eHat.inv
  have hd_imm : IsClosedImmersion d := by
    show IsClosedImmersion (eD.hom ≫ j ≫ eHat.inv)
    have h1 : IsClosedImmersion eD.hom := inferInstance
    have h2 : IsClosedImmersion j := hj
    have h3 : IsClosedImmersion eHat.inv := inferInstance
    have h23 : IsClosedImmersion (j ≫ eHat.inv) :=
      @IsClosedImmersion.comp _ _ _ j eHat.inv h2 h3
    exact @IsClosedImmersion.comp _ _ _ eD.hom (j ≫ eHat.inv) h1 h23
  have hd_inc : d ≫ K.exceptionalDivisor.subschemeι =
      I.exceptionalDivisor.subschemeι ≫ eS.hom ≫ (J.strictTransform K).subschemeι := by
    calc d ≫ K.exceptionalDivisor.subschemeι
        = eD.hom ≫ j ≫ b := rfl
      _ = I.exceptionalDivisor.subschemeι ≫ a := heD
      _ = I.exceptionalDivisor.subschemeι ≫ eS.hom ≫ (J.strictTransform K).subschemeι := rfl
  have hd_comm : d ≫ eHat.hom = eD.hom ≫ j := by
    have hA : d ≫ eHat.hom = eD.hom ≫ j ≫ (eHat.inv ≫ eHat.hom) := by
      calc d ≫ eHat.hom
          = (eD.hom ≫ (j ≫ eHat.inv)) ≫ eHat.hom := rfl
        _ = eD.hom ≫ ((j ≫ eHat.inv) ≫ eHat.hom) := Category.assoc _ _ _
        _ = eD.hom ≫ (j ≫ (eHat.inv ≫ eHat.hom)) :=
              congrArg (fun f => eD.hom ≫ f)
                (Category.assoc j eHat.inv eHat.hom)
    have hB : eD.hom ≫ j ≫ (eHat.inv ≫ eHat.hom) =
        eD.hom ≫ j ≫ 𝟙 (G.projectiveBundle) :=
      congrArg (fun f : G.projectiveBundle ⟶ G.projectiveBundle =>
        eD.hom ≫ j ≫ f) eHat.inv_hom_id
    have hC : eD.hom ≫ j ≫ 𝟙 (G.projectiveBundle) = eD.hom ≫ j :=
      congrArg (fun f : F.projectiveBundle ⟶ G.projectiveBundle =>
        eD.hom ≫ f) (Category.comp_id j)
    exact hA.trans (hB.trans hC)
  -- The projection of `eD` over `Z`.
  have hfst : slice ≫ pullback.fst fX p = 𝟙 X := pullback.lift_fst _ _ _
  have heDπ : eD.hom ≫ F.projectiveBundleπ =
      (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι := by
    apply (cancel_mono I.subschemeι).mp
    have hR : ((I.comapIso I.blowUpπ).hom ≫
          pullback.snd I.blowUpπ I.subschemeι) ≫ I.subschemeι =
        I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
      have hcond : pullback.snd I.blowUpπ I.subschemeι ≫ I.subschemeι =
          pullback.fst I.blowUpπ I.subschemeι ≫ I.blowUpπ :=
        pullback.condition.symm
      calc ((I.comapIso I.blowUpπ).hom ≫
            pullback.snd I.blowUpπ I.subschemeι) ≫ I.subschemeι
          = (I.comapIso I.blowUpπ).hom ≫
              (pullback.snd I.blowUpπ I.subschemeι ≫ I.subschemeι) :=
            Category.assoc _ _ _
        _ = (I.comapIso I.blowUpπ).hom ≫
              (pullback.fst I.blowUpπ I.subschemeι ≫ I.blowUpπ) :=
            congrArg (fun f => (I.comapIso I.blowUpπ).hom ≫ f) hcond
        _ = ((I.comapIso I.blowUpπ).hom ≫
              pullback.fst I.blowUpπ I.subschemeι) ≫ I.blowUpπ :=
            (Category.assoc _ _ _).symm
        _ = (I.comap I.blowUpπ).subschemeι ≫ I.blowUpπ :=
            congrArg (fun f => f ≫ I.blowUpπ)
              (Scheme.IdealSheafData.comapIso_hom_fst I I.blowUpπ)
    have hK : (K.comapIso K.blowUpπ).hom ≫
          (pullback.snd K.blowUpπ K.subschemeι ≫ K.subschemeι) =
        K.exceptionalDivisor.subschemeι ≫ K.blowUpπ := by
      have hcond : pullback.snd K.blowUpπ K.subschemeι ≫ K.subschemeι =
          pullback.fst K.blowUpπ K.subschemeι ≫ K.blowUpπ :=
        pullback.condition.symm
      calc (K.comapIso K.blowUpπ).hom ≫
            (pullback.snd K.blowUpπ K.subschemeι ≫ K.subschemeι)
          = (K.comapIso K.blowUpπ).hom ≫
              (pullback.fst K.blowUpπ K.subschemeι ≫ K.blowUpπ) :=
            congrArg (fun f => (K.comapIso K.blowUpπ).hom ≫ f) hcond
        _ = ((K.comapIso K.blowUpπ).hom ≫
              pullback.fst K.blowUpπ K.subschemeι) ≫ K.blowUpπ :=
            (Category.assoc _ _ _).symm
        _ = (K.comap K.blowUpπ).subschemeι ≫ K.blowUpπ :=
            congrArg (fun f => f ≫ K.blowUpπ)
              (Scheme.IdealSheafData.comapIso_hom_fst K K.blowUpπ)
    have hπ' : j ≫ G.projectiveBundleπ = F.projectiveBundleπ := hπ
    have heHat' : eHat.hom ≫ G.projectiveBundleπ =
        (K.comapIso K.blowUpπ).hom ≫
          pullback.snd K.blowUpπ K.subschemeι ≫ eZ.hom := heHat
    have heZ' : eZ.hom ≫ I.subschemeι = K.subschemeι ≫ pullback.fst fX p := heZ
    have hdInc' : d ≫ K.exceptionalDivisor.subschemeι =
        I.exceptionalDivisor.subschemeι ≫ eS.hom ≫
          (J.strictTransform K).subschemeι := hd_inc
    have heS' : eS.hom ≫ (J.strictTransform K).subschemeι ≫ K.blowUpπ =
        I.blowUpπ ≫ slice := heS
    have h1 : eD.hom ≫ F.projectiveBundleπ =
        d ≫ (eHat.hom ≫ G.projectiveBundleπ) := by
      calc eD.hom ≫ F.projectiveBundleπ
          = eD.hom ≫ (j ≫ G.projectiveBundleπ) :=
              (congrArg (fun f => eD.hom ≫ f) hπ').symm
        _ = (eD.hom ≫ j) ≫ G.projectiveBundleπ :=
              (Category.assoc _ _ _).symm
        _ = (d ≫ eHat.hom) ≫ G.projectiveBundleπ :=
              congrArg (fun f => f ≫ G.projectiveBundleπ) hd_comm.symm
        _ = d ≫ (eHat.hom ≫ G.projectiveBundleπ) :=
              Category.assoc _ _ _
    have hL : (eD.hom ≫ F.projectiveBundleπ) ≫ I.subschemeι =
        I.exceptionalDivisor.subschemeι ≫ I.blowUpπ := by
      calc (eD.hom ≫ F.projectiveBundleπ) ≫ I.subschemeι
          = (d ≫ (eHat.hom ≫ G.projectiveBundleπ)) ≫ I.subschemeι :=
              congrArg (fun f => f ≫ I.subschemeι) h1
        _ = d ≫ ((eHat.hom ≫ G.projectiveBundleπ) ≫ I.subschemeι) :=
              Category.assoc _ _ _
        _ = d ≫ (((K.comapIso K.blowUpπ).hom ≫
                pullback.snd K.blowUpπ K.subschemeι ≫ eZ.hom) ≫ I.subschemeι) :=
              congrArg (fun f => d ≫ (f ≫ I.subschemeι)) heHat'
        _ = d ≫ ((K.comapIso K.blowUpπ).hom ≫
                ((pullback.snd K.blowUpπ K.subschemeι ≫ eZ.hom) ≫ I.subschemeι)) :=
              congrArg (fun f => d ≫ f)
                (Category.assoc (K.comapIso K.blowUpπ).hom
                  (pullback.snd K.blowUpπ K.subschemeι ≫ eZ.hom) I.subschemeι)
        _ = d ≫ ((K.comapIso K.blowUpπ).hom ≫
                (pullback.snd K.blowUpπ K.subschemeι ≫ (eZ.hom ≫ I.subschemeι))) :=
              congrArg (fun f => d ≫ f)
                (congrArg (fun f => (K.comapIso K.blowUpπ).hom ≫ f)
                  (Category.assoc (pullback.snd K.blowUpπ K.subschemeι) eZ.hom I.subschemeι))
        _ = d ≫ ((K.comapIso K.blowUpπ).hom ≫
                (pullback.snd K.blowUpπ K.subschemeι ≫
                  (K.subschemeι ≫ pullback.fst fX p))) :=
              congrArg (fun f => d ≫ ((K.comapIso K.blowUpπ).hom ≫
                (pullback.snd K.blowUpπ K.subschemeι ≫ f))) heZ'
        _ = d ≫ (((K.comapIso K.blowUpπ).hom ≫
                (pullback.snd K.blowUpπ K.subschemeι ≫ K.subschemeι)) ≫
                pullback.fst fX p) := by
              have ha1 : (K.comapIso K.blowUpπ).hom ≫
                  (pullback.snd K.blowUpπ K.subschemeι ≫
                    (K.subschemeι ≫ pullback.fst fX p)) =
                  (K.comapIso K.blowUpπ).hom ≫
                    ((pullback.snd K.blowUpπ K.subschemeι ≫ K.subschemeι) ≫
                      pullback.fst fX p) :=
                congrArg (fun f => (K.comapIso K.blowUpπ).hom ≫ f)
                  (Category.assoc (pullback.snd K.blowUpπ K.subschemeι)
                    K.subschemeι (pullback.fst fX p)).symm
              have ha2 : (K.comapIso K.blowUpπ).hom ≫
                    ((pullback.snd K.blowUpπ K.subschemeι ≫ K.subschemeι) ≫
                      pullback.fst fX p) =
                  ((K.comapIso K.blowUpπ).hom ≫
                    (pullback.snd K.blowUpπ K.subschemeι ≫ K.subschemeι)) ≫
                    pullback.fst fX p :=
                (Category.assoc _ _ _).symm
              exact congrArg (fun f => d ≫ f) (ha1.trans ha2)
        _ = d ≫ ((K.exceptionalDivisor.subschemeι ≫ K.blowUpπ) ≫
                pullback.fst fX p) :=
              congrArg (fun f => d ≫ (f ≫ pullback.fst fX p)) hK
        _ = d ≫ (K.exceptionalDivisor.subschemeι ≫
                (K.blowUpπ ≫ pullback.fst fX p)) :=
              congrArg (fun f => d ≫ f)
                (Category.assoc K.exceptionalDivisor.subschemeι
                  K.blowUpπ (pullback.fst fX p))
        _ = (d ≫ K.exceptionalDivisor.subschemeι) ≫
                (K.blowUpπ ≫ pullback.fst fX p) :=
              (Category.assoc d K.exceptionalDivisor.subschemeι
                (K.blowUpπ ≫ pullback.fst fX p)).symm
        _ = (I.exceptionalDivisor.subschemeι ≫ eS.hom ≫
                (J.strictTransform K).subschemeι) ≫
              (K.blowUpπ ≫ pullback.fst fX p) :=
              congrArg (fun f => f ≫ (K.blowUpπ ≫ pullback.fst fX p)) hdInc'
        _ = I.exceptionalDivisor.subschemeι ≫
              ((eS.hom ≫ (J.strictTransform K).subschemeι) ≫
                (K.blowUpπ ≫ pullback.fst fX p)) :=
              Category.assoc I.exceptionalDivisor.subschemeι
                (eS.hom ≫ (J.strictTransform K).subschemeι)
                (K.blowUpπ ≫ pullback.fst fX p)
        _ = I.exceptionalDivisor.subschemeι ≫
              (eS.hom ≫ ((J.strictTransform K).subschemeι ≫
                (K.blowUpπ ≫ pullback.fst fX p))) :=
              congrArg (fun f => I.exceptionalDivisor.subschemeι ≫ f)
                (Category.assoc eS.hom (J.strictTransform K).subschemeι
                  (K.blowUpπ ≫ pullback.fst fX p))
        _ = I.exceptionalDivisor.subschemeι ≫
              (eS.hom ≫ (((J.strictTransform K).subschemeι ≫ K.blowUpπ) ≫
                pullback.fst fX p)) :=
              congrArg (fun f => I.exceptionalDivisor.subschemeι ≫ (eS.hom ≫ f))
                (Category.assoc (J.strictTransform K).subschemeι
                  K.blowUpπ (pullback.fst fX p)).symm
        _ = I.exceptionalDivisor.subschemeι ≫
              ((eS.hom ≫ ((J.strictTransform K).subschemeι ≫ K.blowUpπ)) ≫
                pullback.fst fX p) :=
              congrArg (fun f => I.exceptionalDivisor.subschemeι ≫ f)
                (Category.assoc eS.hom
                  ((J.strictTransform K).subschemeι ≫ K.blowUpπ)
                  (pullback.fst fX p)).symm
        _ = I.exceptionalDivisor.subschemeι ≫
              ((I.blowUpπ ≫ slice) ≫ pullback.fst fX p) :=
              congrArg (fun f => I.exceptionalDivisor.subschemeι ≫
                (f ≫ pullback.fst fX p)) heS'
        _ = I.exceptionalDivisor.subschemeι ≫
              (I.blowUpπ ≫ (slice ≫ pullback.fst fX p)) :=
              congrArg (fun f => I.exceptionalDivisor.subschemeι ≫ f)
                (Category.assoc I.blowUpπ slice (pullback.fst fX p))
        _ = I.exceptionalDivisor.subschemeι ≫
              (I.blowUpπ ≫ 𝟙 X) :=
              congrArg (fun f => I.exceptionalDivisor.subschemeι ≫
                (I.blowUpπ ≫ f)) hfst
        _ = I.exceptionalDivisor.subschemeι ≫ I.blowUpπ :=
              congrArg (fun f => I.exceptionalDivisor.subschemeι ≫ f)
                (Category.comp_id I.blowUpπ)
    exact hL.trans hR.symm
  refine ⟨hF, hG, eZ, heZ, eS, heS, eD, eHat, j, d,
    hj, hj_cart, hd_imm, heDπ, heHat, hπ, hd_inc, hd_comm, haffine⟩

