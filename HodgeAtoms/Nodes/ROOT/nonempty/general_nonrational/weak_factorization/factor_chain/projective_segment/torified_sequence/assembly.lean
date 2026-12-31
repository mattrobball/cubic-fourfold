module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.relativelyAffine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
public import Hironaka.Scheme.FiniteType
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_birational_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_sequence.chain_of_blowup_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_sequence.iso_over_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.factor_chain.projective_segment.torified_sequence.rational_step
import Hironaka.Scheme.BlowUpSequence.Triple
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The assembly behind the torified sequence: the data handed to `torification`, together with
projective maps `gW j` of the quotients to the base `B0` that have sections over `UB0` with
range the marked opens, give the torified sequence of `f : A0 ⟶ B0`. -/
theorem torifiedSequence_of_torificationData
    {m : ℕ} (hm : 1 ≤ m)
    {V : Scheme} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v] [Smooth v]
    [ModObj 𝐆 (Over.mk v)]
    (P : Fin m → V.Opens)
    [∀ i, IsIntegral (P i).toScheme]
    [∀ i, QuasiCompact ((P i).ι ≫ v)]
    (hP_normal : ∀ i (x : (P i).toScheme),
      IsIntegrallyClosed ((P i).toScheme.presheaf.stalk x))
    (hP_stable : ∀ i, letI := ClosedPointAction.action v
      ∀ (u : ℂˣ) (x : closedPoints V), x.val ∈ P i → (u • x).val ∈ P i)
    {W : Fin (m + 1) → Scheme}
    (w : ∀ j, W j ⟶ 𝐒)
    [∀ j, IsIntegral (W j)]
    [∀ j, IsProper (w j)]
    (hw_smooth0 : Smooth (w 0))
    (hw_smoothm : Smooth (w (Fin.last m)))
    (φ : ∀ i : Fin m, (W i.castSucc).PartialIso (W i.succ))
    (hφ_over : ∀ i, (φ i).IsOver (w i.castSucc) (w i.succ))
    (Bc : ∀ i : Fin m,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      BirationalCobordism ((P i).ι ≫ v) (hP_normal i)
        (w i.castSucc) (w i.succ) (φ i) (hφ_over i))
    (hQE : ∀ i : Fin m,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      quasiElementary ((P i).ι ≫ v) (hP_normal i))
    (hRA : ∀ i : Fin m,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      relativelyAffine (G := 𝐆) ((P i).ι ≫ v))
    (A : Fin (m + 1) → V.Opens)
    (π : ∀ j, (A j).toScheme ⟶ W j)
    (hA_minus : ∀ i,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      (P i).ι ''ᵁ (Bc i).sourceOpen = A i.castSucc)
    (hA_plus : ∀ i,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      (P i).ι ''ᵁ (Bc i).targetOpen = A i.succ)
    (hπ_minus : ∀ i,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      ∃ e : (Bc i).sourceOpen.toScheme ⟶ (A i.castSucc).toScheme,
      e ≫ (A i.castSucc).ι = (Bc i).sourceOpen.ι ≫ (P i).ι ∧
        (Bc i).piMinus.left ≫ (Bc i).kappa1.hom = e ≫ π i.castSucc)
    (hπ_plus : ∀ i,
      letI := ClosedPointAction.openAction v (P i) (hP_stable i)
      ∃ e : (Bc i).targetOpen.toScheme ⟶ (A i.succ).toScheme,
      e ≫ (A i.succ).ι = (Bc i).targetOpen.ι ≫ (P i).ι ∧
        (Bc i).piPlus.left ≫ (Bc i).kappa2.hom = e ≫ π i.succ)
    (UB : V.Opens)
    (hUB_stable : letI := ClosedPointAction.action v
      ∀ (u : ℂˣ) (x : closedPoints V), x.val ∈ UB → (u • x).val ∈ UB)
    (hUB_le : ∀ i : Fin m, UB ≤ A i.castSucc ⊓ A i.succ)
    (hUB_stabilizer : letI := ClosedPointAction.action v
      ∀ x : closedPoints V, x.val ∈ UB → MulAction.stabilizer ℂˣ x = ⊥)
    (U : ∀ j, (W j).Opens)
    (hU : ∀ j, (U j : Set (W j)) = π j '' {x : (A j).toScheme | x.val ∈ UB})
    (A0 B0 : Over 𝐒)
    [IsIntegral A0.left] [IsProper A0.hom] [Smooth A0.hom]
    [IsIntegral B0.left] [IsProper B0.hom] [Smooth B0.hom]
    (f : A0.left ⟶ B0.left) (UB0 : B0.left.Opens)
    (gW : ∀ j, W j ⟶ B0.left) (hgW : ∀ j, gW j ≫ B0.hom = w j)
    (hgW_proj : ∀ j, IsGrothendieckProjective (gW j))
    (hφ_base : ∀ i : Fin m,
      (φ i).iso.hom ≫ (φ i).target.ι ≫ gW i.succ = (φ i).source.ι ≫ gW i.castSucc)
    (hsec : ∀ j, ∃ s : UB0.toScheme ⟶ W j, s ≫ gW j = UB0.ι ∧ Set.range s = U j)
    (hfirst : ∃ e : W 0 ≅ A0.left, e.hom ≫ f = gW 0)
    (hlast : IsIso (gW (Fin.last m))) :
    ∃ (m : ℕ) (Y : Fin (m + 1) → Over 𝐒)
      (hY : ∀ j, IsIntegral (Y j).left ∧ IsProper (Y j).hom ∧ Smooth (Y j).hom ∧
        Scheme.IsSeparated (Y j).left ∧ FiniteType (Y j).hom)
      (g : ∀ j, (Y j).left ⟶ B0.left),
      (∀ j, g j ≫ B0.hom = (Y j).hom) ∧
      (∀ j, IsGrothendieckProjective (g j)) ∧
      (∀ j, IsIso (g j ∣_ UB0)) ∧
      (∃ e₀ : (Y 0).left ≅ A0.left, e₀.hom ≫ f = g 0) ∧
      IsIso (g (Fin.last m)) ∧
      ∀ i : Fin m,
        ∃ (Z₁ Z₂ : Over 𝐒)
          (hZ₁ : IsIntegral Z₁.left ∧ IsProper Z₁.hom ∧ Smooth Z₁.hom ∧
        Scheme.IsSeparated Z₁.left ∧ FiniteType Z₁.hom)
          (hZ₂ : IsIntegral Z₂.left ∧ IsProper Z₂.hom ∧ Smooth Z₂.hom ∧
        Scheme.IsSeparated Z₂.left ∧ FiniteType Z₂.hom)
          (r₁ : Z₁.left ⟶ (Y i.castSucc).left) (r₂ : Z₂.left ⟶ (Y i.succ).left)
          (hr₁ : Z₁.hom = r₁ ≫ (Y i.castSucc).hom) (hr₂ : Z₂.hom = r₂ ≫ (Y i.succ).hom),
          Nonempty (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
            (Y i.castSucc).left Z₁.left (Y i.castSucc).hom Z₁.hom (hY i.castSucc).1 (hY i.castSucc).2.2.2.1 (hY i.castSucc).2.2.2.2 (hY i.castSucc).2.2.1
            hZ₁.1 hZ₁.2.2.2.1 hZ₁.2.2.2.2 hZ₁.2.2.1 r₁ hr₁ (g i.castSucc ⁻¹ᵁ UB0)) ∧
          Nonempty (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_reduction.blowup_chain
            (Y i.succ).left Z₂.left (Y i.succ).hom Z₂.hom (hY i.succ).1 (hY i.succ).2.2.2.1 (hY i.succ).2.2.2.2 (hY i.succ).2.2.1
            hZ₂.1 hZ₂.2.2.2.1 hZ₂.2.2.2.2 hZ₂.2.2.1 r₂ hr₂ (g i.succ ⁻¹ᵁ UB0)) ∧
          ∃ (UZ₁ : Z₁.left.Opens) (UZ₂ : Z₂.left.Opens) (ψ' : Z₁.left.RationalMap Z₂.left)
            (hdom : ψ'.IsDominant),
            (letI := hZ₁.1; letI := hZ₁.2.1; letI := hZ₂.1; letI := hZ₂.2.1; IsToroidalBirationalMap UZ₁ UZ₂ ψ') ∧
            (r₁ ≫ g i.castSucc) ⁻¹ᵁ UB0 ≤ UZ₁ ∧ (r₂ ≫ g i.succ) ⁻¹ᵁ UB0 ≤ UZ₂ ∧
            (letI := hZ₁.1; letI := hZ₂.1; haveI := hdom; ψ'.comp (r₂ ≫ g i.succ).toRationalMap = (r₁ ≫ g i.castSucc).toRationalMap) := by
  classical
  have hPIdom : ∀ {X Y : Scheme} [IsIntegral X] [IsIntegral Y] (i : X.PartialIso Y),
      i.toRationalMap.IsDominant := by
    intro X Y _ _ i
    apply (i.toPartialMap.isDominant_toRationalMap_iff).2
    change IsDominant (i.iso.hom ≫ i.target.ι)
    have : IsDominant i.target.ι := Opens.isDominant_ι i.dense_target
    infer_instance
  obtain ⟨Y, y, hY_int, hY_sep, hY_ft, hY_qc, hY_proper, hY_smooth, ρ, hρ_over, hρ_projective,
      _, hρ_smooth, hρ_iso0, hρ_isom, Sm, Sp, hSm, hSp, hnm, hnp, hdm, hdp, hstm, hstp, hstgm,
      hstgp, Z, hZ_int, hZ_sep, hZ_ft, hZ_qc, hZ_smooth, rm, rp, hrm, hrp, hrms, hrps, UZm, UZp,
      hdom_m, plusIso, _, hplus_rat, ψ, hψ, H⟩ :=
    torification hm v P hP_normal hP_stable w hw_smooth0 hw_smoothm φ hφ_over Bc hQE hRA A π hA_minus
      hA_plus hπ_minus hπ_plus UB hUB_stable hUB_le hUB_stabilizer U hU
  have hsep : ∀ j, IsSeparated (gW j) := by
    intro j
    have : IsSeparated (gW j ≫ B0.hom) := by
      rw [hgW j]
      infer_instance
    exact IsSeparated.of_comp (gW j) B0.hom
  have hiso : ∀ j, gW j ⁻¹ᵁ UB0 = U j ∧ IsIso (gW j ∣_ UB0) := by
    intro j
    haveI := hsep j
    obtain ⟨s, hs, hr⟩ := hsec j
    exact isoOverOpen_preimage_eq_and_isIso UB0 (U j) s hs hr
  have hsmooth : ∀ j, U j ≤ (w j).smoothLocus := by
    intro j
    haveI := (hiso j).2
    have e : (gW j ⁻¹ᵁ UB0).ι ≫ w j = (gW j ∣_ UB0) ≫ UB0.ι ≫ B0.hom := by
      rw [← hgW j, morphismRestrict_ι_assoc]
    rw [← (hiso j).1, ← Scheme.Hom.smooth_ι_comp_iff_le_smoothLocus, e]
    infer_instance
  haveI : IsLocallyNoetherian B0.left := LocallyOfFiniteType.isLocallyNoetherian B0.hom
  haveI : CompactSpace B0.left := QuasiCompact.compactSpace_of_compactSpace B0.hom
  haveI : IsNoetherian B0.left := {}
  have hpre : ∀ j, (ρ j ≫ gW j) ⁻¹ᵁ UB0 = ρ j ⁻¹ᵁ U j := by
    intro j
    rw [Scheme.Hom.comp_preimage, (hiso j).1]
  have hYsep : ∀ j, Scheme.IsSeparated (Y j) := by
    intro j
    haveI := hY_sep j
    exact Scheme.IsSeparated.of_isSeparated (y j)
  have hYft : ∀ j, FiniteType (y j) := by
    intro j
    haveI := hY_ft j
    haveI := hY_qc j
    exact {}
  refine ⟨m, fun j => Over.mk (y j),
    fun j => ⟨hY_int j, hY_proper j, hY_smooth j, hYsep j, hYft j⟩,
    fun j => ρ j ≫ gW j, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    change (ρ j ≫ gW j) ≫ B0.hom = y j
    rw [Category.assoc, hgW j, hρ_over j]
  · intro j
    haveI := hρ_projective j
    haveI := hgW_proj j
    exact composition_projective (Y j) (W j) B0.left (ρ j) (gW j)
  · intro j
    haveI := hsep j
    haveI := hY_int j
    haveI := hY_sep j
    have : IsSeparated (ρ j ≫ w j) := by
      rw [hρ_over j]
      infer_instance
    haveI : IsSeparated (ρ j) := IsSeparated.of_comp (ρ j) (w j)
    obtain ⟨s, hs, hr⟩ := hsec j
    change IsIso ((ρ j ≫ gW j) ∣_ UB0)
    exact isIso_restrict_comp_of_isIso_restrict UB0 (U j) (w j).smoothLocus s hs hr
      (hsmooth j) (hρ_smooth j)
  · obtain ⟨e, he⟩ := hfirst
    haveI := hρ_iso0
    refine ⟨asIso (ρ 0) ≪≫ e, ?_⟩
    change (ρ 0 ≫ e.hom) ≫ f = ρ 0 ≫ gW 0
    rw [Category.assoc, he]
  · haveI := hρ_isom
    haveI := hlast
    change IsIso (ρ (Fin.last m) ≫ gW (Fin.last m))
    infer_instance
  · intro i
    haveI := (hZ_int i).1
    haveI := (hZ_int i).2
    haveI := (hZ_sep i).1
    haveI := (hZ_sep i).2
    haveI := (hZ_ft i).1
    haveI := (hZ_ft i).2
    haveI := (hZ_qc i).1
    haveI := (hZ_qc i).2
    haveI := hY_int i.castSucc
    haveI := hY_int i.succ
    haveI := hY_sep i.castSucc
    haveI := hY_sep i.succ
    haveI := hY_ft i.castSucc
    haveI := hY_ft i.succ
    haveI := hY_smooth i.castSucc
    haveI := hY_smooth i.succ
    haveI := hY_proper i.castSucc
    haveI := hY_proper i.succ
    haveI := hYsep i.castSucc
    haveI := hYsep i.succ
    haveI := hYft i.castSucc
    haveI := hYft i.succ
    haveI : IsLocallyNoetherian (Y i.castSucc) :=
      LocallyOfFiniteType.isLocallyNoetherian (y i.castSucc)
    haveI : IsLocallyNoetherian (Y i.succ) :=
      LocallyOfFiniteType.isLocallyNoetherian (y i.succ)
    haveI := (hZ_smooth i).1
    haveI := (hZ_smooth i).2
    obtain ⟨em, hem⟩ := hrms i
    obtain ⟨ep, hep⟩ := hrps i
    have hrm_proper : IsProper (rm i) := by
      haveI := (Sm i).isProper_composite
      have : rm i = em.inv ≫ (Sm i).composite := by rw [← hem, Iso.inv_hom_id_assoc]
      rw [this]
      infer_instance
    have hrp_proper : IsProper (rp i) := by
      haveI := (Sp i).isProper_composite
      have : rp i = ep.inv ≫ (Sp i).composite := by rw [← hep, Iso.inv_hom_id_assoc]
      rw [this]
      infer_instance
    have hZm_proper : IsProper (Z i).1.hom := by
      rw [← hrm i]
      infer_instance
    have hZp_proper : IsProper (Z i).2.hom := by
      rw [← hrp i]
      infer_instance
    haveI : Scheme.IsSeparated (Z i).1.left := Scheme.IsSeparated.of_isSeparated (Z i).1.hom
    haveI : Scheme.IsSeparated (Z i).2.left := Scheme.IsSeparated.of_isSeparated (Z i).2.hom
    haveI : FiniteType (Z i).1.hom := {}
    haveI : FiniteType (Z i).2.hom := {}
    have hdomψ : (ψ i).IsDominant := (H i).1.isDominant
    refine ⟨(Z i).1, (Z i).2,
      ⟨inferInstance, hZm_proper, inferInstance, inferInstance, inferInstance⟩,
      ⟨inferInstance, hZp_proper, inferInstance, inferInstance, inferInstance⟩,
      rm i, rp i, (hrm i).symm, (hrp i).symm, ?_, ?_, UZm i, UZp i, ψ i, hdomψ, (H i).1,
      ?_, ?_, ?_⟩
    · refine blowupChain_of_blowUpSequence (Sm i) (hSm i) (hnm i) (hstm i) (hstgm i) (rm i)
        (hrm i).symm em hem _ (fun j => ?_)
      rw [hpre]
      exact hdm i j
    · refine blowupChain_of_blowUpSequence (Sp i) (hSp i) (hnp i) (hstp i) (hstgp i) (rp i)
        (hrp i).symm ep hep _ (fun j => ?_)
      rw [hpre]
      exact hdp i j
    · rw [Scheme.Hom.comp_preimage, hpre, ← Scheme.Hom.comp_preimage]
      exact (H i).2.1
    · rw [Scheme.Hom.comp_preimage, hpre, ← Scheme.Hom.comp_preimage]
      exact (H i).2.2
    · haveI := hdom_m i
      haveI : (φ i).toRationalMap.IsDominant := hPIdom (φ i)
      haveI : (plusIso i).toRationalMap.IsDominant := hPIdom (plusIso i)
      haveI : (plusIso i).symm.toRationalMap.IsDominant :=
        hPIdom (plusIso i).symm
      have key := toRationalMap_comp_through_partialIso (rm i ≫ ρ i.castSucc)
        (rp i ≫ ρ i.succ) (φ i) (plusIso i) (gW i.castSucc) (gW i.succ) (hφ_base i)
        (hplus_rat i)
      simp only [hψ i, ← Category.assoc]
      exact key

end HodgeAtoms
