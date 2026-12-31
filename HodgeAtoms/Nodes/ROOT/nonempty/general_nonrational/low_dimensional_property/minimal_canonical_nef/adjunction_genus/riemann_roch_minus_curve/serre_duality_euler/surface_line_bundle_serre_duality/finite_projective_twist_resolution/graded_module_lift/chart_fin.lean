module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Modules.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import Oka.AlgebraicGeometry.Modules.CoherentPushforward
import Oka.AlgebraicGeometry.Modules.TildeExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence.pushforward_finite_kernel_type.projective_space_locally_noetherian

/-!
# Finite sections and canonical comparisons on projective coordinate charts

The ambient scheme is Proj of the standard graded complex polynomial ring.
Its chart rings and chart immersions are Mathlib's homogeneous localizations
and `Proj.awayι`. Invertibility is Tau Ceti's locally free rank-one predicate.
Restriction and localization use Hironaka's existing module-sheaf API.

The closed embedding supplies projectivity of the surface. The smoothness
hypothesis has relative dimension two; connectedness is retained explicitly.
The comparison is the canonical tilde-Gamma counit, not an arbitrary sheaf
isomorphism. The chart ring acts through the canonical `Proj.awayToSection`.
The element used on each overlap is the degree-zero fraction x_k/x_j.

This declaration states the full claim. Its proof remains open.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.finite_projective_twist_resolution.graded_module_lift.chart_fin.invertible_input_coherent"]
theorem chart_fin_invertible_input_coherent (N : ℕ) (S : Scheme)
    (i : S ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    [IsClosedImmersion i] (M : S.Modules)
    [TauCeti.SheafOfModules.IsInvertible M] : SheafOfModules.IsCoherent M := by
  have : IsLocallyNoetherian
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) : Scheme) :=
    projective_space_locally_noetherian ℂ N
  have : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian i
  have hFinite : M.IsFiniteType := by
    obtain ⟨q, hq⟩ :=
      TauCeti.SheafOfModules.IsInvertible.exists_isInvertible (M := M)
    refine ⟨q, { isFiniteType := fun j => ?_ }⟩
    refine ⟨Finite.of_injective (fun _ => PUnit.unit) ?_⟩
    intro a b _
    exact (hq.basisSubsingleton j).elim a b
  have hqc : M.IsQuasicoherent := by
    obtain ⟨q, hq⟩ :=
      TauCeti.SheafOfModules.IsInvertible.exists_isInvertible (M := M)
    exact (@SheafOfModules.LocalGeneratorsData.quasiCoherentData
      _ _ _ _ _ _ _ q hq.isLocallyFreeData).isQuasicoherent
  exact @qc_finite_type_is_coherent_module S ‹IsLocallyNoetherian S› M hqc hFinite

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.finite_projective_twist_resolution.graded_module_lift.chart_fin.pushforward_chart_data"]
theorem chart_fin_pushforward_chart_data (N : ℕ) (S : Scheme)
    (i : S ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ))
    [IsClosedImmersion i] (M : S.Modules) (hM : SheafOfModules.IsCoherent M) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let P := Proj A
    let F := (Scheme.Modules.pushforward i).obj M
    F.IsQuasicoherent ∧
      ∀ j : Fin (N + 1),
        let D := Proj.basicOpen A (MvPolynomial.X j)
        let Aj := HomogeneousLocalization.Away A (MvPolynomial.X j)
        let ρ := Proj.awayToSection A (MvPolynomial.X j)
        (letI := Module.compHom Γ(F, D) ρ.hom
         Module.Finite Aj Γ(F, D)) := by
  intro A P F
  have : IsLocallyNoetherian (P : Scheme) := projective_space_locally_noetherian ℂ N
  have : SheafOfModules.IsCoherent M := hM
  have hFcoh : SheafOfModules.IsCoherent F :=
    @AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion S P i M ‹IsClosedImmersion i›
      ‹IsLocallyNoetherian P› hM
  have : F.IsQuasicoherent :=
    @Scheme.Modules.isQuasicoherent_of_isCoherent P F hFcoh
  have : F.IsFiniteType := hFcoh.isFiniteType
  refine ⟨inferInstance, fun j => ?_⟩
  intro D Aj ρ
  have hj : MvPolynomial.X j ∈ A 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
  have hD : IsAffineOpen D := Proj.isAffineOpen_basicOpen A (MvPolynomial.X j) hj (by decide)
  have hfin_spec :
      Module.Finite Γ(P, D) (moduleSpecΓFunctor.obj (F.restrict hD.fromSpec) : Type _) :=
    Scheme.Modules.module_finite_Γ_restrict hD.fromSpec F
  have hle₁ : hD.fromSpec ''ᵁ (⊤ : (Spec Γ(P, D)).Opens) ≤ D := hD.fromSpec_image_le ⊤
  have hle₂ : D ≤ hD.fromSpec ''ᵁ (⊤ : (Spec Γ(P, D)).Opens) := hD.le_fromSpec_image_top
  let eD : (moduleSpecΓFunctor.obj (F.restrict hD.fromSpec) : Type _) ≃ₗ[Γ(P, D)]
      Γ(F, D) :=
    { toFun := fun x => TopCat.Presheaf.restrictOpen (show Γ(F, hD.fromSpec ''ᵁ ⊤) from x) D hle₂
      invFun := fun x => TopCat.Presheaf.restrictOpen x (hD.fromSpec ''ᵁ ⊤) hle₁
      left_inv := fun x => by
        change TopCat.Presheaf.restrictOpen
          (TopCat.Presheaf.restrictOpen (show Γ(F, hD.fromSpec ''ᵁ ⊤) from x) D hle₂)
          (hD.fromSpec ''ᵁ ⊤) hle₁ = (show Γ(F, hD.fromSpec ''ᵁ ⊤) from x)
        rw [Scheme.Modules.mres_res, Scheme.Modules.mres_self]
      right_inv := fun x => by
        change TopCat.Presheaf.restrictOpen
          (TopCat.Presheaf.restrictOpen x (hD.fromSpec ''ᵁ ⊤) hle₁) D hle₂ = x
        rw [Scheme.Modules.mres_res, Scheme.Modules.mres_self]
      map_add' := fun x y => Scheme.Modules.mres_add F hle₂ x y
      map_smul' := fun r x => by
        have hsmul : (show Γ(F, hD.fromSpec ''ᵁ ⊤) from (r • x : moduleSpecΓFunctor.obj (F.restrict hD.fromSpec))) =
            TopCat.Presheaf.restrictOpen r _ hle₁ • (show Γ(F, hD.fromSpec ''ᵁ ⊤) from x) :=
          IsAffineOpen.smul_restrict_fromSpec hD F ⊤ r x
        change TopCat.Presheaf.restrictOpen
          (show Γ(F, hD.fromSpec ''ᵁ ⊤) from (r • x : moduleSpecΓFunctor.obj (F.restrict hD.fromSpec))) D hle₂ =
          r • TopCat.Presheaf.restrictOpen (show Γ(F, hD.fromSpec ''ᵁ ⊤) from x) D hle₂
        rw [hsmul, Scheme.Modules.mres_smul, Scheme.Modules.ores_res, Scheme.Modules.ores_self] }
  have hfin_D : Module.Finite Γ(P, D) Γ(F, D) := Module.Finite.equiv eD
  let : Module Aj Γ(F, D) := Module.compHom Γ(F, D) ρ.hom
  let eRing : Aj ≃+* Γ(P, D) :=
    (Proj.basicOpenIsoAway A (MvPolynomial.X j) hj (by decide)).commRingCatIsoToRingEquiv
  have heRing_apply : ∀ a : Aj, eRing a = ρ a := fun _ => rfl
  obtain ⟨s, hs⟩ := hfin_D
  refine ⟨⟨s, eq_top_iff.mpr fun x _ => ?_⟩⟩
  have hx : x ∈ Submodule.span Γ(P, D) (s : Set Γ(F, D)) := hs.symm ▸ Submodule.mem_top
  refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
    (fun y z _ _ hy hz => Submodule.add_mem _ hy hz) (fun r y _ hy => ?_) hx
  have hr : r • y = (eRing.symm r) • y := by
    change r • y = ρ (eRing.symm r) • y
    rw [← heRing_apply, eRing.apply_symm_apply]
  rw [hr]
  exact Submodule.smul_mem _ _ hy

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.finite_projective_twist_resolution.graded_module_lift.chart_fin.chart_overlap_localization"]
theorem chart_fin_chart_overlap_localization (N : ℕ) (F : (Proj
    (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)).Modules)
    (hcmp : ∀ j : Fin (N + 1),
      IsIso (F.restrict
        (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ)
          (MvPolynomial.X j) (m := 1)
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
            (MvPolynomial.isHomogeneous_X ℂ j))
          (show 0 < (1 : ℕ) from by decide))).fromTildeΓ) :
    ∀ j : Fin (N + 1),
      let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
      let D := Proj.basicOpen A (MvPolynomial.X j)
      let Aj := HomogeneousLocalization.Away A (MvPolynomial.X j)
      ∀ k : Fin (N + 1),
        let ratio : Aj := HomogeneousLocalization.mk
          { deg := 1
            num := ⟨MvPolynomial.X k,
              (MvPolynomial.mem_homogeneousSubmodule 1 _).2
                (MvPolynomial.isHomogeneous_X ℂ k)⟩
            den := ⟨MvPolynomial.X j,
              (MvPolynomial.mem_homogeneousSubmodule 1 _).2
                (MvPolynomial.isHomogeneous_X ℂ j)⟩
            den_mem := ⟨1, by simp⟩ }
        let r : Γ(Proj A, D) := Proj.awayToSection A (MvPolynomial.X j) ratio
        let Dk := Proj.basicOpen A (MvPolynomial.X k)
        (Proj A).basicOpen r = D ⊓ Dk ∧
          (letI := Module.compHom Γ(F, D ⊓ Dk)
             ((Proj A).presheaf.map
               (homOfLE (inf_le_left : D ⊓ Dk ≤ D)).op).hom
           IsLocalizedModule (Submonoid.powers r)
             (F.resₗ (inf_le_left : D ⊓ Dk ≤ D))) := by
  intro j A D Aj k ratio r Dk
  have hj : MvPolynomial.X j ∈ A 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2
      (MvPolynomial.isHomogeneous_X ℂ j)
  let f : Spec (.of Aj) ⟶ Proj A := Proj.awayι A (MvPolynomial.X j) hj (by decide)
  let hD : IsAffineOpen D := Proj.isAffineOpen_basicOpen A (MvPolynomial.X j) hj (by decide)
  have hChart : (F.restrict f).IsQuasicoherent :=
    (isQuasicoherent_iff_isIso_fromTildeΓ (F.restrict f)).mpr (hcmp j)
  let : (F.restrict f).IsQuasicoherent := hChart
  let e : Spec Γ(Proj A, D) ⟶ Spec (.of Aj) :=
    hD.isoSpec.inv ≫ (Proj.basicOpenIsoSpec A (MvPolynomial.X j) hj (by decide)).hom
  have he : e ≫ f = hD.fromSpec := by
    simp only [e, f, Proj.awayι, Category.assoc, Iso.hom_inv_id_assoc]
    exact hD.isoSpec_inv_ι
  have hCanonical : (F.restrict hD.fromSpec).IsQuasicoherent := by
    have hComp : (F.restrict (e ≫ f)).IsQuasicoherent :=
      (SheafOfModules.isQuasicoherent _).prop_of_iso
        ((Scheme.Modules.restrictFunctorComp e f).app F).symm (by
          change ((F.restrict f).restrict e).IsQuasicoherent
          infer_instance)
    exact (SheafOfModules.isQuasicoherent _).prop_of_iso
      ((Scheme.Modules.restrictFunctorCongr he).app F) hComp
  let : (F.restrict hD.fromSpec).IsQuasicoherent := hCanonical
  have hk : MvPolynomial.X k ∈ A 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2
      (MvPolynomial.isHomogeneous_X ℂ k)
  have hRatio : HomogeneousLocalization.Away.isLocalizationElem hj hk = ratio := by
    apply HomogeneousLocalization.val_injective
    simp [HomogeneousLocalization.Away.isLocalizationElem,
      HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_mk, ratio]
  let b := (Proj.basicOpenIsoSpec A (MvPolynomial.X j) hj (by decide)).hom
  have hb : b ≫ f = D.ι := by
    simp only [b, f, Proj.awayι, Iso.hom_inv_id_assoc]
    rfl
  have hPre : f ⁻¹ᵁ Dk = PrimeSpectrum.basicOpen ratio := by
    simpa only [f, Dk, hRatio] using
      (Proj.awayι_preimage_basicOpen A hj (by decide) hk (by decide))
  have hSection : b ⁻¹ᵁ PrimeSpectrum.basicOpen ratio =
      D.ι ⁻¹ᵁ (Proj A).basicOpen r := by
    change D.toSpecΓ ⁻¹ᵁ PrimeSpectrum.basicOpen r = _
    exact Scheme.Opens.toSpecΓ_preimage_basicOpen D r
  have hBasic : (Proj A).basicOpen r = D ⊓ Dk := by
    have hEq : D.ι ⁻¹ᵁ (Proj A).basicOpen r = D.ι ⁻¹ᵁ Dk := by
      rw [← hSection, ← hb, Scheme.Hom.comp_preimage, hPre]
    have hImage := congrArg (fun U => D.ι ''ᵁ U) hEq
    simpa only [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
      inf_eq_right.mpr ((Proj A).basicOpen_le r)] using hImage
  refine ⟨hBasic, ?_⟩
  have hLoc := (F.isLocalizedModule_restrict_fromSpec_iff hD r).mp
    ((isIso_fromTildeΓ_iff_isLocalizing (F.restrict hD.fromSpec)).mp inferInstance r)
  have hEqLoc (U : (Proj A).Opens) (hU : U = (Proj A).basicOpen r) (hle : U ≤ D) :
      letI := Module.compHom Γ(F, U) ((Proj A).presheaf.map (homOfLE hle).op).hom
      IsLocalizedModule (Submonoid.powers r) (F.resₗ hle) := by
    subst hU
    exact hLoc
  exact hEqLoc (D ⊓ Dk) hBasic.symm inf_le_left

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.finite_projective_twist_resolution.graded_module_lift.chart_fin"]
theorem chart_fin (N : ℕ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ
    let P := Proj A
    let p : P ⟶ Spec (.of ℂ) :=
      Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (A 0)))
    ∀ (S : Scheme) (i : S ⟶ P),
      SmoothOfRelativeDimension 2 (i ≫ p) → ConnectedSpace S →
      IsClosedImmersion i →
      ∀ (M : S.Modules), TauCeti.SheafOfModules.IsInvertible M →
      let F := (Scheme.Modules.pushforward i).obj M
      F.IsQuasicoherent ∧
      ∀ j : Fin (N + 1),
        let D := Proj.basicOpen A (MvPolynomial.X j)
        let Aj := HomogeneousLocalization.Away A (MvPolynomial.X j)
        let ρ := Proj.awayToSection A (MvPolynomial.X j)
        (letI := Module.compHom Γ(F, D) ρ.hom
         Module.Finite Aj Γ(F, D)) ∧
        (let f : Spec (.of Aj) ⟶ P :=
         Proj.awayι A (MvPolynomial.X j) (m := 1)
             ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
               (MvPolynomial.isHomogeneous_X ℂ j))
             (show 0 < (1 : ℕ) from by decide)
         letI : IsOpenImmersion f := by
           change IsOpenImmersion (Proj.awayι A (MvPolynomial.X j)
             ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
               (MvPolynomial.isHomogeneous_X ℂ j))
             (show 0 < (1 : ℕ) from by decide))
           infer_instance
         IsIso (F.restrict f).fromTildeΓ) ∧
        ∀ k : Fin (N + 1),
          let ratio : Aj := HomogeneousLocalization.mk
            { deg := 1
              num := ⟨MvPolynomial.X k,
                (MvPolynomial.mem_homogeneousSubmodule 1 _).2
                  (MvPolynomial.isHomogeneous_X ℂ k)⟩
              den := ⟨MvPolynomial.X j,
                (MvPolynomial.mem_homogeneousSubmodule 1 _).2
                  (MvPolynomial.isHomogeneous_X ℂ j)⟩
              den_mem := ⟨1, by simp⟩ }
          let r : Γ(P, D) := ρ ratio
          let Dk := Proj.basicOpen A (MvPolynomial.X k)
          P.basicOpen r = D ⊓ Dk ∧
          (letI := Module.compHom Γ(F, D ⊓ Dk)
             (P.presheaf.map (homOfLE (inf_le_left : D ⊓ Dk ≤ D)).op).hom
           IsLocalizedModule (Submonoid.powers r)
             (F.resₗ (inf_le_left : D ⊓ Dk ≤ D))) := by
  intro A P p S i hSmooth hConnected hClosed M hM
  let F := (Scheme.Modules.pushforward i).obj M
  have hInput : SheafOfModules.IsCoherent M :=
    @chart_fin_invertible_input_coherent N S i hClosed M hM
  have hData : F.IsQuasicoherent ∧
      ∀ j : Fin (N + 1),
        let D := Proj.basicOpen A (MvPolynomial.X j)
        let Aj := HomogeneousLocalization.Away A (MvPolynomial.X j)
        let ρ := Proj.awayToSection A (MvPolynomial.X j)
        (letI := Module.compHom Γ(F, D) ρ.hom
         Module.Finite Aj Γ(F, D)) := by
    exact @chart_fin_pushforward_chart_data N S i hClosed M hInput
  have hcmp : ∀ j : Fin (N + 1),
      let f : Spec (.of (HomogeneousLocalization.Away A (MvPolynomial.X j))) ⟶ P :=
        Proj.awayι A (MvPolynomial.X j) (m := 1)
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
            (MvPolynomial.isHomogeneous_X ℂ j))
          (show 0 < (1 : ℕ) from by decide)
      IsIso (F.restrict f).fromTildeΓ := by
    intro j
    let f : Spec (.of (HomogeneousLocalization.Away A (MvPolynomial.X j))) ⟶ P :=
      Proj.awayι A (MvPolynomial.X j) (m := 1)
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X ℂ j))
        (show 0 < (1 : ℕ) from by decide)
    have hOpen : IsOpenImmersion f := by
      change IsOpenImmersion (Proj.awayι A (MvPolynomial.X j)
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).2
          (MvPolynomial.isHomogeneous_X ℂ j))
        (show 0 < (1 : ℕ) from by decide))
      infer_instance
    have hRestrict : (F.restrict f).IsQuasicoherent :=
      @Scheme.Modules.isQuasicoherent_restrictFunctor _ _ f hOpen F hData.1
    exact (AlgebraicGeometry.isQuasicoherent_iff_isIso_fromTildeΓ _).mp hRestrict
  have hOverlap := chart_fin_chart_overlap_localization N F hcmp
  refine ⟨hData.1, ?_⟩
  intro j
  refine ⟨hData.2 j, ?_⟩
  refine ⟨hcmp j, ?_⟩
  exact hOverlap j

end HodgeAtoms
