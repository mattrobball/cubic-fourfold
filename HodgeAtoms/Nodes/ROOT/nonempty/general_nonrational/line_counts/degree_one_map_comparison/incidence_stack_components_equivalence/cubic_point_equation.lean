module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.p1_charts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.field_linear_forms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_forward.cubic_line_factorization
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison.api
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ChartEquality
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import TauCeti.RingTheory.GradedAlgebra.Quotient
import StacksFrontier.AlgebraicGeometry.Curves.LinearSystemScheme.ProjCharts
import StacksFrontier.RingTheory.HomogeneousLocalization.AwayDirectLimit

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- If a projective coordinate point `z` over a `ℂ`-algebra `B` with `z s = 1` factors through
the cubic hypersurface of a homogeneous cubic `F` (via the standard projective comparison), then
`F(z) = 0`. -/
theorem cubicPoint_aeval_eq_zero_of_factors_cubic
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    {B : Type} [CommRing B] [Algebra ℂ B]
    (z : Fin 6 → B) (hz : Ideal.span (Set.range z) = ⊤)
    (s : Fin 6) (hzs : z s = 1)
    (hfac : ∃ f : Spec (CommRingCat.of B) ⟶
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left,
      f ≫ cubicHypersurfaceInclusion F hF hhom ≫ (standardProjectiveComparison 5).hom =
        projectiveCoordinatePoint (R := ℂ) z hz) :
    MvPolynomial.aeval z F = 0 := by
  classical
  let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) :=
    Ideal.homogeneous_span 𝒜 {F} (by rintro x rfl; exact ⟨3, hhom⟩)
  let q : MvPolynomial (Fin 6) ℂ →ₐ[ℂ] (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F}) :=
    Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F})
  letI : GradedRing ℬ :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
  have hXs : (MvPolynomial.X s : MvPolynomial (Fin 6) ℂ) ∈ 𝒜 1 :=
    Proj.X_mem_one ℂ s
  have hqXs : q (MvPolynomial.X s) ∈ ℬ 1 :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hXs
  obtain ⟨e, happ⟩ := cubicHypersurfaceInclusion_awayToSection_appLE F hF hhom
    (MvPolynomial.X s) one_pos hXs
  let inc : Proj ℬ ⟶ Proj 𝒜 := cubicHypersurfaceInclusion F hF hhom
  let U : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (MvPolynomial.X s)
  let V : (Proj ℬ).Opens := Proj.basicOpen ℬ (q (MvPolynomial.X s))
  have he : V ≤ inc ⁻¹ᵁ U := e.ge
  let α : CommRingCat.of (Away 𝒜 (MvPolynomial.X s)) ⟶
      CommRingCat.of (Away ℬ (q (MvPolynomial.X s))) :=
    (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X s) hXs one_pos).hom ≫
      inc.appLE U V he ≫
      (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv
  have hres_toSpecΓ : inc.resLE U V he ≫ U.toSpecΓ = V.toSpecΓ ≫ Spec.map (inc.appLE U V he) := by
    dsimp only [Scheme.Opens.toSpecΓ]
    rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp, Category.assoc, ← Spec.map_comp]
    congr 2
    dsimp only [Scheme.Hom.appTop]
    rw [Scheme.Hom.resLE_app_top, Iso.inv_hom_id_assoc]
  have hSpec_α : (Proj.basicOpenIsoSpec ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv ≫
      inc.resLE U V he ≫ (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X s) hXs one_pos).hom =
      Spec.map α := by
    rw [Iso.inv_comp_eq]
    dsimp only [α]
    rw [Proj.basicOpenIsoSpec_hom, Proj.basicOpenIsoSpec_hom]
    dsimp only [Proj.basicOpenToSpec]
    have hspec : Spec.map ((Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X s) hXs one_pos).hom ≫
          inc.appLE U V he ≫
          (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv) =
        Spec.map (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv ≫
          Spec.map (inc.appLE U V he) ≫
          Spec.map (Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X s) hXs one_pos).hom := by
      rw [Spec.map_comp, Spec.map_comp, Category.assoc]
    have hcancel : Spec.map (Proj.awayToSection ℬ (q (MvPolynomial.X s))) ≫
        Spec.map (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv = 𝟙 _ := by
      rw [← Spec.map_comp, ← Proj.basicOpenIsoAway_hom ℬ (q (MvPolynomial.X s)) hqXs one_pos,
        Iso.inv_hom_id, Spec.map_id]
    rw [Category.assoc, hspec, reassoc_of% hcancel, Proj.basicOpenIsoAway_hom,
      reassoc_of% hres_toSpecΓ]
  have haway_comp : Proj.awayι ℬ (q (MvPolynomial.X s)) hqXs one_pos ≫ inc =
      Spec.map α ≫ Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos := by
    calc
      Proj.awayι ℬ (q (MvPolynomial.X s)) hqXs one_pos ≫ inc
          = (Proj.basicOpenIsoSpec ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv ≫ V.ι ≫ inc := by
              rw [Proj.awayι, Category.assoc]
      _ = (Proj.basicOpenIsoSpec ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv ≫
            inc.resLE U V he ≫ U.ι := by
              rw [Scheme.Hom.resLE_comp_ι]
      _ = (Proj.basicOpenIsoSpec ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv ≫
            inc.resLE U V he ≫
            (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X s) hXs one_pos).hom ≫
            Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos := by
              rw [Proj.awayι, Iso.hom_inv_id_assoc]
      _ = ((Proj.basicOpenIsoSpec ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv ≫
            inc.resLE U V he ≫
            (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X s) hXs one_pos).hom) ≫
            Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos := by
              rw [Category.assoc, Category.assoc]
      _ = Spec.map α ≫ Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos := by rw [hSpec_α]
  let ev : MvPolynomial (Fin 6) ℂ →+* B := MvPolynomial.eval₂Hom (algebraMap ℂ B) z
  have hev_top : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map ev = ⊤ := by
    have hmem : (1 : B) ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map ev := by
      have hXs_irrel : (MvPolynomial.X s : MvPolynomial (Fin 6) ℂ) ∈
          (HomogeneousIdeal.irrelevant 𝒜).toIdeal :=
        HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 one_pos hXs
      have hevXs : ev (MvPolynomial.X s) = 1 := by simp [ev, hzs]
      rw [← hevXs]
      exact Ideal.mem_map_of_mem ev hXs_irrel
    exact Ideal.eq_top_of_isUnit_mem _ hmem isUnit_one
  have hunitA : IsUnit (ev (MvPolynomial.X s)) := by
    simp [ev, hzs]
  have hunitA_eq : hunitA.unit = 1 := by
    apply Units.ext
    simp [ev, hzs]
  have hrhs : Proj.fromOfGlobalSections 𝒜
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp ev)
        (irrelevant_ideal_map_eval₂Hom_eq_top (R := ℂ) (A := B) z hz) =
      Spec.map (CommRingCat.ofHom (Away.lift 𝒜 ev hunitA)) ≫
        Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos :=
    Proj.fromOfGlobalSections_Spec_eq_awayLift ev hev_top one_pos hXs hunitA
  let p := projectiveCoordinatePoint (R := ℂ) z hz
  have hp_inv : p ≫ (standardProjectiveComparison 5).inv =
      Proj.fromOfGlobalSections 𝒜
        ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp ev)
        (irrelevant_ideal_map_eval₂Hom_eq_top (R := ℂ) (A := B) z hz) := by
    have h1 : Proj.fromOfGlobalSections 𝒜
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp ev)
          (irrelevant_ideal_map_eval₂Hom_eq_top (R := ℂ) (A := B) z hz) ≫
        (projectiveSpaceProjIso (Fin 6) ℂ).hom = p := by
      rw [← projectiveCoordinatePoint_comp_projectiveSpaceProjIso_inv (R := ℂ) z hz]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      rfl
    have h2 : Proj.fromOfGlobalSections 𝒜
          ((Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom.comp ev)
          (irrelevant_ideal_map_eval₂Hom_eq_top (R := ℂ) (A := B) z hz) ≫
        (standardProjectiveComparison 5).hom = p := by
      rw [standardProjectiveComparison_eq_projectiveSpaceProjIso]
      exact h1
    exact ((Iso.eq_comp_inv (standardProjectiveComparison 5)).mpr h2).symm
  obtain ⟨h, hh⟩ := hfac
  let hP : Spec (CommRingCat.of B) ⟶ Proj ℬ := h
  have hhP : hP ≫ inc ≫ (standardProjectiveComparison 5).hom = p := hh
  have hcomp_inv : hP ≫ inc = p ≫ (standardProjectiveComparison 5).inv := by
    have hhP' : (hP ≫ inc) ≫ (standardProjectiveComparison 5).hom = p :=
      (Category.assoc hP inc (standardProjectiveComparison 5).hom).trans hhP
    exact (Iso.eq_comp_inv (standardProjectiveComparison 5)).mpr hhP'
  have hcall' : hP ≫ inc =
      Spec.map (CommRingCat.ofHom (Away.lift 𝒜 ev hunitA)) ≫
        Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos := by
    rw [hcomp_inv.trans hp_inv, hrhs]
  have he_eq : inc ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X s) =
      Proj.basicOpen ℬ (q (MvPolynomial.X s)) := e
  have hpre_top : hP ⁻¹ᵁ Proj.basicOpen ℬ (q (MvPolynomial.X s)) = ⊤ := by
    have haway_pre : (Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos) ⁻¹ᵁ
        Proj.basicOpen 𝒜 (MvPolynomial.X s) = ⊤ := by
      rw [← Proj.opensRange_awayι]
      exact Scheme.Hom.preimage_opensRange _
    calc
      hP ⁻¹ᵁ Proj.basicOpen ℬ (q (MvPolynomial.X s))
          = hP ⁻¹ᵁ (inc ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X s)) := by rw [he_eq]
      _ = (hP ≫ inc) ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X s) := by
            rw [Scheme.Hom.comp_preimage]
      _ = (Spec.map (CommRingCat.ofHom (Away.lift 𝒜 ev hunitA)) ≫
            Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos) ⁻¹ᵁ
            Proj.basicOpen 𝒜 (MvPolynomial.X s) := by rw [hcall']
      _ = (Spec.map (CommRingCat.ofHom (Away.lift 𝒜 ev hunitA))) ⁻¹ᵁ
            ((Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos) ⁻¹ᵁ
              Proj.basicOpen 𝒜 (MvPolynomial.X s)) := by
              rw [Scheme.Hom.comp_preimage]
      _ = ⊤ := by rw [haway_pre]; exact Scheme.Hom.preimage_top _
  have hsub : Set.range hP ⊆ Set.range (Proj.awayι ℬ (q (MvPolynomial.X s)) hqXs one_pos) :=
    Stacks.LinearSystemScheme.range_subset_range_awayι one_pos hqXs hpre_top
  let hlift : Spec (CommRingCat.of B) ⟶
      Spec (CommRingCat.of (Away ℬ (q (MvPolynomial.X s)))) :=
    IsOpenImmersion.lift (Proj.awayι ℬ (q (MvPolynomial.X s)) hqXs one_pos) hP hsub
  have hlift_fac : hlift ≫ Proj.awayι ℬ (q (MvPolynomial.X s)) hqXs one_pos = hP :=
    IsOpenImmersion.lift_fac (Proj.awayι ℬ (q (MvPolynomial.X s)) hqXs one_pos) hP hsub
  have heq_spec : (hlift ≫ Spec.map α) ≫ Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos =
      (Spec.map (CommRingCat.ofHom (Away.lift 𝒜 ev hunitA))) ≫
        Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos := by
    calc
      (hlift ≫ Spec.map α) ≫ Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos
          = hlift ≫ (Proj.awayι ℬ (q (MvPolynomial.X s)) hqXs one_pos ≫ inc) := by
              rw [Category.assoc, ← haway_comp]
      _ = (hlift ≫ Proj.awayι ℬ (q (MvPolynomial.X s)) hqXs one_pos) ≫ inc := by
              rw [Category.assoc]
      _ = hP ≫ inc := congrArg (fun m => m ≫ inc) hlift_fac
      _ = (Spec.map (CommRingCat.ofHom (Away.lift 𝒜 ev hunitA))) ≫
            Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos := hcall'
  have heq_spec' : hlift ≫ Spec.map α =
      Spec.map (CommRingCat.ofHom (Away.lift 𝒜 ev hunitA)) :=
    (cancel_mono (Proj.awayι 𝒜 (MvPolynomial.X s) hXs one_pos)).mp heq_spec
  have hpre_eq := congrArg Spec.preimage heq_spec'
  simp only [Spec.preimage_comp, Spec.preimage_map] at hpre_eq
  have hFmem : F ∈ 𝒜 (3 • 1) := by
    change F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ (3 • 1)
    have h31 : (3 • 1 : ℕ) = 3 := by norm_num
    rw [h31]
    exact hhom
  have hqFmem : q F ∈ ℬ (3 • 1) :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hFmem
  let xA : Away 𝒜 (MvPolynomial.X s) :=
    Away.mk 𝒜 hXs 3 F hFmem
  have hqFzero : q F = 0 := by
    change Ideal.Quotient.mk (Ideal.span {F}) F = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self F
  have happ' : (inc.appLE U V he).hom
        ((Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X s) hXs one_pos).hom.hom xA) =
      (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).hom.hom
        (Away.mk ℬ hqXs 3 (q F) hqFmem) :=
    happ 3 F hFmem
  have hαx : α.hom xA = Away.mk ℬ hqXs 3 (q F) hqFmem := by
    dsimp only [α]
    change (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).inv.hom
      ((inc.appLE U V he).hom
        ((Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X s) hXs one_pos).hom.hom xA)) = _
    rw [happ']
    exact ConcreteCategory.congr_hom
      (Proj.basicOpenIsoAway ℬ (q (MvPolynomial.X s)) hqXs one_pos).hom_inv_id _
  have hmk0 : Away.mk ℬ hqXs 3 (q F) hqFmem = 0 := by
    rw [Stacks.HomogeneousLocalization.Away.mk_eq_zero_iff (𝒜 := ℬ) hqXs 3 (q F) hqFmem]
    exact ⟨0, by simp [hqFzero]⟩
  have hring := congrArg (fun m : CommRingCat.of (Away 𝒜 (MvPolynomial.X s)) ⟶
      CommRingCat.of B => m.hom xA) hpre_eq
  rw [CommRingCat.hom_comp, CommRingCat.hom_ofHom] at hring
  change (Spec.preimage hlift).hom (α.hom xA) =
    (Away.lift 𝒜 ev hunitA) xA at hring
  have hαx0 : α.hom xA = 0 := hαx.trans hmk0
  rw [hαx0, map_zero] at hring
  have hβzero : Away.lift 𝒜 ev hunitA xA = 0 := hring.symm
  dsimp only [xA] at hβzero
  rw [Away.lift_mk ev hunitA hXs 3 F hFmem] at hβzero
  rw [hunitA_eq] at hβzero
  simp at hβzero
  rw [MvPolynomial.aeval_def]
  exact hβzero

end HodgeAtoms
