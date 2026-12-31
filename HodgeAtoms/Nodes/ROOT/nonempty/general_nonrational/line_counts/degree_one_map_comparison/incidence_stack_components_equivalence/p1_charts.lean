module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Fin.VecNotation
public import TauCeti.AlgebraicGeometry.Scheme.AffinePoints
public import Hironaka.Algebra.Proj.BaseChange
public import Hironaka.Algebra.Proj.Dehomogenize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_proportional
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.local_coordinates
import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Restrict
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

local notation:max "P1" A:max => ProjectiveSpace (Fin 2) (Spec (CommRingCat.of A))
local notation:max "P5" => ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))

/-- Base change of `Proj` along `ULift ℤ → R` identifies `Proj R[X_i]` with
`ProjectiveSpace σ (Spec R)`. -/
noncomputable def projectiveSpaceProjIso (σ : Type) (R : Type) [CommRing R] :
    Proj (MvPolynomial.homogeneousSubmodule σ R) ≅
      ProjectiveSpace.{0, 0} σ (Spec (CommRingCat.of R)) :=
  let R₀ := ULift.{0, 0} ℤ
  let a : R₀ →+* R := (Int.castRingHom R).comp ULift.ringEquiv.toRingHom
  let t : Spec (.of R₀) ≅ ⊤_ Scheme :=
    specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal
  let h := @Proj.isPullback_projMap σ R₀ _ R _ a.toAlgebra
  (h.of_iso
    (P' := Proj (MvPolynomial.homogeneousSubmodule σ R))
    (X' := Spec (.of R))
    (Y' := Proj (MvPolynomial.homogeneousSubmodule σ R₀))
    (Z' := ⊤_ Scheme)
    (fst' := Proj.projToSpec σ R)
    (snd' := @Proj.projMap σ R₀ _ R _ a.toAlgebra)
    (f' := terminal.from (Spec (.of R)))
    (g' := terminal.from (Proj (MvPolynomial.homogeneousSubmodule σ R₀)))
    (Iso.refl _) (Iso.refl _) (Iso.refl _) t
    (by simp) (by simp) (by exact Subsingleton.elim _ _) (by exact Subsingleton.elim _ _)).isoPullback

/-- Compatibility of `projectiveSpaceProjIso` with the structure morphism. -/
lemma projectiveSpaceProjIso_hom_toBase (σ : Type) (R : Type) [CommRing R] :
    (projectiveSpaceProjIso σ R).hom ≫ ProjectiveSpace.toBase σ (Spec (CommRingCat.of R)) =
      Proj.projToSpec σ R := by
  unfold projectiveSpaceProjIso
  exact IsPullback.isoPullback_hom_fst _

/-- Compatibility of `projectiveSpaceProjIso` with the projection to the absolute `Proj`. -/
lemma projectiveSpaceProjIso_hom_snd (σ : Type) (R : Type) [CommRing R] :
    (projectiveSpaceProjIso σ R).hom ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of R)))
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule σ (ULift.{0, 0} ℤ)))) =
      @Proj.projMap σ (ULift.{0, 0} ℤ) _ R _
        ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra := by
  unfold projectiveSpaceProjIso
  exact IsPullback.isoPullback_hom_snd _

/-- The standard affine chart `Spec R[y_i : i ≠ s] ⟶ ℙ(σ; Spec R)`. -/
noncomputable def projectiveStandardChart (σ : Type) (R : Type) [CommRing R] (s : σ) :
    Spec (CommRingCat.of (MvPolynomial {i : σ // i ≠ s} R)) ⟶
      ProjectiveSpace.{0, 0} σ (Spec (CommRingCat.of R)) :=
  Spec.map (CommRingCat.ofHom (Proj.dehom R s (X s) rfl).symm.toRingHom) ≫
    Proj.awayι (MvPolynomial.homogeneousSubmodule σ R) (X s)
      (Proj.X_mem_one R s) one_pos ≫
    (projectiveSpaceProjIso σ R).hom

/-- Properties of the standard affine chart of projective space. -/
theorem projectiveStandardChart_props (σ : Type) (R : Type) [CommRing R] (s : σ) :
    IsOpenImmersion (projectiveStandardChart σ R s) ∧
      projectiveStandardChart σ R s ≫
          ProjectiveSpace.toBase σ (Spec (CommRingCat.of R)) =
        Spec.map (CommRingCat.ofHom
          (algebraMap R (MvPolynomial {i : σ // i ≠ s} R))) ∧
      (∀ y : ProjectiveSpace.{0, 0} σ (Spec (CommRingCat.of R)),
        ∃ t : σ, y ∈ Set.range (projectiveStandardChart σ R t).base) ∧
      (∀ y : ProjectiveSpace.{0, 0} σ (Spec (CommRingCat.of R)),
        y ∈ Set.range (projectiveStandardChart σ R s).base ↔
          y ∈ (pullback.snd (terminal.from (Spec (CommRingCat.of R)))
            (terminal.from (Proj (MvPolynomial.homogeneousSubmodule σ (ULift.{0, 0} ℤ))))) ⁻¹ᵁ
            Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ (ULift.{0, 0} ℤ)) (X s)) := by
  have hiso : ∀ t : σ,
      IsIso (Spec.map (CommRingCat.ofHom (Proj.dehom R t (X t) rfl).symm.toRingHom)) := fun t => by
    change IsIso (Spec.map
      (Proj.dehom R t (X t) rfl).symm.toRingEquiv.toCommRingCatIso.hom)
    infer_instance
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := hiso s
    dsimp only [projectiveStandardChart]
    infer_instance
  · dsimp only [projectiveStandardChart]
    simp only [Category.assoc, projectiveSpaceProjIso_hom_toBase,
      Proj.awayι_projToSpec σ R (X s) (Proj.X_mem_one R s), ← Spec.map_comp]
    congr 1
    refine CommRingCat.hom_ext (RingHom.ext fun c => ?_)
    exact (Proj.dehom R s (X s) rfl).symm.commutes c
  · intro y
    let y' := (projectiveSpaceProjIso σ R).inv.base y
    obtain ⟨t, wt, hwt⟩ : ∃ t : σ,
        y' ∈ Set.range (Proj.awayι (MvPolynomial.homogeneousSubmodule σ R)
          (X t) (Proj.X_mem_one R t) one_pos).base := by
      have hc := (Proj.standardCover σ R).covers y'
      exact ⟨(Proj.standardCover σ R).idx y', hc⟩
    have := hiso t
    let eSpec := Spec.map
      (CommRingCat.ofHom (Proj.dehom R t (X t) rfl).symm.toRingHom)
    refine ⟨t, (inv eSpec).base wt, ?_⟩
    dsimp only [projectiveStandardChart]
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      show eSpec.base ((inv eSpec).base wt) = wt from by
        rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl,
      hwt]
    dsimp only [y']
    rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
  · let R₀ := ULift.{0, 0} ℤ
    letI : Algebra R₀ R :=
      ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
    let 𝒜 := MvPolynomial.homogeneousSubmodule σ R₀
    have hstd_snd : projectiveStandardChart σ R s ≫
        pullback.snd (terminal.from (Spec (CommRingCat.of R))) (terminal.from (Proj 𝒜)) =
        Spec.map (CommRingCat.ofHom
          ((Proj.dehom R s (Proj.gradedMap R₀ R (X s))
            (Proj.gradedMap_X R₀ R s)).symm.toRingHom.comp
            (Away.map (Proj.gradedMap R₀ R) (X s)))) ≫
        Proj.awayι 𝒜 (X s) (Proj.X_mem_one R₀ s) one_pos := by
      dsimp only [projectiveStandardChart, ProjectiveSpace]
      rw [Category.assoc, Category.assoc]
      erw [projectiveSpaceProjIso_hom_snd σ R]
      have hgs : Proj.gradedMap R₀ R (X s) = X s := Proj.gradedMap_X R₀ R s
      have hstep : ∀ (g : MvPolynomial σ R) (hg : g = X s),
          Spec.map (CommRingCat.ofHom (Proj.dehom R s g hg).symm.toRingHom) ≫
            Proj.awayι (MvPolynomial.homogeneousSubmodule σ R) g
              (hg ▸ Proj.X_mem_one R s) one_pos =
          Spec.map (CommRingCat.ofHom (Proj.dehom R s (X s) rfl).symm.toRingHom) ≫
            Proj.awayι (MvPolynomial.homogeneousSubmodule σ R) (X s)
              (Proj.X_mem_one R s) one_pos := by
        rintro _ rfl; rfl
      rw [← Category.assoc, ← hstep _ hgs, Category.assoc]
      have hmap := Proj.awayι_comp_map (Proj.gradedMap R₀ R)
        (Proj.irrelevant_le_map_gradedMap σ R₀ R) one_pos (X s)
        (Proj.X_mem_one R₀ s)
      erw [hmap]
      rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
    intro y
    constructor
    · rintro ⟨t, rfl⟩
      change ((projectiveStandardChart σ R s ≫ pullback.snd _ _).base t) ∈
        Proj.basicOpen 𝒜 (X s)
      rw [hstd_snd, Scheme.Hom.comp_apply]
      rw [← Proj.opensRange_awayι 𝒜 (X s) (Proj.X_mem_one R₀ s) one_pos]
      exact ⟨_, rfl⟩
    · intro hy
      let z := (projectiveSpaceProjIso σ R).inv.base y
      have hyz : (projectiveSpaceProjIso σ R).hom.base z = y := by
        dsimp only [z]
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id]; rfl
      have hprojmap : (Proj.projMap σ R₀ R).base z =
          (pullback.snd (terminal.from (Spec (CommRingCat.of R)))
            (terminal.from (Proj 𝒜))).base y := by
        rw [← projectiveSpaceProjIso_hom_snd σ R]
        change (pullback.snd (terminal.from (Spec (CommRingCat.of R)))
          (terminal.from (Proj 𝒜))).base
            ((projectiveSpaceProjIso σ R).hom.base z) = _
        rw [hyz]
      have hzpre : z ∈ (Proj.projMap σ R₀ R) ⁻¹ᵁ Proj.basicOpen 𝒜 (X s) := by
        change (Proj.projMap σ R₀ R).base z ∈ Proj.basicOpen 𝒜 (X s)
        rw [hprojmap]
        exact hy
      have hpre : (Proj.projMap σ R₀ R) ⁻¹ᵁ Proj.basicOpen 𝒜 (X s) =
          Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (X s) := by
        rw [show Proj.projMap σ R₀ R =
            Proj.map (Proj.gradedMap R₀ R) (Proj.irrelevant_le_map_gradedMap σ R₀ R) from rfl,
          Proj.map_preimage_basicOpen]
        exact congrArg (Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R))
          (Proj.gradedMap_X R₀ R s)
      have hz : z ∈ Proj.basicOpen (MvPolynomial.homogeneousSubmodule σ R) (X s) := by
        rw [← hpre]
        exact hzpre
      rw [← Proj.opensRange_awayι (MvPolynomial.homogeneousSubmodule σ R) (X s)
        (Proj.X_mem_one R s) one_pos] at hz
      obtain ⟨w, hw⟩ := hz
      let eSpec := Spec.map
        (CommRingCat.ofHom (Proj.dehom R s (X s) rfl).symm.toRingHom)
      have hiso_s : IsIso eSpec := by
        change IsIso (Spec.map
          (Proj.dehom R s (X s) rfl).symm.toRingEquiv.toCommRingCatIso.hom)
        infer_instance
      let t := (inv eSpec).base w
      refine ⟨t, ?_⟩
      dsimp only [t]
      have ht : eSpec.base ((inv eSpec).base w) = w := by
        rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]; rfl
      have hcalc : (projectiveStandardChart σ R s).base ((inv eSpec).base w) =
          (projectiveSpaceProjIso σ R).hom.base
            ((Proj.awayι (MvPolynomial.homogeneousSubmodule σ R) (X s)
              (Proj.X_mem_one R s) one_pos).base
              (eSpec.base ((inv eSpec).base w))) := by
        dsimp only [projectiveStandardChart]
        rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      rw [hcalc, ht, hw]
      exact hyz

/-- A projective coordinate point whose `s`-th coordinate is a unit factors through the standard
chart at `s`, and conversely every point landing in that chart has `u s` outside its prime. -/
theorem projectiveCoordinatePoint_stdChart {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    {σ : Type} (u : σ → A) (hu : Ideal.span (Set.range u) = ⊤) (s : σ) :
    (∀ (hs : IsUnit (u s)) (g : MvPolynomial {i : σ // i ≠ s} R →ₐ[R] A),
      (∀ i : {i : σ // i ≠ s}, g (X i) * u s = u i.1) →
      projectiveCoordinatePoint (R := R) u hu =
        Spec.map (CommRingCat.ofHom g.toRingHom) ≫ projectiveStandardChart σ R s) ∧
    (∀ w : Spec (CommRingCat.of A),
      (projectiveCoordinatePoint (R := R) u hu).base w ∈
        Set.range (projectiveStandardChart σ R s).base →
      u s ∉ w.asIdeal) := by
  let R₀ := ULift.{0, 0} ℤ
  letI : Algebra R₀ R :=
    ((Int.castRingHom R).comp ULift.ringEquiv.toRingHom).toAlgebra
  let 𝒜 := MvPolynomial.homogeneousSubmodule σ R₀
  have hstd_snd : projectiveStandardChart σ R s ≫
      pullback.snd (terminal.from (Spec (CommRingCat.of R))) (terminal.from (Proj 𝒜)) =
      Spec.map (CommRingCat.ofHom
        ((Proj.dehom R s (Proj.gradedMap R₀ R (X s))
          (Proj.gradedMap_X R₀ R s)).symm.toRingHom.comp
          (Away.map (Proj.gradedMap R₀ R) (X s)))) ≫
      Proj.awayι 𝒜 (X s) (Proj.X_mem_one R₀ s) one_pos := by
    dsimp only [projectiveStandardChart, ProjectiveSpace]
    rw [Category.assoc, Category.assoc]
    erw [projectiveSpaceProjIso_hom_snd σ R]
    have hgs : Proj.gradedMap R₀ R (X s) = X s := Proj.gradedMap_X R₀ R s
    have hstep : ∀ (g : MvPolynomial σ R) (hg : g = X s),
        Spec.map (CommRingCat.ofHom (Proj.dehom R s g hg).symm.toRingHom) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule σ R) g
            (hg ▸ Proj.X_mem_one R s) one_pos =
        Spec.map (CommRingCat.ofHom (Proj.dehom R s (X s) rfl).symm.toRingHom) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule σ R) (X s)
            (Proj.X_mem_one R s) one_pos := by
      rintro _ rfl; rfl
    rw [← Category.assoc, ← hstep _ hgs, Category.assoc]
    have hmap := Proj.awayι_comp_map (Proj.gradedMap R₀ R)
      (Proj.irrelevant_le_map_gradedMap σ R₀ R) one_pos (X s)
      (Proj.X_mem_one R₀ s)
    erw [hmap]
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  obtain ⟨hf, hp⟩ := projectiveCoordinatePoint_snd (R := R) u hu
  let eA := Scheme.ΓSpecIso (CommRingCat.of A)
  let ev : MvPolynomial σ R₀ →+* A :=
    eval₂Hom ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) u
  let f : MvPolynomial σ R₀ →+* Γ(Spec (CommRingCat.of A), ⊤) :=
    eA.inv.hom.comp ev
  constructor
  · intro hs g hg
    apply pullback.hom_ext
    · change projectiveCoordinatePoint (R := R) u hu ≫
          ProjectiveSpace.toBase σ (Spec (CommRingCat.of R)) =
        (Spec.map (CommRingCat.ofHom g.toRingHom) ≫ projectiveStandardChart σ R s) ≫
          ProjectiveSpace.toBase σ (Spec (CommRingCat.of R))
      rw [projectiveCoordinatePoint_toBase, Category.assoc,
        (projectiveStandardChart_props σ R s).2.1, ← Spec.map_comp]
      congr 1
      refine CommRingCat.hom_ext (RingHom.ext fun c => (g.commutes c).symm)
    · dsimp only [ProjectiveSpace] at hp ⊢
      erw [hp]
      erw [Category.assoc]
      erw [hstd_snd]
      rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      have hfu_top : IsUnit (f (X s)) := by
        have : f (X s) = eA.inv.hom (u s) := by simp [f, ev]
        rw [this]; exact hs.map eA.inv.hom.toMonoidHom
      let U := (Spec (CommRingCat.of A)).basicOpen (f (X s))
      have hU : U = ⊤ := Scheme.basicOpen_of_isUnit _ hfu_top
      have hres := congrArg (fun k => k ≫ (Proj.basicOpen 𝒜 (X s)).ι)
        (Proj.fromOfGlobalSections_resLE 𝒜 f hf one_pos (Proj.X_mem_one R₀ s))
      rw [Scheme.Hom.resLE_comp_ι,
        TauCeti.ProjectiveSpectrum.toBasicOpenOfGlobalSections_eq 𝒜 f one_pos
          (Proj.X_mem_one R₀ s),
        Category.assoc, Category.assoc, Proj.basicOpenIsoSpec_inv_ι] at hres
      let r : Γ(Spec (CommRingCat.of A), ⊤) →+* Γ(Spec (CommRingCat.of A), U) :=
        ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op).hom
      have hfu_U : IsUnit ((r.comp f) (X s)) := by
        exact (Spec (CommRingCat.of A)).toRingedSpace.isUnit_res_basicOpen (f (X s))
      have hlift_eq : Away.lift 𝒜 (r.comp f) hfu_U =
          r.comp (Away.lift 𝒜 f hfu_top) := by
        ext z
        obtain ⟨n, p, hp', rfl⟩ := Away.mk_surjective 𝒜 (Proj.X_mem_one R₀ s) z
        rw [Away.lift_mk (r.comp f) hfu_U]
        dsimp only [RingHom.comp_apply]
        rw [Away.lift_mk f hfu_top]
        rw [map_mul]
        congr 1
        have h2 : (↑(hfu_U.unit ^ n)⁻¹ : Γ(Spec (CommRingCat.of A), U)) *
            r (f (X s)) ^ n = 1 := by
          have h0 := Units.inv_mul (hfu_U.unit ^ n)
          rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec] at h0
        have h3 : r ↑(hfu_top.unit ^ n)⁻¹ * r (f (X s)) ^ n = 1 := by
          rw [← map_pow, ← map_mul]
          have : (↑(hfu_top.unit ^ n)⁻¹ : Γ(Spec (CommRingCat.of A), ⊤)) *
              f (X s) ^ n = 1 := by
            have h0 := Units.inv_mul (hfu_top.unit ^ n)
            rwa [Units.val_pow_eq_pow_val, IsUnit.unit_spec] at h0
          rw [this, map_one]
        exact ((hfu_top.map r.toMonoidHom).pow n).mul_right_cancel (h2.trans h3.symm)
      have hU_toSpec : U.toSpecΓ ≫
          Spec.map ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op) =
          U.ι ≫ (Spec (CommRingCat.of A)).toSpecΓ := by
        simp [Scheme.Hom.appLE, Scheme.Hom.resLE]
      erw [hlift_eq, CommRingCat.ofHom_comp, Spec.map_comp_assoc] at hres
      rw [show Spec.map (CommRingCat.ofHom r) =
        Spec.map ((Spec (CommRingCat.of A)).presheaf.map (homOfLE le_top).op) from rfl,
        reassoc_of% hU_toSpec] at hres
      have : IsIso U.ι := by
        rw [hU, ← Scheme.topIso_hom]; infer_instance
      let gTop : Away 𝒜 (X s) →+* Γ(Spec (CommRingCat.of A), ⊤) :=
        Away.lift 𝒜 f hfu_top
      have hfrom : Proj.fromOfGlobalSections 𝒜 f hf =
          (Spec (CommRingCat.of A)).toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (S := Γ(Spec (CommRingCat.of A), ⊤)) gTop) ≫
            Proj.awayι 𝒜 (X s) (Proj.X_mem_one R₀ s) one_pos :=
        (cancel_epi U.ι).mp hres
      rw [hfrom, show (Spec (CommRingCat.of A)).toSpecΓ = Spec.map eA.hom from by
        have := Scheme.isoSpec_Spec_inv (CommRingCat.of A)
        rw [← cancel_mono (Scheme.isoSpec (Spec (CommRingCat.of A))).inv]
        change (Spec (CommRingCat.of A)).isoSpec.hom ≫
            (Spec (CommRingCat.of A)).isoSpec.inv = _
        rw [Iso.hom_inv_id, this, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id],
        ← Spec.map_comp_assoc]
      congr 2
      apply CommRingCat.hom_ext
      refine RingHom.ext fun z => ?_
      obtain ⟨q, rfl⟩ := (Proj.dehom R₀ s (X s) rfl).surjective z
      have heq : (eA.hom.hom.comp gTop).comp
            (Proj.dehom R₀ s (X s) rfl).toRingHom =
          (g.toRingHom.comp
            ((Proj.dehom R s (Proj.gradedMap R₀ R (X s))
              (Proj.gradedMap_X R₀ R s)).symm.toRingHom.comp
              (Away.map (Proj.gradedMap R₀ R) (X s)))).comp
            (Proj.dehom R₀ s (X s) rfl).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · rintro ⟨n⟩
          have h1 : (C (ULift.up n : R₀) :
                MvPolynomial {i // i ≠ s} R₀) =
              (n : MvPolynomial {i // i ≠ s} R₀) := by
            change (C (n : R₀) : MvPolynomial {i // i ≠ s} R₀) = _
            rw [map_intCast]
          rw [h1, map_intCast, map_intCast]
        · intro i
          change eA.hom.hom (Away.lift 𝒜 f hfu_top
              (Proj.dehom R₀ s (X s) rfl (X i))) =
            g ((Proj.dehom R s (Proj.gradedMap R₀ R (X s))
              (Proj.gradedMap_X R₀ R s)).symm
              (Away.map (Proj.gradedMap R₀ R) (X s)
                (Proj.dehom R₀ s (X s) rfl (X i))))
          rw [Proj.dehom_apply, Proj.awayMap_dehomAux]
          have hrhs : (Proj.dehom R s (Proj.gradedMap R₀ R (X s))
              (Proj.gradedMap_X R₀ R s)).symm
              (Proj.dehomAux R s (Proj.gradedMap R₀ R (X s))
                (Proj.gradedMap_X R₀ R s)
                (MvPolynomial.map (algebraMap R₀ R) (X i))) = X i := by
            rw [map_X]
            exact (Proj.dehom R s (Proj.gradedMap R₀ R (X s))
              (Proj.gradedMap_X R₀ R s)).symm_apply_apply (X i)
          rw [hrhs]
          apply hs.mul_right_cancel
          rw [hg i]
          rw [Proj.dehomAux, aeval_X, Proj.mkX,
            Away.lift_mk f hfu_top (Proj.X_mem_one R₀ s) 1 (X i.1)
              (Proj.X_mem_one R₀ i.1)]
          simp only [pow_one, map_mul]
          have hu_eq : u s = eA.hom.hom (f (X s)) := by
            simp [f, ev]
          rw [hu_eq, mul_assoc, ← map_mul, hfu_top.val_inv_mul, map_one, mul_one]
          simp [f, ev]
      exact RingHom.congr_fun heq q
  · rintro w ⟨t, ht⟩
    have hmem : (pullback.snd (terminal.from (Spec (CommRingCat.of R)))
        (terminal.from (Proj 𝒜))).base
        ((projectiveCoordinatePoint (R := R) u hu).base w) ∈ Proj.basicOpen 𝒜 (X s) := by
      rw [← ht]
      change (projectiveStandardChart σ R s ≫ pullback.snd _ _).base t ∈
        Proj.basicOpen 𝒜 (X s)
      rw [hstd_snd, ← Proj.opensRange_awayι 𝒜 (X s) (Proj.X_mem_one R₀ s) one_pos]
      exact ⟨_, rfl⟩
    have hw : w ∈ ((projectiveCoordinatePoint (R := R) u hu ≫ pullback.snd _ _) ⁻¹ᵁ
        Proj.basicOpen 𝒜 (X s)) := hmem
    erw [hp, Proj.fromOfGlobalSections_preimage_basicOpen 𝒜 f hf one_pos
      (Proj.X_mem_one R₀ s)] at hw
    rw [show f (X s) = eA.inv.hom (u s) by simp [f, ev]] at hw
    simp [eA] at hw
    exact hw

/-- Rescaling a family of homogeneous coordinates by a unit does not change the projective
coordinate point. -/
theorem projectiveCoordinatePoint_eq_of_unit_rescaling
    {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {ι : Type} [Fintype ι]
    (u v : ι → A) (hu : Ideal.span (Set.range u) = ⊤)
    (hv : Ideal.span (Set.range v) = ⊤) (c : Aˣ)
    (huv : ∀ k, u k = (c : A) * v k) :
    projectiveCoordinatePoint (R := R) u hu =
      projectiveCoordinatePoint (R := R) v hv := by
  let cK : Γ(Spec (.of A), ⊤)ˣ :=
    c.map (Scheme.ΓSpecIso (.of A)).inv.hom.toMonoidHom
  apply pullback.hom_ext
  · simp [projectiveCoordinatePoint]
  · dsimp only [projectiveCoordinatePoint]
    rw [pullback.lift_snd, pullback.lift_snd]
    refine TauCeti.ProjectiveSpectrum.fromOfGlobalSections_eq_of_unit_rescaling
      (MvPolynomial.homogeneousSubmodule ι (ULift.{0} ℤ)) _ _ cK (fun n a ha => ?_) _
    have hhomA : a.IsHomogeneous n :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mp ha
    have hSc : MvPolynomial.eval₂
          ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) u a =
        (c : A) ^ n * MvPolynomial.eval₂
          ((Int.castRingHom A).comp ULift.ringEquiv.toRingHom) v a := by
      have huEq : u = fun i => (c : A) * v i := funext huv
      rw [huEq]
      rw [← MvPolynomial.eval_map, ← MvPolynomial.eval_map]
      exact (hhomA.map _).eval_smul (c : A) v
    simp only [RingHom.comp_apply, MvPolynomial.coe_eval₂Hom, hSc, map_mul, map_pow, cK,
      Units.val_pow_eq_pow_val, Units.coe_map, MonoidHom.coe_ofClass,
      RingHom.coe_monoidHom_mk]
    rfl

/-- An algebra map sends coordinates generating the unit ideal to coordinates generating the unit
ideal. -/
theorem ideal_span_range_algHom_eq_top {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {ι : Type} (f : A →ₐ[R] B) {x : ι → A}
    (hx : Ideal.span (Set.range x) = ⊤) :
    Ideal.span (Set.range fun i => f (x i)) = ⊤ := by
  rw [show Set.range (fun i => f (x i)) = f.toRingHom '' Set.range x from by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨x i, ⟨i, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩]
  rw [← Ideal.map_span, hx]
  rw [show (⊤ : Ideal A) = Ideal.span {1} from by simp, Ideal.map_span]
  simp

/-- The standard chart at `0` of the projective line over `A`. -/
noncomputable def p1Chart0 (A : Type) [CommRing A] : Spec (CommRingCat.of (Polynomial A)) ⟶ P1 A :=
  projectiveCoordinatePoint (R := A)
    (![1, Polynomial.X] : Fin 2 → Polynomial A)
    (by
      have h1 : (1 : Polynomial A) ∈
          Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial A)) :=
        Ideal.subset_span ⟨0, by simp⟩
      exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- The standard chart at `1` of the projective line over `A`. -/
noncomputable def p1Chart1 (A : Type) [CommRing A] : Spec (CommRingCat.of (Polynomial A)) ⟶ P1 A :=
  projectiveCoordinatePoint (R := A)
    (![Polynomial.X, 1] : Fin 2 → Polynomial A)
    (by
      have h1 : (1 : Polynomial A) ∈
          Ideal.span (Set.range (![Polynomial.X, 1] : Fin 2 → Polynomial A)) :=
        Ideal.subset_span ⟨1, by simp⟩
      exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

/-- The standard basic open chart `D₊(X_s)` of the projective line over `A`. -/
noncomputable def p1ChartOpen (A : Type) [CommRing A] (s : Fin 2) : (P1 A).Opens :=
  (pullback.snd (terminal.from (Spec (CommRingCat.of A)))
    (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0, 0} ℤ))))) ⁻¹ᵁ
    Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0, 0} ℤ))
      (MvPolynomial.X s)

/-- `p1Chart0` is the projective coordinate point `[1 : X]`. -/
theorem p1Chart0_eq (A : Type) [CommRing A] :
    p1Chart0 A = projectiveCoordinatePoint (R := A)
      (![1, Polynomial.X] : Fin 2 → Polynomial A)
      (by
        have h1 : (1 : Polynomial A) ∈
            Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial A)) :=
          Ideal.subset_span ⟨0, by simp⟩
        exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one) := by
  rfl

/-- `p1Chart1` is the projective coordinate point `[X : 1]`. -/
theorem p1Chart1_eq (A : Type) [CommRing A] :
    p1Chart1 A = projectiveCoordinatePoint (R := A)
      (![Polynomial.X, 1] : Fin 2 → Polynomial A)
      (by
        have h1 : (1 : Polynomial A) ∈
            Ideal.span (Set.range (![Polynomial.X, 1] : Fin 2 → Polynomial A)) :=
          Ideal.subset_span ⟨1, by simp⟩
        exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one) := by
  rfl

/-- The two standard charts cover the projective line, and their ranges are the standard basic
opens. -/
theorem p1Charts_props (A : Type) [CommRing A] :
    IsOpenImmersion (p1Chart0 A) ∧
    IsOpenImmersion (p1Chart1 A) ∧
    (∀ y : P1 A, y ∈ Set.range (p1Chart0 A).base ↔ y ∈ p1ChartOpen A 0) ∧
    (∀ y : P1 A, y ∈ Set.range (p1Chart1 A).base ↔ y ∈ p1ChartOpen A 1) ∧
    (∀ y : P1 A, y ∈ Set.range (p1Chart0 A).base ∨
      y ∈ Set.range (p1Chart1 A).base) := by
  classical
  haveI hU0 : Unique {i : Fin 2 // i ≠ 0} :=
    { default := ⟨1, by decide⟩
      uniq := fun i => by
        apply Subtype.ext
        exact Fin.eq_one_of_ne_zero i.1 i.2 }
  haveI hU1 : Unique {i : Fin 2 // i ≠ 1} :=
    { default := ⟨0, by decide⟩
      uniq := fun i => by
        apply Subtype.ext
        by_contra h0
        exact i.2 (Fin.eq_one_of_ne_zero i.1 h0) }
  let g0 : MvPolynomial {i : Fin 2 // i ≠ 0} A ≃ₐ[A] Polynomial A :=
    MvPolynomial.uniqueAlgEquiv A {i : Fin 2 // i ≠ 0}
  let g1 : MvPolynomial {i : Fin 2 // i ≠ 1} A ≃ₐ[A] Polynomial A :=
    MvPolynomial.uniqueAlgEquiv A {i : Fin 2 // i ≠ 1}
  have hg0 : ∀ i : {i : Fin 2 // i ≠ 0},
      g0 (X i) * (![1, Polynomial.X] : Fin 2 → Polynomial A) 0 =
        (![1, Polynomial.X] : Fin 2 → Polynomial A) i.1 := by
    intro i
    have hi : i.1 = 1 := Fin.eq_one_of_ne_zero i.1 i.2
    rw [hi]
    have hX : g0 (X i) = Polynomial.X := by
      change (MvPolynomial.uniqueAlgEquiv A {i : Fin 2 // i ≠ 0}) (X i) = Polynomial.X
      rw [MvPolynomial.uniqueAlgEquiv_apply]
      simp
    simp [hX]
  have hg1 : ∀ i : {i : Fin 2 // i ≠ 1},
      g1 (X i) * (![Polynomial.X, 1] : Fin 2 → Polynomial A) 1 =
        (![Polynomial.X, 1] : Fin 2 → Polynomial A) i.1 := by
    intro i
    have hi : i.1 = 0 := by
      by_contra h0
      exact i.2 (Fin.eq_one_of_ne_zero i.1 h0)
    rw [hi]
    have hX : g1 (X i) = Polynomial.X := by
      change (MvPolynomial.uniqueAlgEquiv A {i : Fin 2 // i ≠ 1}) (X i) = Polynomial.X
      rw [MvPolynomial.uniqueAlgEquiv_apply]
      simp
    simp [hX]
  have h0eq : p1Chart0 A =
      Spec.map (CommRingCat.ofHom g0.toRingHom) ≫
        projectiveStandardChart (Fin 2) A 0 := by
    dsimp only [p1Chart0]
    exact (projectiveCoordinatePoint_stdChart (R := A)
      (![1, Polynomial.X] : Fin 2 → Polynomial A) _ 0).1 isUnit_one g0 hg0
  have h1eq : p1Chart1 A =
      Spec.map (CommRingCat.ofHom g1.toRingHom) ≫
        projectiveStandardChart (Fin 2) A 1 := by
    dsimp only [p1Chart1]
    exact (projectiveCoordinatePoint_stdChart (R := A)
      (![Polynomial.X, 1] : Fin 2 → Polynomial A) _ 1).1 isUnit_one g1 hg1
  haveI hIso0 : IsIso (Spec.map (CommRingCat.ofHom g0.toRingHom)) := by
    change IsIso (Spec.map g0.toRingEquiv.toCommRingCatIso.hom)
    infer_instance
  haveI hIso1 : IsIso (Spec.map (CommRingCat.ofHom g1.toRingHom)) := by
    change IsIso (Spec.map g1.toRingEquiv.toCommRingCatIso.hom)
    infer_instance
  have hrange_comp_iso : ∀ {X Y Z : Scheme.{0}} (e : X ⟶ Y) [IsIso e]
      (g : Y ⟶ Z) (z : Z),
      z ∈ Set.range ((e ≫ g).base) ↔ z ∈ Set.range g.base := by
    intro X Y Z e he g z
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨e.base x, ?_⟩
      rw [Scheme.Hom.comp_apply]
    · rintro ⟨y, rfl⟩
      refine ⟨(inv e).base y, ?_⟩
      have hinv : e.base ((inv e).base y) = y := by
        rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
        rfl
      rw [Scheme.Hom.comp_apply, hinv]
  have h0open : IsOpenImmersion (p1Chart0 A) := by
    rw [h0eq]
    have := (projectiveStandardChart_props (Fin 2) A 0).1
    infer_instance
  have h1open : IsOpenImmersion (p1Chart1 A) := by
    rw [h1eq]
    have := (projectiveStandardChart_props (Fin 2) A 1).1
    infer_instance
  have h0range : ∀ y : P1 A,
      y ∈ Set.range (p1Chart0 A).base ↔ y ∈ p1ChartOpen A 0 := by
    intro y
    rw [h0eq]
    rw [hrange_comp_iso (Spec.map (CommRingCat.ofHom g0.toRingHom))
      (projectiveStandardChart (Fin 2) A 0) y]
    exact (projectiveStandardChart_props (Fin 2) A 0).2.2.2 y
  have h1range : ∀ y : P1 A,
      y ∈ Set.range (p1Chart1 A).base ↔ y ∈ p1ChartOpen A 1 := by
    intro y
    rw [h1eq]
    rw [hrange_comp_iso (Spec.map (CommRingCat.ofHom g1.toRingHom))
      (projectiveStandardChart (Fin 2) A 1) y]
    exact (projectiveStandardChart_props (Fin 2) A 1).2.2.2 y
  have hcover : ∀ y : P1 A,
      y ∈ Set.range (p1Chart0 A).base ∨ y ∈ Set.range (p1Chart1 A).base := by
    intro y
    obtain ⟨t, ht⟩ := (projectiveStandardChart_props (Fin 2) A 0).2.2.1 y
    fin_cases t
    · left
      exact (h0range y).mpr
        (((projectiveStandardChart_props (Fin 2) A 0).2.2.2 y).mp ht)
    · right
      exact (h1range y).mpr
        (((projectiveStandardChart_props (Fin 2) A 1).2.2.2 y).mp ht)
  exact ⟨h0open, h1open, h0range, h1range, hcover⟩

/-- The standard two-chart open cover of the projective line over `A`.
This is an abbreviation so that its index type reduces to `Fin 2` for case analysis. -/
noncomputable abbrev p1Cover (A : Type) [CommRing A] : (P1 A).OpenCover :=
  Scheme.Cover.mkOfCovers (P := @IsOpenImmersion)
    (Fin 2)
    (fun _ => Spec (CommRingCat.of (Polynomial A)))
    (fun i => if i = 0 then p1Chart0 A else p1Chart1 A)
    (by
      intro x
      rcases (p1Charts_props A).2.2.2.2 x with ⟨y, hy⟩ | ⟨y, hy⟩
      · exact ⟨0, y, by simpa using hy⟩
      · exact ⟨1, y, by simpa using hy⟩)
    (by
      intro i
      fin_cases i
      · simpa using (p1Charts_props A).1
      · simpa using (p1Charts_props A).2.1)

/-- Morphisms out of the projective line are determined by their restrictions to the two standard
charts. -/
theorem p1_hom_ext {A : Type} [CommRing A] {Z : Scheme.{0}}
    (g h : P1 A ⟶ Z)
    (h0 : p1Chart0 A ≫ g = p1Chart0 A ≫ h)
    (h1 : p1Chart1 A ≫ g = p1Chart1 A ≫ h) : g = h := by
  refine (p1Cover A).hom_ext g h ?_
  intro i
  change Fin 2 at i
  fin_cases i
  · change p1Chart0 A ≫ g = p1Chart0 A ≫ h
    exact h0
  · change p1Chart1 A ≫ g = p1Chart1 A ≫ h
    exact h1

/-- Morphisms out of the projective line are determined by their values on all coordinate points. -/
theorem p1_hom_ext_point {A : Type} [CommRing A] {Z : Scheme.{0}}
    (g h : P1 A ⟶ Z)
    (H : ∀ (B : Type) [CommRing B] [Algebra A B] (v : Fin 2 → B)
      (hv : Ideal.span (Set.range v) = ⊤),
      projectiveCoordinatePoint (R := A) v hv ≫ g =
        projectiveCoordinatePoint (R := A) v hv ≫ h) : g = h := by
  have hv0 : Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial A)) = ⊤ := by
    have h1 : (1 : Polynomial A) ∈
        Ideal.span (Set.range (![1, Polynomial.X] : Fin 2 → Polynomial A)) :=
      Ideal.subset_span ⟨0, by simp⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  have hv1 : Ideal.span (Set.range (![Polynomial.X, 1] : Fin 2 → Polynomial A)) = ⊤ := by
    have h1 : (1 : Polynomial A) ∈
        Ideal.span (Set.range (![Polynomial.X, 1] : Fin 2 → Polynomial A)) :=
      Ideal.subset_span ⟨1, by simp⟩
    exact Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one
  refine p1_hom_ext g h ?_ ?_
  · change projectiveCoordinatePoint (R := A)
        (![1, Polynomial.X] : Fin 2 → Polynomial A) _ ≫ g =
      projectiveCoordinatePoint (R := A)
        (![1, Polynomial.X] : Fin 2 → Polynomial A) _ ≫ h
    exact H (Polynomial A) (![1, Polynomial.X] : Fin 2 → Polynomial A) hv0
  · change projectiveCoordinatePoint (R := A)
        (![Polynomial.X, 1] : Fin 2 → Polynomial A) _ ≫ g =
      projectiveCoordinatePoint (R := A)
        (![Polynomial.X, 1] : Fin 2 → Polynomial A) _ ≫ h
    exact H (Polynomial A) (![Polynomial.X, 1] : Fin 2 → Polynomial A) hv1

end HodgeAtoms
