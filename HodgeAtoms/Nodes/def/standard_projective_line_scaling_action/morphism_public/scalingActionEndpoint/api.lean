module

public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
import all HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.GlobalCoordinates
public import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

universe u

/-- The section `scalingActionEndpoint i` meets the standard basic open `D₊(X j)`
exactly where the coordinate value `1` (if `j = i`) or `0` (otherwise) is invertible. -/
theorem scalingActionEndpoint_preimage_basicOpen {B : Scheme.{u}} (i j : Fin 2) :
    ((scalingActionEndpoint (B := B) i).left ≫
        pullback.snd (terminal.from B)
          (terminal.from (Proj (homogeneousSubmodule (Fin 2) (ULift.{u} ℤ))))) ⁻¹ᵁ
      Proj.basicOpen (homogeneousSubmodule (Fin 2) (ULift.{u} ℤ)) (X j) =
    B.basicOpen (if j = i then (1 : Γ(B, ⊤)) else 0) := by
  classical
  have applyToFun (t : MvPolynomial (Fin 2) (ULift.{u} ℤ) → Γ(B, ⊤))
      (hone : t 1 = 1) (hmul : ∀ x y, t (x * y) = t x * t y)
      (hzero : t 0 = 0) (hadd : ∀ x y, t (x + y) = t x + t y)
      (p : MvPolynomial (Fin 2) (ULift.{u} ℤ)) :
      ({ toFun := t, map_one' := hone, map_mul' := hmul, map_zero' := hzero,
          map_add' := hadd } : MvPolynomial (Fin 2) (ULift.{u} ℤ) →+* Γ(B, ⊤)) p = t p := by
    set_option backward.isDefEq.respectTransparency false in rfl
  set_option backward.isDefEq.respectTransparency false in
  dsimp only [scalingActionEndpoint]
  simp only [Over.homMk_left, pullback.lift_snd]
  rw [Proj.fromOfGlobalSections_preimage_basicOpen _ _ _ zero_lt_one (isHomogeneous_X _ j)]
  refine congrArg B.basicOpen ?_
  simp only [MvPolynomial.X]
  delta MvPolynomial.eval₂Hom
  erw [applyToFun]
  rw [MvPolynomial.eval₂_monomial, map_one]
  rw [Finsupp.prod_single_index (by simp)]
  rw [pow_one, one_mul]

/-- The zero endpoint factors through the `X₀`-chart of `ℙ¹` via the
evaluation point of the homogeneous localization at `X₀`: evaluation sends
`X₀` to `1` and `X₁` to `0`, and the resulting point of the chart composed
with the chart inclusion is the endpoint's `Proj` component, with the
evaluation formula on sections of the chart. -/
theorem scalingActionEndpoint_snd_awayι_zero {B : Scheme.{0}} :
    ∃ (hf : IsUnit ((MvPolynomial.eval₂Hom
        ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
        (fun j => if j = (0 : Fin 2) then (1 : Γ(B, ⊤)) else 0) :
        MvPolynomial (Fin 2) (ULift.{0} ℤ) →+* Γ(B, ⊤)) (MvPolynomial.X (0 : Fin 2))))
      (φ : B ⟶
        Spec ↧(HomogeneousLocalization.Away
          (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) (MvPolynomial.X (0 : Fin 2)))),
      φ ≫ Proj.awayι (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.isHomogeneous_X _ _) Nat.zero_lt_one =
        (scalingActionEndpoint (B := B) (0 : Fin 2)).left ≫
          pullback.snd (terminal.from _) (terminal.from _) ∧
      ∀ s : HomogeneousLocalization.Away
          (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) (MvPolynomial.X (0 : Fin 2)),
        φ.appTop ((Scheme.ΓSpecIso _).inv s) =
          HomogeneousLocalization.Away.lift _ _ hf s := by
  classical
  set f : MvPolynomial (Fin 2) (ULift.{0} ℤ) →+* Γ(B, ⊤) :=
    MvPolynomial.eval₂Hom ((Int.castRingHom _).comp ULift.ringEquiv.toRingHom)
      (fun j => if j = (0 : Fin 2) then 1 else 0) with hf_def
  have hfX : f (MvPolynomial.X (0 : Fin 2)) = 1 := by
    simp [hf_def]
  have hf : IsUnit (f (MvPolynomial.X (0 : Fin 2))) := by
    rw [hfX]; exact isUnit_one
  have hx0mem : MvPolynomial.X (0 : Fin 2) ∈
      homogeneousSubmodule (Fin 2) (ULift.{0} ℤ) 1 :=
    MvPolynomial.isHomogeneous_X _ _
  refine ⟨hf, B.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (HomogeneousLocalization.Away.lift _ f hf)), ?_, ?_⟩
  · -- The Proj factorization: both sides factor through the `X₀` chart.
    have hfirr : Ideal.map f
        (HomogeneousIdeal.irrelevant
          (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))).toIdeal = ⊤ := by
      rw [Ideal.eq_top_iff_one, ← hfX]
      exact Ideal.mem_map_of_mem f
        (HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.zero_lt_one (isHomogeneous_X _ _))
    have hRHS : (scalingActionEndpoint (B := B) (0 : Fin 2)).left ≫
          pullback.snd (terminal.from _) (terminal.from _) =
        Proj.fromOfGlobalSections (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) f hfirr := by
      set_option backward.isDefEq.respectTransparency false in
      dsimp only [scalingActionEndpoint]
      simp only [Over.homMk_left, pullback.lift_snd, hf_def]
    rw [hRHS]
    have hpre : Proj.fromOfGlobalSections
          (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) f hfirr ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (0 : Fin 2)) =
        B.basicOpen (f (MvPolynomial.X (0 : Fin 2))) :=
      Proj.fromOfGlobalSections_preimage_basicOpen _ f hfirr Nat.zero_lt_one hx0mem
    have hpreTop : Proj.fromOfGlobalSections
          (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) f hfirr ⁻¹ᵁ
          Proj.basicOpen (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (0 : Fin 2)) = ⊤ := by
      rw [hpre, hfX, Scheme.basicOpen_one]
    have hFι : ((Scheme.topIso B).inv ≫ (B.isoOfEq hpreTop).inv ≫
          (Proj.fromOfGlobalSections (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) f hfirr) ∣_
            Proj.basicOpen (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (0 : Fin 2))) ≫
        (Proj.basicOpen (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (0 : Fin 2))).ι =
      Proj.fromOfGlobalSections (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) f hfirr := by
      rw [Category.assoc, Category.assoc, morphismRestrict_ι, Scheme.isoOfEq_inv_ι_assoc,
        Scheme.toIso_inv_ι_assoc]
    have hkey : (B.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (HomogeneousLocalization.Away.lift
              (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) f hf))) ≫
          (Proj.basicOpenIsoSpec (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (0 : Fin 2)) hx0mem Nat.zero_lt_one).inv =
        (Scheme.topIso B).inv ≫ (B.isoOfEq hpreTop).inv ≫
          (Proj.fromOfGlobalSections (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) f hfirr) ∣_
            Proj.basicOpen (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              (MvPolynomial.X (0 : Fin 2)) := by
      rw [Iso.comp_inv_eq,
        Proj.fromOfGlobalSections_morphismRestrict _ f hfirr Nat.zero_lt_one hx0mem,
        TauCeti.ProjectiveSpectrum.toBasicOpenOfGlobalSections_eq]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      set β : B ⟶ B.basicOpen (f (MvPolynomial.X (0 : Fin 2))) :=
        (Scheme.topIso B).inv ≫ (B.isoOfEq hpreTop).inv ≫ (B.isoOfEq hpre).hom with hβdef
      change B.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (HomogeneousLocalization.Away.lift
              (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) f hf)) =
          β ≫ (B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).toSpecΓ ≫
            Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.lift
              (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              ((B.presheaf.map (homOfLE (le_top :
                B.basicOpen (f (MvPolynomial.X (0 : Fin 2))) ≤ ⊤)).op).hom.comp f)
              (B.toRingedSpace.isUnit_res_basicOpen (f (MvPolynomial.X (0 : Fin 2))))))
      have hβ : β ≫ (B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).ι = 𝟙 B := by
        rw [hβdef, Category.assoc, Category.assoc, Scheme.isoOfEq_hom_ι,
          Scheme.isoOfEq_inv_ι, Scheme.toIso_inv_ι]
      have hβres : ∀ y : Γ(B, ⊤), β.appTop.hom
          ((B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).ι.appTop.hom y) = y := by
        intro y
        have happ : (B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).ι.appTop ≫
            β.appTop = 𝟙 Γ(B, ⊤) := by
          rw [← Scheme.Hom.comp_appTop, hβ]
          simp
        have h2 : ((B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).ι.appTop ≫
            β.appTop).hom y = y := by
          rw [happ]
          rfl
        exact h2
      have htopres : ∀ y : Γ(B, ⊤),
          (B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).topIso.inv.hom
            ((B.presheaf.map (homOfLE (le_top :
              B.basicOpen (f (MvPolynomial.X (0 : Fin 2))) ≤ ⊤)).op).hom y) =
            (B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).ι.appTop.hom y := by
        intro y
        have hcat : (B.presheaf.map (homOfLE (le_top :
              B.basicOpen (f (MvPolynomial.X (0 : Fin 2))) ≤ ⊤)).op) ≫
            (B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).topIso.inv =
          (B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).ι.appTop := by
          rw [Scheme.Opens.ι_appTop]
          show (B.presheaf.map (homOfLE (le_top :
                B.basicOpen (f (MvPolynomial.X (0 : Fin 2))) ≤ ⊤)).op) ≫
              B.presheaf.map (((eqToIso
                (B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).ι_image_top.symm).inv).op) =
            B.presheaf.map (homOfLE (le_top :
              (B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).ι ''ᵁ ⊤ ≤ ⊤)).op
          rw [← CategoryTheory.Functor.map_comp]
          exact congrArg B.presheaf.map (Subsingleton.elim _ _)
        have h2 := congrArg
          (fun q : Γ(B, ⊤) ⟶ (B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).toScheme.presheaf.obj
            (Opposite.op ⊤) => q.hom y) hcat
        exact h2
      have hfunit : hf.unit = 1 := by
        apply Units.ext
        simp [IsUnit.unit_spec, hfX]
      have hresunit : (B.toRingedSpace.isUnit_res_basicOpen
            (f (MvPolynomial.X (0 : Fin 2)))).unit = 1 := by
        apply Units.ext
        simp [IsUnit.unit_spec, hfX]
      rw [show (B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).toSpecΓ =
            (B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).toScheme.toSpecΓ ≫
              Spec.map (B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).topIso.inv from rfl]
      simp only [← Category.assoc]
      rw [Scheme.toSpecΓ_naturality β]
      simp only [Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 3
      ext z
      obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective
        (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) hx0mem z
      let hu : IsUnit ((B.presheaf.map (homOfLE (le_top :
            B.basicOpen (f (MvPolynomial.X (0 : Fin 2))) ≤ ⊤)).op).hom
          (f (MvPolynomial.X (0 : Fin 2)))) :=
        B.toRingedSpace.isUnit_res_basicOpen _
      have hfactor : β.appTop.hom ((B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).topIso.inv.hom
          (↑(hu.unit ^ n)⁻¹)) = 1 := by
        have h1 : (hu.unit : Γ(B, B.basicOpen (f (MvPolynomial.X (0 : Fin 2))))) = 1 := by
          rw [IsUnit.unit_spec, hfX, map_one]
        have h1u : hu.unit = 1 := by
          apply Units.ext
          rw [Units.val_one]
          exact h1
        have h2 : (↑(hu.unit ^ n)⁻¹ : Γ(B, B.basicOpen (f (MvPolynomial.X (0 : Fin 2))))) = 1 := by
          rw [h1u]
          simp only [one_pow, Units.val_one, inv_one]
        rw [h2, map_one, map_one]
      show HomogeneousLocalization.Away.lift (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) f hf
            (HomogeneousLocalization.Away.mk (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              hx0mem n a ha) =
          β.appTop.hom ((B.basicOpen (f (MvPolynomial.X (0 : Fin 2)))).topIso.inv.hom
            (HomogeneousLocalization.Away.lift (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
              ((B.presheaf.map (homOfLE (le_top :
                B.basicOpen (f (MvPolynomial.X (0 : Fin 2))) ≤ ⊤)).op).hom.comp f)
              (B.toRingedSpace.isUnit_res_basicOpen (f (MvPolynomial.X (0 : Fin 2))))
              (HomogeneousLocalization.Away.mk (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
                hx0mem n a ha)))
      have hmk2 := HomogeneousLocalization.Away.lift_mk
        (𝒜 := homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
        ((B.presheaf.map (homOfLE (le_top :
          B.basicOpen (f (MvPolynomial.X (0 : Fin 2))) ≤ ⊤)).op).hom.comp f)
        (B.toRingedSpace.isUnit_res_basicOpen (f (MvPolynomial.X (0 : Fin 2)))) hx0mem n a ha
      rw [HomogeneousLocalization.Away.lift_mk, hmk2,
        RingHom.comp_apply, map_mul, htopres, map_mul, hβres]
      simp only [hfunit, Units.val_pow_eq_pow_val, Units.val_one, one_pow, inv_one,
        map_one, mul_one]
      erw [hfactor]
      rw [mul_one]
    have haw : Proj.awayι (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (0 : Fin 2)) hx0mem Nat.zero_lt_one =
        (Proj.basicOpenIsoSpec (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
          (MvPolynomial.X (0 : Fin 2)) hx0mem Nat.zero_lt_one).inv ≫
          (Proj.basicOpen (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (0 : Fin 2))).ι :=
      (Proj.basicOpenIsoSpec_inv_ι _ _ _ _).symm
    calc (B.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (HomogeneousLocalization.Away.lift
              (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) f hf))) ≫
          Proj.awayι (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (0 : Fin 2)) hx0mem Nat.zero_lt_one
        = ((Scheme.topIso B).inv ≫ (B.isoOfEq hpreTop).inv ≫
            (Proj.fromOfGlobalSections (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) f hfirr) ∣_
              Proj.basicOpen (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
                (MvPolynomial.X (0 : Fin 2))) ≫
          (Proj.basicOpen (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ))
            (MvPolynomial.X (0 : Fin 2))).ι := by
          rw [haw, ← Category.assoc, hkey]
      _ = Proj.fromOfGlobalSections (homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)) f hfirr := hFι
  · intro s
    simp only [Scheme.Hom.comp_appTop, AlgebraicGeometry.Spec.map_appTop,
      Scheme.toSpecΓ_appTop, ConcreteCategory.comp_apply, CommRingCat.hom_ofHom,
      Iso.inv_hom_id_apply]
