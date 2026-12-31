module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.local_fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.gluing
public import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
public import Mathlib.RingTheory.LocalProperties.Basic

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

/-- A morphism factors through a closed subscheme exactly when its pullback of the defining
ideal sheaf vanishes. -/
theorem exists_lift_subscheme_iff_comap_eq_bot
    {X Y : Scheme.{0}} (J : Y.IdealSheafData) (q : X ⟶ Y) :
    (∃ h : X ⟶ J.subscheme, h ≫ J.subschemeι = q) ↔ J.comap q = ⊥ := by
  constructor
  · rintro ⟨h, hh⟩
    rw [← Scheme.IdealSheafData.le_ker_iff_comap_eq_bot]
    have hker : J.subschemeι.ker ≤ (h ≫ J.subschemeι).ker :=
      Scheme.Hom.le_ker_comp h J.subschemeι
    rw [Scheme.IdealSheafData.ker_subschemeι, hh] at hker
    exact hker
  · intro hbot
    rw [← Scheme.IdealSheafData.le_ker_iff_comap_eq_bot] at hbot
    refine ⟨IsClosedImmersion.lift J.subschemeι q ?_, IsClosedImmersion.lift_fac _ _ _⟩
    simpa [Scheme.IdealSheafData.ker_subschemeι] using hbot

/-- Over an arbitrary test algebra, the pullback of the universal incidence ideal along a test
section vanishes exactly when all four specialized binary-form coefficients vanish. -/
theorem universalIncidenceIdeal_comap_sectionAt
    (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (x : ParamIdx a b → ℂ)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
    (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
    (w : ((projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
          (standardProjectiveO1 a).1.hom =
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
          (standardProjectiveO1 b).1.hom)) :
    (universalIncidenceIdeal a b F hhom).comap
      ((pullback.lift
        (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w) ≫
          univSectionAt a b x) = ⊥ ↔
      ∀ k : Fin 4, binCoeff a b F A (fun ι => algebraMap ℂ A (x ι)) u v k = 0 := by
  let p : Spec (CommRingCat.of A) ⟶ projPair a b :=
    pullback.lift
      (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
      (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w
  let q : Spec (CommRingCat.of A) ⟶ univAmbient a b := p ≫ univSectionAt a b x
  have hq_def : (pullback.lift
      (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
      (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w) ≫
        univSectionAt a b x = q := rfl
  rw [show (universalIncidenceIdeal a b F hhom).comap
      ((pullback.lift
        (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
        (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w) ≫
          univSectionAt a b x) =
      (universalIncidenceIdeal a b F hhom).comap q from by rw [hq_def]]
  constructor
  · intro hq k
    apply eq_zero_of_localization
    intro P hP
    let L := Localization.AtPrime P
    let f : A →+* L := algebraMap A L
    letI : Algebra ℂ L := (f.comp (algebraMap ℂ A)).toAlgebra
    let fA : A →ₐ[ℂ] L := { toRingHom := f, commutes' := fun c => rfl }
    let uL : Fin (a + 1) → L := fun i => f (u i)
    let vL : Fin (b + 1) → L := fun j => f (v j)
    have huL : Ideal.span (Set.range uL) = ⊤ := span_range_comp_eq_top f u hu
    have hvL : Ideal.span (Set.range vL) = ⊤ := span_range_comp_eq_top f v hv
    let wL := compatibility_map a b fA u v hu hv huL hvL w
    let pL : Spec (CommRingCat.of L) ⟶ projPair a b :=
      pullback.lift
        (projectiveCoordinatePoint (R := ℂ) uL huL ≫ (standardProjectiveComparison a).inv)
        (projectiveCoordinatePoint (R := ℂ) vL hvL ≫ (standardProjectiveComparison b).inv) wL
    have hpL : Spec.map (CommRingCat.ofHom f) ≫ p = pL :=
      pullback_lift_naturality a b fA u v hu hv huL hvL w
    have hqL : Spec.map (CommRingCat.ofHom f) ≫ q = pL ≫ univSectionAt a b x := by
      dsimp [q]
      rw [← Category.assoc, hpL]
    have hcomapL : (universalIncidenceIdeal a b F hhom).comap
        (pL ≫ univSectionAt a b x) = ⊥ := by
      rw [← hqL, Scheme.IdealSheafData.comap_comp, hq]
      simp
    have hcoeffL := (universalIncidenceIdeal_comap_sectionAt_local a b F hhom x
      uL vL huL hvL wL).mp hcomapL k
    have hnat := binCoeff_naturality a b F fA.toRingHom
      (fun c => rfl) (fun ι => algebraMap ℂ A (x ι)) u v k
    have hfzero : f (binCoeff a b F A (fun ι => algebraMap ℂ A (x ι)) u v k) = 0 := by
      rw [hnat]
      exact hcoeffL
    change f (binCoeff a b F A (fun ι => algebraMap ℂ A (x ι)) u v k) = 0
    exact hfzero
  · intro hcoeff
    refine le_antisymm ?_ bot_le
    refine Scheme.IdealSheafData.le_of_comap_Spec_isLocalRing ?_
    intro R _ _ φ
    obtain ⟨fCat, hfCat⟩ := Spec.map_surjective
      (R := CommRingCat.of A) (S := CommRingCat.of R) φ
    let f : A →+* R := fCat.hom
    have hφ : Spec.map (CommRingCat.ofHom f) = φ := by
      change Spec.map (CommRingCat.ofHom fCat.hom) = φ
      simpa using hfCat
    letI : Algebra ℂ R := (f.comp (algebraMap ℂ A)).toAlgebra
    let fA : A →ₐ[ℂ] R := { toRingHom := f, commutes' := fun c => rfl }
    let uR : Fin (a + 1) → R := fun i => f (u i)
    let vR : Fin (b + 1) → R := fun j => f (v j)
    have huR : Ideal.span (Set.range uR) = ⊤ := span_range_comp_eq_top f u hu
    have hvR : Ideal.span (Set.range vR) = ⊤ := span_range_comp_eq_top f v hv
    let wR := compatibility_map a b fA u v hu hv huR hvR w
    let pR : Spec (CommRingCat.of R) ⟶ projPair a b :=
      pullback.lift
        (projectiveCoordinatePoint (R := ℂ) uR huR ≫ (standardProjectiveComparison a).inv)
        (projectiveCoordinatePoint (R := ℂ) vR hvR ≫ (standardProjectiveComparison b).inv) wR
    have hpR : Spec.map (CommRingCat.ofHom f) ≫ p = pR :=
      pullback_lift_naturality a b fA u v hu hv huR hvR w
    have hqR : Spec.map (CommRingCat.ofHom f) ≫ q = pR ≫ univSectionAt a b x := by
      dsimp [q]
      rw [← Category.assoc, hpR]
    have hcoeffR : ∀ k : Fin 4,
        binCoeff a b F R (fun ι => algebraMap ℂ R (x ι)) uR vR k = 0 := by
      intro k
      have hnat := binCoeff_naturality a b F fA.toRingHom
        (fun c => rfl) (fun ι => algebraMap ℂ A (x ι)) u v k
      rw [hcoeff k, map_zero] at hnat
      exact hnat.symm
    have hzeroR : (universalIncidenceIdeal a b F hhom).comap
        (pR ≫ univSectionAt a b x) = ⊥ :=
      (universalIncidenceIdeal_comap_sectionAt_local a b F hhom x
        uR vR huR hvR wR).mpr hcoeffR
    rw [← hφ]
    have hzero : ((universalIncidenceIdeal a b F hhom).comap q).comap
        (Spec.map (CommRingCat.ofHom f)) = ⊥ := by
      rw [← Scheme.IdealSheafData.comap_comp, hqR]
      exact hzeroR
    rw [hzero]
    exact bot_le

end

end HodgeAtoms

end
