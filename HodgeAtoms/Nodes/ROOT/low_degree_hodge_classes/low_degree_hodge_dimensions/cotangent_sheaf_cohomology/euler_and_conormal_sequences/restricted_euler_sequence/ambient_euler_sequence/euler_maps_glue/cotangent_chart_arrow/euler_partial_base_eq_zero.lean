module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Analysis.Complex.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.localization_dual_partial
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.kahler_differentials
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.localization_dual_partial.api

/-!
# Euler partials kill base constants
-/

@[expose] public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum (Proj.structureSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "A" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ

/-- The partial derivative `∂/∂x_k` kills every section pulled back from the base `Spec ℂ`:
for `a` a section of `𝒪_{Spec ℂ}` over `X`, the pointwise `∂/∂x_k` of its image in `𝒪_{Proj}` over the
preimage of `X` is zero at every point (constants have zero derivative). -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.restricted_euler_sequence.ambient_euler_sequence.euler_maps_glue.cotangent_chart_arrow.euler_partial_base_eq_zero"]
theorem eulerPartial_base_eq_zero (k : Fin 6) (X : (Opens (Spec (CommRingCat.of ℂ)))ᵒᵖ)
    (a : (Spec (CommRingCat.of ℂ)).presheaf.obj X) :
    ∀ y : ((TopologicalSpace.Opens.map (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
            (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)).base).obj X.unop),
      (localizationDualPartial y.1 k
      ((show (Proj.structureSheaf A).1.obj
          (Opposite.op ((TopologicalSpace.Opens.map (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
            (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)).base).obj X.unop)) from
        (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
            (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)).c.app X a).1 y).val).snd = 0 := by
  classical
  let f : Proj A ⟶ Spec (CommRingCat.of ℂ) :=
    Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
      (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)
  intro y
  letI : Subsingleton (Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))
  have hX : X.unop = ⊤ := by
    apply TopologicalSpace.Opens.ext
    apply Set.eq_univ_of_forall
    intro x
    have hx : ((Spec.map (CommRingCat.ofHom
        (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom)).base)
        ((Proj.toSpecZero A).base y.1) ∈ X.unop := y.2
    exact (Subsingleton.elim _ x) ▸ hx
  cases X with
  | op U =>
    have hU : U = ⊤ := hX
    subst U
    obtain ⟨z, hz⟩ := kahler_base_section_scalar_image (Proj A) f ⊤ a
    rw [hz]
    rw [Scheme.Hom.appLE_eq_app]
    rw [CommRingCat.comp_apply]
    let φ : CommRingCat.of ℂ ⟶ CommRingCat.of (A 0) :=
      CommRingCat.ofHom (ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm.toRingHom
    have hglobal :
        f.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) =
          (Proj.toSpecZero A).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (A 0))).inv (φ.hom z)) := by
      change (Proj.toSpecZero A ≫ Spec.map φ).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z) = _
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      congr 1
      exact (congrArg (fun g => g z) (Scheme.ΓSpecIso_inv_naturality φ)).symm
    change (localizationDualPartial y.1 k
      ((f.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv z)).val
        ⟨y.1, Set.mem_univ _⟩).val).snd = 0
    rw [hglobal]
    change (localizationDualPartial y.1 k
      ((((Proj.toSpecZero A).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (A 0))).inv (φ.hom z))).val
        (⟨y.1, Set.mem_univ _⟩ : (⊤ : (Proj A).Opens))).val)).snd = 0
    have hpoint :
        ((((Proj.toSpecZero A).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (A 0))).inv (φ.hom z))).val
          (⟨y.1, Set.mem_univ _⟩ : (⊤ : (Proj A).Opens))).val) =
          Localization.mk (MvPolynomial.C z) 1 := by
      have hpoly : ((φ.hom z : A 0) : MvPolynomial (Fin 6) ℂ) = MvPolynomial.C z := by
        change ((ProjectiveSpace.degreeZeroEquiv (Fin 6) ℂ).symm z).val = MvPolynomial.C z
        rfl
      simpa only [hpoly] using
        (AlgebraicGeometry.Proj.val_toSpecZero_appTop_apply
          (a := φ.hom z) (x := ⟨y.1, Set.mem_univ _⟩))
    rw [hpoint]
    haveI : y.1.asHomogeneousIdeal.toIdeal.IsPrime := y.1.isPrime
    have h1 : (1 : MvPolynomial (Fin 6) ℂ) ∈ y.1.asHomogeneousIdeal.toIdeal.primeCompl := by
      simp
    have hden : (1 : y.1.asHomogeneousIdeal.toIdeal.primeCompl) = ⟨1, h1⟩ :=
      Subtype.ext rfl
    rw [hden]
    rw [localizationDualPartial_mk_snd (x := y.1) (k := k) (b := MvPolynomial.C z)
      (t := 1) h1]
    simp only [MvPolynomial.pderiv_C, MvPolynomial.pderiv_one, mul_zero, sub_zero,
      zero_mul, Localization.mk_zero]

end
