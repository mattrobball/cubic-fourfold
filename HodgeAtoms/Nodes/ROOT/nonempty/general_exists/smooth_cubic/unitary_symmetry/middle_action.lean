module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.embedding
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Action
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.AlgebraicTopology.Cohomology.Basic
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.complex_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.unitary_symmetry.invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.cycle_class_hodge.component_class_hodge.holomorphic_pullback_type_vanishing.holomorphic_pullback_represents
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public section

open TauCeti Projectivization Matrix CategoryTheory
open scoped Manifold ContDiff LinearAlgebra.Projectivization

namespace HodgeAtoms.SmoothCubicEquation

attribute [-instance] AlgebraicGeometry.ComplexProjectiveSpace.instTopologicalSpace

/-- The middle cohomology with complex coefficients. -/
local notation "H⁴(" F ")" =>
  (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (TopCat.of (Points F)) 4)

/-- The pullback along a diffeomorphism on the middle cohomology with complex coefficients. -/
local notation "pb(" φ ")" =>
  (ModuleCat.Hom.hom (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom
      (ContinuousMap.mk φ (ContMDiff.continuous (Diffeomorph.contMDiff φ)))) 4))

variable (F : SmoothCubicEquation)

/-- The class of a closed complex four-form is the class of its real part plus `i` times the class
of its imaginary part. -/
theorem class_eq_complexClass_add (S : (HodgeAtoms.closedForms (Fin 4 → ℂ) F.Points).1 4) :
    (deRhamClass (E := Fin 4 → ℂ) F.Points).1 4 S =
      F.complexClass (complexClosedForms.re 𝓘(ℝ, Fin 4 → ℂ) S) +
        Complex.I • F.complexClass (complexClosedForms.im 𝓘(ℝ, Fin 4 → ℂ) S) := by
  let L : complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4 →ₗ[ℂ]
      (TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4 :=
    (deRhamClass (E := Fin 4 → ℂ) F.Points).1 4
  let S' : complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4 := S
  have h1 : S' = TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) (complexClosedForms.re 𝓘(ℝ, Fin 4 → ℂ) S') +
      Complex.I • TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ)
        (complexClosedForms.im 𝓘(ℝ, Fin 4 → ℂ) S') := by
    refine Subtype.ext (Subtype.ext (funext fun p => ?_))
    refine ContinuousAlternatingMap.ext (f := (S'.1.val p : (Fin 4 → ℂ) [⋀^Fin 4]→L[ℝ] ℂ))
      fun u => ?_
    have h2 (L : ℂ →L[ℝ] ℝ) : (SmoothForm.mapCoeff Complex.ofRealCLM
        (SmoothForm.mapCoeff L S'.1)).val p u = ((L (S'.1.val p u) : ℝ) : ℂ) := by
      rw [SmoothForm.coe_mapCoeff, SmoothForm.coe_mapCoeff, RoughForm.mapCoeff_apply,
        RoughForm.mapCoeff_apply]
      rfl
    rw [Submodule.coe_add, Submodule.coe_smul, closedForms.coe_ofReal, closedForms.coe_ofReal,
      complexClosedForms.coe_re, complexClosedForms.coe_im]
    refine Eq.trans ?_ (congrArg₂ (fun a c : ℂ => a + Complex.I * c) (h2 Complex.reCLM)
      (h2 Complex.imCLM)).symm
    refine (Complex.re_add_im (S'.1.val p u)).symm.trans ?_
    rw [mul_comm]
    rfl
  rw [complexClass_def, complexClass_def]
  exact (congrArg L h1).trans ((L.map_add _ _).trans (congrArg _ (L.map_smul _ _)))

variable {F}

/-- If the pullback of a closed complex form is another one, the same holds for the classes. -/
theorem class_mpullback_diffeomorph
    (φ : F.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points)
    (S S' : (HodgeAtoms.closedForms (Fin 4 → ℂ) F.Points).1 4)
    (h : SmoothForm.mpullback φ φ.contMDiff S.1 = S'.1) :
    pb(φ) ((deRhamClass (E := Fin 4 → ℂ) F.Points).1 4 S) =
      (deRhamClass (E := Fin 4 → ℂ) F.Points).1 4 S' := by
  rw [HodgeAtoms.deRhamClass_fst_eq_deRhamClassMap]
  exact (deRhamClassMap_pullback_natural 4 ⟨φ, φ.contMDiff.continuous⟩ φ.contMDiff S.1 S.2 S'.1 S'.2
    h.symm).symm

/-- Pullbacks on the middle cohomology compose. -/
theorem pullback_comp_apply
    (φ φ' φ'' : F.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points)
    (h : ∀ p, φ'' p = φ (φ' p)) (z : H⁴(F)) : pb(φ'') z = pb(φ') (pb(φ) z) := by
  refine Eq.trans ?_ (TopCat.singularCohomologyMap_comp_apply
    (TopCat.ofHom ⟨φ', φ'.contMDiff.continuous⟩) (TopCat.ofHom ⟨φ, φ.contMDiff.continuous⟩) 4 z)
  have h1 : TopCat.ofHom ⟨φ'', φ''.contMDiff.continuous⟩ =
      TopCat.ofHom ⟨φ', φ'.contMDiff.continuous⟩ ≫ TopCat.ofHom ⟨φ, φ.contMDiff.continuous⟩ := by
    exact TopCat.hom_ext (ContinuousMap.ext h)
  exact congrArg (fun f => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f 4).hom z) h1

/-- The pullback along the identity is the identity. -/
theorem pullback_id_apply (φ : F.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points)
    (h : ∀ p, φ p = p) (z : H⁴(F)) : pb(φ) z = z := by
  have h1 : TopCat.ofHom ⟨φ, φ.contMDiff.continuous⟩ = 𝟙 (TopCat.of F.Points) := by
    exact TopCat.hom_ext (ContinuousMap.ext h)
  refine (congrArg (fun f => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f 4).hom z) h1).trans ?_
  rw [TopCat.singularCohomologyMap_id]
  rfl

/-- **A unitary symmetry is an isometry of the middle cohomology.** -/
@[blueprint "nl_unitary_symmetry_isometry"]
theorem pairing_pullback_of_unitary (q : LinearMap.BilinForm ℂ H⁴(F))
    (hq : ∀ b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4,
      q (F.complexClass b) (F.complexClass b') = (F.pairing b b' : ℂ))
    {U : unitaryGroup (Fin (5 + 1)) ℂ}
    {φ : F.Points ≃ₘ^∞⟮𝓘(ℝ, Fin 4 → ℂ), 𝓘(ℝ, Fin 4 → ℂ)⟯ F.Points}
    (hφ : ∀ p, F.toProjective (φ p) = U • F.toProjective p) (z w : H⁴(F)) :
    q (pb(φ) z) (pb(φ) w) = q z w := by
  obtain ⟨a, a', rfl⟩ := F.exists_complexClass_add z
  obtain ⟨b, b', rfl⟩ := F.exists_complexClass_add w
  simp only [map_add, map_smul, ← F.complexClass_mpullback φ φ.contMDiff, LinearMap.add_apply,
    LinearMap.smul_apply, hq, pairing_mpullback_of_unitary hφ]

end HodgeAtoms.SmoothCubicEquation
