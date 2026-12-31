module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.child2
public import TauCeti.Geometry.Manifold.SmoothSingular.DeRham.Equiv
public import TauCeti.Geometry.Manifold.DeRham.Wedge
public import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.cup_eq_integral.period_eq_integral_top_form
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_positive.cup_eq_integral.fundamental_eq_tau_ceti
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann31
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison.api
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.wedge_closed

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

namespace SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The complex orientation of the complex points of a smooth cubic fourfold. -/
noncomputable abbrev orientation :=
  (TauCeti.complexManifoldOrientation (Fin 4 → ℂ) F.Points).reindex
    (finCongr (show 2 * Module.finrank ℂ (Fin 4 → ℂ) = 4 + 4 by simp))

/-- The class of a closed real form in singular cohomology with real coefficients. -/
noncomputable def realClass (k : ℕ) :
    TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points k →ₗ[ℝ]
      (TopCat.of F.Points).singularCohomology (ModuleCat.of ℝ ℝ) ℝ (ModuleCat.of ℝ ℝ) k :=
  (TauCeti.deRhamHom 𝓘(ℝ, Fin 4 → ℂ) F.Points k).comp
    (TauCeti.deRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) k)

/-- The class of a closed real form is the image of its de Rham class. -/
theorem realClass_apply (k : ℕ) (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points k) :
    F.realClass k b = TauCeti.deRhamHom 𝓘(ℝ, Fin 4 → ℂ) F.Points k
      (TauCeti.deRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) k b) := by
  rfl

/-- The integral of the wedge product of two closed real four-forms. -/
noncomputable def pairing (b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) : ℝ :=
  TauCeti.integralTopForm F.orientation
    (TauCeti.SmoothForm.wedge b.1 b'.1).val

/-- The pairing of two closed real four-forms is the integral of their wedge product. -/
theorem pairing_def (b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
    F.pairing b b' = TauCeti.integralTopForm F.orientation
      (TauCeti.SmoothForm.wedge b.1 b'.1).val := by
  rfl

/-- The intersection pairing of the classes of two closed real four-forms is the integral of their
wedge product. -/
@[blueprint "nl_pairing_eq_integral"]
theorem intersectionPairing_realClass
    (b b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
    (Classical.choose (ExistsUnique.exists
      (intersectionPairingExists F.form F.ne_zero F.mem_homogeneous F.smooth))).2
        (F.realClass 4 b) (F.realClass 4 b') = F.pairing b b' := by
  have hspec := Classical.choose_spec (ExistsUnique.exists
      (intersectionPairingExists F.form F.ne_zero F.mem_homogeneous F.smooth))
  have hc (β : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :=
    ((singularCohomologyComplexification_one_tmul31 (TopCat.of F.Points) 4 (F.realClass 4 β)).symm.trans
      (complexDeRhamComparison_ofReal 𝓘(ℝ, Fin 4 → ℂ) F.Points 4
        (TauCeti.deRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) 4 β)).symm).trans
      (congrArg _ (TauCeti.complexDeRhamCohomology.ofReal_mk 𝓘(ℝ, Fin 4 → ℂ) 4 β))
  let θ : TauCeti.complexClosedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points (4 + 4) :=
    ⟨TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
      (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) b).1
      (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) b').1,
      deRhamWedgeClosed F.Points 4 4 _ _⟩
  let η : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points (4 + 4) :=
    ⟨TauCeti.SmoothForm.wedge b.1 b'.1,
      TauCeti.SmoothForm.wedge_mem_closedForms b.2 b'.2⟩
  have hθ : θ.1 = TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM η.1 := by
    refine (congrArg₂ (fun x y => TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) x y)
      (TauCeti.closedForms.coe_ofReal 𝓘(ℝ, Fin 4 → ℂ) b)
      (TauCeti.closedForms.coe_ofReal 𝓘(ℝ, Fin 4 → ℂ) b')).trans ?_
    refine Eq.trans ?_ (congrArg _ (TauCeti.SmoothForm.wedge_def b.1 b'.1).symm)
    exact (TauCeti.SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℂ) Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM
      (fun x y => Complex.ofReal_mul x y) b.1 b'.1).symm
  have hcup := complexDeRhamComparison_wedgeWith_cup 𝓘(ℝ, Fin 4 → ℂ) F.Points 4 4
    (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) b) (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) b')
    θ rfl
  have hint := cupEqIntegral_period_eq_integralTopForm F.form F.ne_zero F.mem_homogeneous F.smooth
    η θ hθ
  have hfund := cupEqIntegral_fundamental_eq_tauCeti F.form F.ne_zero F.mem_homogeneous F.smooth
  have h1 := (hspec.2 (F.realClass 4 b) (F.realClass 4 b')).trans (hspec.1 _ _)
  refine Complex.ofReal_injective (h1.trans ?_)
  have h2 := (congrArg₂ (fun x y => (TopCat.of F.Points).singularCup ℂ
    (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
    (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom 4 4 8 rfl x y) (hc b) (hc b')).trans
    hcup.symm
  exact (congrArg₂ (fun (z : (TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
    (ModuleCat.of ℂ ℂ) 8) w => ((TopCat.of F.Points).singularKronecker ℂ 8 z).hom
    (integralToComplexHomology F.Points 8 w)) h2 hfund).trans hint

end SmoothCubicEquation

end HodgeAtoms
