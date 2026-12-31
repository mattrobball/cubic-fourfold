module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_form
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.pairing
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.cup_compatibility
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.injective
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.of_real
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison.api
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann31
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric.coefficient_compatibility
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup
import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff TensorProduct

namespace HodgeAtoms

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- The map on singular cohomology given by a homomorphism of coefficient rings. -/
@[blueprint "nl_coefficient_map"]
noncomputable def coefficientMap {k k' : Type} [CommRing k] [CommRing k'] (ψ : k →+* k')
    (T : TopCat.{0}) (n : ℕ) (a : T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    T.singularCohomology (ModuleCat.of k' k') k' (ModuleCat.of k' k') n :=
  singularCohomologyULiftEquiv k' T n
    ((singularCoefficientChange ψ T).1.2 n ((singularCohomologyULiftEquiv k T n).symm a))

/-- The map on singular cohomology is computed with lifted coefficients. -/
theorem coefficientMap_apply {k k' : Type} [CommRing k] [CommRing k'] (ψ : k →+* k')
    (T : TopCat.{0}) (n : ℕ) (a : T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) n) :
    coefficientMap ψ T n a = singularCohomologyULiftEquiv k' T n
      ((singularCoefficientChange ψ T).1.2 n ((singularCohomologyULiftEquiv k T n).symm a)) := by
  rfl

/-- The map from real to complex cohomology is injective. -/
theorem coefficientMap_ofReal_injective (T : TopCat.{0}) (n : ℕ) :
    Function.Injective (coefficientMap (algebraMap ℝ ℂ) T n) :=
  (singularCohomologyULiftEquiv ℂ T n).injective.comp
    ((singularCoefficientChange_injective (algebraMap ℝ ℂ) Complex.ofReal_injective T n).comp
      (singularCohomologyULiftEquiv ℝ T n).symm.injective)

/-- A homomorphism of coefficient rings is compatible with cup products. -/
theorem coefficientMap_cup {k k' : Type} [CommRing k] [CommRing k'] (ψ : k →+* k')
    (T : TopCat.{0}) (p q : ℕ) (a : T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) p)
    (b : T.singularCohomology (ModuleCat.of k k) k (ModuleCat.of k k) q) :
    coefficientMap ψ T (p + q) (T.singularCup k (MonoidalCategory.leftUnitor (ModuleCat.of k k)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of k k)).hom p q (p + q) rfl a b) =
      T.singularCup k' (MonoidalCategory.leftUnitor (ModuleCat.of k' k')).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of k' k')).hom p q (p + q) rfl
        (coefficientMap ψ T p a) (coefficientMap ψ T q b) :=
  singularCoefficientChange_cup T ψ p q a b

namespace SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The complex image of the class of a closed real form is the class of the form with complex
coefficients. -/
theorem coefficientMap_realClass (k : ℕ)
    (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points k) :
    coefficientMap (algebraMap ℝ ℂ) (TopCat.of F.Points) k (F.realClass k b) =
      (deRhamClass (E := Fin 4 → ℂ) F.Points).1 k (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) b) :=
  (singularCohomologyComplexification_one_tmul31 (TopCat.of F.Points) k (F.realClass k b)).symm.trans
    ((congrArg (fun a => singularCohomologyComplexification (TopCat.of F.Points) k (1 ⊗ₜ[ℝ] a))
      (F.realClass_apply k b)).trans (deRhamClass_ofReal F.Points k b).symm)

/-- The wedge product of two closed real forms, as a closed form. -/
noncomputable def closedWedge {k l : ℕ} (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points k)
    (b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points l) :
    TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points (k + l) :=
  ⟨TauCeti.SmoothForm.wedge b.1 b'.1, TauCeti.SmoothForm.wedge_mem_closedForms b.2 b'.2⟩

/-- The complex class of a wedge product of closed real forms is the cup product of the classes. -/
theorem deRhamClass_closedWedge {k l : ℕ}
    (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points k)
    (b' : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points l) :
    (deRhamClass (E := Fin 4 → ℂ) F.Points).1 (k + l)
        (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) (F.closedWedge b b')) =
      (TopCat.of F.Points).singularCup ℂ (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
        (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom k l (k + l) rfl
        ((deRhamClass (E := Fin 4 → ℂ) F.Points).1 k (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) b))
        ((deRhamClass (E := Fin 4 → ℂ) F.Points).1 l
          (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) b')) := by
  have hcl (m : ℕ) (β : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points m) :
      (deRhamClass (E := Fin 4 → ℂ) F.Points).1 m (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) β) =
        complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ) F.Points m
          (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) m
            (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) β)) :=
    (deRhamClass_ofReal F.Points m β).trans
      ((complexDeRhamComparison_ofReal 𝓘(ℝ, Fin 4 → ℂ) F.Points m
        (TauCeti.deRhamCohomology.mk 𝓘(ℝ, Fin 4 → ℂ) m β)).symm.trans
        (congrArg _ (TauCeti.complexDeRhamCohomology.ofReal_mk 𝓘(ℝ, Fin 4 → ℂ) m β)))
  refine (hcl (k + l) _).trans (Eq.trans ?_ (congrArg₂ (fun x y => (TopCat.of F.Points).singularCup ℂ
    (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).inv
    (MonoidalCategory.leftUnitor (ModuleCat.of ℂ ℂ)).hom k l (k + l) rfl x y)
      (hcl k b) (hcl l b')).symm)
  refine complexDeRhamComparison_wedgeWith_cup 𝓘(ℝ, Fin 4 → ℂ) F.Points k l _ _ _ ?_
  refine (TauCeti.closedForms.coe_ofReal 𝓘(ℝ, Fin 4 → ℂ) _).trans ?_
  refine Eq.trans ?_ (congrArg₂
    (fun x y => TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) x y)
      (TauCeti.closedForms.coe_ofReal 𝓘(ℝ, Fin 4 → ℂ) b)
      (TauCeti.closedForms.coe_ofReal 𝓘(ℝ, Fin 4 → ℂ) b')).symm
  refine (congrArg (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM)
    (TauCeti.SmoothForm.wedge_def b.1 b'.1)).trans ?_
  exact TauCeti.SmoothForm.mapCoeff_wedgeWith (ContinuousLinearMap.mul ℝ ℝ)
      (ContinuousLinearMap.mul ℝ ℂ) Complex.ofRealCLM Complex.ofRealCLM Complex.ofRealCLM
      (fun x y => Complex.ofReal_mul x y) b.1 b'.1

/-- The real image of the integral first Chern class of the restriction of `O(1)` is the class of the
restricted Fubini-Study form. -/
theorem coefficientMap_firstChernClass :
    coefficientMap (Int.castRingHom ℝ) (TopCat.of F.Points) 2
        ((cochainModelComparison ℤ (TopCat.of F.Points) 2).hom
          (algebraicLineBundleFirstChernClass F.hypersurface 4
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback F.inclusion.left).obj
              (standardProjectiveO1 5).2))) =
      F.realClass 2 F.closedKahlerForm := by
  apply coefficientMap_ofReal_injective
  refine Eq.trans ?_ (F.coefficientMap_realClass 2 F.closedKahlerForm).symm
  refine Eq.trans ?_ F.deRhamClass_kahlerForm.symm
  exact (primitiveFormCoefficientCompatibility (TopCat.of F.Points) 2 _).symm

/-- The real image of the square of the integral first Chern class of the restriction of `O(1)` is
the class of the square of the restricted Fubini-Study form. -/
theorem coefficientMap_firstChernClass_square :
    let x := (cochainModelComparison ℤ (TopCat.of F.Points) 2).hom
      (algebraicLineBundleFirstChernClass F.hypersurface 4
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback F.inclusion.left).obj
          (standardProjectiveO1 5).2))
    coefficientMap (Int.castRingHom ℝ) (TopCat.of F.Points) 4
        ((TopCat.of F.Points).singularCup ℤ (MonoidalCategory.leftUnitor (ModuleCat.of ℤ ℤ)).inv
          (MonoidalCategory.leftUnitor (ModuleCat.of ℤ ℤ)).hom 2 2 4 rfl x x) =
      F.realClass 4 (F.closedWedge F.closedKahlerForm F.closedKahlerForm) := by
  intro x
  refine (coefficientMap_cup (Int.castRingHom ℝ) (TopCat.of F.Points) 2 2 x x).trans ?_
  rw [F.coefficientMap_firstChernClass]
  apply coefficientMap_ofReal_injective
  refine (coefficientMap_cup (algebraMap ℝ ℂ) (TopCat.of F.Points) 2 2 _ _).trans ?_
  rw [F.coefficientMap_realClass 2]
  exact (F.deRhamClass_closedWedge F.closedKahlerForm F.closedKahlerForm).symm.trans
    (F.coefficientMap_realClass 4 _).symm

end SmoothCubicEquation

end HodgeAtoms
