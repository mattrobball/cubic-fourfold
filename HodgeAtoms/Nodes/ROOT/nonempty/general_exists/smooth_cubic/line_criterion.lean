module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.hodge_riemann
public import HodgeAtoms.Nodes.ROOT.cubic_nonrational_of_ambient.hodge_classes_in_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.coefficients.rational_line
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.constant_dimension_rational_chern
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.api.hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance 2000] ModuleCat.Algebra.instLinear

/-- The second cup power of a class of degree two is its cup square. -/
theorem singularCohomologyCupPower_two (X : TopCat.{0}) {K : Type} [Field K]
    (P : X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2) :
    (singularCohomologyCupPower X P).1 2 =
      X.singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom 2 2 4 rfl P P := by
  let H : ℕ → Type := fun n => X.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) n
  have hsq : DirectSum.of H 4 (X.singularCup K (λ_ (ModuleCat.of K K)).inv
      (λ_ (ModuleCat.of K K)).hom 2 2 4 rfl P P) = DirectSum.of H 2 P * DirectSum.of H 2 P :=
    ((singularCohomologyCupAlgebra X K).1 2 2 P P).symm
  have hpow : DirectSum.of H 4 ((singularCohomologyCupPower X P).1 2) =
      DirectSum.of H 2 P ^ 2 := (singularCohomologyCupPower X P).2.2.2.1 2
  apply DirectSum.of_injective (β := H) 4
  rw [hpow, hsq, pow_two]

namespace SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The rational first Chern class of the restriction of `O(1)` to a smooth cubic fourfold. -/
noncomputable def rationalHyperplaneClass :
    (TopCat.of F.Points).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
  coefficientMap (Int.castRingHom ℚ) (TopCat.of F.Points) 2
    ((cochainModelComparison ℤ (TopCat.of F.Points) 2).hom
      (algebraicLineBundleFirstChernClass F.hypersurface 4
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback F.inclusion.left).obj
          (standardProjectiveO1 5).2)))

/-- The square of the rational hyperplane class. -/
noncomputable def rationalHyperplaneSquare :
    (TopCat.of F.Points).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4 :=
  (TopCat.of F.Points).singularCup ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
    2 2 4 rfl F.rationalHyperplaneClass F.rationalHyperplaneClass

/-- The real image of the square of the rational hyperplane class is the class of the square of the
restricted Fubini-Study form. -/
theorem coefficientMap_rationalHyperplaneSquare :
    coefficientMap (algebraMap ℚ ℝ) (TopCat.of F.Points) 4 F.rationalHyperplaneSquare =
      F.realClass 4 F.kahlerSquare := by
  rw [rationalHyperplaneSquare, rationalHyperplaneClass, kahlerSquare_def]
  refine Eq.trans ?_ F.coefficientMap_firstChernClass_square
  refine (congrArg (coefficientMap (algebraMap ℚ ℝ) (TopCat.of F.Points) 4)
    (coefficientMap_cup (Int.castRingHom ℚ) (TopCat.of F.Points) 2 2 _ _).symm).trans ?_
  refine (coefficientMap_coefficientMap _ _ _ _ _).trans ?_
  exact congrArg (fun ρ : ℤ →+* ℝ => coefficientMap ρ (TopCat.of F.Points) 4 _)
    (Subsingleton.elim _ _)

/-- A rational class whose real image is a real multiple of the class of the square of the restricted
Fubini-Study form is a rational multiple of the square of the hyperplane class. -/
theorem mem_span_rationalHyperplaneSquare
    (u : (TopCat.of F.Points).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4) (t : ℝ)
    (h : coefficientMap (algebraMap ℚ ℝ) (TopCat.of F.Points) 4 u =
      t • F.realClass 4 F.kahlerSquare) :
    u ∈ Submodule.span ℚ {F.rationalHyperplaneSquare} := by
  have key (x) : coefficientMap (algebraMap ℚ ℂ) (TopCat.of F.Points) 4 x =
      coefficientMap (algebraMap ℝ ℂ) (TopCat.of F.Points) 4
        (coefficientMap (algebraMap ℚ ℝ) (TopCat.of F.Points) 4 x) :=
    ((coefficientMap_coefficientMap _ _ _ _ _).trans
      (congrArg (fun ρ : ℚ →+* ℂ => coefficientMap ρ (TopCat.of F.Points) 4 x)
        (Subsingleton.elim _ _))).symm
  refine mem_span_of_coefficientMap_eq_smul 𝓘(ℝ, Fin 4 → ℂ) F.Points 4 u _ (algebraMap ℝ ℂ t) ?_
  rw [key, key, h, coefficientMap_smul, coefficientMap_rationalHyperplaneSquare]

/-- The hyperplane class of a smooth cubic fourfold is the rational first Chern class of the
restriction of `O(1)`. -/
theorem hyperplaneClass_inclusion (i : F.hypersurface ⟶ (standardProjectiveO1 5).1)
    [IsClosedImmersion i.left] (hi : i = F.inclusion) :
    hyperplaneClass F.hypersurface i = F.rationalHyperplaneClass := by
  subst hi
  rw [hyperplaneClass_eq_rationalAlgebraicLineBundleFirstChernClass, rationalHyperplaneClass]
  refine (rationalFirstChern_eq_of_constantDimension F.hypersurface 4 _ _).trans ?_
  exact integralCoefficientMap_eq_coefficientMap _ _ _

/-- **Line criterion.** Suppose that every closed real four-form whose class is of type `(2,2)` and is
the real image of a rational class has the class of a real multiple of the square of the restricted
Fubini-Study form. Then every rational class of type `(2,2)` is a rational multiple of the square of
the hyperplane class. -/
@[blueprint "nl_line_criterion"]
theorem hodgeClassesInLine_of_forms
    (H : ∀ b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4,
      F.complexClass b ∈ (deRhamClass (E := Fin 4 → ℂ) F.Points).2 2 2 →
      (∃ u, coefficientMap (algebraMap ℚ ℝ) (TopCat.of F.Points) 4 u = F.realClass 4 b) →
        ∃ t : ℝ, F.realClass 4 b = t • F.realClass 4 F.kahlerSquare) :
    cubicHodgeClassesInHyperplaneSquareLine F.form F.ne_zero F.mem_homogeneous F.smooth := by
  have main (u : (TopCat.of F.Points).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 4)
      (hu : coefficientMap (algebraMap ℚ ℂ) (TopCat.of F.Points) 4 u ∈
        (deRhamClass (E := Fin 4 → ℂ) F.Points).2 2 2) :
      u ∈ Submodule.span ℚ {F.rationalHyperplaneSquare} := by
    obtain ⟨c, hc⟩ := (TauCeti.bijective_deRhamHom 𝓘(ℝ, Fin 4 → ℂ) F.Points 4).2
      (coefficientMap (algebraMap ℚ ℝ) (TopCat.of F.Points) 4 u)
    obtain ⟨b, rfl⟩ := TauCeti.deRhamCohomology.mk_surjective 𝓘(ℝ, Fin 4 → ℂ) 4 c
    have hb : coefficientMap (algebraMap ℚ ℝ) (TopCat.of F.Points) 4 u = F.realClass 4 b :=
      hc.symm.trans (F.realClass_apply 4 b).symm
    have hcx : coefficientMap (algebraMap ℚ ℂ) (TopCat.of F.Points) 4 u = F.complexClass b := by
      refine Eq.trans ?_ ((congrArg (coefficientMap (algebraMap ℝ ℂ) (TopCat.of F.Points) 4)
        hb).trans ((F.coefficientMap_realClass 4 b).trans (F.complexClass_def b).symm))
      exact ((coefficientMap_coefficientMap _ _ _ _ _).trans
        (congrArg (fun ρ : ℚ →+* ℂ => coefficientMap ρ (TopCat.of F.Points) 4 u)
          (Subsingleton.elim _ _))).symm
    obtain ⟨t, ht⟩ := H b (hcx ▸ hu) ⟨u, hb⟩
    exact F.mem_span_rationalHyperplaneSquare u t (hb.trans ht)
  have hsq (P : (TopCat.of F.Points).singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2)
      (hP : P = F.rationalHyperplaneClass) :
      (singularCohomologyCupPower (TopCat.of F.Points) P).1 2 = F.rationalHyperplaneSquare := by
    rw [hP, singularCohomologyCupPower_two, rationalHyperplaneSquare]
  intro u hu
  have h1 := main u ((congrArg (fun z => z ∈ (deRhamClass (E := Fin 4 → ℂ) F.Points).2 2 2)
    (coefficientMap_apply (algebraMap ℚ ℂ) (TopCat.of F.Points) 4 u)).mpr hu)
  refine (congrArg (fun z => u ∈ Submodule.span ℚ {z}) (hsq _ ?_)).mpr h1
  exact @hyperplaneClass_inclusion F _ (cubicHypersurfaceInclusion_isClosedImmersion F.form F.ne_zero
    F.mem_homogeneous) F.inclusion_def.symm

end SmoothCubicEquation

end HodgeAtoms
