module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.coefficients
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann31
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.hodge_riemann_positive.primitive_hodge_riemann.primitive_form_kahler_metric

public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance 2000] ModuleCat.Algebra.instLinear

namespace SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The square of the restricted Fubini-Study form, as a closed form. -/
noncomputable def kahlerSquare : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4 :=
  F.closedWedge F.closedKahlerForm F.closedKahlerForm

/-- The complex class of a closed real four-form. -/
noncomputable def complexClass (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
    (TopCat.of F.Points).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 4 :=
  (deRhamClass (E := Fin 4 → ℂ) F.Points).1 4 (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) b)

/-- The square of the restricted Fubini-Study form is its wedge product with itself. -/
theorem kahlerSquare_def : F.kahlerSquare = F.closedWedge F.closedKahlerForm F.closedKahlerForm := by
  rfl

/-- The complex class of a closed real four-form is the class of the form with complex
coefficients. -/
theorem complexClass_def (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4) :
    F.complexClass b = (deRhamClass (E := Fin 4 → ℂ) F.Points).1 4
      (TauCeti.closedForms.ofReal 𝓘(ℝ, Fin 4 → ℂ) b) := by
  rfl

/-- **Hodge-Riemann, type (2,2).** If the class of a closed real four-form on a smooth cubic fourfold
is not zero, has type `(2,2)` and is orthogonal to the square of the restricted Fubini-Study form,
then the integral of its square is positive. -/
@[blueprint "nl_pairing_self_pos"]
theorem pairing_self_pos (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4)
    (hb : F.complexClass b ∈ (deRhamClass (E := Fin 4 → ℂ) F.Points).2 2 2)
    (h0 : F.pairing b F.kahlerSquare = 0) (hne : F.realClass 4 b ≠ 0) :
    0 < F.pairing b b := by
  have key := primitive_hodge_riemann F.form F.ne_zero F.mem_homogeneous F.smooth (F.realClass 4 b)
  refine lt_of_lt_of_eq (key ⟨?_, ?_⟩ hne) (F.intersectionPairing_realClass b b)
  · exact (congrArg (fun z => z ∈ (deRhamClass (E := Fin 4 → ℂ) F.Points).2 2 2)
      ((coefficientMap_apply _ _ _ _).symm.trans (F.coefficientMap_realClass 4 b))).mpr hb
  · refine Eq.trans ?_ ((F.intersectionPairing_realClass b F.kahlerSquare).trans h0)
    refine congrArg _ ?_
    have hA : (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback F.inclusion.left).obj
        (standardProjectiveO1 5).2 = (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
          (cubicHypersurfaceInclusion F.form F.ne_zero F.mem_homogeneous)).obj
            (standardProjectiveO1 5).2 := by
      rw [inclusion_def]
      rfl
    have hch := (primitiveCubicHyperplaneChernClass F.form F.ne_zero F.mem_homogeneous
      F.smooth).trans (congrArg (algebraicLineBundleFirstChernClass F.hypersurface 4) hA.symm)
    refine Eq.trans ?_ F.coefficientMap_firstChernClass_square
    refine Eq.trans (coefficientMap_apply (Int.castRingHom ℝ) (TopCat.of F.Points) 4 _).symm ?_
    refine Eq.trans (congrArg (fun h => coefficientMap (Int.castRingHom ℝ) (TopCat.of F.Points) 4
      ((cochainModelComparison ℤ (TopCat.of F.Points) 4).hom
        ((cochainModelComparison ℤ (TopCat.of F.Points) 4).inv
          ((TopCat.of F.Points).singularCup ℤ (MonoidalCategory.leftUnitor (ModuleCat.of ℤ ℤ)).inv
            (MonoidalCategory.leftUnitor (ModuleCat.of ℤ ℤ)).hom 2 2 4 rfl
              ((cochainModelComparison ℤ (TopCat.of F.Points) 2).hom h)
              ((cochainModelComparison ℤ (TopCat.of F.Points) 2).hom h))))) hch) ?_
    exact congrArg (coefficientMap (Int.castRingHom ℝ) (TopCat.of F.Points) 4)
      (Iso.inv_hom_id_apply (cochainModelComparison ℤ (TopCat.of F.Points) 4) _)

/-- **Hodge-Riemann, type (3,1)+(1,3).** If the class of a closed real four-form on a smooth cubic
fourfold is not zero and is a sum of a class of type `(3,1)` and a class of type `(1,3)`, then the
integral of its square is negative. -/
theorem pairing_self_neg (b : TauCeti.closedForms 𝓘(ℝ, Fin 4 → ℂ) F.Points 4)
    (hb : F.complexClass b ∈ (deRhamClass (E := Fin 4 → ℂ) F.Points).2 3 1 ⊔
      (deRhamClass (E := Fin 4 → ℂ) F.Points).2 1 3) (hne : F.realClass 4 b ≠ 0) :
    F.pairing b b < 0 := by
  have key := primitive_hodge_riemann31 F.form F.ne_zero F.mem_homogeneous F.smooth
    (F.realClass 4 b)
  refine lt_of_eq_of_lt (F.intersectionPairing_realClass b b).symm (key ?_ hne)
  exact (congrArg (fun z => z ∈ (deRhamClass (E := Fin 4 → ℂ) F.Points).2 3 1 ⊔
      (deRhamClass (E := Fin 4 → ℂ) F.Points).2 1 3)
    ((coefficientMap_apply _ _ _ _).symm.trans (F.coefficientMap_realClass 4 b))).mpr hb

end SmoothCubicEquation

end HodgeAtoms
