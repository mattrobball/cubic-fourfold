module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.analytic_picard_algebraic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.chern_class_iso_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.hodge_class_structure_sheaf_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.integral_multiple
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SupportedInjectiveModel
public import TauCeti.AlgebraicGeometry.CartierDivisor.Representation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift.child1
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `integralCoefficientMap`.
attribute [local instance 2000] ModuleCat.Algebra.instLinear
open scoped Manifold ContDiff

namespace HodgeAtoms

attribute [local instance 2000] AlgebraicGeometry.ComplexPoint.complexHasExt

/-- The Lefschetz theorem on rational classes of Hodge type `(1,1)`. The hypothesis `h11`
places `h` in `AlgebraicGeometry.ComplexPoint.hodgeClasses ℚ Y 1`. The conclusion supplies a
`TauCeti.AlgebraicGeometry.Scheme.CartierDivisor` `D`; its associated invertible sheaf is
`TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toInvertibleSheaf D`. A positive integral multiple of `h` is the image of that sheaf's first
Chern class after the integral cochain-model and coefficient comparisons and the inverse rational
coefficient comparison. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.lefschetz_11_divisor_lift"]
theorem lefschetz11DivisorLift
    (Y : Over (Spec ↧ℂ)) (d : ℕ)
    [AlgebraicGeometry.IsIntegral Y.left] [Smooth Y.hom] [SmoothOfRelativeDimension d Y.hom]
    [T2Space (ComplexPoint Y)] [SecondCountableTopology (ComplexPoint Y)]
    (hY : «def.projective_variety» Y.left Y.hom)
    (h : Sheaf.H.{0} ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).obj
      (AddCommGrpCat.of ℚ)) 2)
    (h11 : h ∈ AlgebraicGeometry.ComplexPoint.hodgeClasses ℚ Y 1) :
    letI : IsProjective Y.hom := hY.2
    letI : CompactSpace (ComplexPoint Y) := inferInstance
    let T := TopCat.of (ComplexPoint Y)
    let coefficientComparison :=
      rationalSheafSingularCoefficientCompatibility Y d 2
    let eQ := Classical.choose coefficientComparison
    ∃ m : ℕ, 0 < m ∧ ∃ D : TauCeti.AlgebraicGeometry.Scheme.CartierDivisor Y.left,
      eQ.symm
        ((integralCoefficientMap T 2).hom
          ((cochainModelComparison ℤ T 2).hom
            (algebraicLineBundleFirstChernClass Y d D.toInvertibleSheaf))) =
        (m : ℚ) • h := by
  have : IsProjective Y.hom := hY.2
  have : CompactSpace (ComplexPoint Y) := inferInstance
  intro T coefficientComparison eQ
  obtain ⟨m, hm, x, hx⟩ :=
    exists_integralMultiple_singularCohomology (d := d) (ComplexPoint Y) 2 (eQ h)
  have hxh : eQ.symm ((integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom x)) = (m : ℚ) • h := by
    have hx' : (integralCoefficientMap T 2).hom
        ((cochainModelComparison ℤ T 2).hom x) = (m : ℚ) • eQ h := hx
    rw [hx', map_smul, LinearEquiv.symm_apply_apply]
  have hHodge : eQ.symm ((integralCoefficientMap T 2).hom
      ((cochainModelComparison ℤ T 2).hom x)) ∈
      AlgebraicGeometry.ComplexPoint.hodgeClasses ℚ Y 1 := by
    rw [hxh]
    exact Submodule.smul_mem _ _ h11
  let u : AddCommGrpCat.of (ULift.{0} ℤ) ≅ AddCommGrpCat.of ℤ :=
    (AddEquiv.ulift (α := ℤ)).toAddCommGrpIso
  let ι := (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).map u.hom
  let ιinv := (TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).map u.inv
  have hιι : ιinv ≫ ι = 𝟙 _ :=
    ((TopCat.Sheaf.constantFunctor (TopCat.of (ComplexPoint Y))).mapIso u).inv_hom_id
  let z : Sheaf.H (exponentialSequence d (ComplexPoint Y)).X₁ 2 :=
    (Abelian.Ext.mk₀ ιinv).postcomp _ (add_zero 2)
      (SheafSingular.singularToConstantSheafCohomology d (ComplexPoint Y) 2 x)
  have hz : ((Abelian.Ext.mk₀ ι).postcomp _ (add_zero 2) z :
      CategoryTheory.Sheaf.H (TopCat.Sheaf.const (TopCat.of (ComplexPoint Y)) (AddCommGrpCat.of ℤ)) 2) =
      SheafSingular.singularToConstantSheafCohomology d (ComplexPoint Y) 2 x := by
    simp [z, Abelian.Ext.mk₀_comp_mk₀, hιι]
  have hvanish := hodgeIntegralClass_structureSheaf_vanishing Y d hY x z hz hHodge
  obtain ⟨ξ, hξ⟩ : ∃ ξ : Sheaf.H (exponentialSequence d (ComplexPoint Y)).X₃ 1,
      Sheaf.H.δ (exponentialSequence_shortExact d (ComplexPoint Y)) 1 2 rfl ξ = z :=
    (ShortComplex.ab_exact_iff _).1
      (Sheaf.H.longSequence_exact₁' (exponentialSequence_shortExact d (ComplexPoint Y)) 1 2 rfl)
      z hvanish
  obtain ⟨L, hL⟩ := exists_invertibleSheaf_firstChernClass_eq_connecting Y d hY ξ
  have hLx : algebraicLineBundleFirstChernClass Y d L = x := by
    apply (SheafSingular.singularToConstantSheafCohomology_bijective d (ComplexPoint Y) 2).1
    rw [hL, hξ]
    exact hz
  obtain ⟨D, hD⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toLineBundleClass_surjective
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk L)
  obtain ⟨e⟩ :=
    TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toLineBundleClass_eq_mk_iff.mp hD
  refine ⟨m, hm, D, ?_⟩
  have hDL : algebraicLineBundleFirstChernClass Y d D.toInvertibleSheaf =
      algebraicLineBundleFirstChernClass Y d L :=
    algebraicLineBundleFirstChernClass_eq_of_iso Y d
      (ObjectProperty.isoMk _
        (eqToIso (TauCeti.AlgebraicGeometry.Scheme.CartierDivisor.toInvertibleSheaf_obj D) ≪≫ e))
  rw [hDL, hLx]
  exact hxh

end HodgeAtoms
