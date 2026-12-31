module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.oriented_fundamental_class_normalization.general_chain_coefficient_change
public import HodgeAtoms.Nodes.Concepts.FiniteFunctionFieldExtensionAlongMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.birational_degree_functionFieldMapIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class.birational_degree_one_of_functionFieldMapIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.holomorphic_regular_fiber_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.generic_degree_regular_fiber
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open scoped Manifold ContDiff

namespace HodgeAtoms

theorem birational_proper_isDominant
    {Y Z : Scheme} (f : Y ⟶ Z)
    (hbirational : Scheme.BirationalOver f (𝟙 Z)) :
    IsDominant f := by
  classical
  let p := hbirational.partialIso f (𝟙 Z)
  have hover : p.iso.hom ≫ p.target.ι = p.source.ι ≫ f := by
    simpa [p, Scheme.PartialIso.IsOver] using
      hbirational.partialIso_isOver f (𝟙 Z)
  have hfactor : p.target.ι = (p.iso.inv ≫ p.source.ι) ≫ f := by
    calc
      p.target.ι = 𝟙 _ ≫ p.target.ι := by simp
      _ = (p.iso.inv ≫ p.iso.hom) ≫ p.target.ι := by simp
      _ = p.iso.inv ≫ (p.iso.hom ≫ p.target.ι) := by simp [Category.assoc]
      _ = p.iso.inv ≫ (p.source.ι ≫ f) := by rw [hover]
      _ = (p.iso.inv ≫ p.source.ι) ≫ f := by simp [Category.assoc]
  have htarget : IsDominant p.target.ι := Opens.isDominant_ι p.dense_target
  have : IsDominant ((p.iso.inv ≫ p.source.ι) ≫ f) := by
    rw [← hfactor]
    exact htarget
  exact IsDominant.of_comp (p.iso.inv ≫ p.source.ι) f

theorem birational_proper_degree_one
    (k : ℕ)
    (Y Z : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [AlgebraicGeometry.IsIntegral Z.left]
    [ConnectedSpace Y.left] [ConnectedSpace Z.left]
    [SmoothOfRelativeDimension k Y.hom] [SmoothOfRelativeDimension k Z.hom]
    [IsProjective Y.hom] [IsProjective Z.hom]
    (f : Y ⟶ Z)
    [IsProjective f.left]
    [IsDominant f.left]
    (hbirational : Scheme.BirationalOver f.left (𝟙 Z.left)) :
    finiteFunctionFieldExtensionAlongMorphism ℂ f.left = some 1 := by
  have hdom : IsDominant f.left := birational_proper_isDominant f.left hbirational
  have hmap : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap f.left) :=
    birational_degree_functionFieldMapIso f.left hbirational
  exact birational_degree_one_of_functionFieldMapIso ℂ f.left hmap

/-! A proper birational morphism between smooth connected projective varieties of the
same complex dimension sends the complex-oriented fundamental class to the fundamental
class. The rational classes below are the canonical coefficient images of the integral
classes supplied by `integral_complex_fundamental_class`. -/

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.proper_birational_fundamental_class"]
theorem proper_birational_fundamental_class
    (k : ℕ)
    (Y Z : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral Y.left] [AlgebraicGeometry.IsIntegral Z.left]
    [ConnectedSpace Y.left] [ConnectedSpace Z.left]
    [SmoothOfRelativeDimension k Y.hom] [SmoothOfRelativeDimension k Z.hom]
    [IsProjective Y.hom] [IsProjective Z.hom]
    (f : Y ⟶ Z)
    [IsProjective f.left]
    (hbirational : Scheme.BirationalOver f.left (𝟙 Z.left)) :
    let cY := Classical.choose (integral_complex_fundamental_class k Y)
    let cZ := Classical.choose (integral_complex_fundamental_class k Z)
    let ρ : ℤ →+* ℚ := Int.castRingHom ℚ
    let qY := ((generalChainCoefficientChange).1 ρ).2.2.2.1
      (TopCat.of (ComplexPoint Y)) (2 * k) cY
    let qZ := ((generalChainCoefficientChange).1 ρ).2.2.2.1
      (TopCat.of (ComplexPoint Z)) (2 * k) cZ
    homologyMap ℚ (2 * k) (complexAnalytification.map f) qY = qZ := by
  classical
  have hdom : IsDominant f.left := birational_proper_isDominant f.left hbirational
  haveI : IsDominant f.left := hdom
  have hdeg1 : finiteFunctionFieldExtensionAlongMorphism ℂ f.left = some 1 :=
    birational_proper_degree_one k Y Z f hbirational
  obtain ⟨y, hcard, hreg⟩ := exists_regular_fiber_of_generic_degree k Y Z f (e := 1) hdeg1
  have hint := holomorphic_regular_fiber_pushforward k Y Z f y 1 hcard hreg
  have hY : Classical.choose (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class k Y).2.2.2) =
      Classical.choose (integral_complex_fundamental_class k Y) := by
    have hspecI := Classical.choose_spec (integral_complex_fundamental_class k Y)
    have hspecA := Classical.choose_spec (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class k Y).2.2.2)
    exact hspecI.2 _ hspecA
  have hZ : Classical.choose (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class k Z).2.2.2) =
      Classical.choose (integral_complex_fundamental_class k Z) := by
    have hspecI := Classical.choose_spec (integral_complex_fundamental_class k Z)
    have hspecA := Classical.choose_spec (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class k Z).2.2.2)
    exact hspecI.2 _ hspecA
  have hmap : homologyMap ℤ (2 * k) (complexAnalytification.map f)
      (Classical.choose (integral_complex_fundamental_class k Y)) =
      homologyMap ℤ (2 * k) (complexAnalytification.map f)
        (Classical.choose (ExistsUnique.exists
          (analytic_manifold_orientation_fundamental_class k Y).2.2.2)) :=
    (congrArg (fun c => homologyMap ℤ (2 * k) (complexAnalytification.map f) c) hY).symm
  have h1smul : (1 : ℕ) • Classical.choose (ExistsUnique.exists
      (analytic_manifold_orientation_fundamental_class k Z).2.2.2) =
      (1 : ℕ) • Classical.choose (integral_complex_fundamental_class k Z) :=
    congrArg (fun c => (1 : ℕ) • c) hZ
  have hone : (1 : ℕ) • Classical.choose (integral_complex_fundamental_class k Z) =
      Classical.choose (integral_complex_fundamental_class k Z) :=
    one_smul _ _
  have hint2 : homologyMap ℤ (2 * k) (complexAnalytification.map f)
      (Classical.choose (integral_complex_fundamental_class k Y)) =
      Classical.choose (integral_complex_fundamental_class k Z) :=
    hmap.trans (hint.trans (h1smul.trans hone))
  have hnat : ((generalChainCoefficientChange).1 (Int.castRingHom ℚ)).2.2.2.1
      (TopCat.of (ComplexPoint Z)) (2 * k)
      (homologyMap ℤ (2 * k) (complexAnalytification.map f)
        (Classical.choose (integral_complex_fundamental_class k Y))) =
      homologyMap ℚ (2 * k) (complexAnalytification.map f)
        (((generalChainCoefficientChange).1 (Int.castRingHom ℚ)).2.2.2.1
          (TopCat.of (ComplexPoint Y)) (2 * k)
          (Classical.choose (integral_complex_fundamental_class k Y))) :=
    (generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.2.2.2.2.2.2.2.2.2.2.2.1
      _ _ (complexAnalytification.map f) (2 * k)
      (Classical.choose (integral_complex_fundamental_class k Y))
  show homologyMap ℚ (2 * k) (complexAnalytification.map f)
      (((generalChainCoefficientChange).1 (Int.castRingHom ℚ)).2.2.2.1
        (TopCat.of (ComplexPoint Y)) (2 * k)
        (Classical.choose (integral_complex_fundamental_class k Y))) =
    ((generalChainCoefficientChange).1 (Int.castRingHom ℚ)).2.2.2.1
      (TopCat.of (ComplexPoint Z)) (2 * k)
      (Classical.choose (integral_complex_fundamental_class k Z))
  exact hnat.symm.trans
    (congrArg (fun c => ((generalChainCoefficientChange).1 (Int.castRingHom ℚ)).2.2.2.1
      (TopCat.of (ComplexPoint Z)) (2 * k) c) hint2)

end HodgeAtoms

