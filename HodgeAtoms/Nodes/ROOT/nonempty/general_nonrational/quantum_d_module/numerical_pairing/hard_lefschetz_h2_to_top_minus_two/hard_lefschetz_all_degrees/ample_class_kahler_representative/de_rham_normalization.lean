module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».geometry.ample_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.normalized_fubini_study_metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.complex_coefficient_image
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.MapCoeff
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Basic
public import Mathlib.Geometry.Manifold.Immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.ample_class_de_rham_class_eq

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

set_option linter.unusedVariables false

/-- The fundamental form of the pullback metric represents `r` times the complex image
of `c₁(A)` when the immersion pulls `O(1)` back to the `r`-th tensor power of `A` and the
ambient Fubini–Study metric has its hyperplane-class normalization. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization"]
theorem ampleClassDeRhamNormalization
    (Y : Over (Spec (CommRingCat.of ℂ)))
    (N : ℕ) (hN : 2 ≤ N)
    (hY : «def.projective_variety» Y.left Y.hom)
    [ConnectedSpace Y.left]
    [SmoothOfRelativeDimension N Y.hom]
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hA : HodgeAtoms.IsAmple Y.left A)
    (n : ℕ) (f : ComplexPoint Y → TauCeti.ComplexProjectiveSpace n)
    (r : ℕ) (hr : 0 < r)
    (i : Y ⟶ (standardProjectiveO1 n).1)
    (hi : IsClosedImmersion i.left)
    (hPower : TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
          (standardProjectiveO1 n).2) =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk A) ^ r)
    (hPoint : ∀ x, standardProjectiveComplexPointMap n (f x) = Point.map i x)
    (hf : MDifferentiable 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) f)
    (himm : Manifold.IsImmersion 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) ω f)
    (hT2 : T2Space (ComplexPoint Y))
    (hSC : SecondCountableTopology (ComplexPoint Y))
    (G : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n))
    (hG : G.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
          (TauCeti.ComplexProjectiveSpace n)))
    (hFS : IsNormalizedFubiniStudyMetric G)
    (g : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin N → ℂ) (ComplexPoint Y))
    (hg : g.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ) (ComplexPoint Y)))
    (hPullback : g.val = TauCeti.mpullback 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin n → ℂ) f G.val) :
    letI : IsProjective Y.hom := hY.2
    letI : T2Space (ComplexPoint Y) := hT2
    letI : SecondCountableTopology (ComplexPoint Y) := hSC
    ∃ (η : _) (_hη : (η.1 : ∀ x : ComplexPoint Y,
            TangentSpace 𝓘(ℝ, Fin N → ℂ) x [⋀^Fin 2]→L[ℝ] ℂ) =
            (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM g).1),
          ((HodgeAtoms.deRhamClass (E := Fin N → ℂ) (ComplexPoint Y)).1 2 η) =
            ((r : ℤ) : ℂ) • HodgeAtoms.complexCoefficientImage Y N A := by
  classical
  haveI : IsProjective Y.hom := hY.2
  haveI : T2Space (ComplexPoint Y) := hT2
  haveI : SecondCountableTopology (ComplexPoint Y) := hSC
  haveI : IsManifold 𝓘(ℝ, Fin N → ℂ) 2 (ComplexPoint Y) :=
    IsManifold.of_le (m := 2) (n := ∞) (by norm_num)
  have hP2 : SecondCountableTopology (TauCeti.ComplexProjectiveSpace n) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)
  let η : (HodgeAtoms.closedForms (Fin N → ℂ) (ComplexPoint Y)).1 2 :=
      ⟨TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM g,
        TauCeti.mapCoeff_ofRealCLM_mem_complexClosedForms (I := 𝓘(ℝ, Fin N → ℂ)) (M := ComplexPoint Y)
          ((TauCeti.mem_closedForms_iff_mextDerivₗ_eq_zero (I := 𝓘(ℝ, Fin N → ℂ)) g).2
            ((TauCeti.SmoothForm.isClosed_iff_mextDerivₗ_eq_zero g).1 hg.isClosed))⟩
  have hη : (η.1 : ∀ x : ComplexPoint Y,
      TangentSpace 𝓘(ℝ, Fin N → ℂ) x [⋀^Fin 2]→L[ℝ] ℂ) =
      (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM g).1 := rfl
  refine ⟨η, hη, ampleClassDeRhamClassEq Y N n hT2 hSC inferInstance hP2 A f r i hPower hPoint hf
    G hG hFS g hg ?_ η hη⟩
  intro x v
  rw [hPullback, TauCeti.mpullback_apply]

end HodgeAtoms
