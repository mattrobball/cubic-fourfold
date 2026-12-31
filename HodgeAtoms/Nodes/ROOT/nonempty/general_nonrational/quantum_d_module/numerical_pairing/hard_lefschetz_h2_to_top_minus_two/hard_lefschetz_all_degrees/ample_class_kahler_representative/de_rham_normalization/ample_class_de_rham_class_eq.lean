module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.standard_projective_complex_point_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.normalized_fubini_study_metric
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.complex_coefficient_image
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import TauCeti.Geometry.Manifold.Instances.ComplexProjectiveSpace.Basic
public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.standard_projective_o1_hypotheses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.normalized_fubini_study_de_rham_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.kahler_form_pullback_de_rham_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization.ample_power_complex_chern_image
import Mathlib.Geometry.Manifold.ContMDiff.Defs
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Sites.Adjunction
public import TauCeti.AlgebraicGeometry.LineBundle.Class
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

set_option linter.style.haveILetI false

/-- The closed fundamental form pulled back from a normalized Fubini–Study metric has de Rham
class equal to `r` times the complex coefficient image of `c₁(A)`. -/
@[blueprint "ample_class_de_rham_class_eq"]
theorem ampleClassDeRhamClassEq
    (Y : Over (Spec (CommRingCat.of ℂ)))
    (N n : ℕ)
    [SmoothOfRelativeDimension N Y.hom]
    (hT2 : T2Space (ComplexPoint Y))
    (hSC : SecondCountableTopology (ComplexPoint Y))
    (hManR : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (ComplexPoint Y))
    (hP2 : SecondCountableTopology (TauCeti.ComplexProjectiveSpace n))
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (f : ComplexPoint Y → TauCeti.ComplexProjectiveSpace n)
    (r : ℕ)
    (i : Y ⟶ (standardProjectiveO1 n).1)
    (hPower : TauCeti.AlgebraicGeometry.LineBundleClass.mk
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i.left).obj
          (standardProjectiveO1 n).2) =
      (TauCeti.AlgebraicGeometry.LineBundleClass.mk A) ^ r)
    (hPoint : ∀ x, standardProjectiveComplexPointMap n (f x) = Point.map i x)
    (hf : MDifferentiable 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin n → ℂ) f)
    (G : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n))
    (hG : G.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) (TauCeti.ComplexProjectiveSpace n)))
    (hFS : IsNormalizedFubiniStudyMetric G)
    (g : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin N → ℂ) (ComplexPoint Y))
    (hg : g.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ) (ComplexPoint Y)))
    (hPullback : ∀ (x : ComplexPoint Y) (v : Fin 2 → TangentSpace 𝓘(ℝ, Fin N → ℂ) x),
      g.val x v = G.val (f x) (fun i => mfderiv 𝓘(ℝ, Fin N → ℂ) 𝓘(ℝ, Fin n → ℂ) f x (v i)))
    (ηY : (closedForms (Fin N → ℂ) (ComplexPoint Y)).1 2)
    (hηY : (ηY.1 : ∀ x : ComplexPoint Y, TangentSpace 𝓘(ℝ, Fin N → ℂ) x [⋀^Fin 2]→L[ℝ] ℂ) =
      (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM g).1) :
    haveI : SecondCountableTopology (ComplexPoint Y) := hSC
    haveI : LocallyCompactSpace (ComplexPoint Y) :=
      ChartedSpace.locallyCompactSpace (Fin N → ℂ) (ComplexPoint Y)
    (deRhamClass (E := Fin N → ℂ) (ComplexPoint Y)).1 2 ηY =
      ((r : ℤ) : ℂ) • complexCoefficientImage Y N A := by
  haveI : T2Space (ComplexPoint Y) := hT2
  haveI : SecondCountableTopology (ComplexPoint Y) := hSC
  haveI : LocallyCompactSpace (ComplexPoint Y) :=
    ChartedSpace.locallyCompactSpace (Fin N → ℂ) (ComplexPoint Y)
  haveI : IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (ComplexPoint Y) := hManR
  haveI : SecondCountableTopology (TauCeti.ComplexProjectiveSpace n) := hP2
  obtain ⟨hSmoothP, hT2P, hSCP⟩ := standardProjectiveO1_hypotheses n
  haveI : SmoothOfRelativeDimension n (standardProjectiveO1 n).1.hom := hSmoothP
  haveI : T2Space (ComplexPoint (standardProjectiveO1 n).1) := hT2P
  haveI : SecondCountableTopology (ComplexPoint (standardProjectiveO1 n).1) := hSCP
  obtain ⟨ηG, hηG, hclassG⟩ := normalizedFubiniStudyDeRhamClass n G hG hFS
  have hclassY :=
    kahlerFormPullbackDeRhamClass Y N n f hf g hg G hG hPullback ηY hηY ηG hηG
  have hchern := amplePowerComplexChernImage Y N A n r i hPower
  have hcont : Continuous f := hf.continuous
  have hmaps :
      (standardProjectiveComplexPointMap n).comp ⟨f, hcont⟩ = Point.continuousMap i := by
    apply ContinuousMap.ext
    intro x
    exact hPoint x
  have hfun := congrArg
    (fun φ => φ.hom (complexCoefficientImage (standardProjectiveO1 n).1 n (standardProjectiveO1 n).2))
    ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2).map_comp
      (TopCat.ofHom (standardProjectiveComplexPointMap n)).op (TopCat.ofHom ⟨f, hcont⟩).op)
  rw [← op_comp, ← TopCat.ofHom_comp] at hfun
  rw [hclassY, hclassG]
  erw [← hfun]
  rw [hmaps]
  exact hchern

end HodgeAtoms
