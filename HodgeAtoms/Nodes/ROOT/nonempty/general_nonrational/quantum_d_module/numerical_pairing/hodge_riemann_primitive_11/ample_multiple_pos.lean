module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.e0c33bf04f640f53f2ffa6dc
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Symplectic.Manifold.AlmostComplex.Metric

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_riemann_primitive_11.complex_coefficient_image_eq
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.analytic_manifold_orientation_fundamental_class.complex_points_connected
import SymplecticGeometry.Geometry.Symplectic.Manifold.LiouvilleMeasure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.projective_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.pullback_kahler_metric
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hard_lefschetz_h2_to_top_minus_two.hard_lefschetz_all_degrees.ample_class_kahler_representative.de_rham_normalization

public section

open CategoryTheory AlgebraicTopology.Singular AlgebraicGeometry
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The integer multiple of the ample polarization class represented by a Kähler form is
positive. -/
@[blueprint "HodgeAtoms.hodgeRiemannPrimitive11_ampleMultiple_pos"]
theorem hodgeRiemannPrimitive11_ampleMultiple_pos
    (N : ℕ) (hN : 2 ≤ N)
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension N Y.structureMap]
    (hProjective : IsGrothendieckProjective Y.structureMap)
    (A : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.scheme)
    (hA : HodgeAtoms.IsAmple Y.scheme A)
    [SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y.over)]
    [IsManifold 𝓘(ℝ, Fin N → ℂ) ∞ (AlgebraicGeometry.ComplexPoint Y.over)] :
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint Y.over)
    let omegaR := (HodgeAtoms.cochainModelComparison ℝ T 2).hom
      (HodgeAtoms.realPolarizationClass Y N hProjective A hA)
    let omegaC := HodgeAtoms.singularCohomologyULiftEquiv ℂ T 2
      ((HodgeAtoms.singularCoefficientChange (algebraMap ℝ ℂ) T).1.2 2
        ((HodgeAtoms.singularCohomologyULiftEquiv ℝ T 2).symm omegaR))
    ∀ (σ0 : TauCeti.SmoothTwoForm 𝓘(ℝ, Fin N → ℂ) (AlgebraicGeometry.ComplexPoint Y.over))
      (hσ0 : σ0.IsKahler
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ)
          (AlgebraicGeometry.ComplexPoint Y.over)))
      (m : ℤ) (η : (HodgeAtoms.closedForms (Fin N → ℂ)
        (AlgebraicGeometry.ComplexPoint Y.over)).1 2),
      (η.1 : ∀ x : AlgebraicGeometry.ComplexPoint Y.over,
          TangentSpace 𝓘(ℝ, Fin N → ℂ) x [⋀^Fin 2]→L[ℝ] ℂ) =
        (TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ0).1 →
      (HodgeAtoms.deRhamClass (E := Fin N → ℂ)
        (AlgebraicGeometry.ComplexPoint Y.over)).1 2 η = (m : ℂ) • omegaC →
      0 < (m : ℝ) := by
  intro T omegaR omegaC σ0 hσ0 m η hηform hηclass
  let X := ComplexPoint Y.over
  let I := 𝓘(ℝ, Fin N → ℂ)
  have hY : «def.projective_variety» Y.scheme Y.structureMap :=
    ⟨Y.isIntegral, Y.projective⟩
  let : T2Space X := (analytic_manifold_orientation_fundamental_class N Y.over).1.2.2.1
  let : ConnectedSpace X := complexPoint_connectedSpace Y.over
  have hCCI : complexCoefficientImage Y.over N A = omegaC := by
    dsimp only [omegaC, omegaR]
    rw [singularCohomologyULiftEquiv.eq_def, singularCohomologyULiftEquiv.eq_def]
    exact hodgeRiemannPrimitive11_complexCoefficientImage_eq N hN Y hProjective A hA
  -- A positive multiple is represented by the pullback along an ample embedding.
  choose n f r hr i hEmbedding using ampleClassProjectiveImmersion Y.over N hN hY A hA
  have hf := hEmbedding.2.2.2.1
  have himm := hEmbedding.2.2.2.2
  obtain ⟨G, g, hG, hg, hFS, hPullback⟩ :=
    ampleClassPullbackKahlerMetric Y.over N hN hY A hA n f hf himm
  obtain ⟨ξ, hξform, hξclass⟩ :=
    ampleClassDeRhamNormalization Y.over N hN hY A hA n f r hr i
      hEmbedding.1 hEmbedding.2.1 hEmbedding.2.2.1 hf himm inferInstance inferInstance
      G hG hFS g hg (by
        funext x
        apply ContinuousAlternatingMap.ext
        intro v
        simpa only [TauCeti.mpullback_apply] using hPullback x v)
  rw [hCCI] at hξclass
  by_contra! hm
  -- The form rσ₀ − mg tames the complex structure, so it cannot be exact.
  let W : TauCeti.SmoothTwoForm I X := (r : ℝ) • σ0 + ((-m : ℤ) : ℝ) • g
  have ht : W.Tames (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin N → ℂ) X) := by
    apply TauCeti.SmoothTwoForm.tames_iff.mpr
    intro x v hv
    dsimp only [W]
    rw [TauCeti.SmoothBundleForm.eval₂_add, TauCeti.SmoothForm.eval₂_smul,
      TauCeti.SmoothForm.eval₂_smul, smul_eq_mul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg
      (mul_pos (by exact_mod_cast hr) ((TauCeti.SmoothTwoForm.tames_iff.mp hσ0.compatible.tames) x v hv))
      (mul_nonneg (by rw [Int.cast_neg]; exact neg_nonneg.mpr hm)
        (hg.compatible.tames.eval₂_nonneg x v))
  have hdim : Module.finrank ℝ (Fin N → ℂ) = 2 * N := by
    rw [finrank_real_of_complex, Module.finrank_fin_fun]
  apply ht.isNondegenerate.notMem_exactForms hdim (by omega)
  -- Its complex class vanishes. Taking real parts gives the forbidden primitive.
  let a : TauCeti.complexClosedForms I X 2 := η
  let b : TauCeti.complexClosedForms I X 2 := ξ
  let z := (r : ℂ) • a + ((-m : ℤ) : ℂ) • b
  let C := complexDeRhamComparison I X 2
  let D := C.comp (TauCeti.complexDeRhamCohomology.mk I 2)
  have ha : D a = (m : ℂ) • omegaC := by
    rw [deRhamClass_fst_eq_deRhamClassMap, deRhamClassMap_eq] at hηclass
    exact hηclass
  have hb : D b = ((r : ℤ) : ℂ) • omegaC := by
    rw [deRhamClass_fst_eq_deRhamClassMap, deRhamClassMap_eq] at hξclass
    exact hξclass
  have hz : D z = 0 := by
    dsimp only [z]
    rw [map_add, map_smul, map_smul, ha, hb, smul_smul, smul_smul, ← add_smul]
    rw [show (r : ℂ) * m + ((-m : ℤ) : ℂ) * ((r : ℤ) : ℂ) = 0 by push_cast; ring,
      zero_smul]
  have hzero : TauCeti.complexDeRhamCohomology.mk I 2 z = 0 :=
    (integrationComparison_bijective_degrees (E := Fin N → ℂ) X 2).1
      (show C (TauCeti.complexDeRhamCohomology.mk I 2 z) = C 0 from
        hz.trans (map_zero C).symm)
  have he := (TauCeti.complexDeRhamCohomology.mk_eq_zero_iff I 2 z).mp hzero
  have hre := ((TauCeti.mem_complexExactForms_iff_realPart_imaginaryPart I z.val).mp he).1
  have hcoeff : z.val = TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM W := by
    have hη : a.val =
        TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM σ0 := Subtype.ext hηform
    have hξ : b.val =
        TauCeti.SmoothForm.mapCoeff Complex.ofRealCLM g := Subtype.ext hξform
    dsimp only [z, W]
    rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, hη, hξ]
    rw [map_add, map_smul, map_smul]
    exact congrArg₂ (· + ·)
      ((Nat.cast_smul_eq_nsmul ℂ r _).trans (Nat.cast_smul_eq_nsmul ℝ r _).symm)
      ((Int.cast_smul_eq_zsmul ℂ (-m) _).trans (Int.cast_smul_eq_zsmul ℝ (-m) _).symm)
  have hcomp : Complex.reCLM.comp Complex.ofRealCLM = ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp
  rw [hcoeff, TauCeti.SmoothForm.mapCoeff_mapCoeff, hcomp, TauCeti.SmoothForm.mapCoeff_id] at hre
  exact hre

end HodgeAtoms
