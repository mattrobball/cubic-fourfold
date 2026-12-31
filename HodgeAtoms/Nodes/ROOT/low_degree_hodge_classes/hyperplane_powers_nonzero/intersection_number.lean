module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.rational_integration
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Basic
public import Other.AlgebraicGeometry.ComplexPoint.SmoothConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.candidate_classes_independent.singular_cap_cohomology_model_comparison
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projection_integral
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree_chart_class
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.integral_rational_model_comparison
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_fundamental_class_comparison
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.RingTheory.Henselian
public import Oka.AlgebraicGeometry.ProjectiveSpace.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.serre_core_chern_class.complex_chart_coordinate
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class_public.hyperplaneCycleClass
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.projective_ambient_public.cubicHypersurface_isProjective
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle.integral
import Mathlib.Algebra.Group.Action.Sigma
import Mathlib.Algebra.Group.Pointwise.Set.Small
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Lie.DirectSum
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Algebra.Module.Submodule.Order
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.Archimedean.Submonoid
import Mathlib.Algebra.Ring.Subring.Order
import Mathlib.Algebra.Ring.Subsemiring.Order
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.StrongTopology
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.CategoryTheory.Monoidal.Cartesian.Normal
import Mathlib.CategoryTheory.Monoidal.Ring
import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Sigma.Interval
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.LinearAlgebra.DirectSum.Finite
import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.RingTheory.GradedAlgebra.Noetherian
import Mathlib.RingTheory.SimpleModule.Isotypic
public import Mathlib.Topology.Instances.ENat
import Mathlib.Topology.Order.Separable
import Other.AlgebraicGeometry.ComplexPoint.ManifoldOrientation
import Std.Sat.CNF.Basic
import TauCeti.Algebra.Homology.Semisimple
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.VectorBundle.Coordinates

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicTopology.Singular AlgebraicGeometry
open scoped TensorProduct
open scoped ContDiff Manifold

/- `ModuleCat ℤ` carries two `ℤ`-linear structures: the preadditive one (found by default) and the
module one `ModuleCat.Algebra.instLinear`, for which Mathlib provides `MonoidalLinear ℤ (ModuleCat ℤ)`.
Tau Ceti's cup at `k = ℤ` needs the latter (as do `HodgeAtoms.singularCohomologyGSemiring` and
`HodgeAtoms.singularCochainULiftIso` at `k = ℤ`). -/
attribute [local instance 2000] ModuleCat.Algebra.instLinear

/- The fourth self-intersection of the rational hyperplane class of a smooth cubic fourfold,
evaluated against its complex-oriented fundamental class, is 3. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number"]
theorem hyperplane_powers_intersection_number
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let Y := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    letI : AlgebraicGeometry.Smooth Y.hom := hSmooth
    letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 Y.hom :=
      HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
    letI : IsProjective Y.hom :=
      HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
    letI : AlgebraicGeometry.IsIntegral Y.left :=
      (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
    letI : QuasiSeparated Y.hom := inferInstance
    letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
    letI : ConnectedSpace Y.left := inferInstance
    letI : ConnectedSpace (AlgebraicGeometry.ComplexPoint Y) :=
      AlgebraicGeometry.ComplexPoint.connectedSpace Y
    let X := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (AlgebraicGeometry.ComplexPoint Y)
    let bundleData := HodgeAtoms.hyperplaneCycleClass F hF hhom hSmooth
    let L := Classical.choose bundleData
    let hL := (Classical.choose_spec bundleData).1
    letI : L.IsContMDiff 𝓘(ℂ, Fin 4 → ℂ) ω := hL
    let T := TopCat.of (AlgebraicGeometry.ComplexPoint Y)
    let h := HodgeAtoms.integralFirstChernClass 4 (AlgebraicGeometry.ComplexPoint Y) L.Fiber
    let R := ModuleCat.of ℚ ℚ
    let H (k : ℕ) := T.singularCohomology R ℚ R k
    let p : H 2 :=
      (HodgeAtoms.integralCoefficientMap T 2).hom
        ((HodgeAtoms.cochainModelComparison ℤ T 2).hom h)
    let cup22 := fun (a : H 2) (b : H 2) =>
      T.singularCup ℚ (CategoryTheory.MonoidalCategoryStruct.leftUnitor R).inv
        (CategoryTheory.MonoidalCategoryStruct.leftUnitor R).hom 2 2 4 rfl a b
    let cup44 := fun (a : H 4) (b : H 4) =>
      T.singularCup ℚ (CategoryTheory.MonoidalCategoryStruct.leftUnitor R).inv
        (CategoryTheory.MonoidalCategoryStruct.leftUnitor R).hom 4 4 8 rfl a b
    HodgeAtoms.rationalIntegration 4 Y
      (DirectSum.of (β := fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) 8
        ((HodgeAtoms.cochainModelComparison ℚ T 8).inv
          (cup44 (cup22 p p) (cup22 p p)))) = (3 : ℚ) := by
  intro Y X bundleData L hL T h R H p cup22 cup44
  classical
  letI hS4 : SmoothOfRelativeDimension 4 Y.hom :=
    HodgeAtoms.cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hSmooth
  letI hPr : IsProjective Y.hom := HodgeAtoms.cubicHypersurface_isProjective F hF hhom hSmooth
  letI hInt : AlgebraicGeometry.IsIntegral Y.left := (HodgeAtoms.cubicHypersurface_isIntegral F hF hhom hSmooth).1
  letI : QuasiSeparated Y.hom := inferInstance
  letI : QuasiSeparatedSpace Y.left := quasiSeparatedSpace_of_quasiSeparated Y.hom
  letI : ConnectedSpace Y.left := inferInstance
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) (ComplexPoint Y)
  have hproj := HodgeAtoms.projectionIntegral F hF hhom hSmooth
  obtain ⟨hPull, -, -, hP4, hrest⟩ := hproj
  have hgysin := HodgeAtoms.hypersurface_gysin_class F hF hhom hSmooth
  obtain ⟨cX, hcX, hcXu⟩ := HodgeAtoms.integral_complex_fundamental_class 4 Y
  have hchoose : Classical.choose (ExistsUnique.exists
      (HodgeAtoms.integral_complex_fundamental_class 4 Y)) = cX :=
    hcXu _ (Classical.choose_spec (ExistsUnique.exists
      (HodgeAtoms.integral_complex_fundamental_class 4 Y)))
  have hb := (Classical.choose_spec bundleData).2.1
  have hc := (Classical.choose_spec bundleData).2.2.1
  -- Bridge 1: the two Kronecker evaluations agree through the cochain comparison.
  set_option backward.isDefEq.respectTransparency false in
  have hKron : ∀ (S : TopCat.{0}) (n : ℕ)
      (z : S.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) n)
      (c : AlgebraicTopology.Singular.Homology ℚ S n),
      AlgebraicTopology.Singular.cohomologyEquivDualHomology ℚ S n
          ((HodgeAtoms.cochainModelComparison ℚ S n).inv z) c =
        (S.singularKronecker ℚ n z).hom c := by
    intro S n z c
    let K := AlgebraicTopology.Singular.SingularChainComplex ℚ S
    let E₀ := ShortComplex.homologyMapIso (K.linearDualCochainComplexScIso n)
    obtain ⟨phi, hphi⟩ := ((K.sc n).linearDual).moduleCatHomologyClass_surjective
      (E₀.hom ((HodgeAtoms.cochainModelComparison ℚ S n).inv z))
    obtain ⟨x, hx⟩ := (K.sc n).moduleCatHomologyClass_surjective c
    subst hx
    have hw : (HodgeAtoms.cochainModelComparison ℚ S n).inv z =
        E₀.inv (((K.sc n).linearDual).moduleCatHomologyClass phi) := by
      rw [hphi]
      exact (ConcreteCategory.congr_hom E₀.hom_inv_id _).symm
    have hL : AlgebraicTopology.Singular.cohomologyEquivDualHomology ℚ S n
        ((HodgeAtoms.cochainModelComparison ℚ S n).inv z) ((K.sc n).moduleCatHomologyClass x) =
        (show Module.Dual ℚ (K.sc n).X₂ from phi.1) x.1 := by
      change (K.sc n).linearDualHomologyEquiv
        (E₀.hom ((HodgeAtoms.cochainModelComparison ℚ S n).inv z))
        ((K.sc n).moduleCatHomologyClass x) = _
      rw [← hphi]
      exact ShortComplex.linearDualHomologyEquiv_class_apply_class _ phi x
    rw [hL]
    have hz : z = (HodgeAtoms.cochainModelComparison ℚ S n).hom
        (E₀.inv (((K.sc n).linearDual).moduleCatHomologyClass phi)) := by
      rw [← hw]
      exact (ConcreteCategory.congr_hom (HodgeAtoms.cochainModelComparison ℚ S n).inv_hom_id z).symm
    rw [hz]
    have hclass : ∀ (U : ShortComplex (ModuleCat ℚ)) (v : LinearMap.ker U.g.hom),
        U.moduleCatHomologyClass v = U.homologyπ (U.moduleCatCyclesIso.inv v) := fun U v => by
      change U.moduleCatHomologyIso.inv (U.moduleCatLeftHomologyData.π v) = _
      exact (ConcreteCategory.congr_hom
        (U.moduleCatLeftHomologyData.π_comp_homologyIso_inv) v).trans rfl
    rw [hclass, hclass]
    let d := ((K.sc n).linearDual).moduleCatCyclesIso.inv phi
    have h1 : E₀.inv (((K.sc n).linearDual).homologyπ d) =
        (K.linearDualCochainComplex.homologyπ n)
          (ShortComplex.cyclesMap (K.linearDualCochainComplexScIso n).inv d) :=
      ConcreteCategory.congr_hom
        (ShortComplex.homologyπ_naturality (K.linearDualCochainComplexScIso n).inv) d
    rw [h1]
    let E := (bettiHcCochainIso ℚ S).symm
    have h2 : (HodgeAtoms.cochainModelComparison ℚ S n).hom
        ((K.linearDualCochainComplex.homologyπ n)
          (ShortComplex.cyclesMap (K.linearDualCochainComplexScIso n).inv d)) =
        ((S.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).homologyπ n)
          (HomologicalComplex.cyclesMap E.hom n
            (ShortComplex.cyclesMap (K.linearDualCochainComplexScIso n).inv d)) :=
      ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality E.hom n) _
    rw [h2]
    refine Eq.symm ((ConcreteCategory.congr_hom (S.singularKronecker_homologyπ
      (R := ModuleCat.of ℚ ℚ) (M := ModuleCat.of ℚ ℚ) ℚ n (HomologicalComplex.cyclesMap E.hom n
        (ShortComplex.cyclesMap (K.linearDualCochainComplexScIso n).inv d)))
      ((K.sc n).moduleCatCyclesIso.inv x)).trans ?_)
    have hx' : (K.iCycles n) ((K.sc n).moduleCatCyclesIso.inv x) = x.1 :=
      ConcreteCategory.congr_hom (K.sc n).moduleCatCyclesIso_inv_iCycles x
    have hc' : ((K.sc n).linearDual.iCycles) d = phi.1 :=
      ConcreteCategory.congr_hom (K.sc n).linearDual.moduleCatCyclesIso_inv_iCycles phi
    have h4 : (S.singularCochainComplex (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ)).iCycles n
        (HomologicalComplex.cyclesMap E.hom n
          (ShortComplex.cyclesMap (K.linearDualCochainComplexScIso n).inv d)) =
        E.hom.f n ((K.linearDualCochainComplexScIso n).inv.τ₂ ((K.sc n).linearDual.iCycles d)) :=
      (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i E.hom n) _).trans
        (congrArg (E.hom.f n) (ConcreteCategory.congr_hom
          (ShortComplex.cyclesMap_i (K.linearDualCochainComplexScIso n).inv) d))
    rw [ConcreteCategory.comp_apply]
    erw [hx', h4, hc']
    rfl
  -- Bridge 2: the two integral-to-rational coefficient maps agree.
  have hCoef : ∀ (S : TopCat.{0}) (n : ℕ) (a : AlgebraicTopology.Singular.Cohomology ℤ S n),
      (HodgeAtoms.cochainModelComparison ℚ S n).hom (HodgeAtoms.integralToRationalCohomology S n a) =
        (HodgeAtoms.integralCoefficientMap S n).hom
          ((HodgeAtoms.cochainModelComparison ℤ S n).hom a) :=
    fun S n a => HodgeAtoms.integralRationalModelComparison S n a
  -- Bridge 3: the two cap products agree through the cochain comparison.
  have hCap : ∀ (S : TopCat.{0}) (p q : ℕ)
      (α : S.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) p)
      (z : AlgebraicTopology.Singular.Homology ℚ S (p + q)),
      (S.singularCap ℚ (λ_ (ModuleCat.of ℚ ℚ)).inv (λ_ (ModuleCat.of ℚ ℚ)).hom
          p q (p + q) rfl α).hom z =
        AlgebraicTopology.Singular.standardCapCohomologyLinear ℚ S p q
          ((HodgeAtoms.cochainModelComparison ℚ S p).inv α) z := by
    intro S p q α z
    have hc := (Classical.choose_spec (betti_hc_cochain_comparison ℚ)).1
    have hcS : Classical.choose (betti_hc_cochain_comparison ℚ) S =
        bettiHcCochainIso ℚ S := by
      apply Iso.ext
      apply HomologicalComplex.hom_ext
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro φ
      exact hc S n φ
    have h := HodgeAtoms.singularCapCohomologyModelComparison ℚ S p q α z
    refine h.trans ?_
    have he : ((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) p).mapIso
        (Classical.choose (betti_hc_cochain_comparison ℚ) S)).hom =
        (HodgeAtoms.cochainModelComparison ℚ S p).inv := by
      rw [hcS]
      rfl
    exact congrArg (fun w => AlgebraicTopology.Singular.standardCapCohomologyLinear ℚ S p q
      (w.hom α) z) he
  -- Bridge 4: homology coefficient change is natural.
  have hToQ : ∀ (S S' : TopCat.{0}) (f : S ⟶ S') (j : ℕ)
      (c : AlgebraicTopology.Singular.Homology ℤ S j),
      (HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 S' j
          (AlgebraicTopology.Singular.homologyMap ℤ j f c) =
        AlgebraicTopology.Singular.homologyMap ℚ j f
          ((HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 S j c) := by
    intro S S' f j c
    exact (HodgeAtoms.generalChainCoefficientChange.2.1 (Int.castRingHom ℚ)).2.2.2.2.2.2.2.2.2.2.2.2.1
      S S' f j c
  -- The ambient data, named as in the child lemmas.
  letI grA : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
    MvPolynomial.gradedAlgebra
  let A : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let P5 : Over (Spec ↧ℂ) :=
    Over.mk (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
  let e : Proj A ≅ P5.left := Classical.choose HodgeAtoms.cubicAmbientProjectiveSpaceComparison
  letI : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible (Proj A)
      (Proj.twistingSheaf A 1) := HodgeAtoms.projectiveSpaceTwistInvertible 1
  let O1 : TauCeti.AlgebraicGeometry.InvertibleSheaf P5.left :=
    ⟨(Scheme.Modules.pullback e.inv).obj (Proj.twistingSheaf A 1), inferInstance⟩
  let L5 := HodgeAtoms.generalAnalyticLineBundle P5 O1
  letI : SmoothOfRelativeDimension 5 P5.hom :=
    HodgeAtoms.projective_space_smooth_relative_dimension 5
  letI : SecondCountableTopology (ComplexPoint P5) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 5 → ℂ) (ComplexPoint P5)
  letI : L5.IsContMDiff 𝓘(ℂ, Fin 5 → ℂ) ω :=
    (HodgeAtoms.algebraicLineBundleCore_isHolomorphic P5 O1).1 5
  let T5 : TopCat := TopCat.of (ComplexPoint P5)
  let c5 := HodgeAtoms.integralFirstChernClass 5 (ComplexPoint P5) L5.Fiber
  let h5 : T5.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2 :=
    (HodgeAtoms.integralCoefficientMap T5 2).hom ((HodgeAtoms.cochainModelComparison ℤ T5 2).hom c5)
  -- Bridge 5: a chart-normalized class of `P⁵`; the degree computation is stated against it.
  obtain ⟨cP, hcP, -⟩ := HodgeAtoms.projectiveFundamentalClassComparison
  have hinv : (HodgeAtoms.cochainModelComparison ℚ T5 2).inv ((3 : ℚ) • h5) =
      3 • HodgeAtoms.integralToRationalCohomology T5 2 c5 := by
    have h1 := hCoef T5 2 c5
    have h2 : h5 = (HodgeAtoms.cochainModelComparison ℚ T5 2).hom
        (HodgeAtoms.integralToRationalCohomology T5 2 c5) := h1.symm
    rw [h2, ← Nat.cast_smul_eq_nsmul ℚ 3, ← map_smul]
    simp
  have hfin := (hrest cP hcP cX hcX ((3 : ℚ) • h5) (by
    refine (hCap T5 2 8 _ _).trans ?_
    rw [hinv]
    have hg := (hgysin cP hcP cX hcX
      (3 • HodgeAtoms.integralToRationalCohomology T5 2 c5)).2 rfl
    exact hg.trans (hToQ _ _ _ 8 cX))).2
  let iY : Y ⟶ (standardProjectiveO1 5).1 :=
    Over.homMk (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom) (by
      let h := HodgeAtoms.cubicAmbientProjectiveSpaceComparison
      have hi := HodgeAtoms.cubicHypersurfaceStructureMapFactorization F hF hhom
        (Classical.choose h) (Classical.choose_spec h)
      rw [Classical.choose_spec h] at hi
      letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
        MvPolynomial.gradedAlgebra
      rw [show (standardProjectiveO1 5).1.hom =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]]
      exact hi)
  have hc1 := HodgeAtoms.serreCore_integralFirstChernClass F hF hhom hSmooth iY rfl L hL hb
    (fun j k z hj hk => by
      beta_reduce; rw [HodgeAtoms.complexChartCoordinate_eq_mk]; exact hc j k z hj hk)
  have hp : p = (HodgeAtoms.integralCoefficientMap T 2).hom
      ((HodgeAtoms.cochainModelComparison ℤ T 2).hom
        (HodgeAtoms.algebraicLineBundleFirstChernClass Y 4
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback iY.left).obj
            (standardProjectiveO1 5).2))) :=
    congrArg (fun z => (HodgeAtoms.integralCoefficientMap T 2).hom
      ((HodgeAtoms.cochainModelComparison ℤ T 2).hom z)) hc1
  have hEval : ∀ w : H 8, HodgeAtoms.rationalIntegration 4 Y
      (DirectSum.of (β := fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) 8
        ((HodgeAtoms.cochainModelComparison ℚ T 8).inv w)) =
      (T.singularKronecker ℚ 8 w).hom
        ((HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * 4) cX) := by
    intro w
    have hcomp : DirectSum.component ℚ ℕ (fun k => AlgebraicTopology.Singular.Cohomology ℚ T k)
        (2 * 4) (DirectSum.of (β := fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) 8
          ((HodgeAtoms.cochainModelComparison ℚ T 8).inv w)) =
        (HodgeAtoms.cochainModelComparison ℚ T 8).inv w :=
      DirectSum.component.lof_self ℚ 8 _
    change AlgebraicTopology.Singular.cohomologyEquivDualHomology ℚ T (2 * 4)
        (DirectSum.component ℚ ℕ (fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) (2 * 4)
          (DirectSum.of (β := fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) 8
            ((HodgeAtoms.cochainModelComparison ℚ T 8).inv w)))
        ((HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * 4)
          (Classical.choose (ExistsUnique.exists
            (HodgeAtoms.integral_complex_fundamental_class 4 Y)))) = _
    rw [hcomp, hchoose]
    exact hKron T 8 w _
  have hAssocX : cup44 (cup22 p p) (cup22 p p) =
      T.singularCup ℚ (λ_ R).inv (λ_ R).hom 6 2 8 rfl
        (T.singularCup ℚ (λ_ R).inv (λ_ R).hom 4 2 6 rfl (cup22 p p) p) p :=
    (TopCat.singularCup_assoc_unit T ℚ (p := 4) (q := 2) (r := 2) (m := 6) (m' := 4) (n := 8)
      rfl rfl rfl rfl (cup22 p p) p p).symm
  let R5 : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ
  let η := (3 : ℚ) • h5
  let Y5 := T5.singularCup ℚ (λ_ R5).inv (λ_ R5).hom 2 2 4 rfl h5 h5
  let X5 := T5.singularCup ℚ (λ_ R5).inv (λ_ R5).hom 4 2 6 rfl Y5 h5
  have a1 := TopCat.singularCup_assoc_unit T5 ℚ (p := 2) (q := 6) (r := 2) (m := 8) (m' := 8)
    (n := 10) rfl rfl rfl rfl η X5 h5
  have a2 := TopCat.singularCup_assoc_unit T5 ℚ (p := 2) (q := 4) (r := 2) (m := 6) (m' := 6)
    (n := 8) rfl rfl rfl rfl η Y5 h5
  have a3 := TopCat.singularCup_assoc_unit T5 ℚ (p := 2) (q := 2) (r := 2) (m := 4) (m' := 4)
    (n := 6) rfl rfl rfl rfl η h5 h5
  have hAssoc5 : T5.singularCup ℚ (λ_ R5).inv (λ_ R5).hom 2 8 10 rfl η
        (T5.singularCup ℚ (λ_ R5).inv (λ_ R5).hom 6 2 8 rfl X5 h5) =
      T5.singularCup ℚ (λ_ R5).inv (λ_ R5).hom 8 2 10 rfl
        (T5.singularCup ℚ (λ_ R5).inv (λ_ R5).hom 6 2 8 rfl
          (T5.singularCup ℚ (λ_ R5).inv (λ_ R5).hom 4 2 6 rfl
            (T5.singularCup ℚ (λ_ R5).inv (λ_ R5).hom 2 2 4 rfl η h5) h5) h5) h5 := by
    refine a1.symm.trans ?_
    refine congrArg (fun z => T5.singularCup ℚ (λ_ R5).inv (λ_ R5).hom 8 2 10 rfl z h5) ?_
    refine a2.symm.trans ?_
    exact congrArg (fun z => T5.singularCup ℚ (λ_ R5).inv (λ_ R5).hom 6 2 8 rfl z h5) a3.symm
  rw [hEval, hAssocX]
  have hfin' : (T.singularKronecker ℚ 8
      (T.singularCup ℚ (λ_ R).inv (λ_ R).hom 6 2 8 rfl
        (T.singularCup ℚ (λ_ R).inv (λ_ R).hom 4 2 6 rfl (cup22 p p) p) p)).hom
      ((HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T (2 * 4) cX) =
      (T5.singularKronecker ℚ 10 (T5.singularCup ℚ (λ_ R5).inv (λ_ R5).hom 2 8 10 rfl η
        (T5.singularCup ℚ (λ_ R5).inv (λ_ R5).hom 6 2 8 rfl X5 h5))).hom
      ((HodgeAtoms.generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1 T5 (2 * 5) cP) := by
    simp only [cup22, hp]
    exact hfin
  refine hfin'.trans ?_
  rw [hAssoc5]
  exact (HodgeAtoms.projectiveSpaceDegreeChartClass cP hcP).2

end
