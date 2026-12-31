module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.fiber_conjugation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.projective_bundle_formula.surjective.exceptional_fiber_cohomology.exceptional_fiber_complex_model_spec.api
public import HodgeAtoms.Nodes.def.iritani.master_curve_coordinate_equiv.projective_line_coordinates.weight_one_hyperplane
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.integral_coefficient_map.ulift_comparison
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.naturality
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_naturality
public import SymplecticGeometry.Topology.VectorBundle.Orientation.Complex.Tensor
public import SymplecticGeometry.Geometry.Manifold.Projectivization.Tautological
public import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp
public import Mathlib.Topology.FiberBundle.Constructions

public section

open AlgebraicGeometry CategoryTheory Bundle

namespace HodgeAtoms

/-- Morphism-level form of rationalizing a lifted integral class commuting with
pullback in every cohomological degree `n`, before applying to a class. -/
theorem exceptionalFiberRationalPullback_morphEq {X Y : TopCat.{0}} (g : X ⟶ Y) (n : ℕ) :
    (singularCoefficientChange (Int.castRingHom ℚ) Y).1.2 n ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℚ Y).1).hom ≫
            TopCat.singularCohomologyMap (R := ModuleCat.of ℚ ℚ) (k := ℚ)
              (M := ModuleCat.of ℚ ℚ) g n) =
      (@TopCat.singularCohomologyMap (ModuleCat.{0} ℤ) _ _ _ (ModuleCat.of ℤ (ULift ℤ)) ℤ _ ModuleCat.Algebra.instLinear (ModuleCat.of ℤ (ULift ℤ)) _ _ g n ≫
        (singularCoefficientChange (Int.castRingHom ℚ) X).1.2 n) ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
          (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) n).mapIso
              (singularCochainULiftIso ℚ X).1).hom) := by
  have h1 := (singularCochainULiftIso_naturality ℚ g).2 n
  have h2 := (singularCoefficientChange_naturality (Int.castRingHom ℚ) g).2 n
  rw [← h1, Functor.map_comp, ← Category.assoc, ← h2] <;> dsimp only

/-- The Euler class of the weight-one line bundle on the sphere model is the pullback of
the Euler class of `𝒪(1)` on linear projectivization. -/
theorem exceptionalFiberWeightEuler_eq_pullback (k : ℕ) :
    TauCeti.complexEulerClass (r := 0) ℂ (HodgeAtoms.weightOneLineBundle (k + 1)).Fiber
        (Module.finrank_self ℂ) =
      (TopCat.singularCohomologyMap
        (TopCat.ofHom (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization
          (k + 1)).toContinuousMap) 2).hom
        (TauCeti.complexEulerClass (r := 0) ℂ (Projectivization.twistCore (n := k + 1) 1).Fiber
          (Module.finrank_self ℂ)) := by
  have hinj : Function.Injective
      (((TopCat.of (TauCeti.ComplexProjectiveSpace (k + 1))).uliftIntegralCohomologyIso 2).hom) := by
    intro x y hxy
    have h2 := congrArg (ConcreteCategory.hom
      ((TopCat.of (TauCeti.ComplexProjectiveSpace (k + 1))).uliftIntegralCohomologyIso 2).inv) hxy
    simpa using h2
  apply hinj
  have h := weightOneLineBundle_eulerClass_eq_hyperplaneClass (k + 1)
  rw [h, TopCat.uliftIntegralCohomologyIso_naturality_apply,
    Projectivization.complexEulerClass_twistCore_one]

/-- The rational hyperplane class of standard complex projective space is the rationalized
Euler class of the weight-one line bundle. -/
theorem exceptionalFiberRationalHyperplane_eq (k : ℕ) :
    projectiveSpaceRationalHyperplane (k + 1) =
      ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.up ℕ) 2).mapIso
        (singularCochainULiftIso ℚ (TopCat.of (TauCeti.ComplexProjectiveSpace (k + 1)))).1).hom
        ((singularCoefficientChange (Int.castRingHom ℚ)
          (TopCat.of (TauCeti.ComplexProjectiveSpace (k + 1)))).1.2 2
          (TauCeti.complexEulerClass (r := 0) ℂ (HodgeAtoms.weightOneLineBundle (k + 1)).Fiber
            (Module.finrank_self ℂ))) := by
  rw [projectiveSpaceRationalHyperplane_eq, TauCeti.lineFirstChernClass_def]
  exact integralCoefficientMap_ulift 2 _

end HodgeAtoms
