module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Subdivision.AffinePrism
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralKronecker
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.homologyComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison

/-!
# Integral singular homology and the Kronecker pairing

HodgeConjecture supplies the singular chains, cohomology and pullback. Mathlib's
natural comparison for singular chains and the functor forgetting integer scalars
identifies `IntegralSingularHomology` with `Singular.Homology ℤ`. The integral pairing itself is
Tau Ceti's Kronecker map `TopCat.singularKronecker`, read on HodgeConjecture's integral cohomology
through `HodgeAtoms.cochainModelComparison ℤ`. The resulting pairing retains integral
coefficients and asserts no perfectness or Poincaré duality.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms.IntegralKronecker



set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing.homology_comparison_naturality"]
theorem homologyComparison_naturality {X Y : TopCat} (n : ℕ) (f : X ⟶ Y)
    (z : IntegralSingularHomology n X) :
    homologyComparison Y n (integralHomologyMap n f z) =
      homologyMap ℤ n f (homologyComparison X n z) := by
  let F := forget₂ (ModuleCat ℤ) AddCommGrpCat
  let e := SSet.chainComplexFunctorObjCompMapIso F (ModuleCat.of ℤ ℤ)
  let H := HomologicalComplex.homologyFunctor AddCommGrpCat (.down ℕ) n
  have he := congrArg H.map (e.inv.naturality (TopCat.toSSet.map f))
  rw [Functor.map_comp, Functor.map_comp] at he
  have hc := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (.down ℕ) n).map
      (singularChainComplexMap ℤ f)) F
  rw [HodgeAtoms.IntegralKronecker.integralHomologyMap_def]
  change (H.map ((SSet.chainComplexFunctor AddCommGrpCat).obj (AddCommGrpCat.of ℤ)
      |>.map (TopCat.toSSet.map f)) ≫
      (H.map (e.inv.app (TopCat.toSSet.obj Y)) ≫
        ((SingularChainComplex ℤ Y).sc n |>.mapHomologyIso F).hom)) z =
    ((H.map (e.inv.app (TopCat.toSSet.obj X)) ≫
      ((SingularChainComplex ℤ X).sc n |>.mapHomologyIso F).hom) ≫
      F.map (HomologicalComplex.homologyMap (singularChainComplexMap ℤ f) n)) z
  exact ConcreteCategory.congr_hom
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (fun t => t ≫ ((SingularChainComplex ℤ Y).sc n |>.mapHomologyIso F).hom)
        he).trans
        ((Category.assoc _ _ _).trans
          ((congrArg (fun t => H.map (e.inv.app (TopCat.toSSet.obj X)) ≫ t) hc).trans
            (Category.assoc _ _ _).symm)))) z

-- `ModuleCat ℤ` with its `ℤ`-linear structure as a category of modules, as in
-- `HodgeAtoms.cochainModelComparison ℤ`.
attribute [local instance 2000] ModuleCat.Algebra.instLinear


set_option backward.isDefEq.respectTransparency false in
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing.pairing_naturality"]
theorem pairing_naturality {X Y : TopCat} (n : ℕ) (f : X ⟶ Y)
    (a : Cohomology ℤ Y n) (z : IntegralSingularHomology n X) :
    (X.integralKronecker n
      ((X.integralCohomologyEquiv n).symm
        ((cochainModelComparison ℤ X n).hom (cohomologyMap ℤ n f a))))
      (homologyComparison X n z) =
    (Y.integralKronecker n
      ((Y.integralCohomologyEquiv n).symm ((cochainModelComparison ℤ Y n).hom a)))
      (homologyComparison Y n (integralHomologyMap n f z)) := by
  rw [TopCat.integralKronecker_integralCohomologyEquiv_symm,
    TopCat.integralKronecker_integralCohomologyEquiv_symm]
  change (X.singularKronecker ℤ n
      ((cochainModelComparison ℤ X n).hom (cohomologyMap ℤ n f a))).hom
      (homologyComparison X n z) =
    (Y.singularKronecker ℤ n ((cochainModelComparison ℤ Y n).hom a)).hom
      (homologyComparison Y n (integralHomologyMap n f z))
  rw [integralCochainModelComparison_naturality, TopCat.singularKronecker_naturality,
    homologyComparison_naturality]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the classes of explicit representatives is literal cochain evaluation. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing.pairing_class"]
theorem pairing_class (X : TopCat.{0}) (n : ℕ)
    (phi : LinearMap.ker ((SingularChainComplex ℤ X).sc n).f.hom.dualMap)
    (z : LinearMap.ker ((SingularChainComplex ℤ X).sc n).g.hom) :
    (X.integralKronecker n
      ((X.integralCohomologyEquiv n).symm
        ((cochainModelComparison ℤ X n).hom
          ((ShortComplex.homologyMapIso
            ((SingularChainComplex ℤ X).linearDualCochainComplexScIso n)).inv
            (((SingularChainComplex ℤ X).sc n).linearDual.moduleCatHomologyClass phi)))))
      (homologyComparison X n
        ((homologyComparison X n).symm
          (((SingularChainComplex ℤ X).sc n).moduleCatHomologyClass z))) = phi.1 z.1 := by
  rw [TopCat.integralKronecker_integralCohomologyEquiv_symm]
  -- HodgeConjecture's homology class of a cycle is the categorical class `homologyπ`
  have hclass : ∀ (S : ShortComplex (ModuleCat ℤ)) (w : LinearMap.ker S.g.hom),
      S.moduleCatHomologyClass w = S.homologyπ (S.moduleCatCyclesIso.inv w) := fun S w => by
    change S.moduleCatHomologyIso.inv (S.moduleCatLeftHomologyData.π w) = _
    exact (ConcreteCategory.congr_hom
      (S.moduleCatLeftHomologyData.π_comp_homologyIso_inv) w).trans rfl
  change (X.singularKronecker ℤ n ((cochainModelComparison ℤ X n).hom _)).hom
    ((homologyComparison X n) ((homologyComparison X n).symm _)) = _
  rw [AddEquiv.apply_symm_apply, hclass, hclass]
  let K := SingularChainComplex ℤ X
  let c := ((K.sc n).linearDual).moduleCatCyclesIso.inv phi
  have h1 : (ShortComplex.homologyMapIso (K.linearDualCochainComplexScIso n)).inv
      (((K.sc n).linearDual).homologyπ c) =
      (K.linearDualCochainComplex.homologyπ n)
        (ShortComplex.cyclesMap (K.linearDualCochainComplexScIso n).inv c) :=
    ConcreteCategory.congr_hom
      (ShortComplex.homologyπ_naturality (K.linearDualCochainComplexScIso n).inv) c
  rw [h1]
  -- the cochain isomorphism underlying `cochainModelComparison ℤ`
  let E := (bettiHcCochainIso ℤ X).symm
  have h2 : (cochainModelComparison ℤ X n).hom
      ((K.linearDualCochainComplex.homologyπ n)
        (ShortComplex.cyclesMap (K.linearDualCochainComplexScIso n).inv c)) =
      ((X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).homologyπ n)
        (HomologicalComplex.cyclesMap E.hom n
          (ShortComplex.cyclesMap (K.linearDualCochainComplexScIso n).inv c)) :=
    ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality E.hom n) _
  rw [h2]
  refine (ConcreteCategory.congr_hom (X.singularKronecker_homologyπ (R := ModuleCat.of ℤ ℤ)
    (M := ModuleCat.of ℤ ℤ) ℤ n (HomologicalComplex.cyclesMap E.hom n
      (ShortComplex.cyclesMap (K.linearDualCochainComplexScIso n).inv c)))
    ((K.sc n).moduleCatCyclesIso.inv z)).trans ?_
  have hz : (K.iCycles n) ((K.sc n).moduleCatCyclesIso.inv z) = z.1 :=
    ConcreteCategory.congr_hom (K.sc n).moduleCatCyclesIso_inv_iCycles z
  have hc : ((K.sc n).linearDual.iCycles) c = phi.1 :=
    ConcreteCategory.congr_hom (K.sc n).linearDual.moduleCatCyclesIso_inv_iCycles phi
  have h4 : (X.singularCochainComplex (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)).iCycles n
      (HomologicalComplex.cyclesMap E.hom n
        (ShortComplex.cyclesMap (K.linearDualCochainComplexScIso n).inv c)) =
      E.hom.f n ((K.linearDualCochainComplexScIso n).inv.τ₂ ((K.sc n).linearDual.iCycles c)) :=
    (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i E.hom n) _).trans
      (congrArg (E.hom.f n) (ConcreteCategory.congr_hom
        (ShortComplex.cyclesMap_i (K.linearDualCochainComplexScIso n).inv) c))
  rw [ConcreteCategory.comp_apply]
  erw [hz, h4, hc]
  rfl

end HodgeAtoms.IntegralKronecker
