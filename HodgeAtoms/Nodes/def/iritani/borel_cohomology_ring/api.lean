module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
public import TauCeti.Logic.Function.Extend
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
import all HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

section Pullback

variable {Y Y' : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
  [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']


/-- Equivariant pullback sends `λ_{Y'}` to `λ_Y`. -/
theorem borelCohomologyRingPullback_lambda {R : Type} [CommRing R] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) :
    borelCohomologyRingPullback (R := R) f hf (borelLambda Y' R) = borelLambda Y R := by
  have hproj : borelApproximationMap f hf 2 ≫ TopCat.ofHom (finiteModelProjectiveProjection Y' 2) =
      TopCat.ofHom (finiteModelProjectiveProjection Y 2) := by
    ext x
    refine Quotient.inductionOn' x fun ⟨e, y⟩ => ?_
    change finiteModelProjectiveProjection Y' 2
        (borelApproximationMap f hf 2 (TauCeti.BalancedProduct.mk ℂˣ e y)) =
      finiteModelProjectiveProjection Y 2 (TauCeti.BalancedProduct.mk ℂˣ e y)
    rw [borelApproximationMap_mk]
    change TauCeti.ComplexProjectiveSpace.mk 2 _ = TauCeti.ComplexProjectiveSpace.mk 2 _
    congr 1
    apply Subtype.ext
    simp only [TauCeti.coe_normalizeToSphere_apply]
  unfold borelCohomologyRingPullback borelLambda
  dsimp only
  rw [DirectSum.toAlgebra_apply]
  refine (DirectSum.toSemiring_of _ _ _ 2 _).trans ?_
  change DirectSum.of (fun k => (borelCohomology (ModuleCat.of R R) Y k : Type)) 2 _ = _
  congr 1
  have hcomp :
      TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (TopCat.ofHom (finiteModelProjectiveProjection Y' 2)) 2 ≫
      borelRestriction (ModuleCat.of R R) f hf 2 =
      TopCat.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := ModuleCat.of R R)
        (TopCat.ofHom (finiteModelProjectiveProjection Y 2)) 2 := by
    rw [← hproj]
    exact ((TauCeti.singularCohomologyFunctor (ModuleCat.of R R) R (ModuleCat.of R R) 2).map_comp
      (TopCat.ofHom (finiteModelProjectiveProjection Y' 2)).op (borelApproximationMap f hf 2).op).symm
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hcomp) _



/-- Pullback on a pure graded element is the degree-wise restriction. -/
theorem borelCohomologyRingPullback_apply_of {R : Type} [CommRing R] (f : C(Y, Y'))
    (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) (k : ℕ)
    (a : borelCohomology (ModuleCat.of R R) Y' k) :
    borelCohomologyRingPullback (R := R) f hf
        (DirectSum.lof R ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y' k : Type)) k a) =
      DirectSum.lof R ℕ (fun k : ℕ => (borelCohomology (ModuleCat.of R R) Y k : Type)) k
        ((borelRestriction (ModuleCat.of R R) f hf k).hom a) := by
  unfold borelCohomologyRingPullback
  dsimp only
  rw [DirectSum.toAlgebra_apply]
  refine (DirectSum.toSemiring_of _ _ _ k _).trans ?_
  rfl

/-- Pullback of Borel cohomology rings is contravariantly functorial. -/
@[blueprint "HodgeAtoms.borelCohomologyRingPullback_comp"]
theorem borelCohomologyRingPullback_comp {R : Type} [CommRing R] {Y Y' Y'' : Type}
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Y'] [MulAction ℂˣ Y'] [ContinuousSMul ℂˣ Y']
    [TopologicalSpace Y''] [MulAction ℂˣ Y''] [ContinuousSMul ℂˣ Y'']
    (f : C(Y', Y'')) (hf : ∀ (t : ℂˣ) (y : Y'), f (t • y) = t • f y)
    (g : C(Y, Y')) (hg : ∀ (t : ℂˣ) (y : Y), g (t • y) = t • g y)
    (hfg : ∀ (t : ℂˣ) (y : Y), (f.comp g) (t • y) = t • (f.comp g) y)
    (x : BorelCohomologyRing Y'' R) :
    borelCohomologyRingPullback (R := R) (f.comp g) hfg x =
      borelCohomologyRingPullback (R := R) g hg (borelCohomologyRingPullback (R := R) f hf x) := by
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of k a =>
    rw [← DirectSum.lof_eq_of R, borelCohomologyRingPullback_apply_of,
      borelCohomologyRingPullback_apply_of, borelCohomologyRingPullback_apply_of,
      borelRestriction_comp]
    rfl
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

end Pullback

end HodgeAtoms
