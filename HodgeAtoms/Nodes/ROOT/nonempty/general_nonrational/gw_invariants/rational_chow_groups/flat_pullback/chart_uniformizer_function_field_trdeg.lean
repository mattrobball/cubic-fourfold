module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.coarse_dense_affine_finite_type
public import Mathlib.FieldTheory.FinTrdeg
import TauCeti.AlgebraicGeometry.Scheme.FunctionField
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_space_dimension

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- The canonical `K`-action on the function field of `W` (through the structure map of
its selected coarse dense affine open to `Spec K`) has transcendence degree `k + 1` over
`K` when `W` has dimension `k + 1`. -/
@[blueprint "flat_pullback_chart_uniformizer_function_field_trdeg"]
theorem substackFunctionField_canonical_trdeg_eq (K : Type u) [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (W : IntegralClosedSubstack X)
    (k : ℤ) (hk : 0 ≤ k)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    [IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1] :
    ∃ ι : K →+* substackFunctionField X W,
      (∀ c : K, ι c =
        ((selectedCoarseDenseAffineOpen X W).2.2.1.germToFunctionField ⊤)
          ((yoneda.preimage ((selectedCoarseDenseAffineOpen X W).2.2.2.1 ≫
              (selectedCoarseDenseAffineOpen X W).1.hom.hom)).appTop.hom
            (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c))) ∧
      @Algebra.trdeg K (substackFunctionField X W) _ _ ι.toAlgebra =
        ((k + 1).toNat : Cardinal) := by
  let sV : (selectedCoarseDenseAffineOpen X W).2.2.1 ⟶ Spec (CommRingCat.of K) :=
    yoneda.preimage ((selectedCoarseDenseAffineOpen X W).2.2.2.1 ≫
      (selectedCoarseDenseAffineOpen X W).1.hom.hom)
  letI : (selectedCoarseDenseAffineOpen X W).2.2.1.Over (Spec (CommRingCat.of K)) := ⟨sV⟩
  haveI : LocallyOfFiniteType sV := coarseDenseAffine_locallyOfFiniteType X W
  haveI : LocallyOfFiniteType
      ((selectedCoarseDenseAffineOpen X W).2.2.1 ↘ Spec (CommRingCat.of K)) :=
    coarseDenseAffine_locallyOfFiniteType X W
  haveI : Nonempty (selectedCoarseDenseAffineOpen X W).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties X W).2.1
  refine ⟨Scheme.baseRingToFunctionField K (selectedCoarseDenseAffineOpen X W).2.2.1, ?_, ?_⟩
  · intro c
    show Scheme.baseRingToFunctionField K (selectedCoarseDenseAffineOpen X W).2.2.1 c =
      ((selectedCoarseDenseAffineOpen X W).2.2.1.germToFunctionField ⊤)
        ((yoneda.preimage ((selectedCoarseDenseAffineOpen X W).2.2.2.1 ≫
            (selectedCoarseDenseAffineOpen X W).1.hom.hom)).appTop.hom
          (((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) c))
    rw [Scheme.baseRingToFunctionField_apply,
      Scheme.Modules.baseRingToGlobalSections_apply]
    rfl
  · have hdimV : topologicalKrullDim (selectedCoarseDenseAffineOpen X W).2.2.1 =
        ((k + 1).toNat : WithBot ℕ∞) := by
      rw [selectedCoarseDenseAffineOpen_dimension_eq_points X W,
        selectedCoarseSpace_dimension X W, hW,
        if_pos (show (0 : ℤ) ≤ k + 1 by omega)]
    have hfin : Algebra.trdeg K (selectedCoarseDenseAffineOpen X W).2.2.1.functionField <
        Cardinal.aleph0 :=
      trdeg_lt_aleph0 K _
    have hTau := TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_toNat_trdeg_functionField K
      (X := (selectedCoarseDenseAffineOpen X W).2.2.1)
    change Algebra.trdeg K (selectedCoarseDenseAffineOpen X W).2.2.1.functionField =
      ((k + 1).toNat : Cardinal)
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hfin]
    congr 1
    have hcast : ((Algebra.trdeg K
        (selectedCoarseDenseAffineOpen X W).2.2.1.functionField).toNat : WithBot ℕ∞) =
        ((k + 1).toNat : WithBot ℕ∞) := by
      rw [← hTau]
      exact hdimV
    exact_mod_cast hcast

end HodgeAtoms.Stack.IntegralSubstack
