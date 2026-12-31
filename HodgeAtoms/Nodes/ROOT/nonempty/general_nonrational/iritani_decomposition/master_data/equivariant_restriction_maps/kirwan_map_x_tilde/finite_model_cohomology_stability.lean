module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_last_point_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_last_point_relative_vanishing
public import TauCeti.Logic.Function.Extend
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
public import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Limits.MorphismProperty

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

/-- Zero-padding pullback is an isomorphism on complex cohomology through degree
`2 * s`, where `s` is the smaller Borel stage. -/
@[blueprint "finite_borel_cohomology_stability"]
theorem finiteBorelCohomologyStability (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (s t q : ℕ) (hst : s ≤ t) (hq : q ≤ 2 * s) :
    Function.Bijective
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q).map
        (finiteModelInclusion Y s t hst).op).hom) := by
  have step : ∀ (u r : ℕ), r ≤ 2 * u → Function.Bijective
      (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r).map
        (finiteModelInclusion Y u (u + 1) (Nat.le_succ u)).op).hom) := by
    intro u r hr
    obtain ⟨j, hj, hjiso⟩ := finiteModelLastPoint_retract (ModuleCat.of ℂ ℂ) Y u
    let P := TopPair.ofSubset (X := borelApproximation Y (u + 1))
      (finiteModelLastPointLocus Y (u + 1))ᶜ
    let i : TopCat.of ↥(finiteModelLastPointLocus Y (u + 1))ᶜ ⟶ borelApproximation Y (u + 1) :=
      TopCat.ofHom (ContinuousMap.subtypeVal _)
    have hmono : Mono (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) i r) :=
      (P.singularCohomology_exact_space _ ℂ (ModuleCat.of ℂ ℂ) r).mono_g
        ((finiteModelLastPoint_relativeCohomology_isZero (ModuleCat.of ℂ ℂ) Y u r
          (by omega)).eq_of_src _ _)
    have hepi : Epi (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) i r) :=
      (P.singularCohomology_exact_subspace _ ℂ (ModuleCat.of ℂ ℂ) r (r + 1)).epi_f
        ((finiteModelLastPoint_relativeCohomology_isZero (ModuleCat.of ℂ ℂ) Y u (r + 1)
          (by omega)).eq_of_tgt _ _)
    have hiso := isIso_of_mono_of_epi (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
      (k := ℂ) (M := ModuleCat.of ℂ ℂ) i r)
    have hjr := hjiso r
    have hfac : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Y u (u + 1) (Nat.le_succ u)) r =
        TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) i r ≫
        TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) j r := by
      rw [← hj, TopCat.singularCohomologyMap_comp]
      rfl
    have hincl : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Y u (u + 1) (Nat.le_succ u)) r) := by
      rw [hfac]
      infer_instance
    exact ConcreteCategory.bijective_of_isIso (TopCat.singularCohomologyMap
      (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
      (finiteModelInclusion Y u (u + 1) (Nat.le_succ u)) r)
  have hself : finiteModelInclusion Y s s le_rfl = 𝟙 _ := by
    ext x
    refine Quotient.inductionOn' x fun ⟨e, y⟩ => ?_
    change finiteModelInclusion Y s s le_rfl (TauCeti.BalancedProduct.mk ℂˣ e y) =
      TauCeti.BalancedProduct.mk ℂˣ e y
    rw [finiteModelInclusion_mk Y s s le_rfl e y]
    congr 1
    apply Subtype.ext
    have hc : Fin.castLE (Nat.add_le_add_right (le_refl s) 1) = id := by
      funext i
      rfl
    simp only [Function.ExtendByZero.continuousLinearMap_apply]
    rw [hc]
    exact Function.extend_id e.val 0
  have hcomp : ∀ (u : ℕ) (hsu : s ≤ u), finiteModelInclusion Y s (u + 1) (hsu.trans (Nat.le_succ u)) =
      finiteModelInclusion Y s u hsu ≫ finiteModelInclusion Y u (u + 1) (Nat.le_succ u) := by
    intro u hsu
    ext x
    refine Quotient.inductionOn' x fun ⟨e, y⟩ => ?_
    change finiteModelInclusion Y s (u + 1) (hsu.trans (Nat.le_succ u))
        (TauCeti.BalancedProduct.mk ℂˣ e y) =
      finiteModelInclusion Y u (u + 1) (Nat.le_succ u)
        (finiteModelInclusion Y s u hsu (TauCeti.BalancedProduct.mk ℂˣ e y))
    rw [finiteModelInclusion_mk Y s u hsu e y, finiteModelInclusion_mk Y u (u + 1) (Nat.le_succ u) _ y,
      finiteModelInclusion_mk Y s (u + 1) (hsu.trans (Nat.le_succ u)) e y]
    congr 1
    apply Subtype.ext
    have hc : Fin.castLE (Nat.add_le_add_right (Nat.le_succ u) 1) ∘
        Fin.castLE (Nat.add_le_add_right hsu 1) =
        Fin.castLE (Nat.add_le_add_right (hsu.trans (Nat.le_succ u)) 1) := by
      funext i
      rfl
    simp only [Function.ExtendByZero.continuousLinearMap_apply]
    rw [← hc]
    exact Function.Injective.extend_comp_extend
      (Fin.castLE_injective (Nat.add_le_add_right (Nat.le_succ u) 1)) e.val 0
  induction t, hst using Nat.le_induction with
  | base =>
    rw [hself]
    simp only [op_id, CategoryTheory.Functor.map_id]
    exact Function.bijective_id
  | succ u hsu ih =>
    rw [hcomp u hsu, op_comp, Functor.map_comp, ModuleCat.hom_comp, LinearMap.coe_comp]
    exact ih.comp (step u q (by omega))

end HodgeAtoms
