module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage_kunneth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.weight_power_ne_zero
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Cohomology

public section

open CategoryTheory Manifold MonoidalCategory
open scoped Manifold ContDiff

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Hc(" X "," j ")" =>
  (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j)
local notation "pull(" f "," j ")" =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) f j)
local notation "cap(" X "," p "," q "," n "," h ")" =>
  (TopCat.singularCap X ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom p q n h)

-- C1
theorem cpIncl_cohomology_surjective {n m : ℕ} (h : n ≤ m) (q : ℕ) :
    Function.Surjective (pull(TopCat.ofHom (cpIncl h), q)).hom := by
  by_cases hq : Even q ∧ q ≤ 2 * n
  · obtain ⟨⟨j, hjq⟩, hj⟩ := hq
    obtain rfl : q = 2 * j := by omega
    have hne := weightOneChernClass_cupPower_ne_zero n j (by omega)
    have hrk := TauCeti.ComplexProjectiveSpace.finrank_singularCohomology (n := n) ℂ (2 * j)
    rw [ite_eq_left ⟨even_two_mul j, hj⟩] at hrk
    intro y
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' _ hne).1 hrk y
    refine ⟨c • (singularCohomologyCupPower _ (K := ℂ) (weightOneChernClass m)).1 j, ?_⟩
    rw [map_smul]
    refine Eq.trans (congrArg (c • ·) ?_) hc
    refine (cupPower_map (TopCat.ofHom (cpIncl h)) (weightOneChernClass m) j).trans ?_
    rw [weightOneChernClass_cpIncl h]
  · have hz : Limits.IsZero (Hc(TopCat.of (TauCeti.ComplexProjectiveSpace n), q)) := by
      rw [not_and_or, Nat.not_even_iff_odd, not_le] at hq
      exact hq.elim (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_odd _ _)
        (TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt _ _)
    have := ModuleCat.subsingleton_of_isZero hz
    exact fun y => ⟨0, Subsingleton.elim _ _⟩

-- C2a
theorem finiteModelInclusion_proj {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] {s t : ℕ} (h : s ≤ t) :
    finiteModelInclusion Z s t h ≫ TopCat.ofHom (finiteModelProjectiveProjection Z t) =
      TopCat.ofHom (finiteModelProjectiveProjection Z s) ≫ TopCat.ofHom (cpIncl h) := by
  induction t, h using Nat.le_induction with
  | base => rw [finiteModelInclusion_self, cpIncl_refl]; rfl
  | succ t h ih =>
    have hsucc : finiteModelInclusion Z t (t + 1) (Nat.le_succ t) ≫
          TopCat.ofHom (finiteModelProjectiveProjection Z (t + 1)) =
        TopCat.ofHom (finiteModelProjectiveProjection Z t) ≫
          TopCat.ofHom (TauCeti.ComplexProjectiveSpace.inclusion t) := by
      ext x
      obtain ⟨⟨v, y⟩, rfl⟩ := Quotient.exists_rep x
      exact finiteModelProjectiveProjection_inclusion_mk t v y
    rw [← finiteModelInclusion_trans Z h (Nat.le_succ t), cpIncl_succ h]
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (finiteModelInclusion Z s t h ≫ ·) hsucc).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ TopCat.ofHom (TauCeti.ComplexProjectiveSpace.inclusion t)) ih

theorem pull_comp {A B C : TopCat.{0}} (f : A ⟶ B) (g : B ⟶ C) (q : ℕ) (z : Hc(C, q)) :
    (pull(f, q)).hom ((pull(g, q)).hom z) = (pull(f ≫ g, q)).hom z := by
  rw [TopCat.singularCohomologyMap_comp]
  rfl

-- C2
theorem finiteModelInclusion_point_cohomology_surjective {s t : ℕ} (h : s ≤ t) (q : ℕ) :
    Function.Surjective (pull(finiteModelInclusion PUnit.{1} s t h, q)).hom := by
  intro y
  let e := TopCat.isoOfHomeo (X := borelApproximation PUnit.{1} s)
    (Y := TopCat.of (TauCeti.ComplexProjectiveSpace s))
    (finiteModelProjectiveProjection_point_isHomeomorph.{0} s).homeomorph
  have he : e.hom = TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s) := rfl
  obtain ⟨w, hw⟩ := cpIncl_cohomology_surjective h q ((pull(e.inv, q)).hom y)
  refine ⟨(pull(TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} t), q)).hom w, ?_⟩
  refine (pull_comp _ _ q w).trans ?_
  refine (congrArg (fun f => (pull(f, q)).hom w) (finiteModelInclusion_proj h)).trans ?_
  refine (pull_comp _ _ q w).symm.trans ?_
  refine (congrArg (pull(e.hom, q)).hom hw).trans ?_
  refine (pull_comp e.hom e.inv q y).trans ?_
  rw [e.hom_inv_id, TopCat.singularCohomologyMap_id]
  rfl

end HodgeAtoms
