module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mixed_tests
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.slot_lambda.api
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.def.iritani.master_borel_support_restrictions.ordinary_cohomology_pullback_of
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_borel_trivial_action_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection.api
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular

namespace HodgeAtoms

/-- For a space `A` with trivial `ℂˣ`-action, a natural number `s`, and continuous maps
`g : Z → A` and `r : Z → E_s ×_T A` such that every point of `r` lies over the corresponding
point of `g`, pulling an ordinary class on `A` back along `g` agrees with first sending it to
Borel cohomology, restricting to stage `s`, and pulling back along `r`. -/
theorem bigJFixed_poly_stage (A Z : Type) [TopologicalSpace A] [TopologicalSpace Z]
    [MulAction ℂˣ A] [ContinuousSMul ℂˣ A] (ht : ∀ (t : ℂˣ) (x : A), t • x = x)
    (s : ℕ) (g : C(Z, A)) (r : C(Z, borelApproximation A s))
    (h : ∀ z : Z, ∃ v : {v : Fin (s + 1) → ℂ // v ≠ 0},
      r z = Quotient.mk _ (v, g z))
    (x : OrdinaryCohomologyRing A ℂ) :
    ordinaryCohomologyPullback ℂ r
        (borelStageRestriction A s (ordinaryToBorelCohomology A ht x)) =
      ordinaryCohomologyPullback ℂ g x := by
  classical
  obtain ⟨q, -, -, hpcomp, -⟩ := finiteBorelTrivialActionProduct A ht
  have hpcomp' : ∀ {n m : ℕ} (hmn : n ≤ m),
      finiteModelInclusion A n m hmn ≫ finiteModelProjection A ht m =
        finiteModelProjection A ht n :=
    fun hmn => hpcomp _ _ hmn
  have hrg : TopCat.ofHom r ≫ finiteModelProjection A ht s = TopCat.ofHom g := by
    ext z
    obtain ⟨v, hv⟩ := h z
    change finiteModelProjection A ht s (r z) = g z
    rw [hv]
    exact finiteModelProjection_mk A ht s v (g z)
  have hcomp : ∀ (k : ℕ)
      (a : (TopCat.of A).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k),
      borelStageComponent A s k
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (finiteModelProjection A ht k) k).hom a) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelProjection A ht s) k).hom a := by
    intro k a
    by_cases hle : s ≤ k
    · rw [borelStageComponent_of_le hle]
      refine ((TopCat.singularCohomologyMap_comp_apply (finiteModelInclusion A s k hle)
        (finiteModelProjection A ht k) k a).symm.trans ?_)
      exact congrArg (fun φ => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ) φ k).hom a) (hpcomp' hle)
    · rw [borelStageComponent_of_lt hle]
      have hj : k ≤ s := Nat.le_of_lt (Nat.lt_of_not_ge hle)
      have hkey : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion A k s hj) k).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelProjection A ht s) k).hom a) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelProjection A ht k) k).hom a := by
        refine ((TopCat.singularCohomologyMap_comp_apply (finiteModelInclusion A k s hj)
          (finiteModelProjection A ht s) k a).symm.trans ?_)
        exact congrArg (fun φ => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
          (k := ℂ) (M := ModuleCat.of ℂ ℂ) φ k).hom a) (hpcomp' hj)
      exact (LinearEquiv.symm_apply_eq
        (LinearEquiv.ofBijective
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (finiteModelInclusion A k s (Nat.le_of_lt (Nat.lt_of_not_ge hle))) k).hom
          (finiteBorelCohomologyStability A k s k
            (Nat.le_of_lt (Nat.lt_of_not_ge hle)) (by omega)))).mpr
        (hkey.symm.trans rfl)
  induction x using DirectSum.induction_on with
  | zero => simp
  | add y₁ y₂ hy₁ hy₂ => simp only [map_add, hy₁, hy₂]
  | of k a =>
    have hstage : borelStageRestriction A s
        (DirectSum.of (fun q => (borelCohomology (ModuleCat.of ℂ ℂ) A q : Type)) k
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelProjection A ht k) k).hom a)) =
      DirectSum.of (borelStageFamily A s) k
        (borelStageComponent A s k
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelProjection A ht k) k).hom a)) := by
      refine (congrArg (borelStageRestriction A s)
        (DirectSum.lof_eq_of ℂ ℕ (borelRingFamily A) k
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (finiteModelProjection A ht k) k).hom a)).symm).trans ?_
      refine (borelStageRestriction_of A s k _).trans ?_
      exact DirectSum.lof_eq_of ℂ ℕ (borelStageFamily A s) k _
    rw [ordinaryToBorelCohomology_apply_of A ht k a,
      hstage,
      masterBorelSupportGysin_ordinaryCohomologyPullback_of r k _,
      masterBorelSupportGysin_ordinaryCohomologyPullback_of g k a,
      hcomp k a]
    congr 1
    refine ((TopCat.singularCohomologyMap_comp_apply (TopCat.ofHom r)
      (finiteModelProjection A ht s) k a).symm.trans ?_)
    exact congrArg (fun φ => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
      (k := ℂ) (M := ModuleCat.of ℂ ℂ) φ k).hom a) hrg

end HodgeAtoms
