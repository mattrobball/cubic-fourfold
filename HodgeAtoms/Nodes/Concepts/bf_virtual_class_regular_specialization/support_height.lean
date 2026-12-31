module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.generic_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic
import StacksFrontier.AlgebraicGeometry.Variety.FindingAffineOpens.OpenImmersionCriterion

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Order

namespace HodgeAtoms.Stack

/-- A drop of one in stack height gives codimension one on the
reduced inverse image of the point closure in an etale atlas. -/
theorem regularSpecialization_supportHeight {K : Type} [Field K]
    (X : StackOver (Spec (.of K))) (hX : IsSeparatedDMFiniteType X)
    (ξ : StackPoints X.X) {U : Scheme.{0}} [IsNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hts : IsRepresentableWith (HoldsViaSome @Surjective) t) (d : ℕ)
    (hξ : @height _ (specializationPreorder (StackPoints X.X)) ξ = d + 1) :
    let V := reducedClosedSubscheme (ordAtlasSupport ξ t)
    let i : V ⟶ U := reducedClosedSubschemeι (ordAtlasSupport ξ t)
    ∀ z : V, @height _ (specializationPreorder (StackPoints X.X))
      (StackPoints.ofScheme t (i z)) = d → coheight z = 1 := by
  intro V i z hz
  let _ : Preorder (StackPoints X.X) := specializationPreorder _
  let f := StackPoints.ofScheme t
  have hc : Continuous f := ⟨fun _ hs => (StackPoints.isOpen_iff_ofScheme.mp hs) U t⟩
  have strict : StrictMono (fun y : V => f (i y)) := by
    intro a b hab
    have hba : i b ⤳ i a := (Scheme.le_iff_specializes.mp hab.le).map i.continuous
    refine lt_of_le_not_ge (hba.map hc) fun hfa => hab.not_ge ?_
    obtain ⟨c, hcb, he⟩ := etaleChart_lift_generization X hX t ht (i b) (f (i a)) hfa
    have eq := etaleChart_eq_of_specializes_of_map_eq X hX t ht c (i a) (hcb.trans hba) he
    exact Scheme.le_iff_specializes.mpr (i.isClosedEmbedding.specializes_iff.mp (eq ▸ hcb))
  have upper (w : V) : height (f (i w)) ≤ (d : ℕ∞) + 1 := by
    rw [← hξ]
    apply height_mono
    apply specializes_iff_mem_closure.mpr
    have h : i w ∈ Set.range i := Set.mem_range_self _
    unfold i at h
    rw [range_reducedClosedSubschemeι] at h
    exact h
  apply le_antisymm
  · change coheight z ≤ ((1 : ℕ) : ℕ∞)
    apply coheight_le_coe_iff.mpr
    intro y hy
    have hm : IsMax y := by
      intro w hw
      by_contra hn
      have h := (add_le_add_left (height_add_one_le (strict hy)) (1 : ℕ∞)).trans
        ((height_add_one_le (strict (lt_of_le_not_ge hw hn))).trans (upper w))
      change height (f (i z)) = d at hz
      rw [hz] at h
      exact (show ¬ ((d : ℕ∞) + 1 + 1 ≤ (d : ℕ∞) + 1) by exact_mod_cast Nat.not_succ_le_self (d + 1)) h
    rw [coheight_eq_zero.mpr hm]
    simp
  · obtain ⟨y, hy, hyz⟩ := Stacks.AlgebraicGeometry.exists_genericPoint_specializes z
    have hne : z ≠ y := by
      rintro rfl
      have eq := regularSpecialization_genericSupport X hX ξ t ht hts ⟨z, hy⟩
      change StackPoints.ofScheme t (i z) = ξ at eq
      rw [eq, hξ] at hz
      exact (show (d : ℕ∞) + 1 ≠ d by exact_mod_cast Nat.succ_ne_self d) hz
    exact le_trans (by simp) (coheight_add_one_le (lt_of_le_not_ge
      (Scheme.le_iff_specializes.mpr hyz) (fun h => hne ((Scheme.le_iff_specializes.mp h).antisymm hyz).eq)))

end HodgeAtoms.Stack
