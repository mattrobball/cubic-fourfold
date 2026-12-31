module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
import all HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.coefficient_extension
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.change_of_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.degree_zero_unit

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular HodgeAtoms.Stack

namespace HodgeAtoms

theorem finiteBorelDescendantCoefficient_threePoint_primary
    {D : Type*} [Zero D] (d : D) {Y B : TopCat.{0}} {a b : ℕ}
    (st : FiniteBorelDescendantStage PUnit.{1} 3 a b Y B)
    (t : ℕ) (ht : (t : ℤ) = st.v PUnit.unit + a)
    (v : Fin 3 → OrdinaryCohomologyRing Y ℂ) :
    letI := st.hausdorff
    letI := st.charts
    letI := st.compact
    letI := st.integral
    letI := st.noetherian
    letI := st.projective
    letI := st.finiteType
    let i := PUnit.unit
    let vir := (Equiv.ofBijective _ (st.homotopy i)).symm (st.cone i)
    let e := (exists_addEquiv_chowGroup_schemeStack ℂ st.P.left (t : ℤ)).choose
    let z : Homology ℚ (TopCat.of (ComplexPoint st.P)) (2 * t) :=
      projectiveCycleClass st.P (t : ℤ)
        ((e.toIntLinearEquiv.toLinearMap.baseChange ℚ)
          (chowProperPushforward ℂ (t : ℤ) (st.hM i) st.hP (st.ev i) (st.proper i)
            (ht.symm ▸ vir)))
    finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
        (fun _ => d) (fun _ => True) (by intro j; simp)
        (st.reindex (fun _ : ↥(Finset.univ : Finset PUnit.{1}) => PUnit.unit)) v (fun _ => 0) =
      virtualBorelPushforward ℂ b (2 * t) st.orientation st.p (qToCHomology _ (2 * t) z)
        (externalCupProduct ℂ 3 st.pr v) := by
  classical
  have he : t = (st.v PUnit.unit + a).toNat := by omega
  subst t
  have hnonneg : 0 ≤ st.v PUnit.unit + a := by omega
  have hsum : ∀ F : ↥(Finset.univ : Finset PUnit.{1}) →
      DirectSum ℕ (fun j => ↥(Cohomology ℂ B j)),
      (∑ x, F x) = F ⟨PUnit.unit, Finset.mem_univ _⟩ := fun F => by simp
  unfold finiteBorelDescendantCoefficient
  rw [ite_eq_right (show ¬ (d = 0 ∧ 3 < 3) from fun h => (lt_irrefl _) h.2), hsum]
  dsimp only
  split_ifs with h
  · rfl
  · exact (h hnonneg).elim

theorem virtualBorelPushforward_threePoint_diagonal
    {X Z Y : TopCat.{0}} {B : Type} [TopologicalSpace B] [T2Space B] [CompactSpace B]
    (b t : ℕ) [ChartedSpace (Fin b → ℝ) B]
    (o : TauCeti.HomologicalOrientation B (Fin b → ℝ) b)
    (p : X ⟶ TopCat.of B) (pr : Fin 3 → (X ⟶ Y)) (π : Y ⟶ TopCat.of B)
    (δ : Z ⟶ X) (e : Z ⟶ Y) (hp : δ ≫ p = e ≫ π) (hpr : ∀ i, δ ≫ pr i = e)
    (z : Homology ℚ Z t) (v : Fin 3 → OrdinaryCohomologyRing Y ℂ) (hu : v 2 = 1) :
    virtualBorelPushforward ℂ b t o p (qToCHomology X t (homologyMap ℚ t δ z))
        (externalCupProduct ℂ 3 pr v) =
      virtualBorelPushforward ℂ b t o π (homologyMap ℂ t e (qToCHomology Z t z))
        (v 0 * v 1) := by
  rw [qToCHomology_homologyMap]
  refine (virtualBorelPushforward_homologyMap b t o δ p (qToCHomology Z t z)
    (externalCupProduct ℂ 3 pr v)).trans ?_
  refine Eq.trans ?_ (virtualBorelPushforward_homologyMap b t o e π
    (qToCHomology Z t z) (v 0 * v 1)).symm
  rw [hp]
  apply congrArg (virtualBorelPushforward ℂ b t o (e ≫ π) (qToCHomology Z t z))
  refine (externalCupProduct_precomp ℂ δ 3 pr v).symm.trans ?_
  rw [funext hpr, externalCupProduct_three_const, hu, map_one, mul_one, map_mul]

end HodgeAtoms
