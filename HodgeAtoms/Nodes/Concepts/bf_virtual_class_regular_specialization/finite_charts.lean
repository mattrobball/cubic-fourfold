module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.double_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_points
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.surjection_independence.trivial_chart
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
theorem regularSpecialization_finiteCharts {K : Type} [Field K]
    (N : StackOver (Spec (.of K))) (hN : IsSeparatedDMFiniteType N)
    {M : Type*} (U : M → Scheme.{0}) (τ : ∀ m, StackInGroupoids.Hom (schemeStack (U m)) N.X)
    (het : ∀ m, IsRepresentableWith (HoldsViaSome @Etale) (τ m))
    (cover : ∀ z : StackPoints N.X, ∃ (m : M) (x : U m), StackPoints.ofScheme (τ m) x = z) :
    ∃ (n : ℕ) (f : Fin n → M), ∀ z : StackPoints N.X,
      ∃ (j : Fin n) (x : U (f j)), StackPoints.ofScheme (τ (f j)) x = z := by
  classical
  obtain ⟨A,p,hA,_,hp,hs⟩ := exists_affine_etale_atlas N hN.1 hN.2.2
  let V := fun m => StackPoints.ofScheme p.left ⁻¹' Set.range (StackPoints.ofScheme (τ m))
  have hV : ∀ m, IsOpen (V m) := fun m =>
    StackPoints.isOpen_iff_ofScheme.mp (isOpen_range_ofScheme (τ m) (het m)) A.left p.left
  have h : Set.univ ⊆ ⋃ m, V m := by
    intro a _
    obtain ⟨m,x,hx⟩ := cover (StackPoints.ofScheme p.left a)
    exact Set.mem_iUnion.mpr ⟨m,x,hx⟩
  obtain ⟨s,hs'⟩ := isCompact_univ.elim_finite_subcover V hV h
  let e := Fintype.equivFin (↥s)
  refine ⟨_,fun j => (e.symm j).val,fun z => ?_⟩
  obtain ⟨a,rfl⟩ := exists_ofScheme_eq_of_etale_surjective p.left hp hs z
  obtain ⟨m,hm⟩ := Set.mem_iUnion.mp (hs' (Set.mem_univ a))
  obtain ⟨hms,hx⟩ := Set.mem_iUnion.mp hm
  refine ⟨e ⟨m,hms⟩,?_⟩
  exact (congrArg (fun k : ↥s => a ∈ V k.val) (e.symm_apply_apply ⟨m,hms⟩)).mpr hx
end HodgeAtoms.Stack
