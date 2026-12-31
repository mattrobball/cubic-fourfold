module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.decent_algebraic_space
public import Mathlib.Topology.Sober
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_algspace_closed_subspace
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_algspace_dense_open_scheme

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The point space of a decent algebraic space is quasi-sober. -/
@[blueprint "decent_points_quasisober"]
theorem decent_points_quasisober (M : AlgSpace.{u})
    (hDecent : decentAlgebraicSpace M) : QuasiSober (Points M.obj) := by
  refine ⟨?_⟩
  intro S hS hSclosed
  obtain ⟨Z, i, _hClosedImm, hDecentZ, e, he⟩ :=
    decentAlgSpace_closedSubspace_exists hDecent S hSclosed
  have hSirrSpace : IrreducibleSpace S := Subtype.irreducibleSpace hS
  haveI : IrreducibleSpace (Points Z.obj) :=
    (e.irreducibleSpace_iff).mpr hSirrSpace
  have hZirr : IsIrreducible (Set.univ : Set (Points Z.obj)) :=
    IrreducibleSpace.isIrreducible_univ (Points Z.obj)
  obtain ⟨U, a, _hOpenImm, hOpenEmb, hDense, hUirr⟩ :=
    decentAlgSpace_exists_denseOpenScheme hDecentZ hZirr
  haveI : QuasiSober U := inferInstance
  obtain ⟨η, hη⟩ := QuasiSober.sober hUirr isClosed_univ
  let f : U → Points Z.obj := fun x => Points.map a (schemePoint U x)
  have hRange : Set.range f ⊆ closure ({f η} : Set (Points Z.obj)) := by
    intro z hz
    obtain ⟨x, rfl⟩ := hz
    have hx : η ⤳ x := by
      apply specializes_iff_mem_closure.mpr
      rw [hη.def]
      exact Set.mem_univ x
    exact specializes_iff_mem_closure.mp (hx.map hOpenEmb.continuous)
  have hZClosure : closure ({f η} : Set (Points Z.obj)) = Set.univ := by
    apply Set.eq_univ_iff_forall.mpr
    intro z
    have hz : z ∈ closure (Set.range f) := by
      rw [hDense.closure_eq]
      exact Set.mem_univ z
    exact (closure_minimal hRange isClosed_closure) hz
  have hGen :
      IsGenericPoint ((e (f η) : S) : Points M.obj) S := by
    rw [isGenericPoint_iff_specializes]
    intro y
    constructor
    · intro hxy
      have hxS : ((e (f η) : S) : Points M.obj) ∈ S := (e (f η)).property
      have hcl : closure ({((e (f η) : S) : Points M.obj)} : Set (Points M.obj)) ⊆ S :=
        closure_minimal (Set.singleton_subset_iff.mpr hxS) hSclosed
      exact hcl (specializes_iff_mem_closure.mp hxy)
    · intro hy
      let z : Points Z.obj := e.symm ⟨y, hy⟩
      have hzmem : z ∈ closure ({f η} : Set (Points Z.obj)) := by
        rw [hZClosure]
        exact Set.mem_univ z
      have hz : f η ⤳ z := specializes_iff_mem_closure.mpr hzmem
      have hze : e (f η) ⤳ e z := hz.map e.continuous
      have hzy := hze.map continuous_subtypeVal
      simpa [z] using hzy
  refine ⟨Points.map i (f η), ?_⟩
  rw [← he (f η)]
  exact hGen

end HodgeAtoms.Stack
