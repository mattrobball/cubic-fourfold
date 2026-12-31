module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_fixed_pointwise.dichotomy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.prestable_curve_fundamental_cycle_pairing
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.component_normalization_h1_zero.component_generic_normalization_modification
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stable_map

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "P₁" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- A degree-one projection of a prestable curve is an isomorphism on
one reduced component and constant on every other component. -/
theorem projectiveLineDegreeOneComponent (C : Over S) [PrestableFamily C.hom]
    [AlgebraicGeometry.IsNoetherian C.left] (g : C ⟶ P₁) :
    letI : C.left.Over S := ⟨C.hom⟩
    InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback g.left).obj projectiveLineO1) = 1 →
    let j := fun v : irreducibleComponents C.left =>
      C.left.irreducibleComponentι v.val v.property
    ∃ v, IsIso (j v ≫ g.left) ∧ ∀ w, w ≠ v → ∃ y, ∀ x, (j w ≫ g.left) x = y := by
  classical
  letI : C.left.Over S := ⟨C.hom⟩
  letI : (P₁).left.Over S := ⟨(P₁).hom⟩
  intro h j
  let V := irreducibleComponents C.left
  letI : Finite V := finite_irreducibleComponents_of_isNoetherian
  letI : Fintype V := Fintype.ofFinite _
  let D : V → Over S := fun v => Over.mk (j v ≫ C.hom)
  let p : ∀ v, D v ⟶ P₁ := fun v => Over.homMk (j v ≫ g.left)
    (by rw [Category.assoc, g.w]; rfl)
  let L := (InvertibleSheaf.pullback g.left).obj projectiveLineO1
  let d : V → ℤ := fun v =>
    letI : (C.left.irreducibleComponent v.val v.property).Over S := ⟨j v ≫ C.hom⟩
    InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback (j v)).obj L)
  have hsum : ∑ v, d v = 1 := by
    have hs := HilbertGraph.prestableCurve_fundamentalCycle_pairing_eq_sum_components C L
    rw [finsum_eq_sum_of_fintype] at hs
    exact hs.symm.trans ((HilbertGraph.prestableCurve_fundamentalCycle_pairing C L).trans h)
  have hcase : ∀ v, (d v = 0 ∧ ∃ y, ∀ x, (j v ≫ g.left) x = y) ∨
      (0 < d v ∧ (d v = 1 → IsIso (p v))) := by
    intro v
    letI : (C.left.irreducibleComponent v.val v.property).Over S := ⟨j v ≫ C.hom⟩
    obtain ⟨_, hc, _⟩ := component_generic_normalization_is_modification ℂ C.hom v.property
    have hd : d v = InvertibleSheaf.eulerDegree ℂ
        ((InvertibleSheaf.pullback (p v).left).obj projectiveLineO1) :=
      eulerDegree_pullback_comp (j v) g.left projectiveLineO1
    rw [hd]
    exact projectiveLineDegreeDichotomy (D v) (p v) hc
  have hn : ∀ v, 0 ≤ d v := fun v =>
    (hcase v).elim (fun h => h.1.ge) (fun h => h.1.le)
  obtain ⟨v, hv, hv'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  have hle : d v ≤ 1 := (Finset.single_le_sum (fun w _ => hn w) hv).trans_eq hsum
  have hone : d v = 1 := by have := hn v; omega
  have hvp := ((hcase v).resolve_left (fun a => hv' a.1)).2 hone
  have hi : IsIso (p v).left := inferInstance
  refine ⟨v, hi, ?_⟩
  intro w hw
  have hz : ∑ u ∈ Finset.univ.erase v, d u = 0 := by
    rw [Finset.sum_erase_eq_sub hv, hsum, hone, sub_self]
  have hw0 := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hn u)).mp hz w
    (Finset.mem_erase.mpr ⟨hw, Finset.mem_univ _⟩)
  exact ((hcase w).resolve_right (fun a => a.1.ne' hw0)).2

end HodgeAtoms
