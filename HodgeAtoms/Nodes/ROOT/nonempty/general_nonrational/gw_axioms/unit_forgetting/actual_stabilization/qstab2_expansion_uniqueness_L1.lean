module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.genus_zero_pushforward_base_change
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback.Dual
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
public import Mathlib.AlgebraicGeometry.Normalization
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Relative.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.HilbertCycleOfClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.pullback_dual_euler_degree_eq_finrank_comap
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.marking_divisor_pullback_component_degree

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The pointed prestable family over the same base with the same total space and only the `i`th
marking of `P`. -/
def singleMarkingFamily {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n) (i : Fin n) :
    PointedPrestableFamily S 1 where
  total := P.total
  toBase := P.toBase
  marking _ := P.marking i
  marking_comp_toBase _ := P.marking_comp_toBase i
  pairwise_disjoint_range := by
    intro j k hjk
    exact absurd (Subsingleton.elim j k) hjk
  range_marking_subset_smoothLocus _ := P.range_marking_subset_smoothLocus i

/-- The line bundle of the marking divisor of a pointed prestable family at a marking: the dual
of the ideal sheaf of the marking section. -/
def markingSectionLineBundle {S : Scheme.{u}} {n : ℕ} (P : PointedPrestableFamily S n) (i : Fin n) :
    InvertibleSheaf P.total :=
  (P.isRelativeEffectiveCartier_ker_marking i).isEffectiveCartier.toInvertibleSheaf.dual

/-- The `n = 1` case: the marking line bundle of a one-marked pointed prestable family over an
algebraically closed field has, on the normalization of an irreducible component, Euler degree
equal to the number of points of the normalization over the marking. -/
theorem eulerDegree_markingSectionLineBundle_normalization_one {K : Type u} [Field K]
    [IsAlgClosed K] (C : PointedPrestableFamily (Spec (.of K)) 1)
    (v : Set C.total) (hv : v ∈ irreducibleComponents C.total) :
    let g := C.total.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ C.toBase⟩
    InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback ν).obj (markingSectionLineBundle C 0)) =
      ({x : g.normalization | ν x ∈ Set.range (C.marking 0)}.ncard : ℤ) := by
  classical
  have h := marking_divisor_pullback_component_degree K 1 C v hv
  have hprod : (∏ j : Fin 1, (C.marking j).ker) = (C.marking 0).ker := by
    rw [Fintype.prod_unique]
    rfl
  have hI : C.isRelativeEffectiveCartier_prod_ker_marking.isEffectiveCartier.toInvertibleSheaf
      = (C.isRelativeEffectiveCartier_ker_marking 0).isEffectiveCartier.toInvertibleSheaf := by
    apply ObjectProperty.FullSubcategory.ext
    rw [AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj,
      AlgebraicGeometry.Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf_obj, hprod]
  have hset : ({x : (C.total.fromSpecResidueField hv.1.genericPoint).normalization |
        ∃ j : Fin 1, (C.total.fromSpecResidueField hv.1.genericPoint).fromNormalization x ∈
          Set.range (C.marking j)} : Set _)
      = {x : (C.total.fromSpecResidueField hv.1.genericPoint).normalization |
          (C.total.fromSpecResidueField hv.1.genericPoint).fromNormalization x ∈
            Set.range (C.marking 0)} := by
    ext x
    exact ⟨fun ⟨j, hj⟩ => by rwa [Subsingleton.elim j 0] at hj, fun h => ⟨0, h⟩⟩
  dsimp only at h ⊢
  rw [hI, hset] at h
  exact h

/-- On a geometric fibre of a pointed prestable family, the degree of the marking line bundle
pulled back to the normalization of an irreducible component equals the number of points of
that normalization over the marking. -/
theorem eulerDegree_markingSectionLineBundle_normalization {K : Type u} [Field K] [IsAlgClosed K]
    {n : ℕ} (C : PointedPrestableFamily (Spec (.of K)) n) (i : Fin n)
    (v : Set C.total) (hv : v ∈ irreducibleComponents C.total) :
    let g := C.total.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ C.toBase⟩
    InvertibleSheaf.eulerDegree K
        ((InvertibleSheaf.pullback ν).obj (markingSectionLineBundle C i)) =
      ({x : g.normalization | ν x ∈ Set.range (C.marking i)}.ncard : ℤ) := by
  exact eulerDegree_markingSectionLineBundle_normalization_one (singleMarkingFamily C i) v hv

end HodgeAtoms
