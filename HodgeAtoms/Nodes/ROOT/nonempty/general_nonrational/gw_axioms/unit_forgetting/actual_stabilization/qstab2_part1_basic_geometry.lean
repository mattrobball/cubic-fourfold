module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_reindex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_part1_basic_geometry_nonconstant
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.reindex_perm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change_public.isProjective_pullback_snd
import Mathlib.Logic.Equiv.Fin.Rotate

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- The geometric family and contraction obtained by forgetting the first marking. -/
@[blueprint "qstab2_part1_basic_geometry"]
theorem qstab2Part1BasicGeometry
    (V : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap n).obj
      (LocallyDiscrete.mk (op S)))
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk V.structureMap)))
    (hβ : HodgeAtoms.Stack.homologicalDegreeSubstackCondition
      V.scheme V.structureMap n S ξ.obj β)
    (hn : 0 < n) (hβn : β ≠ 0 ∨ 4 ≤ n) :
    ∃ (ζ : (HodgeAtoms.Stack.stableMapSlicePseudofunctor V.structureMap (n - 1)).obj
      (LocallyDiscrete.mk (op S))),
      ∃ (ρ : ξ.obj.of.obj.curve.total ⟶ ζ.obj.of.obj.curve.total),
      ∃ (hbase : ρ ≫ ζ.obj.of.obj.curve.toBase = ξ.obj.of.obj.curve.toBase),
      ∃ (hmap : ρ ≫ ζ.obj.of.obj.map = ξ.obj.of.obj.map),
      (∀ i : Fin (n - 1),
        ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ ρ =
          ζ.obj.of.obj.curve.marking i) ∧
      IsForgottenMarkFiberContraction ξ.obj.of.obj ζ.obj.of.obj ⟨0, hn⟩ ρ hbase := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n.pred, (Nat.succ_pred_eq_of_pos hn).symm⟩
  let q := Limits.pullback.snd V.structureMap S.hom
  haveI : IsProjective q := HodgeAtoms.isProjective_pullback_snd S.hom V.projective
  haveI : IsGrothendieckProjective q := HodgeAtoms.projectiveToGrothendieckProjective q
  haveI : IsProper q := inferInstance
  haveI : IsSeparated q := (inferInstance : IsProper q).toIsSeparated
  let F : PrestableMap q (m + 1) := ξ.obj.of.obj
  have hF : PrestableMap.IsStableMap F := ξ.property
  have hg : HodgeAtoms.Stack.GenusZero F.curve.toBase := ξ.obj.of.property
  have hrange : ∀ (K : Type) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S.left),
      3 ≤ m ∨ ¬ (Set.range ((F.reindex (finRotate (m + 1)).toEmbedding).pullback s).map).Subsingleton := by
    intro K _ _ s
    rcases hβn with hβ0 | h4
    · right
      have hnc := qstab2Part1BasicGeometryNonconstant V (m + 1) S ξ β hβ hβ0 K s
      have hmap : ((F.reindex (finRotate (m + 1)).toEmbedding).pullback s).map =
          (F.pullback s).map := by
        show ((F.pullback s).reindex (finRotate (m + 1)).toEmbedding).map = (F.pullback s).map
        rw [PrestableMap.reindex_map]
      rw [hmap]
      exact hnc
    · left
      omega
  obtain ⟨c, hG, -, -⟩ :=
    HodgeAtoms.Stack.forgetOne_stabilization q m (F.reindex (finRotate (m + 1)).toEmbedding)
      (HodgeAtoms.isStableMap_reindex_perm F (finRotate (m + 1)) hF) hg hrange
  have hbase : c.c.curve.hom ≫ c.target.curve.toBase = ξ.obj.of.obj.curve.toBase :=
    c.c.curve.hom_comp_toBase
  have hmap : c.c.curve.hom ≫ c.target.map = ξ.obj.of.obj.map := by
    simpa only [F, PrestableMap.reindex_map] using c.c.hom_comp_map
  have hmarks : ∀ i : Fin m,
      ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) ≫ c.c.curve.hom =
        c.target.curve.marking i := by
    intro i
    have h := c.c.curve.marking_comp_hom i
    have hτ : finRotate (m + 1) (Fin.castSucc i) = i.succ := by
      simpa using finRotate_of_lt (n := m) i.isLt
    have hmark : (ξ.obj.of.obj.curve.marking i.succ : S.left ⟶ ξ.obj.of.obj.curve.total) =
        (((ξ.obj.of.obj.reindex (finRotate (m + 1)).toEmbedding).reindex
          Fin.castSuccEmb).curve.marking i : S.left ⟶ ξ.obj.of.obj.curve.total) :=
      congrArg ξ.obj.of.obj.curve.marking hτ.symm
    rw [show ξ.obj.of.obj.curve.marking (Fin.cast (by omega) i.succ) =
      ξ.obj.of.obj.curve.marking i.succ from by congr 1, hmark]
    exact h
  have hfib : IsForgottenMarkFiberContraction
      (F.reindex (finRotate (m + 1)).toEmbedding) c.target (Fin.last m) c.c.curve.hom hbase :=
    HodgeAtoms.Stack.isForgottenMarkFiberContraction_of_stableMapFamilyContraction
      q m (F.reindex (finRotate (m + 1)).toEmbedding)
      (HodgeAtoms.isStableMap_reindex_perm F (finRotate (m + 1)) hF) hg hrange c
  have hperm :=
    (isForgottenMarkFiberContraction_reindex_perm (F := F) (G := c.target)
      (σ := finRotate (m + 1)) (x := Fin.last m) (ρ := c.c.curve.hom) (hρ := hbase)).mp hfib
  have hx : finRotate (m + 1) (Fin.last m) = ⟨0, hn⟩ := by
    rw [finRotate_last]
    exact Fin.ext rfl
  rw [hx] at hperm
  exact ⟨⟨⟨⟨c.target, hG⟩⟩, c.stable⟩, c.c.curve.hom, hbase, hmap, hmarks, hperm⟩

end HodgeAtoms
