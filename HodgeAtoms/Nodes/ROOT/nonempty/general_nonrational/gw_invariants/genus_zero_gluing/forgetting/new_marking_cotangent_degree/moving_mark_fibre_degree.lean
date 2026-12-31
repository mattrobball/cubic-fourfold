module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
public import HodgeAtoms.Nodes.Concepts.GwMarkedSectionCotangentLine
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.nodal_euler_degree_sum_normalizations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.genus_zero_special_point_sum
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.special_point_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.component_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.diagonal_component
public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The moving marking of a diagonal expansion has fibre degree n minus two. -/
@[blueprint "moving_mark_fibre_degree"]
theorem movingMarkFibreDegree
    (Y : SmoothProjectiveComplexVariety) (n : ℕ) (T : Over (Spec (.of ℂ)))
    (A : PrestableMap (pullback.snd Y.structureMap T.hom) n) (hA : GenusZero A.curve.toBase)
    (F : PrestableMap (pullback.snd Y.structureMap (A.curve.toBase ≫ T.hom)) (n + 1))
    (hF : GenusZero F.curve.toBase) :
    let G := A.pullback A.curve.toBase
    ∀ (e : pullback (pullback.snd Y.structureMap T.hom) A.curve.toBase ≅
            pullback Y.structureMap (A.curve.toBase ≫ T.hom))
          (r : F.curve.total ⟶ G.curve.total)
          (hb : r ≫ G.curve.toBase = F.curve.toBase)
          (hs : (F.curve.marking 0 ≫ r) ≫ G.curve.toBase = 𝟙 _)
          (_ : F.curve.marking 0 ≫ r ≫ pullback.fst A.curve.toBase A.curve.toBase = 𝟙 _)
          (_ : extraMarkFiberDescription (Nat.succ_pos n) F G e r hb (F.curve.marking 0 ≫ r) hs),
    let P := F.curve
    let N : InvertibleSheaf A.curve.total := ⟨HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine P.toBase (P.marking 0),
          gwMarkedSectionCotangentLine_isInvertible_ofPointed P 0⟩
    ∀ (t : Spec (.of ℂ) ⟶ T.left), t ≫ T.hom = 𝟙 _ →
      letI : (pullback A.curve.toBase t).Over (Spec (.of ℂ)) := ⟨pullback.snd A.curve.toBase t⟩
      InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback (pullback.fst A.curve.toBase t)).obj N) = (n : ℤ) - 2 := by
  classical
  intro G e r hb hs h0 hd P N t ht
  let G₀ := A.pullback t
  let D := G₀.curve
  let L : InvertibleSheaf D.total := (InvertibleSheaf.pullback (pullback.fst A.curve.toBase t)).obj N
  have hD : GenusZero D.toBase := GenusZero.of_isPullback (IsPullback.of_hasPullback _ t) hA
  letI : D.total.Over (Spec (.of ℂ)) := ⟨D.toBase⟩
  have : IsLocallyNoetherian D.total := LocallyOfFiniteType.isLocallyNoetherian D.toBase
  have : CompactSpace D.total := QuasiCompact.compactSpace_of_compactSpace D.toBase
  have : AlgebraicGeometry.IsNoetherian D.total := ⟨⟩
  have : Finite (irreducibleComponents D.total) := finite_irreducibleComponents_of_isNoetherian
  letI := Fintype.ofFinite (irreducibleComponents D.total)
  have hsum : InvertibleSheaf.eulerDegree ℂ L =
      ∑ w : irreducibleComponents D.total, (-2 + (specialPointCount D w.2.1.genericPoint : ℤ)) := by
    refine (nodal_euler_degree_sum_normalizations ℂ D.total D.toBase L).trans
      (Finset.sum_congr rfl fun w _ => ?_)
    obtain ⟨B, u, hu, hδ, hB, hu0, hdesc, ⟨iso⟩⟩ :=
      diagonalExpansionOnComponent Y n T A hA F hF e r hb hs h0 hd t ht w.1 w.2
    letI : (D.total.fromSpecResidueField w.2.1.genericPoint).normalization.Over (Spec (.of ℂ)) :=
      ⟨(D.total.fromSpecResidueField w.2.1.genericPoint).fromNormalization ≫ D.toBase⟩
    have hlocal := contraction_special_point_factor _ n G₀ hD w.1 w.2 B hB u hu hδ hu0 hdesc
    have hcomp := newMarkingLine_component_degree _ n G₀ hD w.1 w.2 B hB u hu hδ hu0 hdesc hlocal
    exact (InvertibleSheaf.eulerDegree_congr ℂ iso).trans hcomp
  have hspecial : (∑ w : irreducibleComponents D.total,
      (specialPointCount D w.2.1.genericPoint : ℤ)) =
      2 * (Fintype.card (irreducibleComponents D.total) : ℤ) - 2 + (n : ℤ) :=
    genus_zero_special_point_sum ℂ n D hD
  change InvertibleSheaf.eulerDegree ℂ L = _
  rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hspecial]
  ring

end HodgeAtoms.Stack
