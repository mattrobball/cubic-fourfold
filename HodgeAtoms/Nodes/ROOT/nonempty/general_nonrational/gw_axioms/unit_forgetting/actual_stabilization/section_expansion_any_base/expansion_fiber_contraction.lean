module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkFiberDescription
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_stable_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.extra_smooth_fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.exceptional_fiber

public section

universe u

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Geometric expansion of a stable map has the fibrewise contraction property
for forgetting the new marking. The component through this marking is unique
because a marking is a smooth point. -/
theorem isForgottenMarkFiberContraction_of_extraMarkFiberDescription {S V : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q (n + 1)) (G : PrestableMap q n)
    (hF : GenusZero F.curve.toBase) (hG : GenusZero G.curve.toBase) (hs : G.IsStableMap)
    (r : F.curve.total ⟶ G.curve.total) (hbase : r ≫ G.curve.toBase = F.curve.toBase)
    (δ : S ⟶ G.curve.total) (hδ : δ ≫ G.curve.toBase = 𝟙 S)
    (hExtra : extraMarkFiberDescription (Nat.succ_pos n) F G (Iso.refl V) r hbase δ hδ) :
    IsForgottenMarkFiberContraction F G 0 r hbase := by
  rw [isForgottenMarkFiberContraction_iff]
  intro K _ _ s Ft Gt rt exceptional
  by_cases hi : IsIso rt
  · have hn : ¬ exceptional := by
      rintro ⟨E, hE, hm, h3⟩
      exact no_exceptional_of_extraMark_iso F G hF hG hs r hbase δ hδ hExtra K s hi
        E hE (hm (Set.mem_singleton _)) h3
    refine ⟨Or.inl hi, iff_of_false hn (not_not.mpr hi), ?_⟩
    exact fun E hE hm h3 => (hn ⟨E, hE, hm, h3⟩).elim
  · obtain ⟨E, hE, hm, h3, p, hp, he, hsub, hu⟩ :=
      exceptional_of_extraMark_not_iso F G hF hG hs r hbase δ hδ hExtra K s hi
    have hex : exceptional := ⟨E, hE, Set.singleton_subset_iff.mpr hm, h3⟩
    refine ⟨Or.inr hex, iff_of_true hex hi, ?_⟩
    intro E' hE' hm' _
    have heq : E' = E := eq_of_mem_smoothLocus_irreducibleComponents Ft.curve.toBase
      (Ft.curve.range_marking_subset_smoothLocus 0 ⟨IsLocalRing.closedPoint K, rfl⟩)
      hE'.mem_irreducibleComponents hE.mem_irreducibleComponents
      (hm' (Set.mem_singleton _)) hm
    subst E'
    exact ⟨p, hp, he, hsub, hu⟩

end HodgeAtoms.Stack
