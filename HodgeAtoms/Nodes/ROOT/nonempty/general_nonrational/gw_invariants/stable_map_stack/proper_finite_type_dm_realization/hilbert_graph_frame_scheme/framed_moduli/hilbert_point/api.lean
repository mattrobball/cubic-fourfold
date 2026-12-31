module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_unmarked_locus_exists

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry (InvertibleSheaf)

namespace HodgeAtoms.HilbertGraph

variable {S : Scheme.{0}} (W : Scheme.{0}) (w : W ⟶ S)
  [IsGrothendieckProjective w] [LocallyOfFinitePresentation w] (L₁ L₂ : InvertibleSheaf W)
  (hA : HodgeAtoms.IsSheafRelativelyAmple w (InvertibleSheaf.tensorProduct L₁ L₂))
  (poly : MvPolynomial (Fin 2) ℚ)

/-- Every closed subscheme with the Hilbert condition over a test scheme is the inverse image of
the universal one along exactly one map to the Hilbert scheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.hilbert_point_classify"]
theorem existsUnique_comap_universalIdeal (T : Over S) (J : (pullback T.hom w).IdealSheafData)
    (hJ : hilbertFiberCondition W w L₁ L₂ poly T J) :
    ∃! a : T ⟶ bihomogeneousHilbertScheme W w L₁ L₂ hA poly,
      (universalIdeal W w L₁ L₂ hA poly).1.comap ((Over.pullback w).map a).left = J := by
  let F := (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor
  have : F.IsRepresentable := bihomogeneousHilbertRepresentable W w L₁ L₂ hA poly
  let r : F.RepresentableBy (bihomogeneousHilbertScheme W w L₁ L₂ hA poly) := F.representableBy
  have key : ∀ a : T ⟶ bihomogeneousHilbertScheme W w L₁ L₂ hA poly,
      (r.homEquiv a).1 =
        (universalIdeal W w L₁ L₂ hA poly).1.comap ((Over.pullback w).map a).left := by
    intro a
    exact congrArg Subtype.val (r.homEquiv_eq a)
  let J' : F.obj (Opposite.op T) := ⟨J, hJ⟩
  refine ⟨r.homEquiv.symm J', ?_, fun a ha => ?_⟩
  · exact (key _).symm.trans (congrArg Subtype.val (r.homEquiv.apply_symm_apply J'))
  · apply r.homEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact Subtype.ext ((key a).trans ha)

/-- Two maps to the Hilbert scheme pulling the universal closed subscheme back to the same closed
subscheme are equal. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.hilbert_point_injective"]
theorem hom_ext_comap_universalIdeal (T : Over S)
    (a₁ a₂ : T ⟶ bihomogeneousHilbertScheme W w L₁ L₂ hA poly)
    (h : (universalIdeal W w L₁ L₂ hA poly).1.comap ((Over.pullback w).map a₁).left =
      (universalIdeal W w L₁ L₂ hA poly).1.comap ((Over.pullback w).map a₂).left) : a₁ = a₂ := by
  let F := (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor
  have : F.IsRepresentable := bihomogeneousHilbertRepresentable W w L₁ L₂ hA poly
  let r : F.RepresentableBy (bihomogeneousHilbertScheme W w L₁ L₂ hA poly) := F.representableBy
  have key : ∀ a : T ⟶ bihomogeneousHilbertScheme W w L₁ L₂ hA poly,
      (r.homEquiv a).1 =
        (universalIdeal W w L₁ L₂ hA poly).1.comap ((Over.pullback w).map a).left := by
    intro a
    exact congrArg Subtype.val (r.homEquiv_eq a)
  apply r.homEquiv.injective
  exact Subtype.ext ((key a₁).trans (h.trans (key a₂).symm))

end HodgeAtoms.HilbertGraph
