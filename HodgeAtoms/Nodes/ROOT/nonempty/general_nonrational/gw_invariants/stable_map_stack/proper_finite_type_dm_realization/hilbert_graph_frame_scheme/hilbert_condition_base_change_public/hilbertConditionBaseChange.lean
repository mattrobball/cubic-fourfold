module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_fiber_condition
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
@[expose] public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace HodgeAtoms




end HodgeAtoms

/-- Flatness, local finite presentation, and the specified geometric fiber Hilbert polynomial are preserved by arbitrary base change. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change"]
theorem hilbertConditionBaseChange {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (poly : MvPolynomial (Fin 2) ℚ)
    {T T' : (Over S)ᵒᵖ} (φ : T ⟶ T')
    (I : (TauCeti.AlgebraicGeometry.baseChangeIdealSheafFunctor w).obj T)
    (h : hilbertFiberCondition W w L₁ L₂ poly T.unop I) :
    hilbertFiberCondition W w L₁ L₂ poly T'.unop
      ((TauCeti.AlgebraicGeometry.baseChangeIdealSheafFunctor w).map φ I) := by
  change hilbertFiberCondition W w L₁ L₂ poly T'.unop
    (Scheme.IdealSheafData.comap (Y := pullback T.unop.hom w) I
      ((Over.pullback w).map φ.unop).left)
  obtain ⟨hf, hl, hfib⟩ := h
  set b := ((Over.pullback w).map φ.unop).left with hb
  have hb₁ : b ≫ pullback.fst T.unop.hom w = pullback.fst T'.unop.hom w ≫ φ.unop.left := by
    simp [hb]
  have hb₂ : b ≫ pullback.snd T.unop.hom w = pullback.snd T'.unop.hom w := by
    simp [hb]
  have P₂ : IsPullback b (pullback.fst T'.unop.hom w) (pullback.fst T.unop.hom w) φ.unop.left := by
    refine IsPullback.of_right (h₁₂ := pullback.snd T.unop.hom w) (h₂₂ := T.unop.hom) ?_ hb₁
      (IsPullback.of_hasPullback T.unop.hom w).flip
    rw [hb₂, Over.w φ.unop]
    exact (IsPullback.of_hasPullback T'.unop.hom w).flip
  have P := I.isPullback_subschemeMap_comap (pullback.fst T.unop.hom w) P₂
  refine ⟨MorphismProperty.of_isPullback P hf, MorphismProperty.of_isPullback P hl, ?_⟩
  intro K _ _ s'
  have hs := hfib K (s' ≫ φ.unop.left)
  have Q := (IsPullback.of_hasPullback
    ((Scheme.IdealSheafData.comap (Y := pullback T.unop.hom w) I b).subschemeι ≫
      pullback.fst T'.unop.hom w)
    s').paste_horiz P
  refine HodgeAtoms.hilbertFiber_transport w L₁ L₂ poly K
    (by rw [Category.assoc, Over.w φ.unop]) _ _ Q.isoPullback ?_ ?_ hs
  · simp only [pullback.lift_fst, IsPullback.isoPullback_hom_fst_assoc, Category.assoc]
    simp [hb₂]
  · simp only [pullback.lift_snd, IsPullback.isoPullback_hom_snd]
