module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_site_topology_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_ringed_scheme_site
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_slice_abelian_quotient_algebraic.site_p

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe v u w

variable {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) (U : AsSmall.{1} F.CoGrothendieck)

/-- The small-universe chart functor `skelP` is an equivalence, and the topology it induces
on `Over U` from the big fppf topology over the base's left is the slice of the topology
induced on the small copy of the Grothendieck construction. -/
@[blueprint "csa_site_p_facts"]
theorem skelP_facts : (skelP F U).IsEquivalence ∧
    (skelP F U).inducedTopology (Scheme.fppfTopology.over _) =
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
        (StackBigFlatSite.siteTopology site)).over U := by
  let U' := (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).obj U
  let a : Over U ⥤ Over U' := Over.post (X := U) (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
  let b : Over U' ⥤ Over U'.base := Over.post (X := U') (Pseudofunctor.CoGrothendieck.forget F)
  let q : Over U'.base ⥤ Over U'.base.left := Over.iteratedSliceForward U'.base
  have hfacts := flatSlice_ringedSchemeSite F site U'
  have h₁ : (b ⋙ q).IsEquivalence := hfacts.1
  have h₂ : (b ⋙ q).inducedTopology (Scheme.fppfTopology.over U'.base.left) =
      site.siteTopology.over U' := hfacts.2.1
  have h₃ : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsEquivalence :=
    AsSmall.equiv.symm.isEquivalence_functor
  have ha : a.IsEquivalence := inferInstance
  have hskel : skelP F U = a ⋙ (b ⋙ q) := rfl
  have hp : (skelP F U).IsEquivalence := by
    rw [hskel]
    infer_instance
  refine ⟨hp, ?_⟩
  -- Step 1: the induced topology along the composite `a ⋙ (b ⋙ q)` is the induced
  -- topology along `a` of the induced topology along `b ⋙ q`.
  have hp_eq : (skelP F U).inducedTopology (Scheme.fppfTopology.over U'.base.left) =
      a.inducedTopology ((b ⋙ q).inducedTopology (Scheme.fppfTopology.over U'.base.left)) := by
    haveI hp' : (skelP F U).IsCoverDense (Scheme.fppfTopology.over U'.base.left) := by
      haveI := hp
      infer_instance
    haveI hcb : (b ⋙ q).IsCoverDense (Scheme.fppfTopology.over U'.base.left) := by
      haveI := h₁
      infer_instance
    haveI hacomposite : (a ⋙ (b ⋙ q)).IsCoverDense
        (Scheme.fppfTopology.over U'.base.left) := hskel ▸ hp'
    haveI := ha
    ext Y T
    simp only [hskel, Functor.mem_inducedTopology_iff_of_isCoverDense,
      Sieve.functorPushforward_comp]
    exact Iff.rfl
  -- Step 2: the induced topology along `a` is the slice of the induced
  -- topology along `AsSmall.down`.
  have ha_eq : a.inducedTopology (site.siteTopology.over U') =
      ((AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).inducedTopology
        (StackBigFlatSite.siteTopology site)).over U := by
    haveI hacover : a.IsCoverDense (site.siteTopology.over U') := by
      haveI := ha
      infer_instance
    haveI hadowncover : (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _).IsCoverDense
        site.siteTopology := by
      haveI := h₃
      infer_instance
    ext Y T
    simp only [Functor.mem_inducedTopology_iff_of_isCoverDense,
      GrothendieckTopology.mem_over_iff]
    change (Sieve.functorPushforward (Over.forget U') (Sieve.functorPushforward a T)) ∈
        site.siteTopology (AsSmall.down.obj Y.left) ↔
      (Sieve.functorPushforward (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ _)
        (Sieve.functorPushforward (Over.forget U) T)) ∈
        site.siteTopology (AsSmall.down.obj Y.left)
    rw [← Sieve.functorPushforward_comp (F := a) (G := Over.forget U')]
    rw [← Sieve.functorPushforward_comp (F := Over.forget U) (G := AsSmall.down)]
    exact Iff.rfl
  rw [hp_eq, h₂, ha_eq]

end HodgeAtoms.Stack
