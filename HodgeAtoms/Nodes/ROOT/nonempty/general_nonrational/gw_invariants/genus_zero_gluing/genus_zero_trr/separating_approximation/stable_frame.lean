module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.fine_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.fine_degree
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)

set_option quotPrecheck false in
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension in
private theorem fineFrames_sliceExtension {F : LocallyDiscrete (Over S₀)ᵒᵖ ⥤ᵖ Cat.{0, 1}} {r : ℕ}
    (h : HasFineFrames (Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S₀) r) :
    HasFineFrames (Pseudofunctor.CoGrothendieck.forget (sliceExtension F)) r := by
  let c := sliceExtensionTotalComparison F
  haveI : c.IsEquivalence := sliceExtensionTotalComparison_isEquivalence F
  have hs : Function.Surjective c.obj := fun x => ⟨⟨x.base.left, ⟨x, rfl⟩⟩, rfl⟩
  have e : Pseudofunctor.CoGrothendieck.forget (sliceExtension F) =
      c ⋙ Pseudofunctor.CoGrothendieck.forget F ⋙ Over.forget S₀ := by
    refine CategoryTheory.Functor.ext (fun x => x.fiber.2.symm) ?_
    intro x y f
    exact (HodgeAtoms.sliceExtensionTotalComparison_map_base_left F f).symm
  rw [e]
  exact HasFineFrames.precomp h c hs

/-- The stack of stable maps has a vector bundle of positive rank whose frames form a scheme. -/
theorem exists_frameScheme_stableMaps (Y : SmoothProjectiveComplexVariety) (k : ℕ) (β : H₂(Y)) :
    ∃ (E : StackFiniteLocallyFreeModule M(Y,k,β).X) (r : ℕ) (_ : 0 < r)
      (_ : ∀ (x : Pseudofunctor.CoGrothendieck M(Y,k,β).X.toSchPseudofunctor) (t : x.base), (E.pullback x).rank t = r)
      (R : Over S₀) (x₀ : Pseudofunctor.CoGrothendieck M(Y,k,β).X.toSchPseudofunctor), IsFrameScheme E r R x₀ := by
  letI := degreeStableMapProperty_isClosed Y k β
  obtain ⟨r, hr, h⟩ := stableMap_fineFrames Y k β
  have hf := fineFrames_sliceExtension (F := (degreeStableMapProperty Y k β).fullsubcategory) h
  obtain ⟨E, rk, R, x, hx⟩ := frameScheme_of_fineFrames (B := M(Y,k,β)) hf
  exact ⟨E, r, hr, rk, R, x, hx⟩

end HodgeAtoms.Stack
