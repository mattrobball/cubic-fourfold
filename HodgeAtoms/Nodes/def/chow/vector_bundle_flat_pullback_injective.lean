module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_flat
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_kernel_top_chern
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.top_chern_projection
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback along a vector bundle total space is injective on the quotient
presentation of rational Chow groups. -/
@[blueprint "vector_bundle_flat_pullback_injective"]
theorem vectorBundleFlatPullbackInjective
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
    let π : StackOver.Hom V X := Over.homMk bundle.proj rfl
    ∀ (hV : IsDeligneMumford V.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack V ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack V)
      (hf : IsFlatMorphismDMStacks π.left) (hr : IsPureRelativeDimensionDMStacks π.left r)
      (d : ℤ),
        Function.Injective (FlatPullback K hV hX π hf r hr d) := by
  intro V π hV hf hr d
  have hE := bundle.rank_eq
  -- the projective completion, the chart embedding and the top Chern data
  let P : StackOver (Spec (CommRingCat.of K)) := (projectiveCompletionProjPair X hX.1 E hE).1
  let q : StackOver.Hom P X := (projectiveCompletionProjPair X hX.1 E hE).2
  let j : StackOver.Hom V P :=
    CategoryStruct.comp
      (X := StackOver.toOver V)
      (Y := StackOver.toOver (projectiveCompletionAffineChart X hX.1 E hE))
      (Z := StackOver.toOver P)
      (projectiveCompletionGraphMap X hX.1 E hE bundle)
      (projectiveCompletionAffineChartIncl X hX.1 E hE)
  have hP : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P :=
    ⟨stackProjectiveBundle_isDeligneMumford hX.1 _ _,
      HodgeAtoms.stackProjectiveBundle_isSeparated hX.1 hX.2.1 _ _,
      stackProjectiveBundle_isFiniteType hX.1 hX.2.2 _ _⟩
  have hqFlat : IsFlatMorphismDMStacks q.left := stackProjectiveBundle_isFlat hX.1 _ _
  have hqRel : IsPureRelativeDimensionDMStacks q.left r :=
    stackProjectiveBundle_isPureRelativeDimension hX.1 _ (by omega) _
  obtain ⟨hj, hj0⟩ := projectiveCompletionChart_flat X hX.1 r E bundle
  obtain ⟨hjq, hjqd, hcomp⟩ :=
    rationalChowFlatPullback_comp_zero hV hP hX j q hj hqFlat r hj0 hqRel
  -- the composite `q ∘ j` is `π`
  have hqj : (Over.homMk (j.left ≫ q.left)
      (by rw [Category.assoc, Over.w q, Over.w j]) : StackOver.Hom V X) = π := by
    have h := projectiveCompletionGraphMap_over_X X hX.1 E hE bundle
    apply Over.OverMorphism.ext
    have h' := congrArg CommaMorphism.left h
    simpa [j] using h'
  have congrPB : ∀ (f g : StackOver.Hom V X) (_ : f = g) (hf₁ : IsFlatMorphismDMStacks f.left)
      (hr₁ : IsPureRelativeDimensionDMStacks f.left r) (hf₂ : IsFlatMorphismDMStacks g.left)
      (hr₂ : IsPureRelativeDimensionDMStacks g.left r) (α : rationalChowGroup X.X d),
      rationalChowFlatPullback hV hX f hf₁ r hr₁ d α =
        rationalChowFlatPullback hV hX g hf₂ r hr₂ d α := by
    intro f g e _ _ _ _ α
    subst e
    rfl
  have reindex_eq_zero : ∀ {a b : ℤ} (e : a = b) (x : rationalChowGroup V.X a),
      rationalChowReindex (X := V.X) e x = 0 → x = 0 := by
    intro a b e x hx
    subst e
    exact hx
  have castZero : ∀ {a b : ℤ} (e : a = b),
      cast (congrArg (rationalChowGroup P.X) e) (0 : rationalChowGroup P.X a) = 0 := by
    intro a b e
    subst e
    rfl
  -- the kernel of `π^*` on rational Chow groups is zero
  have hker : ∀ α : rationalChowGroup X.X d,
      rationalChowFlatPullback hV hX π hf r hr d α = 0 → α = 0 := by
    intro α hα
    have h1 : rationalChowFlatPullback hV hP j hj 0 hj0 (d + (r : ℤ))
        (rationalChowFlatPullback hP hX q hqFlat r hqRel d α) = 0 := by
      apply reindex_eq_zero (Int.add_zero (d + (r : ℤ)))
      rw [← hcomp d α]
      exact (congrPB _ _ hqj _ _ hf hr α).trans hα
    have h2 := projectiveCompletionChartKernel_topChern X hX r E bundle hV hj hj0
      (d + (r : ℤ)) _ h1
    have h3 := topChernProjection X hX r E hE d α
    refine h3.symm.trans ?_
    rw [h2, castZero (add_sub_cancel_right d (r : ℤ)), map_zero]
  -- transport to the quotient presentation
  intro a b hab
  let eX := (rationalChowQuotientComparison X hX d).exists.choose
  have hinj : Function.Injective (rationalChowFlatPullback hV hX π hf r hr d) :=
    (injective_iff_map_eq_zero _).mpr hker
  have key : rationalChowFlatPullback hV hX π hf r hr d (eX a) =
      rationalChowFlatPullback hV hX π hf r hr d (eX b) := by
    show (rationalChowQuotientComparison V hV (d + (r : ℤ))).exists.choose
        (FlatPullback K hV hX π hf r hr d (eX.symm (eX a))) =
      (rationalChowQuotientComparison V hV (d + (r : ℤ))).exists.choose
        (FlatPullback K hV hX π hf r hr d (eX.symm (eX b)))
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hab]
  exact eX.injective (hinj key)

end HodgeAtoms.Stack
