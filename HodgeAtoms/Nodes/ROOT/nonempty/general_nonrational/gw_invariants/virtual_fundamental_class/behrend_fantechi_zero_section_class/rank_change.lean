module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.coneChartZeroSectionClass
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class.no_dim
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.cone_chart_api.api
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.refinement_classes
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Pullback of the zero-section class along a flat square with balanced relative
dimensions. Neither the ranks of the two bundles nor the dimensions of the components
of the closed substack need to agree. -/
theorem rationalChowFlatPullback_coneChartZeroSectionClass_of_rank_balance
    {K : Type} [Field K] {X X' : StackOver (Spec (CommRingCat.of K))} {r r' s t : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hX' : IsSeparatedDMFiniteType X')
    (g : StackOver.Hom X' X)
    (flat : IsFlatMorphismDMStacks g.left) (pure : IsPureRelativeDimensionDMStacks g.left s)
    (M : StackFiniteLocallyFreeModule X.X) (M' : StackFiniteLocallyFreeModule X'.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r M)
    (V' : AlgebraicVectorBundleTotalSpaceZeroSection X'.X hX'.1 r' M')
    (hV : IsSeparatedDMFiniteType
      (⟨V.total, V.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))))
    (hV' : IsSeparatedDMFiniteType
      (⟨V'.total, V'.proj.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K))))
    (hf : IsFlatMorphismDMStacks (Over.homMk V.proj rfl : StackOver.Hom
      (⟨V.total, V.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))) X).left)
    (hr : IsPureRelativeDimensionDMStacks (Over.homMk V.proj rfl : StackOver.Hom
      (⟨V.total, V.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))) X).left r)
    (hf' : IsFlatMorphismDMStacks (Over.homMk V'.proj rfl : StackOver.Hom
      (⟨V'.total, V'.proj.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K))) X').left)
    (hr' : IsPureRelativeDimensionDMStacks (Over.homMk V'.proj rfl : StackOver.Hom
      (⟨V'.total, V'.proj.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K))) X').left r')
    (gV : StackOver.Hom
      (⟨V'.total, V'.proj.vcomp X'.toBase⟩ : StackOver (Spec (CommRingCat.of K)))
      (⟨V.total, V.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))))
    (eV : (gV.left ≫ V.proj : V'.total.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
      V'.proj ≫ g.left)
    (hgV : IsFlatMorphismDMStacks gV.left) (hgVs : IsPureRelativeDimensionDMStacks gV.left t)
    (C : ClosedSubstack V.total) (v v' : ℤ) (hv : v + (s : ℤ) = v')
    (balance : s + r' = r + t) :
    rationalChowReindex (X := X'.X) hv
      (rationalChowFlatPullback hX' hX g flat s pure v
        (coneChartZeroSectionClass X hX r M V hV hf hr C v)) =
      coneChartZeroSectionClass X' hX' r' M' V' hV' hf' hr' (C.inverseImage gV.left) v' := by
  subst hv
  let VO : StackOver (Spec (CommRingCat.of K)) := ⟨V.total, V.proj.vcomp X.toBase⟩
  let VO' : StackOver (Spec (CommRingCat.of K)) := ⟨V'.total, V'.proj.vcomp X'.toBase⟩
  let π : StackOver.Hom VO X := Over.homMk V.proj rfl
  let π' : StackOver.Hom VO' X' := Over.homMk V'.proj rfl
  have hReindexComp : ∀ {Z : StackInGroupoids.{0}} {k₁ k₂ k₃ : ℤ}
      (h₁₂ : k₁ = k₂) (h₂₃ : k₂ = k₃) (z : rationalChowGroup Z k₁),
      rationalChowReindex (X := Z) h₂₃ (rationalChowReindex (X := Z) h₁₂ z) =
        rationalChowReindex (X := Z) (h₁₂.trans h₂₃) z := by
    intro Z k₁ k₂ k₃ h₁₂ h₂₃ z
    subst h₁₂; subst h₂₃; rfl
  -- pulling the zero-section class back to the bundle gives the fundamental class of the cone
  have hPullV : rationalChowFlatPullback hV hX π hf r hr v
      (coneChartZeroSectionClass X hX r M V hV hf hr C v) =
        closedSubstackFundamentalChowClass VO hV C (v + (r : ℤ)) := by
    rw [coneChartZeroSectionClass_eq]
    rw [rationalChowZeroSectionGysin_def (X := X) (hX := hX) (r := r) (E := M) (bundle := V)
      (hV := hV) (hf := hf) (hr := hr) (d := v)]
    exact (LinearEquiv.ofBijective (rationalChowFlatPullback hV hX π hf r hr v)
      (rationalChowVectorBundleHomotopy X hX r M V hV hf hr v)).apply_symm_apply _
  have hPullV' : rationalChowFlatPullback hV' hX' π' hf' r' hr' (v + (s : ℤ))
      (coneChartZeroSectionClass X' hX' r' M' V' hV' hf' hr' (C.inverseImage gV.left)
        (v + (s : ℤ))) =
        closedSubstackFundamentalChowClass VO' hV' (C.inverseImage gV.left)
          ((v + (s : ℤ)) + (r' : ℤ)) := by
    rw [coneChartZeroSectionClass_eq]
    rw [rationalChowZeroSectionGysin_def (X := X') (hX := hX') (r := r') (E := M') (bundle := V')
      (hV := hV') (hf := hf') (hr := hr') (d := v + (s : ℤ))]
    exact (LinearEquiv.ofBijective
      (rationalChowFlatPullback hV' hX' π' hf' r' hr' (v + (s : ℤ)))
      (rationalChowVectorBundleHomotopy X' hX' r' M' V' hV' hf' hr'
        (v + (s : ℤ)))).apply_symm_apply _
  change rationalChowFlatPullback hX' hX g flat s pure v _ = _
  -- it is enough to compare after pulling back to `V'`
  apply (rationalChowVectorBundleHomotopy X' hX' r' M' V' hV' hf' hr' (v + (s : ℤ))).1
  refine Eq.trans ?_ hPullV'.symm
  generalize coneChartZeroSectionClass X hX r M V hV hf hr C v = c at hPullV ⊢
  obtain ⟨hFlat₁, hDim₁, hComp₁⟩ :=
    rationalChowFlatPullback_comp hV' hX' hX π' g hf' flat r' s hr' pure v
  obtain ⟨hFlat₂, hDim₂, hComp₂⟩ :=
    rationalChowFlatPullback_comp hV' hV hX gV π hgV hf t r hgVs hr v
  let a₁ : StackOver.Hom VO' X :=
    Over.homMk (π'.left ≫ g.left) (by rw [Category.assoc, Over.w g, Over.w π'])
  let a₂ : StackOver.Hom VO' X :=
    Over.homMk (gV.left ≫ π.left) (by rw [Category.assoc, Over.w π]; exact Over.w gV)
  have hTransport : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
      (hD₁ : IsPureRelativeDimensionDMStacks a₁.left m₁)
      (hD₂ : IsPureRelativeDimensionDMStacks a₂.left m₂) (z : rationalChowGroup X.X v),
      rationalChowReindex (X := VO'.X) (show v + (m₁ : ℤ) = v + (m₂ : ℤ) by omega)
        (rationalChowFlatPullback hV' hX a₁ hFlat₁ m₁ hD₁ v z) =
      rationalChowFlatPullback hV' hX a₂ hFlat₂ m₂ hD₂ v z := by
    intro m₁ m₂ hm hD₁ hD₂ z
    subst hm
    exact congrFun (congrArg DFunLike.coe
      (dmFlatPullbackIsoInvariance hV' hX a₁ a₂ eV.symm hFlat₁ hFlat₂ m₁ hD₁ hD₂ v)) z
  have hTwo : rationalChowFlatPullback hV' hX' π' hf' r' hr' (v + (s : ℤ))
        (rationalChowFlatPullback hX' hX g flat s pure v c) =
      rationalChowReindex (X := VO'.X)
        (show (v + (r : ℤ)) + (t : ℤ) = (v + (s : ℤ)) + (r' : ℤ) by omega)
        (rationalChowFlatPullback hV' hV gV hgV t hgVs (v + (r : ℤ))
          (rationalChowFlatPullback hV hX π hf r hr v c)) := by
    rw [← hComp₁ c, ← hComp₂ c, hReindexComp, ← hTransport balance hDim₁ hDim₂ c,
      hReindexComp]
  refine hTwo.trans ?_
  rw [hPullV]
  have hfund := dmFlatPullbackClosedFundamentalClassWithoutDim (X := VO') (Y := VO)
    hV' hV gV hgV t hgVs C (v + (r : ℤ))
  refine (congrArg (rationalChowReindex (X := VO'.X)
    (show v + (r : ℤ) + (t : ℤ) = v + (s : ℤ) + (r' : ℤ) by omega)) hfund).trans ?_
  exact closedSubstackFundamentalChowClass_reindex hV' (C.inverseImage gV.left) _

end HodgeAtoms.Stack
