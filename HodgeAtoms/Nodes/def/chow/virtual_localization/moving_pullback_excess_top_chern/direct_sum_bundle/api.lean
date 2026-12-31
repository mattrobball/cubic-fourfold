module

public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.vectorBundleZeroSectionOver
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import all HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack
import all HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.direct_sum_bundle.biprod_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.direct_sum_bundle.iso_zero_one
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.direct_sum_bundle.pair_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.direct_sum_bundle.section_square

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Direct-sum vector bundle geometry on a Deligne–Mumford stack `M`
over `B`: constructs `pr₁ : W → V`, `pr₂ : W → U`, `zero : V → W`, all compatibility
2-isomorphisms, and both 2-Cartesian squares `W ≃ V ×_M U` and `V ≃ M ×_U W`. -/
theorem directSumBundleGeometry {B : Scheme.{u}} (M : StackOver B)
    (hM : IsDeligneMumford M.X)
    {r₁ s : ℕ}
    (E₁ E₂ : StackFiniteLocallyFreeModule M.X)
    (V₁ : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM r₁ E₁)
    (VN : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM s E₂)
    (VS : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM (r₁ + s)
      (stackFiniteLocallyFree_biprod E₁ E₂)) :
    let V := bundleTotalSpace (W := M) hM V₁
    let U := bundleTotalSpace (W := M) hM VN
    let W := bundleTotalSpace (W := M) hM VS
    let π := bundleProj (W := M) hM V₁
    let πU := bundleProj (W := M) hM VN
    let πW := bundleProj (W := M) hM VS
    let s₀ := vectorBundleZeroSectionOver M hM E₂ VN
    ∃ (pr₁ : StackOver.Hom W V) (pr₂ : StackOver.Hom W U) (zero : StackOver.Hom V W),
      IsTwoCartesian pr₁.left pr₂.left π.left πU.left ∧
      IsTwoCartesian π.left zero.left s₀.left pr₂.left ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
        (pr₁.left.vcomp π.left) πW.left) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := W.X.toSchPseudofunctor) (G := M.X.toSchPseudofunctor))
        (pr₂.left.vcomp πU.left) πW.left) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := V.X.toSchPseudofunctor) (G := V.X.toSchPseudofunctor))
        (zero.left.vcomp pr₁.left) (𝟙 V.X.toSchPseudofunctor)) ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := V.X.toSchPseudofunctor) (G := U.X.toSchPseudofunctor))
        (zero.left.vcomp pr₂.left) (π.left.vcomp VN.zero)) := by
  intro V U W π πU πW s₀
  let p := biprodSectionFst E₁ E₂
  let q := biprodSectionSnd E₁ E₂
  let i := biprodSectionInl E₁ E₂
  let pr₁ : StackOver.Hom W V := StackOver.Hom.mk' (totalStackPresheafMap p) (fun _ _ => rfl)
  let pr₂ : StackOver.Hom W U := StackOver.Hom.mk' (totalStackPresheafMap q) (fun _ _ => rfl)
  let zero : StackOver.Hom V W := StackOver.Hom.mk' (totalStackPresheafMap i) (fun _ _ => rfl)
  have h₁ : IsTwoCartesian pr₁.left pr₂.left π.left πU.left :=
    totalStackPresheafMap_pair_square p q
      (fun y _ _ => biprodSection_ext E₁ E₂ y)
      (fun y a d => ⟨_, biprodSection_pair_fst E₁ E₂ y a d, biprodSection_pair_snd E₁ E₂ y a d⟩)
      M.X.isGroupoid V.X.isGroupoid U.X.isGroupoid
  let G := (bundleSectionSheaf M.X E₂).obj
  have h₂ : IsTwoCartesian π.left zero.left s₀.left pr₂.left := by
    refine totalStackPresheafMap_section_square p q i
      (fun y => (0 : G.obj (op y)))
      (fun f => (map_zero (G.map ((Pseudofunctor.CoGrothendieck.map
        (𝟙 M.X.toSchPseudofunctor)).map f).op).hom).symm)
      (fun y _ _ => biprodSection_ext E₁ E₂ y) ?_ ?_
      M.X.isGroupoid U.X.isGroupoid W.X.isGroupoid
    · intro y a
      unfold i
      rw [biprodSectionInl_app_apply]
      exact biprodSection_fst_inl E₁ E₂ y a
    · intro y a
      unfold i
      rw [biprodSectionInl_app_apply]
      exact biprodSection_snd_inl E₁ E₂ y a
  refine ⟨pr₁, pr₂, zero, h₁, h₂, ⟨eqToIso ?_⟩, ⟨eqToIso ?_⟩,
    directSumIsoZeroOne E₁ E₂, ⟨h₂.twoCell.some.symm⟩⟩
  · exact totalStackPresheafLift_proj πW.left _
      (fun y => p.app (op ⟨y.base, y.fiber.base⟩) y.fiber.fiber.down.as)
      (fun f => totalStackPresheafMap_natural p f)
  · exact totalStackPresheafLift_proj πW.left _
      (fun y => q.app (op ⟨y.base, y.fiber.base⟩) y.fiber.fiber.down.as)
      (fun f => totalStackPresheafMap_natural q f)

end HodgeAtoms.Stack
