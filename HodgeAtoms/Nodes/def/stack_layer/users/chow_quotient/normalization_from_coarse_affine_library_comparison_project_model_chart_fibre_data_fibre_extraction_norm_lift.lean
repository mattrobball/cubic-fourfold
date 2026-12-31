module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import StacksFrontier.CategoryTheory.TwoFibreProduct.Fibres
import StacksFrontier.Deformation.ArtinCriteria.RimSchlessingerEquivalenceOver
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- An isomorphism `σ` of the site object of `U` lifts through the normalization projection: by the universal property of normalization (dominant maps from the normal scheme `U^ν`), the composite of the normalization with `σ` factors through the normalization, uniquely, and the factor is an isomorphism. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.fibre_data_fibre_extraction_norm_lift"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_fibre_data_fibre_extraction_norm_lift
    (K : Type u) [Field K]
    (U : Scheme.{u}) (bU : U ⟶ Spec (CommRingCat.of K))
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K))) (hBU : B.Contains U)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (σ : Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU ⟶ Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (hσ : IsIso σ) :
    ∃ τ : Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin ⟶
        Stacks.AlgebraicGeometry.Space.normSpace B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin,
      IsIso τ ∧
      τ ≫ Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin =
        Stacks.AlgebraicGeometry.Space.normSpaceProj B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin ≫ σ := by
  have hgen : ∀ (k : Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU ⟶ Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU), IsIso k →
      ∀ η : genericPoints ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)),
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map k η.val ∈
          genericPoints ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).obj (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU)) := by
    intro k hk η
    haveI := hk
    exact Stacks.AlgebraicGeometry.mem_genericPoints_of_iso
      (asIso ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B _ hS).map k)) η.property
  haveI := hσ
  refine ⟨Stacks.AlgebraicGeometry.Space.normSpaceMap B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin σ (hgen σ hσ), ?_,
    Stacks.AlgebraicGeometry.Space.normSpaceMap_comp_normSpaceProj B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin σ (hgen σ hσ)⟩
  refine ⟨⟨Stacks.AlgebraicGeometry.Space.normSpaceMap B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin (inv σ)
    (hgen _ (by infer_instance)), ?_, ?_⟩⟩
  · calc Stacks.AlgebraicGeometry.Space.normSpaceMap B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin σ (hgen σ hσ) ≫
          Stacks.AlgebraicGeometry.Space.normSpaceMap B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin (inv σ)
            (hgen _ (by infer_instance))
        = Stacks.AlgebraicGeometry.Space.normSpaceMap B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin (σ ≫ inv σ)
            (hgen _ (by infer_instance)) :=
          (Stacks.AlgebraicGeometry.Space.normSpaceMap_comp B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₃ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin hUfin (inv σ) σ
            _ _ _).symm
      _ = Stacks.AlgebraicGeometry.Space.normSpaceMap B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin (𝟙 _)
            (hgen _ (by infer_instance)) :=
          Stacks.AlgebraicGeometry.Space.normSpaceMap_congr B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin _ _ _ _
            (IsIso.hom_inv_id σ)
      _ = 𝟙 _ := Stacks.AlgebraicGeometry.Space.normSpaceMap_id B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin _
  · calc Stacks.AlgebraicGeometry.Space.normSpaceMap B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin (inv σ)
          (hgen _ (by infer_instance)) ≫
          Stacks.AlgebraicGeometry.Space.normSpaceMap B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin σ (hgen σ hσ)
        = Stacks.AlgebraicGeometry.Space.normSpaceMap B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin (inv σ ≫ σ)
            (hgen _ (by infer_instance)) :=
          (Stacks.AlgebraicGeometry.Space.normSpaceMap_comp B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₃ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin hUfin σ (inv σ)
            _ _ _).symm
      _ = Stacks.AlgebraicGeometry.Space.normSpaceMap B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin (𝟙 _)
            (hgen _ (by infer_instance)) :=
          Stacks.AlgebraicGeometry.Space.normSpaceMap_congr B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) (U₂ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin hUfin _ _ _ _
            (IsIso.inv_hom_id σ)
      _ = 𝟙 _ := Stacks.AlgebraicGeometry.Space.normSpaceMap_id B _ hS (U₁ := Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) hUfin _

end HodgeAtoms.Stack.IntegralSubstack
