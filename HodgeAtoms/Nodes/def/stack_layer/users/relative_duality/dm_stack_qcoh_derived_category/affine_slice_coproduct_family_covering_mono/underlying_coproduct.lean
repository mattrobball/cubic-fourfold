module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.algspace_coproduct
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.chart_object
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono.chart_colimit

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The underlying algebraic-space cocone of a coproduct in the slice of the small étale
site is a coproduct in the category of algebraic spaces. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono_mono.underlying_coproduct"]
theorem affineSlice_coproductFamily_underlying_isColimit (X : StackInGroupoids.{u})
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (n : ℕ) (W' : Fin n → Over U)
    (W : Over U) (j : ∀ k, W' k ⟶ W) (hcol : Nonempty (IsColimit (Cofan.mk W j))) :
    Nonempty (IsColimit (Cofan.mk W.left.V (fun k => EtaleSiteHom.φ (j k).left))) := by
  obtain ⟨hw⟩ := hcol
  obtain ⟨S, inj, ⟨hS⟩⟩ :=
    affineSlice_algSpaceCoproduct_exists (fun k => (W' k).left.V)
  obtain ⟨V, leg, p, ψ, hφ, hleg⟩ :=
    affineSlice_coproductChart_of_algSpaceCoproduct X U n W' S inj hS
  obtain ⟨hv⟩ :=
    affineSlice_chartCoproduct_colimit_of_algSpaceCoproduct X U n W' S inj hS
      V leg p ψ hφ hleg
  -- Compare the given coproduct with the chart presented by S.
  let e : W ≅ Over.mk p := hw.coconePointUniqueUpToIso hv
  have he (k : Fin n) : j k ≫ e.hom = Over.homMk (leg k) (hleg k) :=
    hw.fac _ (Discrete.mk k)
  let f : W.left.V ≅ V.V :=
    { hom := EtaleSiteHom.φ e.hom.left
      inv := EtaleSiteHom.φ e.inv.left
      hom_inv_id := congrArg (fun g : W ⟶ W => EtaleSiteHom.φ g.left) e.hom_inv_id
      inv_hom_id := congrArg (fun g : Over.mk p ⟶ Over.mk p => EtaleSiteHom.φ g.left)
        e.inv_hom_id }
  have hf (k : Fin n) : EtaleSiteHom.φ (j k).left ≫ f.hom = EtaleSiteHom.φ (leg k) :=
    congrArg (fun g : W' k ⟶ Over.mk p => EtaleSiteHom.φ g.left) (he k)
  refine ⟨IsColimit.ofIsoColimit hS (Cofan.ext (f ≪≫ ψ) ?_).symm⟩
  intro k
  calc
    EtaleSiteHom.φ (j k).left ≫ (f.hom ≫ ψ.hom) =
        (EtaleSiteHom.φ (j k).left ≫ f.hom) ≫ ψ.hom := (Category.assoc _ _ _).symm
    _ = inj k := by rw [hf k, hφ k]

end HodgeAtoms.Stack
