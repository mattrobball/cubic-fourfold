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

/-- Every finite family of objects of the slice `X_et/U` of the small étale site of a stack
in groupoids over schemes has a coproduct in the slice. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_coproduct_family_covering_mono_exists"]
theorem affineSlice_coproductFamily_exists (X : StackInGroupoids.{u})
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (n : ℕ) (W' : Fin n → Over U) :
    ∃ (W : Over U) (j : ∀ k, W' k ⟶ W), Nonempty (IsColimit (Cofan.mk W j)) := by
  obtain ⟨S, inj, ⟨hScol⟩⟩ :=
    affineSlice_algSpaceCoproduct_exists (fun k => (W' k).left.V)
  obtain ⟨Vchart, leg, hV, ψ, hφ, hleg⟩ :=
    affineSlice_coproductChart_of_algSpaceCoproduct X U n W' S inj hScol
  exact ⟨Over.mk hV, fun k => Over.homMk (leg k) (hleg k),
    affineSlice_chartCoproduct_colimit_of_algSpaceCoproduct X U n W' S inj hScol
      Vchart leg hV ψ hφ hleg⟩

end HodgeAtoms.Stack
