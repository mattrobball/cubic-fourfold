module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.discrete_hom
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
import all HodgeAtoms.Nodes.def.stack_layer.discrete_hom
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_sheaf_public.simplicialSpaceEtaleSite_degreeInclusion

public section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}

/-- Degree inclusion records the chosen degree. -/
theorem degreeInclusion_obj_degree (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    ((degreeInclusion Y n).obj W).obj.right = n := by
  rfl

/-- Degree inclusion preserves the underlying space of an étale chart. -/
theorem degreeInclusion_obj_space (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    ((degreeInclusion Y n).obj W).obj.left = W.V := by
  rfl

/-- The structure map chosen by degree inclusion is the underlying
presheaf map of the chart's structure transformation. -/
theorem degreeInclusion_obj_structure (n : SemiSimplexCategoryᵒᵖ)
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor) :
    ((degreeInclusion Y n).obj W).obj.hom.hom = homOfStrongTrans W.v := by
  rfl

/-- The space map of a degree-included arrow is the original chart map. -/
theorem degreeInclusion_map_presheaf (n : SemiSimplexCategoryᵒᵖ)
    {W W' : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor}
    (h : W ⟶ W') : HEq (((degreeInclusion Y n).map h).hom.left.hom)
      h.φ.hom := by
  rfl

/-- A degree-included arrow has identity index map. -/
theorem degreeInclusion_map_degree (n : SemiSimplexCategoryᵒᵖ)
    {W W' : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor}
    (h : W ⟶ W') : HEq (((degreeInclusion Y n).map h).hom.right) (𝟙 n) := by
  rfl

/-- A total chart is the inclusion of its chart at its own degree. -/
theorem degreeInclusion_obj_of_total (U : SimplicialSpaceEtaleSite Y) :
    (degreeInclusion Y U.obj.right).obj
      ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom,
        (isEtaleSpaceHom_iff _).1 U.property⟩ = U := by
  let n := U.obj.right
  let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace (Y.obj n)).toSchPseudofunctor :=
    ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom, (isEtaleSpaceHom_iff _).1 U.property⟩
  have hφeq : ((degreeInclusion Y n).obj U₀).obj.hom = U.obj.hom := by
    apply InducedCategory.hom_ext
    ext T x
    rfl
  rcases U with ⟨⟨left, right, hom⟩, prop⟩
  dsimp only [degreeInclusion, simplicialSpaceEtaleSite_degreeInclusion, n, U₀] at hφeq ⊢
  congr 1

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
