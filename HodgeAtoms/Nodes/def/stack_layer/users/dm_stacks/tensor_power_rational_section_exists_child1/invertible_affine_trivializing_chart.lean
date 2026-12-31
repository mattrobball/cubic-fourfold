module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Restriction
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api

/-!
# An affine étale chart through a given point trivializing an invertible module

On a Deligne–Mumford stack, an invertible module over any sheaf of rings on the small étale site
is trivial (isomorphic to the ring itself) on some affine étale chart refining a given chart and
passing through a given point of it.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `X` be a Deligne–Mumford stack, `R` a sheaf of rings on its small étale site and `L` an
invertible `R`-module. For every object `V` of the étale site and every point `x` of `V` there is
an affine object `W` with a morphism `f : W ⟶ V`, a point of `W` over `x`, and an isomorphism of
`R|_W`-modules between `R|_W` and `L|_W`. -/
@[blueprint "invertible_affine_trivializing_chart"]
theorem exists_affine_trivializing_chart_through_point
    (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X)
    {R : Sheaf (etaleTopology X.toSchPseudofunctor) RingCat.{u + 1}}
    (L : SheafOfModules.{u + 1} R)
    [TauCeti.SheafOfModules.IsInvertible (C := AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (J := etaleTopology X.toSchPseudofunctor) L]
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (x : Points V.V.obj) :
    ∃ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (f : W ⟶ V),
      IsAffineEtaleObject W ∧
      (∃ y : Points W.V.obj, Points.map (EtaleSiteHom.φ f).hom y = x) ∧
      Nonempty (SheafOfModules.unit (R.over W) ≅ L.over W) := by
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L
  -- A chart through `x` mapping into a member of the trivializing cover.
  obtain ⟨Z, g, ⟨i, ⟨h⟩⟩, z, hz⟩ := etaleTopology_pointSurj_of_mem X hX (t.coversTop V) x
  -- An affine chart through `z` mapping into `Z`.
  obtain ⟨Z', g', ⟨Y, a, b, hY, rfl⟩, y', hy'⟩ := etaleTopology_pointSurj_of_mem X hX
    (affineEtale_coversByProperty X.toSchPseudofunctor Z) z
  refine ⟨Y, b ≫ g, hY, ⟨Points.map (EtaleSiteHom.φ a).hom y', ?_⟩, ⟨?_⟩⟩
  · rw [EtaleSiteHom.comp_φ, ObjectProperty.FullSubcategory.comp_hom, pointsMap_comp] at hy' ⊢
    rw [hy', hz]
  · exact (TauCeti.SheafOfModules.freePUnitIsoUnit (R.over Y)).symm ≪≫ t.isoOver i (b ≫ h)

end HodgeAtoms.Stack
