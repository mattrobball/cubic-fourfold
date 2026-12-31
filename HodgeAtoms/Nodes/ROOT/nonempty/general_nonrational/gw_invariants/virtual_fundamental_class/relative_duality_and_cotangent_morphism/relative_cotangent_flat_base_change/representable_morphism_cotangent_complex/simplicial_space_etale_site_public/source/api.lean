module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.source
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.source
public noncomputable section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite
universe u v w
/-- The source functor sends a chart morphism to its underlying algebraic-space map. -/
theorem source_map_hom {C : Type v} [Category.{w} C] {X : Cᵒᵖ ⥤ AlgSpace.{u}}
    {P : MorphismProperty AlgSpace.{u}} {U V : SimplicialSpaceEtaleSite X P} (f : U ⟶ V) :
    ((source (X := X) (P := P)).map f).hom = f.hom.left.hom := by
  rfl
end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
