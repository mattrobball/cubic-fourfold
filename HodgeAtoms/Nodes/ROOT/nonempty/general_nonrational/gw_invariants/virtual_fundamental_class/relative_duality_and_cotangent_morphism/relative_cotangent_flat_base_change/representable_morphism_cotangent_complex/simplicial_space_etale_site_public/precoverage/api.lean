module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v w

namespace SimplicialSpaceEtaleSite

/-- Membership in the simplicial-space étale precoverage, unfolded: a presieve
covers when its arrows induce isomorphisms on indexing objects and étale maps of
algebraic spaces, and every point of the target source space is hit along a
covering arrow. -/
theorem precoverage_mem_iff {C : Type v} [Category.{w} C] (X : Cᵒᵖ ⥤ AlgSpace.{u})
    (P : MorphismProperty AlgSpace.{u} := @IsEtaleSpaceHom)
    (U : SimplicialSpaceEtaleSite X P) (R : Presieve U) :
    R ∈ (SimplicialSpaceEtaleSite.precoverage X P) U ↔
      (∀ ⦃W : SimplicialSpaceEtaleSite X P⦄ (f : W ⟶ U), R f →
        IsIso f.hom.right ∧ IsEtaleSpaceHom ((source (P := P)).map f)) ∧
      ∀ x : Points ((source (P := P)).obj U).obj, ∃ (W : SimplicialSpaceEtaleSite X P)
        (f : W ⟶ U), R f ∧
        ∃ y : Points ((source (P := P)).obj W).obj,
          Points.map ((source (P := P)).map f).hom y = x := by
  unfold SimplicialSpaceEtaleSite.precoverage
  rfl

end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack
