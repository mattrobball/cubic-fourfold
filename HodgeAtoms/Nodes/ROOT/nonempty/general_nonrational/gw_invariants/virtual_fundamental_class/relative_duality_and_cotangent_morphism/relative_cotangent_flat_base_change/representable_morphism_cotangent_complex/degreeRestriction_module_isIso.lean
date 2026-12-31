module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

universe u


namespace SimplicialSpaceEtaleSite

variable {D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}}
variable {R : Sheaf (topology D) RingCat.{u + 1}}
variable {M N : SheafOfModules.{u + 1} R}

/-- A morphism of sheaves of modules on the total étale site of `D` whose section maps at every
degree-included level object are isomorphisms is an isomorphism: every object of the total site
is a degree inclusion of its underlying level object, a morphism of sheaves of modules is an
isomorphism when its underlying presheaf morphism is, and a presheaf morphism is an isomorphism
when it is one at every object. -/
theorem isIso_of_forall_degreeInclusion_isIso_app (φ : M ⟶ N)
    (h : ∀ (n : SemiSimplexCategoryᵒᵖ)
      (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      IsIso (φ.val.app (op ((degreeInclusion D n).obj V)))) :
    IsIso φ := by
  have happ : ∀ U : (SimplicialSpaceEtaleSite D)ᵒᵖ, IsIso (φ.val.app U) := by
    intro U
    cases U with | op U =>
    let n := U.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor :=
      ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom, (isEtaleSpaceHom_iff _).1 U.property⟩
    have heq := degreeInclusion_obj_of_total U
    dsimp only [n, U₀] at heq ⊢
    rw [← heq]
    exact h n U₀
  have he : (PresheafOfModules.isoMk
      (fun U => @asIso _ _ _ _ (φ.val.app U) (happ U))
      (fun {X Y} f => by
        simp only [asIso_hom]
        exact φ.val.naturality f)).hom = φ.val := by
    ext U
    simp
  have hmain : IsIso φ.val := by
    rw [← he]
    infer_instance
  exact (isIso_iff_of_reflects_iso φ (SheafOfModules.forget R)).mp hmain

end SimplicialSpaceEtaleSite

end HodgeAtoms.Stack
