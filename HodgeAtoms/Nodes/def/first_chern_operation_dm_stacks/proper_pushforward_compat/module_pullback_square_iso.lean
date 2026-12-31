module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.CategoryTheory.Limits.Shapes.Countable

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pseudofunctoriality of ringed-topos module pullback along the induced étale
ringed-topos morphisms on a 2-commutative square of Deligne–Mumford stacks:
for `f ≫ iV ≅ iW ≫ p`, ringed-topos module pullback along the induced morphism
of `iV` then that of `f` is isomorphic to module pullback along the induced
morphism of `p` then that of `iW` as functors on sheaves of modules. -/
@[blueprint "module_pullback_square_iso"]
theorem modulePullback_square_iso
    {X Y W V : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hW : IsDeligneMumford W) (hV : IsDeligneMumford V)
    (p : StackInGroupoids.Hom X Y)
    (iW : StackInGroupoids.Hom W X)
    (iV : StackInGroupoids.Hom V Y)
    (f : StackInGroupoids.Hom W V)
    (α : (show W.toSchPseudofunctor ⟶ V.toSchPseudofunctor from f) ≫
        (show V.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from iV) ≅
      (show W.toSchPseudofunctor ⟶ X.toSchPseudofunctor from iW) ≫
        (show X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from p)) :
    Nonempty ((Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing V.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism iV hY hV) ⋙
      Sheaf.modulePullback (structureSheafCommRing V.toSchPseudofunctor)
        (structureSheafCommRing W.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism f hV hW)) ≅
      (Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism p hY hX) ⋙
      Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing W.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism iW hX hW))) := by
  refine ⟨?_⟩
  exact
    (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso iV f hY hV hW) ≪≫
        Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism iV hY hV)
          (inducedEtaleRingedToposMorphism f hV hW)).symm ≪≫
      Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hY hW α) ≪≫
      (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso p iW hY hX hW) ≪≫
        Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism p hY hX)
          (inducedEtaleRingedToposMorphism iW hX hW))

end HodgeAtoms.Stack
