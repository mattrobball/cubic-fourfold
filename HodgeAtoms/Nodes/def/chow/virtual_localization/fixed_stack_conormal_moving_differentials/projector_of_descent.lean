module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api

/-!
# The weight projector of a linearization given on the projection

For the trivial action the action map is the projection. A linearization can then be given as an
automorphism of the pullback along the projection, and the weight projector is computed from it.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

/-- An isomorphism to the pullback along a map equal to `p`, followed by the comparison of the two
pullbacks, is the same isomorphism read on the pullback along `p`. -/
theorem hom_comp_dmModulePullbackCongr_of_heq {Z X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z) {p a : StackInGroupoids.Hom Z X} (h : a = p)
    (H : DifferentialStackModules X)
    (l : (dmModulePullback p hX hZ).obj H ≅ (dmModulePullback a hX hZ).obj H)
    (t : (dmModulePullback p hX hZ).obj H ≅ (dmModulePullback p hX hZ).obj H) (hl : HEq l t) :
    l.hom ≫ (dmModulePullbackCongr hX hZ h).hom.app H = t.hom := by
  subst h
  obtain rfl := eq_of_heq hl
  rw [dmModulePullbackCongr_hom_app, eqToHom_refl, Category.comp_id]

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- If a linearization for the trivial action of the split torus is the automorphism `t` of the
pullback along the projection, its weight projectors are those of `t`. -/
theorem moduleWeightProjector_of_heq (r : ℕ) {S : Scheme.{u}} (F : FppfSliceStack S)
    (hF : IsDeligneMumford (OnBase F).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct
      (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)).X)
    (hGGF : IsDeligneMumford (tripDom
      (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (OnBase F).toBase))
    (H : DifferentialStackModules (OnBase F).X)
    (hH : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) H)
    (lin : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hF
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) F) hGF hGGF H)
    (t : (dmModulePullback (groupSchemeActionProjectionPseudofunctor
        (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)) hF hGF).obj H ≅
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor
        (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)) hF hGF).obj H)
    (ht : HEq lin.lin t) (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    moduleWeightProjector r F hF H hH lin χ =
      dmModuleWeightProjectorOfProjFormula r
        (groupSchemeActionProjectionPseudofunctor
          (splitTorusOver S (ULift.{u} (Fin r))).X (OnBase F)) hF hGF
        (splitTorusProjectionFormula r (OnBase F) hF) H hH t.hom χ := by
  rw [← hom_comp_dmModulePullbackCongr_of_heq hF hGF
    (trivialDmStackGroupAction_smul_eq_proj (splitTorusOver S (ULift.{u} (Fin r))) F) H lin.lin t ht]
  exact moduleWeightProjector_def r F hF H hH lin χ

end HodgeAtoms
