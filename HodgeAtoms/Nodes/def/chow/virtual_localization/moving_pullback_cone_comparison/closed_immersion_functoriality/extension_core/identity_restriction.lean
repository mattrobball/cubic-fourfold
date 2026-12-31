module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.moduleDirectImageIdIso.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.identity_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.dm_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))


open CategoryTheory.Sheaf

private theorem coneSpecialization_identityUnitUnderlying.{u}
    {C : Type (u+1)} [Category.{u+1} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {R : Sheaf J CommRingCat.{u+1}} {f : RingedToposMorphism R R}
    (e : RingedToposMorphism.Iso f (RingedToposMorphism.id R))
    (M : SheafOfModules.{u+1} (ringCatSheaf R)) :
    let N := (modulePullback R R f).obj M
    (modulePullbackTwoIso.{u+1} e ≪≫ modulePullbackIdIso R).inv.app M =
      (modulePullbackDirectImageAdjunction R R f).unit.app M ≫
        (moduleDirectImageTwoIso e).inv.app N ≫ (moduleDirectImageIdIso R).hom.app N := by
  intro N
  have h := modulePullback_identity_mate e (𝟙 N)
  erw [Category.comp_id,Adjunction.homEquiv_apply,CategoryTheory.Functor.map_id,Category.comp_id] at h
  exact h

private theorem coneSpecialization_identityEval {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {M N : Mod(X.toSchPseudofunctor)}
    (u : M ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism
      (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX)).obj N)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (x : M.val.obj (op U)) :
    let flat := SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{1})
    ((etaleRingedToposIdentityIso X hX).toGeometricIso.beta.hom.app (flat.obj N)).hom.app
      (op U) (u.val.app (op U) x) =
      etaleEvalPub (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX u U U (dmEtaleDiagPair hX U) x := by
  intro flat
  rw [etaleEvalPub_apply]
  exact dmEtaleIdIso_beta_hom_eval hX (flat.obj N) U (u.val.app (op U) x)

private theorem coneSpecialization_diagRestriction {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {M N : Mod(X.toSchPseudofunctor)}
    (u : M ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism
      (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX)).obj N)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (x : M.val.obj (op U)) :
    (u ≫ (moduleDirectImageTwoIso (etaleRingedToposIdentityIso X hX)).inv.app N ≫
      (moduleDirectImageIdIso (structureSheafCommRing X.toSchPseudofunctor)).hom.app N).val.app
      (op U) x =
      etaleEvalPub (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX u U U (dmEtaleDiagPair hX U) x := by
  exact (moduleDirectImageIdIso_hom_app_apply _ N (op U) _).trans
    ((sheafMod_directImageTwoIso_inv_app_pub (etaleRingedToposIdentityIso X hX) N (op U)
      (u.val.app (op U) x)).trans (coneSpecialization_identityEval hX u U x))

private theorem coneSpecialization_idValue {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {M N : Mod(X.toSchPseudofunctor)}
    (u : M ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism
      (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX)).obj N)
    (a : M ⟶ N)
    (ha : a = u ≫ (moduleDirectImageTwoIso (etaleRingedToposIdentityIso X hX)).inv.app N ≫
      (moduleDirectImageIdIso (structureSheafCommRing X.toSchPseudofunctor)).hom.app N)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (x : M.val.obj (op U)) :
    a.val.app (op U) x =
      etaleEvalPub (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX u U U (dmEtaleDiagPair hX U) x := by
  subst a
  exact coneSpecialization_diagRestriction hX u U x

/-- The inverse module comparison for identity pullback restricts a section
along the given étale arrow. -/
theorem coneSpecialization_identityRestriction {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (M : Mod(X.toSchPseudofunctor)) {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (k : U ⟶ V) (x : M.val.obj (op V)) :
    let e := modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso X hX) ≪≫
      modulePullbackIdIso (structureSheafCommRing X.toSchPseudofunctor)
    (e.inv.app M).val.app (op U) (M.val.map k.op x) =
      etaleSectionPullbackPub (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX M V U
        (((sectionPairFunctor (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX).map k).hom.app (op U)
          (dmEtaleDiagPair hX U)) x := by
  intro e
  refine Eq.trans ?_ (etaleSectionPullbackPub_map_chart (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX M k U (dmEtaleDiagPair hX U) x)
  refine Eq.trans ?_ (etaleSectionPullback_apply (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    hX hX M U U (dmEtaleDiagPair hX U) (M.val.map k.op x)).symm
  have ha := coneSpecialization_identityUnitUnderlying (etaleRingedToposIdentityIso X hX) M
  dsimp only at ha
  have hh := coneSpecialization_idValue hX (M := M) (N :=
    (modulePullback.{1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX)).obj M)
    _ _ ha
  exact hh U (M.val.map k.op x)
end HodgeAtoms.Stack
