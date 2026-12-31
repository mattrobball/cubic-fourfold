module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.projection_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.module_pullback_point_value_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_retraction_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.projector_of_semiinvariant
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

theorem coneSpecialization_identityPoint {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} [J.HasSheafCompose (forget₂ CommRingCat RingCat.{1})]
    [HasSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    (R : Sheaf J CommRingCat.{1}) (g : Sheaf.RingedToposMorphism R R)
    (a : Sheaf.RingedToposMorphism.Iso g (Sheaf.RingedToposMorphism.id R)) (U : C) :
    ∃ q : (g.geometric.L.obj ((presheafToSheaf J (Type 1)).obj (yoneda.obj U))).obj.obj (op U),
      ∀ (M : SheafOfModules.{1} (ringCatSheaf R)) (x : M.val.obj (op U)),
        ((Sheaf.modulePullbackTwoIso.{1} a ≪≫ Sheaf.modulePullbackIdIso R).inv.app M).val.app (op U) x =
          modulePullbackPointValue g M q x := by
  let T := (presheafToSheaf J (Type 1)).obj (yoneda.obj U)
  let p := ((sheafificationAdjunction J (Type 1)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)
  let b := a.toGeometricIso.alpha.app T
  let q := b.inv.hom.app (op U) p
  refine ⟨q,?_⟩
  intro M x
  have hp : b.hom.hom.app (op U) q = p := congr($(b.inv_hom_id).hom.app (op U) p)
  have hi := modulePullbackIdIso_inv_pointValue R M U x
  have h := modulePullbackPointValue_twoIso_inv a M q x
  have h' := (congrArg (fun t => modulePullbackPointValue (Sheaf.RingedToposMorphism.id R) M t x) hp).trans hi.symm
  exact (congrArg (((Sheaf.modulePullbackTwoIso.{1} a).inv.app M).val.app (op U)) h'.symm).trans h

-- Use the sheafification instance of etaleSectionPullbackPub_eq_pointValue.
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
theorem coneSpecialization_idPointPair {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (f : StackInGroupoids.Hom X X)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (a : Sheaf.RingedToposMorphism.Iso (inducedEtaleRingedToposMorphism f hX hX)
      (Sheaf.RingedToposMorphism.id (structureSheafCommRing X.toSchPseudofunctor))) :
    let R := structureSheafCommRing X.toSchPseudofunctor
    ∃ v : (sectionPairPresheaf f U hX hX).obj (op U),
      ∀ (M : SheafOfModules.{1} (ringCatSheaf R)) (x : M.val.obj (op U)),
        ((Sheaf.modulePullbackTwoIso.{1} a ≪≫ Sheaf.modulePullbackIdIso R).inv.app M).val.app (op U) x =
          etaleSectionPullbackPub f hX hX M U U v x := by
  intro R
  obtain ⟨q,hq⟩ := coneSpecialization_identityPoint R (inducedEtaleRingedToposMorphism f hX hX) a U
  obtain ⟨v,hv⟩ := dmSectionPairPoint_surjective f hX hX U U q
  refine ⟨v, fun M x => (hq M x).trans ?_⟩
  exact (congrArg (fun t => modulePullbackPointValue (inducedEtaleRingedToposMorphism f hX hX)
    M t x) (hv.symm.trans (dmSectionPairPoint_eq_sectionPairs f hX hX v))).trans
      (etaleSectionPullbackPub_eq_pointValue f hX hX M U U v x).symm

end HodgeAtoms.Stack
