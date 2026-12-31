module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_conormal_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_section
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_frame_values
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.identity_restriction
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_chart_identity_pair
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

/-- The diagonal pair postcomposed with an étale arrow carries the inverse
of the chart cell, with the identity unitor on the source. -/
theorem coneSpecialization_restrictionPair {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {U V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (k : U ⟶ V) :
    ((sectionPairFunctor (𝟙 X.toSchPseudofunctor) hX hX).map k).hom.app (op U)
      (dmEtaleDiagPair hX U) =
    (⟨k.φ, k.iso.symm ≪≫ (Pseudofunctor.StrongTrans.rightUnitor U.v).symm⟩ :
      (sectionPairPresheaf (𝟙 X.toSchPseudofunctor) V hX hX).obj (op U)) := by
  apply sectionPair_ext_app _ hX hX V U
  · rw [sectionPairFunctor_map_fst,dmEtaleDiagPair_fst,Category.id_comp]
  intro T x
  let y : (ofAlgSpace U.V).toSchPseudofunctor.obj T := ULift.up (Discrete.mk x)
  refine HEq.trans (heq_of_eq (sectionPairFunctor_map_snd_hom_app
    (𝟙 X.toSchPseudofunctor) hX hX k U (dmEtaleDiagPair hX U) T y)) ?_
  erw [dmEtaleDiagPair_snd_app]
  have hh (a : U.V ⟶ U.V) (h : a = 𝟙 U.V) :
      HEq ((EtaleSiteHom.α k T.as (a.hom.app T.as x)).inv ≫
        eqToHom (congrArg (fun m : U.V ⟶ U.V =>
          ((Pseudofunctor.StrongTrans.vcomp (ofPresheafHom m.hom) U.v).app T).toFunctor.obj y) h))
        ((EtaleSiteHom.α k T.as x).inv ≫ 𝟙 _) := by
    subst a
    exact HEq.rfl
  refine HEq.trans (hh _ (dmEtaleDiagPair_fst hX U)) ?_
  change HEq (((Pseudofunctor.StrongTrans.isoApp k.iso T).inv.toNatTrans.app y) ≫ 𝟙 _) _
  rw [Pseudofunctor.StrongTrans.isoApp_inv]
  exact HEq.rfl
end HodgeAtoms.Stack
