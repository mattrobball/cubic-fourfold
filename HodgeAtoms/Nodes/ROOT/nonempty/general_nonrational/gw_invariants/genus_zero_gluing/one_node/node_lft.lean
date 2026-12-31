module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
theorem spaceRep_test_lft {S T : Scheme.{0}} {X Y : StackOver S}
    (p : StackOver.Hom X Y) (hx : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack X)
    (hy : IsAlgebraicStack Y.X) (t : StackInGroupoids.Hom (schemeStack T) Y.X)
    (R : SpaceRep p.left t) : HoldsViaSome @LocallyOfFiniteType R.toBase := by
  obtain ⟨U, a, ha⟩ := R.isAlgebraicSpace.exists_etaleAtlas
  let π : EtalePresentation R.space := ⟨U, a, ha⟩
  obtain ⟨et, sur⟩ := etalePresentation_representable π
  let E := R.bicategoricalEquivalence
  let v := Pseudofunctor.ofPresheafMap.{1} π.a
  let W : StackOver T := ⟨twoFibreProductStack p.left t, TauCeti.Stack.twoFiberProduct.snd p.left t⟩
  let A : SmoothAtlas W.X.toSchPseudofunctor := ⟨U, v.vcomp E.hom,
    isRepresentableWith_smooth_of_etale ((isRepresentableWith_vcomp_equivalence_hom_iff _ E v).mp et),
    (isRepresentableWith_vcomp_equivalence_hom_iff _ E v).mp sur⟩
  have hw := stackBaseChange_locallyOfFiniteType p hx hy t
  have ht : LocallyOfFiniteType (W.atlasStr A) := (finite_type_atlas_criterion W hw.1).1.mpr hw A
  refine ⟨π, ?_⟩
  have eq : W.atlasStr A = yoneda.preimage (π.a ≫ R.toBase) := by
    let x := π.a.app (op U) (𝟙 U)
    have h := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp R.bicategoricalEquivalenceToBase
      ⟨op U⟩)).app (show ULift.{1} (Discrete (R.space.obj (op U))) from ⟨⟨x⟩⟩)
    have hh : W.atlasStr A = R.toBase.app (op U) x := Discrete.eq_of_hom h.hom
    have hpre := yoneda.map_preimage (π.a ≫ R.toBase)
    exact hh.trans ((Category.id_comp _).symm.trans
      (congrArg (fun ψ : yoneda.obj U ⟶ yoneda.obj T => ψ.app (op U) (𝟙 U)) hpre)).symm
  rw [eq] at ht
  exact ht

end HodgeAtoms.Stack
