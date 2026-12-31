module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».chow.chow_proper_flat_positive_push.representable_proper_dm_morphism_lft.smooth_atlas_equiv_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack TauCeti.AlgebraicGeometry.Spaces
set_option backward.isDefEq.respectTransparency false

/-- An étale presentation of a space is smooth and surjective as a map to its stack. -/
theorem smoothAtlasOfEtalePresentation (Y : AlgSpace.{0}) (V : Scheme.{0})
    (a : yoneda.obj V ⟶ Y.obj) (ha : EtaleAtlas a) :
    let p : StackInGroupoids.Hom (schemeStack V) (ofAlgSpace Y) := ofPresheafHom a
    IsRepresentableWith (HoldsViaSome @Smooth) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p := by
  let p : StackInGroupoids.Hom (schemeStack V) (ofAlgSpace Y) := ofPresheafHom a
  have hp : homOfStrongTrans (X := yoneda.obj V) (Y := Y.obj) p = a := by
    ext b x
    rfl
  have hrep (T : Scheme.{0}) (u : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace Y)) :
      ∃ Q : SpaceRep p u, HoldsViaSome @Smooth Q.toBase ∧ HoldsViaSome @Surjective Q.toBase := by
    let g : yoneda.obj T ⟶ Y.obj := homOfStrongTrans u
    obtain ⟨W,w,k,hpb⟩ := ha.etale.1 g
    have hpb' : IsPullback k (yoneda.map w) (homOfStrongTrans (X := yoneda.obj V)
        (Y := Y.obj) p) g := by rw [hp]; exact hpb
    obtain ⟨Q, e, hQ⟩ := exists_spaceRep_toBase_eq (X := AlgSpace.ofScheme.obj V)
      (Y := Y) (m := p) (t := u) (IsAlgebraicSpace.yoneda_obj W) hpb'
    let π : EtalePresentation Q.space := ⟨W, eqToHom e.symm, EtaleAtlas.of_isIso _⟩
    have he : yoneda.preimage (π.a ≫ Q.toBase) = w := by simp [π, hQ]
    have : Etale w := ha.etale.2 g k w hpb
    refine ⟨Q, (holdsViaSome_iff_exists _).mpr ⟨π, ?_⟩, (holdsViaSome_iff_exists _).mpr ⟨π, ?_⟩⟩
    · rw [he]; infer_instance
    · rw [he]; exact ha.surjective.2 g k w hpb
  exact ⟨(isRepresentableWith_iff _).mpr
      ⟨(schemeStack V).isGroupoid, (ofAlgSpace Y).isGroupoid,
       fun T u => let ⟨Q, h, _⟩ := hrep T u; ⟨Q,h⟩⟩,
      (isRepresentableWith_iff _).mpr
      ⟨(schemeStack V).isGroupoid, (ofAlgSpace Y).isGroupoid,
       fun T u => let ⟨Q, _, h⟩ := hrep T u; ⟨Q,h⟩⟩⟩

/-- An étale presentation of a representing space supplies a smooth atlas on the
two-fibre product, with the same morphism to the test scheme. -/
theorem qrrSpaceRep_atlas (Y : AlgSpace.{0}) (P : SchPseudofunctor.{0})
    {U : Scheme.{0}} (q : Y.obj ⟶ yoneda.obj U) (r : P ⟶ Pseudofunctor.ofPresheaf.{1} (yoneda.obj U))
    (e : Bicategory.Equivalence (Pseudofunctor.ofPresheaf.{1} Y.obj) P)
    (he : e.hom ≫ r ≅ ofPresheafHom q) :
    ∃ (A : SmoothAtlas P) (a : yoneda.obj A.U ⟶ Y.obj),
      EtaleAtlas a ∧ homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj U)
        (A.map.vcomp r) = a ≫ q := by
  obtain ⟨V,a,ha⟩ := Y.2.exists_etaleAtlas
  have hmap {F G : SchemePresheaf.{0}} (m : F ⟶ G) :
      homOfStrongTrans (ofPresheafHom m) = m :=
    Pseudofunctor.eq_of_ofPresheafMap_modification
      (mapNatTransHomOfStrongTransIso (ofPresheafHom m)).hom.as
  have hp := smoothAtlasOfEtalePresentation Y V a ha
  let D : SmoothAtlas (Pseudofunctor.ofPresheaf.{1} Y.obj) :=
    ⟨V, ofPresheafHom a, hp.1, hp.2⟩
  have tr := smoothAtlas_equiv_transport e D
  let A : SmoothAtlas P := ⟨V, (ofPresheafHom a) ≫ e.hom, tr.1, tr.2⟩
  refine ⟨A, a, ha, ?_⟩
  have ec : ((ofPresheafHom a) ≫ e.hom) ≫ r ≅ (ofPresheafHom a) ≫ ofPresheafHom q :=
    (α_ (ofPresheafHom a) e.hom r) ≪≫ Bicategory.whiskerLeftIso (ofPresheafHom a) he
  have e1 : homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj U)
      (((ofPresheafHom a) ≫ e.hom) ≫ r) = homOfStrongTrans (X := yoneda.obj V) (Y := yoneda.obj U)
        ((ofPresheafHom a) ≫ ofPresheafHom q) := homOfStrongTrans_functorial.2.2 ec
  have e2 := homOfStrongTrans_functorial.2.1 (ofPresheafHom a) (ofPresheafHom q)
  rw [hmap a, hmap q] at e2
  exact e1.trans e2

/-- A proper DM map induces a locally finitely presented scheme map on an étale presentation of its base change to a noetherian affine test. -/
theorem qrrProperTestAtlas {X Z : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsSeparatedDMFiniteType X) (hZ : IsSeparatedDMFiniteType Z)
    (i : StackOver.Hom Z X) (hi : IsProperMorphismDMStacks hZ hX i)
    (U : Scheme.{0}) [IsAffine U] [IsLocallyNoetherian U]
    (t : StackInGroupoids.Hom (schemeStack U) X.X) (R : SpaceRep i.left t) :
    ∃ π : EtalePresentation R.space, LocallyOfFinitePresentation (yoneda.preimage (π.a ≫ R.toBase)) := by
  obtain ⟨A,a,ha,hh⟩ := qrrSpaceRep_atlas ⟨R.space,R.isAlgebraicSpace⟩
    (TauCeti.Stack.twoFiberProduct.{1,0} i.left t) R.toBase
    (TauCeti.Stack.twoFiberProduct.snd.{1,0} i.left t) R.bicategoricalEquivalence
    R.bicategoricalEquivalenceToBase
  have hl := ((IsProperMorphismDMStacks.iff_stackPointsMap hZ hX i).mp hi).2.1 U t A
  refine ⟨⟨A.U,a,ha⟩, LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr ?_⟩
  rw [hh] at hl
  exact hl

end HodgeAtoms
