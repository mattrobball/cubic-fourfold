module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A space representation moved along an isomorphism `e : P ≅ R.space` of presheaves: the
representing space becomes `P`, and the comparison functors first apply `e`. -/
private noncomputable def spaceRepOfSpaceIso {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)
    {P : SchemePresheaf.{u}} (hP : IsAlgebraicSpace P) (e : P ≅ R.space) : SpaceRep f t where
  space := P
  isAlgebraicSpace := hP
  equiv b := ((Pseudofunctor.ofPresheafMap.{u + 1} e.hom).app ⟨b⟩).toFunctor ⋙ R.equiv b
  isEquivalence b := by
    let E : (Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ ≌
        (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩ :=
      CategoryTheory.Equivalence.mk ((Pseudofunctor.ofPresheafMap.{u + 1} e.hom).app ⟨b⟩).toFunctor
        ((Pseudofunctor.ofPresheafMap.{u + 1} e.inv).app ⟨b⟩).toFunctor
        (NatIso.ofComponents (fun x => eqToIso (by
          rcases x with ⟨⟨x⟩⟩
          exact congrArg (fun y => (ULift.up (Discrete.mk y) :
            (Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩))
            (congrArg (fun φ : P ⟶ P => φ.app b x) e.hom_inv_id).symm))
          (fun _ => Subsingleton.elim _ _))
        (NatIso.ofComponents (fun x => eqToIso (by
          rcases x with ⟨⟨x⟩⟩
          exact congrArg (fun y => (ULift.up (Discrete.mk y) :
            (Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩))
            (congrArg (fun φ : R.space ⟶ R.space => φ.app b x) e.inv_hom_id)))
          (fun _ => Subsingleton.elim _ _))
    haveI := R.isEquivalence b
    haveI : ((Pseudofunctor.ofPresheafMap.{u + 1} e.hom).app ⟨b⟩).toFunctor.IsEquivalence :=
      E.isEquivalence_functor
    infer_instance
  naturality {b b'} u :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Cat.Hom.toNatIso ((Pseudofunctor.ofPresheafMap.{u + 1} e.hom).naturality u.toLoc))
        (R.equiv b') ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (R.naturality u) ≪≫
      (Functor.associator _ _ _).symm

/-- Moving a space representation along `e : P ≅ R.space` precomposes its projection with `e`. -/
private theorem spaceRepOfSpaceIso_toBase {F G : SchPseudofunctor.{u}} {f : F.StrongTrans G}
    {T : Scheme.{u}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)
    {P : SchemePresheaf.{u}} (hP : IsAlgebraicSpace P) (e : P ≅ R.space) :
    (spaceRepOfSpaceIso R hP e).toBase = e.hom ≫ R.toBase := by
  ext b x
  rfl

/-- For a scheme chart `t : h_T ⟶ S`, a representation `R` of `X ×_S h_T` and an
isomorphism `e : R.space ≅ h_Y`, the scheme `Y` itself is an étale chart of `X` carrying a
cartesian section pair over the chart of `S` defined by `t`, whose space map is the scheme
morphism `g = yoneda.preimage (e.inv ≫ R.toBase) : Y ⟶ T`. -/
@[blueprint "def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.scheme_chart_pair"]
theorem schemeChartPairOfRep {X S : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (f : StackInGroupoids.Hom X S) {T Y : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans S.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) (R : SpaceRep f t)
    (e : R.space ≅ yoneda.obj Y) :
    ∃ (v : (ofAlgSpace (AlgSpace.ofScheme.obj Y)).toSchPseudofunctor.StrongTrans
        X.toSchPseudofunctor)
      (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
      (s : (sectionPairPresheaf f ⟨AlgSpace.ofScheme.obj T, t, ht⟩ hS hX).obj
        (op ⟨AlgSpace.ofScheme.obj Y, v, hv⟩)),
      s.1 = AlgSpace.ofScheme.map (yoneda.preimage (e.inv ≫ R.toBase)) ∧
        ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          Function.Bijective
            (fun a : W ⟶ ⟨AlgSpace.ofScheme.obj Y, v, hv⟩ =>
              (sectionPairPresheaf f ⟨AlgSpace.ofScheme.obj T, t, ht⟩ hS hX).map a.op s) := by
  let R' := spaceRepOfSpaceIso R (IsAlgebraicSpace.yoneda_obj Y) e.symm
  obtain ⟨v, hv, s, hs, hb⟩ := stackProperDirectImageSpaceRepChartPair_toBase hX hS f t ht R'
  have h1 : R'.toBase = yoneda.map (yoneda.preimage (e.inv ≫ R.toBase)) := by
    rw [Functor.map_preimage]
    exact spaceRepOfSpaceIso_toBase R _ e.symm
  refine ⟨v, hv, s, ?_, hb⟩
  rw [hs, h1]
  rfl

end HodgeAtoms.Stack
