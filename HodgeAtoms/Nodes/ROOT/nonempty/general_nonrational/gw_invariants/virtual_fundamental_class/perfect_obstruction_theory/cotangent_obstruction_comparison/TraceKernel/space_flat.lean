module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_simultaneous_subproduct_refinement.etale_fibre_cover
import Mathlib.AlgebraicGeometry.Morphisms.Flat

public section
open CategoryTheory Limits AlgebraicGeometry MorphismProperty
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false in
/-- A flat presentation of a space over a scheme gives a flat presentation
after every scheme test of the associated stack morphism. -/
theorem traceKernel_space_flat {X : AlgSpace.{u}} {T : Scheme.{u}}
    (p : X ⟶ AlgSpace.ofScheme.obj T) (hp : HoldsViaSome @Flat p.hom) :
    IsRepresentableWith (HoldsViaSome @Flat)
      (show StackInGroupoids.Hom (ofAlgSpace X) (ofAlgSpace (AlgSpace.ofScheme.obj T)) from
        ofPresheafHom p.hom) := by
  refine ⟨(ofAlgSpace X).isGroupoid, (ofAlgSpace (AlgSpace.ofScheme.obj T)).isGroupoid, ?_⟩
  intro V t
  let v : V ⟶ T := yoneda.preimage (homOfStrongTrans t)
  have hv : yoneda.map v = homOfStrongTrans t := yoneda.map_preimage _
  obtain ⟨R, _, _⟩ := exists_spaceRep_toBase_eq (X := X) (Y := AlgSpace.ofScheme.obj T)
    (m := ofPresheafHom p.hom) (t := t)
    (isAlgebraicSpace_pullback p.hom (homOfStrongTrans t) X.property
      (AlgSpace.ofScheme.obj V).property (AlgSpace.ofScheme.obj T).property)
    (IsPullback.of_hasPullback _ _)
  refine ⟨R, ?_⟩
  let r := homOfStrongTrans (R.bicategoricalEquivalence.hom ≫
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (ofPresheafHom p.hom) t)
  have sq : IsPullback r R.toBase p.hom (yoneda.map v) := by
    rw [hv]
    exact spaceRep_isPullback (A := X) (B := AlgSpace.ofScheme.obj T) _ _ R
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists (P := @Flat) (q := p.hom)).mp hp
  let u : π.U ⟶ T := yoneda.preimage (π.a ≫ p.hom)
  have hu : yoneda.map u = π.a ≫ p.hom := yoneda.map_preimage _
  have hs := (IsPullback.of_hasPullback u v).map yoneda
  rw [hu] at hs
  let c := sq.lift (yoneda.map (pullback.fst u v) ≫ π.a) (yoneda.map (pullback.snd u v))
    (by rw [Category.assoc, hs.w])
  have hc : c ≫ r = yoneda.map (pullback.fst u v) ≫ π.a := sq.lift_fst _ _ _
  have hd : c ≫ R.toBase = yoneda.map (pullback.snd u v) := sq.lift_snd _ _ _
  have sc : IsPullback c (yoneda.map (pullback.fst u v)) r π.a := by
    refine IsPullback.of_right (h₁₂ := R.toBase) (v₁₃ := yoneda.map v) (h₂₂ := p.hom) ?_ hc sq.flip
    rw [hd]
    exact hs.flip
  have : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderBaseChange :=
    relative_isStableUnderBaseChange _
  have : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderBaseChange :=
    relative_isStableUnderBaseChange _
  refine (holdsViaSome_iff_exists (P := @Flat) (q := R.toBase)).mpr
    ⟨⟨pullback u v, c, (MorphismProperty.presheaf @Etale).of_isPullback sc.flip π.isEtaleAtlas.etale,
      (MorphismProperty.presheaf @Surjective).of_isPullback sc.flip π.isEtaleAtlas.surjective⟩, ?_⟩
  show Flat (yoneda.preimage (c ≫ R.toBase))
  rw [hd, Functor.preimage_map]
  have : Flat u := hπ
  infer_instance

end HodgeAtoms.Stack
