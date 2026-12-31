module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.etale_local_finite_of_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism of stacks whose base change along one representable étale surjective `p : h_U ⟶ W`
is represented by a finite morphism of schemes is representable by finite morphisms of schemes. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite"]
theorem isRepresentableWith_isFinite_of_atlas {S W : StackInGroupoids.{u}}
    (ν : StackInGroupoids.Hom S W) {U U' : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) W)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (q : U' ⟶ U) (hq : IsFinite q) (R : SpaceRep ν p)
    (hR : Nonempty (Over.mk (yoneda.map q) ≅ Over.mk R.toBase)) :
    IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q' : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q') ν := by
  refine ⟨S.isGroupoid, hpEt.2.1, fun T t => ?_⟩
  obtain ⟨RT⟩ := nonempty_spaceRep_of_etale_atlas ν p hpEt hpSurj R T t
  obtain ⟨Z, f, e, hf, he⟩ :=
    FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme RT.isAlgebraicSpace
      RT.toBase (spaceRep_etaleLocal_finite_of_atlas ν p hpEt hpSurj q hq R hR T t RT)
  exact ⟨RT, Z, T, f, hf, ⟨Arrow.isoMk e (Iso.refl _) (by simpa using he)⟩⟩

end HodgeAtoms.Stack
