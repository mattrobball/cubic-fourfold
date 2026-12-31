module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Descent.MorphismProperty
import Mathlib.AlgebraicGeometry.Sites.Representability
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.affine_local_finite_scheme_representable.zariski_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.affine_local_finite_scheme_representable.local_charts_locally_surjective

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- Compatible scheme representatives of an algebraic space over every affine open glue to a
global scheme representative. -/
@[blueprint "finite_inertia_of_separated.finite_scheme_of_affine_local_finite_scheme.representable"]
theorem finite_scheme_of_affine_local_finite_scheme_representable
    {E : Scheme.{u}} {F : SchemePresheaf.{u}}
    (hF : IsAlgebraicSpace F) (q : F ⟶ yoneda.obj E)
    (hLoc : ∀ (U : E.Opens) (hU : IsAffineOpen U),
      ∃ (Z : Scheme.{u}) (f : Z ⟶ U)
        (iso : yoneda.obj Z ≅ pullback q (yoneda.map (Scheme.Opens.ι U))),
        iso.hom ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι U)) = yoneda.map f) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ E) (iso : yoneda.obj Z ≅ F),
      iso.hom ≫ q = yoneda.map f := by
  classical
  let 𝒰 := E.directedAffineCover
  let Z (i : 𝒰.I₀) : Scheme := (hLoc i.1 i.2).choose
  let f (i : 𝒰.I₀) : Z i ⟶ i.1 :=
    ((hLoc i.1 i.2).choose_spec).choose
  let e (i : 𝒰.I₀) : yoneda.obj (Z i) ≅
      pullback q (yoneda.map (Scheme.Opens.ι i.1)) :=
    ((hLoc i.1 i.2).choose_spec.choose_spec).choose
  have hCompat (i : 𝒰.I₀) :
      (e i).hom ≫ pullback.snd q (yoneda.map (Scheme.Opens.ι i.1)) = yoneda.map (f i) :=
    (hLoc i.1 i.2).choose_spec.choose_spec.choose_spec
  let a (i : 𝒰.I₀) : yoneda.obj (Z i) ⟶ F :=
    (e i).hom ≫ pullback.fst q (yoneda.map (Scheme.Opens.ι i.1))
  have hOpen : ∀ i, IsOpenImmersion.presheaf (a i) := by
    intro i
    have hι : IsOpenImmersion.presheaf (yoneda.map (Scheme.Opens.ι i.1)) := by
      apply MorphismProperty.relative_map
      infer_instance
    have hProj :
        IsOpenImmersion.presheaf (pullback.fst q (yoneda.map (Scheme.Opens.ι i.1))) := by
      letI : MorphismProperty.IsStableUnderBaseChange IsOpenImmersion.presheaf :=
        MorphismProperty.relative_isStableUnderBaseChange
          (P := IsOpenImmersion) (F := yoneda)
      exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (IsPullback.of_hasPullback q (yoneda.map (Scheme.Opens.ι i.1))).flip hι
    have he : IsOpenImmersion.presheaf (e i).hom := by
      exact MorphismProperty.of_isIso IsOpenImmersion.presheaf (e i).hom
    exact MorphismProperty.comp_mem IsOpenImmersion.presheaf (e i).hom
      (pullback.fst q (yoneda.map (Scheme.Opens.ι i.1))) he hProj
  have hZar : Presheaf.IsSheaf Scheme.zariskiTopology F :=
    finite_scheme_of_affine_local_finite_scheme_representable_zariskiSheaf hF
  have hLocally : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc a) :=
    finite_scheme_of_affine_local_finite_scheme_representable_localChartsLocallySurjective q hLoc
  let FZ : Sheaf Scheme.zariskiTopology (Type u) := ⟨F, hZar⟩
  letI : Presheaf.IsLocallySurjective Scheme.zariskiTopology (Sigma.desc a) := hLocally
  have hRep : FZ.obj.IsRepresentable :=
    Scheme.LocalRepresentability.isRepresentable (F := FZ) (f := a) hOpen
  obtain ⟨Z, ⟨rep⟩⟩ := hRep.has_representation
  let iso : yoneda.obj Z ≅ F := rep.toIso
  let f : Z ⟶ E := yoneda.preimage (iso.hom ≫ q)
  exact ⟨Z, f, iso, by simpa [f] using yoneda.map_preimage (iso.hom ≫ q)⟩

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
