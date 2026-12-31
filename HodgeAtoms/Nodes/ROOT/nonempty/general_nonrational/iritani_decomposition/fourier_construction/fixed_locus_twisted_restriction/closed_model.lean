module

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- The essential image of a closed evaluation into a scheme is represented
by a closed subscheme, on arbitrary test schemes including thickenings. -/
theorem bigJFixed_closed_model {G : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (f : StackInGroupoids.Hom G (schemeStack Y)) (hf : HodgeAtoms.Stack.IsClosedImmersion f) :
    ∃ (Z : Scheme.{0}) (i : Z ⟶ Y), AlgebraicGeometry.IsClosedImmersion i ∧
      ∀ (U : Scheme.{0}) (a : U ⟶ Y),
        (∃ w, ((f.app ⟨op U⟩).toFunctor.obj w).down.as = a) ↔ ∃ b : U ⟶ Z, b ≫ i = a := by
  let idY := Pseudofunctor.StrongTrans.id (schemeStack Y).toSchPseudofunctor
  obtain ⟨R,hR⟩ : ∃ R : SpaceRep f idY,
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R.toBase :=
    ((isClosedImmersion_iff_isRepresentableWith f).mp hf).2.2 Y idY
  let g : yoneda.obj Y ⟶ yoneda.obj Y := 𝟙 _
  let Z := hR.1.pullback g
  let i : Z ⟶ Y := hR.1.snd g
  let p : yoneda.obj Z ⟶ R.space := hR.1.fst g
  have sq : IsPullback p (yoneda.map i) R.toBase g := hR.1.isPullback g
  have : IsIso p := sq.isIso_fst_of_isIso
  refine ⟨Z,i,hR.property_snd g,fun U a => ?_⟩
  have hp (b : U ⟶ Z) : R.toBase.app (op U) (p.app (op U) b) = b ≫ i := by
    have e := congrArg (fun τ => τ.app (op U) b) sq.w
    simpa [g] using e
  constructor
  · rintro ⟨w,rfl⟩
    let c : Limits.CategoricalPullback (f.app ⟨op U⟩).toFunctor (idY.app ⟨op U⟩).toFunctor :=
      { fst := w, snd := (f.app ⟨op U⟩).toFunctor.obj w, iso := Iso.refl _ }
    have := R.isEquivalence (op U)
    let x := (R.equiv (op U)).objPreimage c
    let b := (inv p).app (op U) x.down.as
    refine ⟨b,?_⟩
    have hb : p.app (op U) b = x.down.as := by
      change (inv p ≫ p).app (op U) x.down.as = x.down.as
      rw [IsIso.inv_hom_id]
      rfl
    rw [← hp, hb]
    exact hom_eq (yoneda.obj Y) (((R.equiv (op U)).objObjPreimageIso c).hom.snd)
  · rintro ⟨b,rfl⟩
    let c := (R.equiv (op U)).obj ⟨⟨p.app (op U) b⟩⟩
    exact ⟨c.fst, (hom_eq (yoneda.obj Y) c.iso.hom).trans (hp b)⟩

end HodgeAtoms
