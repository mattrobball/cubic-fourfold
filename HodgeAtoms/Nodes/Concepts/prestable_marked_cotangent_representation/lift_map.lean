module

public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.carrier_map
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.along.api
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits HodgeAtoms.Stack.MarkedCurveSections
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

/-- A base-change compatible operation on marked infinitesimal lifts between two families over a stack induces a map of the representing carriers in the reverse direction, with its affine evaluation formula. -/
theorem markedLift_carrier_of_family_map {X : StackInGroupoids.{u}} {n m : ℕ}
    (i : Fin n) (j : Fin m)
    (a : X.toSchPseudofunctor ⟶ markedCurveStack n)
    (b : X.toSchPseudofunctor ⟶ markedCurveStack m)
    {L₁ L₂ : StackFiniteLocallyFreeModule X}
    (h₁ : IsMarkedCotangentRepresentationAlong i a L₁)
    (h₂ : IsMarkedCotangentRepresentationAlong j b L₂) :
  let obj {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :
      X.toSchPseudofunctor.CoGrothendieck := ⟨Spec R, x⟩
  let sections₁ {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) : ModuleCat.{u} R :=
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L₁.carrier.val.obj (op (obj x)))
  let sections₂ {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) : ModuleCat.{u} R :=
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L₂.carrier.val.obj (op (obj x)))
  letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  letI {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  let F {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :=
    familyOf ((a.app ⟨op (Spec R)⟩).toFunctor.obj x)
  let G {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :=
    familyOf ((b.app ⟨op (Spec R)⟩).toFunctor.obj x)
  let e₁ := (markedLift_arrow_iff i a h₁).choose
  let e₂ := (markedLift_arrow_iff j b h₂).choose
  ∀ Ψ : ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (N : ModuleCat.{u} R),
    markedCurveInfinitesimalLifts (F x) i N → markedCurveInfinitesimalLifts (G x) j N,
  (
    ∀ {R A : CommRingCat.{u}} (f : R ⟶ A) (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩) (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (t : obj x ⟶ obj y) (_ht : t.base = Spec.map f)
      (N : ModuleCat.{u} R) (P : ModuleCat.{u} A) (g : TrivSqZeroExt R N →+* TrivSqZeroExt A P),
      (∀ r, g (TrivSqZeroExt.inl r) = TrivSqZeroExt.inl (f r)) →
      (∀ s, (g (TrivSqZeroExt.inr s)).fst = 0) →
      ∀ (v : markedCurveInfinitesimalLifts (F y) i N) (v' : markedCurveInfinitesimalLifts (F x) i P),
        let r := (familyHom ((Pseudofunctor.CoGrothendieck.map a).map t).fiber).left.hom ≫
          pullback.fst (F y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
        let s := (familyHom ((Pseudofunctor.CoGrothendieck.map b).map t).fiber).left.hom ≫
          pullback.fst (G y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
        r.app (op (Spec (CommRingCat.of (TrivSqZeroExt A P)))) v'.val =
          (F y).space.left.obj.map (Spec.map (CommRingCat.ofHom g)).op v.val →
        s.app (op (Spec (CommRingCat.of (TrivSqZeroExt A P)))) (Ψ A x P v').val =
          (G y).space.left.obj.map (Spec.map (CommRingCat.ofHom g)).op (Ψ R y N v).val) →
    ∃ φ : L₂.carrier ⟶ L₁.carrier,
      ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
        (N : ModuleCat.{u} R) (ω : sections₁ x ⟶ N) (z : sections₂ x),
        ω (φ.val.app (op (obj x)) z) = (e₂ R x N).symm (Ψ R x N (e₁ R x N ω)) z := by
  intro obj sections₁ sections₂ F G e₁ e₂ Ψ hΨ
  refine markedLift_carrier_map L₁ L₂
    (fun R x N ω => (e₂ R x N).symm (Ψ R x N (e₁ R x N ω))) ?_
  intro R A f x y t ht N P g hl hr ω ω' hw
  apply ((markedLift_arrow_iff j b h₂).choose_spec f x y t ht N P g hl hr _ _).mpr
  dsimp only [e₂]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact hΨ f x y t ht N P g hl hr _ _
    (((markedLift_arrow_iff i a h₁).choose_spec f x y t ht N P g hl hr ω ω').mp hw)

end HodgeAtoms.Stack
