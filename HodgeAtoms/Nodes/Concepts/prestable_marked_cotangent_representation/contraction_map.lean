module

public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.carrier_map
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.lift_map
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

/-- A contraction of the two classified families on affine tests that preserves the designated markings and commutes with changes of test induces the contravariant cotangent map, computed on lifts by postcomposition. -/
theorem markedLift_carrier_of_contraction {X : StackInGroupoids.{u}} {n m : ℕ}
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
  ∀ c : ∀ {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩),
      (F x).space.left.obj ⟶ (G x).space.left.obj,
    (∀ {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩),
      c x ≫ (G x).space.hom.hom = (F x).space.hom.hom) →
    (∀ {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩),
      ((F x).marking i).hom ≫ c x = ((G x).marking j).hom) →
    (∀ {R A : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩)
      (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) (t : obj x ⟶ obj y),
      let r := (familyHom ((Pseudofunctor.CoGrothendieck.map a).map t).fiber).left.hom ≫
        pullback.fst (F y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
      let s := (familyHom ((Pseudofunctor.CoGrothendieck.map b).map t).fiber).left.hom ≫
        pullback.fst (G y).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
      c x ≫ s = r ≫ c y) →
    ∃ φ : L₂.carrier ⟶ L₁.carrier,
      ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
        (N : ModuleCat.{u} R) (ω : sections₁ x ⟶ N),
        ∃ v : markedCurveInfinitesimalLifts (G x) j N,
          v.val = (c x).app _ (e₁ R x N ω).val ∧
          ∀ z : sections₂ x, ω (φ.val.app (op (obj x)) z) = (e₂ R x N).symm v z := by
  intro obj sections₁ sections₂ F G e₁ e₂ c over mark natural
  let {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let {R : CommRingCat.{u}} (N : ModuleCat.{u} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  let Ψ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
      (N : ModuleCat.{u} R) (v : markedCurveInfinitesimalLifts (F x) i N) :
      markedCurveInfinitesimalLifts (G x) j N := by
    let W := Spec (CommRingCat.of (TrivSqZeroExt R N))
    let zero : Spec R ⟶ W := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom)
    refine ⟨(c x).app (op W) v.val, ?_, ?_⟩
    · exact (congrArg (fun k => k.app (op W) v.val) (over x)).trans v.property.1
    · exact (congrArg (fun k => k v.val) ((c x).naturality zero.op).symm).trans
        ((congrArg ((c x).app (op (Spec R))) v.property.2).trans
          (congrArg (fun k => k.app (op (Spec R)) (𝟙 _)) (mark x)))
  refine (markedLift_carrier_of_family_map i j a b h₁ h₂ Ψ ?_).imp ?_
  swap
  · intro φ hφ R x N ω
    exact ⟨Ψ R x N (e₁ R x N ω), rfl, hφ R x N ω⟩
  · intro R A f x y t ht N P g hl hr v v' r s hv
    let W := Spec (CommRingCat.of (TrivSqZeroExt A P))
    exact (congrArg (fun k => k.app (op W) v'.val) (natural x y t)).trans
      ((congrArg ((c y).app (op W)) hv).trans
        (congrArg (fun k => k v.val) ((c y).naturality (Spec.map (CommRingCat.ofHom g)).op)))

end HodgeAtoms.Stack
