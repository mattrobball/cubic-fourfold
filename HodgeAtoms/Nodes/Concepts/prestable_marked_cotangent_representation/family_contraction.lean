module

public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.carrier_map
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.lift_map
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.contraction_map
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

set_option quotPrecheck false
local notation "Fam(" a "," x ")" => familyOf (((a).app ⟨op _⟩).toFunctor.obj x)

/-- A morphism between two families of marked curves classified over one stack, preserving a designated section and compatible with every change of test scheme. -/
structure MarkedFamilyContraction {X : StackInGroupoids.{u}} {n m : ℕ}
    (i : Fin n) (j : Fin m)
    (a : X.toSchPseudofunctor ⟶ markedCurveStack n)
    (b : X.toSchPseudofunctor ⟶ markedCurveStack m) where
  map : ∀ {S : Scheme.{u}} (x : X.toSchPseudofunctor.obj ⟨op S⟩),
    (Fam(a,x)).space.left.obj ⟶ (Fam(b,x)).space.left.obj
  over : ∀ {S : Scheme.{u}} (x : X.toSchPseudofunctor.obj ⟨op S⟩),
    map x ≫ (Fam(b,x)).space.hom.hom = (Fam(a,x)).space.hom.hom
  mark : ∀ {S : Scheme.{u}} (x : X.toSchPseudofunctor.obj ⟨op S⟩),
    ((Fam(a,x)).marking i).hom ≫ map x = ((Fam(b,x)).marking j).hom
  natural : ∀ {S T : Scheme.{u}} (x : X.toSchPseudofunctor.obj ⟨op S⟩)
    (y : X.toSchPseudofunctor.obj ⟨op T⟩)
    (t : (⟨S,x⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T,y⟩),
    let r := (familyHom ((Pseudofunctor.CoGrothendieck.map a).map t).fiber).left.hom ≫
      pullback.fst (Fam(a,y)).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
    let s := (familyHom ((Pseudofunctor.CoGrothendieck.map b).map t).fiber).left.hom ≫
      pullback.fst (Fam(b,y)).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
    map x ≫ s = r ≫ map y

/-- A morphism of marked families over the stack induces a contravariant map of their representing modules whose effect on every affine lift is given by postcomposition. -/
theorem markedFamilyContraction_carrier {X : StackInGroupoids.{u}} {n m : ℕ}
    (i : Fin n) (j : Fin m)
    (a : X.toSchPseudofunctor ⟶ markedCurveStack n)
    (b : X.toSchPseudofunctor ⟶ markedCurveStack m)
    (c : MarkedFamilyContraction (X := X) i j a b)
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
  let G {R : CommRingCat.{u}} (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :=
    familyOf ((b.app ⟨op (Spec R)⟩).toFunctor.obj x)
  let e₁ := (markedLift_arrow_iff i a h₁).choose
  let e₂ := (markedLift_arrow_iff j b h₂).choose
    ∃ φ : L₂.carrier ⟶ L₁.carrier,
      ∀ (R : CommRingCat.{u}) (x : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
        (N : ModuleCat.{u} R) (ω : sections₁ x ⟶ N),
        ∃ v : markedCurveInfinitesimalLifts (G x) j N,
          v.val = (c.map x).app _ (e₁ R x N ω).val ∧
          ∀ z : sections₂ x, ω (φ.val.app (op (obj x)) z) = (e₂ R x N).symm v z := by
  exact markedLift_carrier_of_contraction i j a b h₁ h₂
    (fun x => c.map x) (fun x => c.over x) (fun x => c.mark x) (fun x y t => c.natural x y t)

end HodgeAtoms.Stack
