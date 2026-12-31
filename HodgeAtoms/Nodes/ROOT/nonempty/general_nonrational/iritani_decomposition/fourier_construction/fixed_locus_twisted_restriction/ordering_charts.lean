module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_total

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Classical Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

variable {m : ℕ} {I : Type} (ρ : I ↪ Equiv.Perm (Fin m)) {Q R Z : StackOver S}
  (π : StackOver.Hom Q R) (ι₀ : StackOver.Hom Z R) (D : ClosedSubstack Q.X)

/-- The marked node charts over a component, indexed by its orderings.
The point condition also records the case of no admissible ordering. -/
def bigJFixed_hasOrderingCharts : Prop :=
    (∀ x : (D.toStackOver Q).X.toSchPseudofunctor.obj ⟨op S⟩,
      (D.toStackOver Q).str x = 𝟙 S → Nonempty I) ∧
    ∃ (Y : Scheme.{0}) (f : Y ⟶ S) (k : ℕ) (P : (markedMapSlicePseudofunctor f k).ObjectProperty)
      (_inst : P.IsClosedUnderMapObj),
    letI := _inst
    ∃ (hP : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
      P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    let M : FppfSliceStack S := ⟨P.fullsubcategory, hP⟩
    ∃ (X₀ : FppfSliceStack S) (E : StackOver.Hom Q (OnBase X₀))
      (r : StackOver.Hom R (OnBase M)) (α : X₀.val ⟶ P.fullsubcategory),
    (∀ V, (E.left.app V).toFunctor.IsEquivalence) ∧
    (∀ V, Nonempty (r.left.app V).toFunctor.FullyFaithful) ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (E.left.vcomp (sliceExtensionMap α)) (π.left.vcomp r.left)) ∧
    let B := D.toStackOver Q
    let X := X₀.val
    let j : B.X.toSchPseudofunctor ⟶ sliceExtension X := (D.inclusionOver Q).left.vcomp E.left
    let i : Z.X.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory := ι₀.left.vcomp r.left
    let G := Pseudofunctor.CoGrothendieck.map α
    let C := fun x => (G.obj x).fiber.obj.of.obj.curve
    ∃ w : ∀ x, Fin m → (x.base.left ⟶ (C x).total),
    (∀ x b, w x b ≫ (C x).toBase = 𝟙 _) ∧
    (∀ {x y} (r : x ⟶ y) b, w x b ≫ markedMapTotalCurveMap P (G.map r) =
      r.base.left ≫ w y b) ∧
    (∀ (V : Over S) (x y : X.obj ⟨op V⟩),
      let F := (α.app ⟨op V⟩).toFunctor
      ∀ l : F.obj x ⟶ F.obj y,
      (∀ b (z : V.left), (w ((Pseudofunctor.CoGrothendieck.«ι» X V).obj x) b ≫ l.hom.iso.hom.hom.curve.hom) z =
        w ((Pseudofunctor.CoGrothendieck.«ι» X V).obj y) b z) → ∃! h : x ⟶ y, F.map h = l) ∧
    (∀ z : Z.X.toSchPseudofunctor.obj ⟨op S⟩, Z.str z = 𝟙 S →
      ∃ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      (∃ a : S ⟶ U, Nonempty ((p.app ⟨op S⟩).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨a⟩⟩) ≅ z)) ∧
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let T := (Pseudofunctor.CoGrothendieck.map (p ≫ i)).obj o
    let A := T.fiber.1.fiber.obj.of.obj.curve
    ∃ s : Fin m → (U ⟶ A.total),
    (∀ b, s b ≫ A.toBase ≫ eqToHom T.fiber.2 = 𝟙 U) ∧
    (∀ b, AlgebraicGeometry.IsClosedImmersion (s b)) ∧
    (∀ z : U, Function.Injective fun b => s b z) ∧
    let J := fun (V : Scheme.{0}) => (j.app ⟨op V⟩).toFunctor
    (∀ (x : B.X.toSchPseudofunctor.obj ⟨op S⟩), B.str x = 𝟙 S →
      let y := (J S).obj x
      ∀ l : G.obj y.1 ⟶ T.fiber.1, ∃ r, ∀ b,
        ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) (IsLocalRing.closedPoint ℂ) =
        s (ρ r b) ((eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2) (IsLocalRing.closedPoint ℂ))) ∧
    (∀ r, ∃ x : B.X.toSchPseudofunctor.obj ⟨op U⟩,
      let y := (J U).obj x
      ∃ l : G.obj y.1 ⟶ T.fiber.1,
        eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2 = 𝟙 U ∧
        ∀ z b, ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) z = s (ρ r b) z))

/-- A chart consists of natural sections on the matching and étale local
sections on the component with the indicated ordering and lifting laws. -/
theorem bigJFixed_hasOrderingCharts_iff :
    bigJFixed_hasOrderingCharts ρ π ι₀ D ↔
    (∀ x : (D.toStackOver Q).X.toSchPseudofunctor.obj ⟨op S⟩,
      (D.toStackOver Q).str x = 𝟙 S → Nonempty I) ∧
    ∃ (Y : Scheme.{0}) (f : Y ⟶ S) (k : ℕ) (P : (markedMapSlicePseudofunctor f k).ObjectProperty)
      (_inst : P.IsClosedUnderMapObj),
    letI := _inst
    ∃ (hP : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
      P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)),
    let M : FppfSliceStack S := ⟨P.fullsubcategory, hP⟩
    ∃ (X₀ : FppfSliceStack S) (E : StackOver.Hom Q (OnBase X₀))
      (r : StackOver.Hom R (OnBase M)) (α : X₀.val ⟶ P.fullsubcategory),
    (∀ V, (E.left.app V).toFunctor.IsEquivalence) ∧
    (∀ V, Nonempty (r.left.app V).toFunctor.FullyFaithful) ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (E.left.vcomp (sliceExtensionMap α)) (π.left.vcomp r.left)) ∧
    let B := D.toStackOver Q
    let X := X₀.val
    let j : B.X.toSchPseudofunctor ⟶ sliceExtension X := (D.inclusionOver Q).left.vcomp E.left
    let i : Z.X.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory := ι₀.left.vcomp r.left
    let G := Pseudofunctor.CoGrothendieck.map α
    let C := fun x => (G.obj x).fiber.obj.of.obj.curve
    ∃ w : ∀ x, Fin m → (x.base.left ⟶ (C x).total),
    (∀ x b, w x b ≫ (C x).toBase = 𝟙 _) ∧
    (∀ {x y} (r : x ⟶ y) b, w x b ≫ markedMapTotalCurveMap P (G.map r) =
      r.base.left ≫ w y b) ∧
    (∀ (V : Over S) (x y : X.obj ⟨op V⟩),
      let F := (α.app ⟨op V⟩).toFunctor
      ∀ l : F.obj x ⟶ F.obj y,
      (∀ b (z : V.left), (w ((Pseudofunctor.CoGrothendieck.«ι» X V).obj x) b ≫ l.hom.iso.hom.hom.curve.hom) z =
        w ((Pseudofunctor.CoGrothendieck.«ι» X V).obj y) b z) → ∃! h : x ⟶ y, F.map h = l) ∧
    (∀ z : Z.X.toSchPseudofunctor.obj ⟨op S⟩, Z.str z = 𝟙 S →
      ∃ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      (∃ a : S ⟶ U, Nonempty ((p.app ⟨op S⟩).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨a⟩⟩) ≅ z)) ∧
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let T := (Pseudofunctor.CoGrothendieck.map (p ≫ i)).obj o
    let A := T.fiber.1.fiber.obj.of.obj.curve
    ∃ s : Fin m → (U ⟶ A.total),
    (∀ b, s b ≫ A.toBase ≫ eqToHom T.fiber.2 = 𝟙 U) ∧
    (∀ b, AlgebraicGeometry.IsClosedImmersion (s b)) ∧
    (∀ z : U, Function.Injective fun b => s b z) ∧
    let J := fun (V : Scheme.{0}) => (j.app ⟨op V⟩).toFunctor
    (∀ (x : B.X.toSchPseudofunctor.obj ⟨op S⟩), B.str x = 𝟙 S →
      let y := (J S).obj x
      ∀ l : G.obj y.1 ⟶ T.fiber.1, ∃ r, ∀ b,
        ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) (IsLocalRing.closedPoint ℂ) =
        s (ρ r b) ((eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2) (IsLocalRing.closedPoint ℂ))) ∧
    (∀ r, ∃ x : B.X.toSchPseudofunctor.obj ⟨op U⟩,
      let y := (J U).obj x
      ∃ l : G.obj y.1 ⟶ T.fiber.1,
        eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2 = 𝟙 U ∧
        ∀ z b, ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) z = s (ρ r b) z)) := Iff.rfl

end HodgeAtoms
