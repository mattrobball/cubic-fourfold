module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_slice
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_order_chart
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_extension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_basechange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_charts
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map ι)
set_option cleanup.letToHave false in
/-- Smooth pointed tests for ordered families give the local atlas tests on
the closed summand over the chosen connected component. -/
theorem bigJFixed_ordered_local {m : ℕ} {I : Type} (ρ : I ↪ Equiv.Perm (Fin m))
    {Q R : StackOver S} {Z₀ : FppfSliceStack S} (hZ : IsSeparatedDMFiniteType (OnBase Z₀))
    (π : StackOver.Hom Q R) (c : ConnectedComponents (StackPoints R.X))
    (ι₀ : StackOver.Hom (OnBase Z₀) R) (hi : IsStackConnectedComponentInclusion ι₀.left c)
    (D : ClosedSubstack Q.X)
    (hD : ∀ (U : Scheme.{0}) (x : Q.X.toSchPseudofunctor.obj ⟨op U⟩),
      D.objects.prop ⟨op U⟩ x ↔ ∀ u : U,
        ConnectedComponents.mk (show StackPoints R.X from stackPointsMap π.left (StackPoints.ofObj x u)) = c)
    {Y : Scheme.{0}} {f : Y ⟶ S} {k : ℕ}
    (P : (markedMapSlicePseudofunctor f k).ObjectProperty) [P.IsClosedUnderMapObj]
    (hP : (∀ V, IsGroupoid (P.fullsubcategory.obj ⟨V⟩)) ∧
      P.fullsubcategory.IsStack (Scheme.fppfTopology.over S)) :
    let Z := OnBase Z₀
    let M : FppfSliceStack S := ⟨P.fullsubcategory, hP⟩
    ∀ (X₀ : FppfSliceStack S) (E : StackOver.Hom Q (OnBase X₀))
      (r : StackOver.Hom R (OnBase M)) (α : X₀.val ⟶ P.fullsubcategory),
    (∀ V, (E.left.app V).toFunctor.IsEquivalence) →
    (∀ V, Nonempty (r.left.app V).toFunctor.FullyFaithful) →
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (E.left.vcomp (sliceExtensionMap α)) (π.left.vcomp r.left)) →
    ∀ (δ : Z₀.val ⟶ P.fullsubcategory),
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (sliceExtensionMap δ) (ι₀.left.vcomp r.left)) →
    let B := D.toStackOver Q
    let X := X₀.val
    let j : B.X.toSchPseudofunctor ⟶ sliceExtension X := (D.inclusionOver Q).left.vcomp E.left
    let i : Z.X.toSchPseudofunctor ⟶ sliceExtension P.fullsubcategory := ι₀.left.vcomp r.left
    let G := map α
    let C := fun x => (G.obj x).fiber.obj.of.obj.curve
    ∀ w : ∀ x, Fin m → (x.base.left ⟶ (C x).total),
    (∀ x b, w x b ≫ (C x).toBase = 𝟙 _) →
    (∀ {x y} (r : x ⟶ y) b, w x b ≫ markedMapTotalCurveMap P (G.map r) =
      r.base.left ≫ w y b) →
    let good := fun T : P.fullsubcategory.CoGrothendieck =>
      let A := T.fiber.obj.of.obj.curve
      ∃ s : Fin m → (T.base.left ⟶ A.total),
      (∀ b, s b ≫ A.toBase = 𝟙 _) ∧ (∀ b, IsClosedImmersion (s b)) ∧
      (∀ z : T.base.left, Function.Injective fun b => s b z) ∧
      (∀ (x : X.CoGrothendieck) (v : Over.mk (𝟙 S) ⟶ x.base) (l : G.obj x ⟶ T),
        ∃ a, ∀ b, (w x b ≫ markedMapTotalCurveMap P l) (v.left (IsLocalRing.closedPoint ℂ)) =
          (l.base.left ≫ s (ρ a b)) (v.left (IsLocalRing.closedPoint ℂ))) ∧
      (∀ a, ∃ (x : X.obj ⟨op T.base⟩) (l : (α.app ⟨op T.base⟩).toFunctor.obj x ⟶ T.fiber),
        ∀ b, w ((ι X T.base).obj x) b ≫ l.hom.iso.hom.hom.curve.hom = s (ρ a b))
    (∀ (D₀ : Type) [CommRing D₀] [IsNoetherianRing D₀] [ConnectedSpace (Spec (.of D₀))]
      (base : Spec (.of D₀) ⟶ S) [LocallyOfFiniteType base]
      (a : Z₀.val.obj ⟨op (Over.mk base)⟩) (t : Over.mk (𝟙 S) ⟶ Over.mk base),
      ∃ (V : Over S) (v : V ⟶ Over.mk base), Smooth v.left ∧
        (∃ w : Over.mk (𝟙 S) ⟶ V, w ≫ v = t) ∧
        good ⟨V, (δ.app ⟨op V⟩).toFunctor.obj ((Z₀.val.map v.op.toLoc).toFunctor.obj a)⟩) →
    ∀ z : Z.X.toSchPseudofunctor.obj ⟨op S⟩, Z.str z = 𝟙 S →
      ∃ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      (∃ a : S ⟶ U, Nonempty ((p.app ⟨op S⟩).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨a⟩⟩) ≅ z)) ∧
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let T := (map (p ≫ i)).obj o
    let A := T.fiber.1.fiber.obj.of.obj.curve
    ∃ s : Fin m → (U ⟶ A.total),
    (∀ b, s b ≫ A.toBase ≫ eqToHom T.fiber.2 = 𝟙 U) ∧
    (∀ b, IsClosedImmersion (s b)) ∧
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
        ∀ z b, ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) z = s (ρ r b) z) := by
  intro Z M X₀ E r α hE hr he δ hδ B X j i G C w hw hn good test z hz
  let : ∀ U, IsGroupoid (P.fullsubcategory.obj U) := fun U => hP.1 U.as
  have bc : ∀ {x y}, (x ⟶ y) → good y → good x :=
    fun l => bigJFixed_ordered_basechange P α ρ w hw hn l
  obtain ⟨U,p,hp,pt,hg⟩ := bigJFixed_ordered_slice (Z := Z₀) (M := M) δ i hδ hZ good @bc test z hz
  refine ⟨U,p,hp,pt,?_⟩
  let y := (p.app ⟨op U⟩).toFunctor.obj (show ULift.{1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  have image := bigJFixed_ordered_image π c ι₀ hi D hD (X := X₀) (M := M) E hE r hr α he U y
  exact bigJFixed_ordered_extension ρ P α (B := B) j
    (fun x => (StackOver.Hom.str_app E S _).trans (StackOver.Hom.str_app (D.inclusionOver Q) S x))
    ((i.app ⟨op U⟩).toFunctor.obj y) image w hw hn
    hg
end HodgeAtoms
