module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_identity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_local
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map
public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open HodgeAtoms.Stack

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
open scoped Classical
open Opposite AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
open IsLocalRing
open Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
/-- Local degree charts on a matching stack presented directly on the slice. -/
theorem bigJFixed_ordered_consumer {l : ℕ} {I : Type} (ρ : I ↪ Equiv.Perm (Fin l))
    {Y : Scheme.{0}} {f : Y ⟶ S} {k : ℕ}
    (Q : (markedMapSlicePseudofunctor f k).ObjectProperty) [Q.IsClosedUnderMapObj]
    (hQ : (∀ V, IsGroupoid (Q.fullsubcategory.obj ⟨V⟩)) ∧
      Q.fullsubcategory.IsStack (Scheme.fppfTopology.over S))
    {Z₀ : FppfSliceStack S} (δ : Z₀.val ⟶ Q.fullsubcategory)
    (X : FppfSliceStack S) (α : X.val ⟶ Q.fullsubcategory) :
    let X₀ := X.val
    let G := map α
    let Z := Z₀.val
    let pt := Over.mk (𝟙 S)
    ∀ w : ∀ x : X₀.CoGrothendieck, Fin l → (x.base.left ⟶ (G.obj x).fiber.obj.of.obj.curve.total),
    (∀ x b, w x b ≫ (G.obj x).fiber.obj.of.obj.curve.toBase = 𝟙 _) →
    (∀ {x y} (g : x ⟶ y) b, w x b ≫ markedMapTotalCurveMap Q (G.map g) =
      g.base.left ≫ w y b) →
    let good := fun V : Q.fullsubcategory.CoGrothendieck =>
      let A := V.fiber.obj.of.obj.curve
      ∃ s : Fin l → (V.base.left ⟶ A.total),
      (∀ b, s b ≫ A.toBase = 𝟙 _) ∧ (∀ b, IsClosedImmersion (s b)) ∧
      (∀ z : V.base.left, Function.Injective fun b => s b z) ∧
      (∀ (x : X₀.CoGrothendieck) (v : Over.mk (𝟙 S) ⟶ x.base) (l : G.obj x ⟶ V),
        ∃ a, ∀ b, (w x b ≫ markedMapTotalCurveMap Q l) (v.left (IsLocalRing.closedPoint ℂ)) =
          (l.base.left ≫ s (ρ a b)) (v.left (IsLocalRing.closedPoint ℂ))) ∧
      (∀ a, ∃ (x : X₀.obj ⟨op V.base⟩) (l : (α.app ⟨op V.base⟩).toFunctor.obj x ⟶ V.fiber),
        ∀ b, w ((Pseudofunctor.CoGrothendieck.ι X₀ V.base).obj x) b ≫ l.hom.iso.hom.hom.curve.hom = s (ρ a b))
    (∀ (D₀ : Type) [CommRing D₀] [IsNoetherianRing D₀] [ConnectedSpace (Spec (.of D₀))]
      (base : Spec (.of D₀) ⟶ S) [LocallyOfFiniteType base]
      (a : Z.obj ⟨op (Over.mk base)⟩) (r : pt ⟶ Over.mk base),
    ∃ (V : Over S) (v : V ⟶ Over.mk base), Smooth v.left ∧ (∃ w : pt ⟶ V, w ≫ v = r) ∧
      good ⟨V, (δ.app ⟨op V⟩).toFunctor.obj ((Z.map v.op.toLoc).toFunctor.obj a)⟩) →
    let M₀ : FppfSliceStack S := ⟨Q.fullsubcategory,hQ⟩
    let L₀ := OnBase X
    let F := OnBase Z₀
    ∀ {R : StackOver S} (_hF : IsSeparatedDMFiniteType F)
      (ψ : StackOver.Hom L₀ R) (c : ConnectedComponents (StackPoints R.X))
      (ι₀ : StackOver.Hom F R) (_hi : IsStackConnectedComponentInclusion ι₀.left c)
      (g : StackOver.Hom R (OnBase M₀)),
    (∀ V, Nonempty (g.left.app V).toFunctor.FullyFaithful) →
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (ψ.left.vcomp g.left) (StackOver.ofSliceMap X.property.1 M₀.property.1 X.property.2 M₀.property.2 α).left) →
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (sliceExtensionMap δ) (ι₀.left.vcomp g.left)) →
    ∀ D₀ : ClosedSubstack L₀.X,
    (∀ (U : Scheme.{0}) (x : L₀.X.toSchPseudofunctor.obj ⟨op U⟩),
      D₀.objects.prop ⟨op U⟩ x ↔ ∀ u : U,
        ConnectedComponents.mk (show StackPoints R.X from stackPointsMap ψ.left (StackPoints.ofObj x u)) = c) →
    let E : StackOver.Hom L₀ L₀ := 𝟙 (StackOver.toOver L₀)
    (∀ V, (E.left.app V).toFunctor.IsEquivalence) ∧
    Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      (E.left.vcomp (sliceExtensionMap α)) (ψ.left.vcomp g.left)) ∧
    let B := D₀.toStackOver L₀
    let j : B.X.toSchPseudofunctor ⟶ sliceExtension X₀ := (D₀.inclusionOver L₀).left.vcomp E.left
    let i : F.X.toSchPseudofunctor ⟶ sliceExtension Q.fullsubcategory := ι₀.left.vcomp g.left
    ∀ z : F.X.toSchPseudofunctor.obj ⟨op S⟩, F.str z = 𝟙 S →
      ∃ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) F.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      (∃ a : S ⟶ U, Nonempty ((p.app ⟨op S⟩).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨a⟩⟩) ≅ z)) ∧
    let o : (schemeStack U).toSchPseudofunctor.CoGrothendieck := ⟨U,⟨⟨𝟙 U⟩⟩⟩
    let T := (map (p ≫ i)).obj o
    let A := T.fiber.1.fiber.obj.of.obj.curve
    ∃ s : Fin l → (U ⟶ A.total),
    (∀ b, s b ≫ A.toBase ≫ eqToHom T.fiber.2 = 𝟙 U) ∧
    (∀ b, IsClosedImmersion (s b)) ∧
    (∀ z : U, Function.Injective fun b => s b z) ∧
    let J := fun (V : Scheme.{0}) => (j.app ⟨op V⟩).toFunctor
    (∀ (x : B.X.toSchPseudofunctor.obj ⟨op S⟩), B.str x = 𝟙 S →
      let y := (J S).obj x
      ∀ l : G.obj y.1 ⟶ T.fiber.1, ∃ r, ∀ b,
        ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap Q l) (IsLocalRing.closedPoint ℂ) =
        s (ρ r b) ((eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2) (IsLocalRing.closedPoint ℂ))) ∧
    (∀ r, ∃ x : B.X.toSchPseudofunctor.obj ⟨op U⟩,
      let y := (J U).obj x
      ∃ l : G.obj y.1 ⟶ T.fiber.1,
        eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.fiber.2 = 𝟙 U ∧
        ∀ z b, ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap Q l) z = s (ρ r b) z) := by
  intro X₀ G Z pt w hw hn good test M₀ L₀ F R hF ψ c ι₀ hi₀ g hg hψ hδ D₀ hD E
  with_reducible_and_instances
    have cmp := bigJFixed_ordered_identity X M₀ α ψ g hψ
    exact ⟨cmp.1,cmp.2,bigJFixed_ordered_local ρ (Z₀ := Z₀) hF ψ c ι₀ hi₀ D₀ hD Q hQ X E g α cmp.1 hg cmp.2 δ hδ w hw hn test⟩
end HodgeAtoms
