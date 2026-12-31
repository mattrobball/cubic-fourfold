module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_order_chart
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.vertical_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_fibre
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
/-- Transport the slice chart to the matching summand, lifting each
prescribed order through the equivalence over the whole chart. -/
theorem bigJFixed_ordered_extension {m : ℕ} {I : Type} (ρ : I ↪ Equiv.Perm (Fin m))
    {Y : Scheme.{0}} {f : Y ⟶ S} {k : ℕ}
    (P : (markedMapSlicePseudofunctor f k).ObjectProperty) [P.IsClosedUnderMapObj]
    {X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (α : X ⟶ P.fullsubcategory)
    {B : StackOver S} (j : B.X.toSchPseudofunctor ⟶ sliceExtension X)
    (str : ∀ x : B.X.toSchPseudofunctor.obj ⟨op S⟩,
      SliceExtension.g ((j.app ⟨op S⟩).toFunctor.obj x) = B.str x)
    {U : Scheme.{0}} (T : (totalProj P.fullsubcategory).Fiber U)
    (image : ∀ x : (totalProj X).Fiber U, (((sliceExtensionMap α).app ⟨op U⟩).toFunctor.obj x ⟶ T) →
      ∃ o : B.X.toSchPseudofunctor.obj ⟨op U⟩, Nonempty ((j.app ⟨op U⟩).toFunctor.obj o ≅ x)) :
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
    good T.1 →
    let A := T.1.fiber.obj.of.obj.curve
    ∃ s : Fin m → (U ⟶ A.total),
    (∀ b, s b ≫ A.toBase ≫ eqToHom T.2 = 𝟙 U) ∧
    (∀ b, IsClosedImmersion (s b)) ∧
    (∀ z : U, Function.Injective fun b => s b z) ∧
    let J := fun (V : Scheme.{0}) => (j.app ⟨op V⟩).toFunctor
    (∀ (x : B.X.toSchPseudofunctor.obj ⟨op S⟩), B.str x = 𝟙 S →
      let y := (J S).obj x
      ∀ l : G.obj y.1 ⟶ T.1, ∃ r, ∀ b,
        ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) (IsLocalRing.closedPoint ℂ) =
        s (ρ r b) ((eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.2) (IsLocalRing.closedPoint ℂ))) ∧
    (∀ r, ∃ x : B.X.toSchPseudofunctor.obj ⟨op U⟩,
      let y := (J U).obj x
      ∃ l : G.obj y.1 ⟶ T.1,
        eqToHom y.2.symm ≫ l.base.left ≫ eqToHom T.2 = 𝟙 U ∧
        ∀ z b, ((eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P l) z = s (ρ r b) z) := by
  intro G C w hw hn good
  rintro ⟨s,hs,hc,hd,test,con⟩
  let s' := fun b => eqToHom T.2.symm ≫ s b
  refine ⟨s',?_,?_,?_,?_⟩
  · intro b
    have aux {A B C : Scheme.{0}} (e : A = B) (s : A ⟶ C) (p : C ⟶ A)
        (h : s ≫ p = 𝟙 A) : (eqToHom e.symm ≫ s) ≫ p ≫ eqToHom e = 𝟙 B := by
      subst B
      simpa using h
    exact aux T.2 (s b) _ (hs b)
  · intro b
    have closed {A B C : Scheme.{0}} (f : A ⟶ B) (g : B ⟶ C)
        [IsClosedImmersion f] [IsClosedImmersion g] : IsClosedImmersion (f ≫ g) := by infer_instance
    exact @closed _ _ _ (eqToHom T.2.symm) (s b) (by infer_instance) (hc b)
  · intro y
    exact hd ((eqToHom T.2.symm) y)
  · intro J
    constructor
    · intro x hx y l
      have eq : SliceExtension.g y = 𝟙 S :=
        (str x).trans hx
      let v : Over.mk (𝟙 S) ⟶ y.1.base :=
        Over.homMk (eqToHom y.2.symm) ((sliceExtension_g_eq_eqToHom y).symm.trans eq)
      obtain ⟨a',ha⟩ := test y.1 v l
      refine ⟨a',fun b => ?_⟩
      have aux {A B C D Z : Scheme.{0}} (e : A = B) (s : A ⟶ C) (v : S ⟶ D)
          (w : D ⟶ Z) (f : Z ⟶ C) (r : D ⟶ A) (p : S)
          (h : (w ≫ f) (v p) = (r ≫ s) (v p)) :
          ((v ≫ w) ≫ f) p = (eqToHom e.symm ≫ s) ((v ≫ r ≫ eqToHom e) p) := by
        subst B
        exact h
      exact aux T.2 (s (ρ a' b)) (eqToHom y.2.symm) (w y.1 b) (markedMapTotalCurveMap P l)
        l.base.left (IsLocalRing.closedPoint ℂ) (ha b)
    · intro a'
      obtain ⟨x,l,hl⟩ := con a'
      obtain ⟨o,g,hg,fac⟩ := bigJFixed_ordered_fibre P α (J U).obj T w hn image x l
      refine ⟨o,g,hg,fun z b => ?_⟩
      exact congrArg (fun t : U ⟶ _ => t z)
        ((fac b).trans (congrArg (eqToHom T.2.symm ≫ ·) (hl b)))
end HodgeAtoms
