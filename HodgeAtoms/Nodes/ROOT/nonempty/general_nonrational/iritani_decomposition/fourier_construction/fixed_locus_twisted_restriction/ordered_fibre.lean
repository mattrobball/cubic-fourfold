module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.slice_order_chart
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.fiber.api
import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_map.api
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map ι)
/-- Lift an ordered comparison on the slice to an object of a chart
with the required essential image. -/
theorem bigJFixed_ordered_fibre {Y U : Scheme.{0}} {f : Y ⟶ S} {k m : ℕ}
    (P : (markedMapSlicePseudofunctor f k).ObjectProperty) [P.IsClosedUnderMapObj]
    {X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (α : X ⟶ P.fullsubcategory)
    {B : Type 1} (J : B → (totalProj X).Fiber U)
    (T : (totalProj P.fullsubcategory).Fiber U) :
    let G := map α
    let C := fun x => (G.obj x).fiber.obj.of.obj.curve
    ∀ w : ∀ x, Fin m → (x.base.left ⟶ (C x).total),
    (∀ {x y} (r : x ⟶ y) b, w x b ≫ markedMapTotalCurveMap P (G.map r) =
      r.base.left ≫ w y b) →
    (∀ x : (totalProj X).Fiber U, (((sliceExtensionMap α).app ⟨op U⟩).toFunctor.obj x ⟶ T) →
      ∃ o : B, Nonempty (J o ≅ x)) →
    ∀ (x : X.obj ⟨op T.1.base⟩)
      (l : (α.app ⟨op T.1.base⟩).toFunctor.obj x ⟶ T.1.fiber),
    ∃ o : B, let y := J o
      ∃ g : G.obj y.1 ⟶ T.1,
        eqToHom y.2.symm ≫ g.base.left ≫ eqToHom T.2 = 𝟙 U ∧
        ∀ b, (eqToHom y.2.symm ≫ w y.1 b) ≫ markedMapTotalCurveMap P g =
          eqToHom T.2.symm ≫ w ((ι X T.1.base).obj x) b ≫ l.hom.iso.hom.hom.curve.hom := by
  obtain ⟨t,rfl⟩ := T
  intro G C w hn image x l
  let x' := (inclFibre (F := X) t.base.left t.base.hom).obj x
  have m : ((sliceExtensionMap α).app ⟨op t.base.left⟩).toFunctor.obj x' =
      (inclFibre (F := P.fullsubcategory) t.base.left t.base.hom).obj
        ((α.app ⟨op t.base⟩).toFunctor.obj x) :=
    Functor.congr_obj (sliceMap_inclFibre_eq α t.base.left t.base.hom) x
  obtain ⟨o,⟨e⟩⟩ := image x' (eqToHom m ≫
    (inclFibre (F := P.fullsubcategory) t.base.left t.base.hom).map l)
  let y := J o
  let h : y.1 ⟶ (ι X t.base).obj x := e.hom.1
  have : (totalProj X).IsHomLift (𝟙 t.base.left) h := e.hom.2
  have hb : 𝟙 t.base.left = eqToHom y.2.symm ≫ h.base.left ≫ eqToHom rfl :=
    IsHomLift.fac (totalProj X) (𝟙 t.base.left) h
  have he : eqToHom y.2.symm ≫ h.base.left = 𝟙 t.base.left :=
    (Category.comp_id _).symm.trans ((Category.assoc _ _ _).trans hb.symm)
  refine ⟨o,G.map h ≫ (ι P.fullsubcategory t.base).map l,?_,?_⟩
  · change eqToHom y.2.symm ≫ (h.base.left ≫ 𝟙 _) ≫ 𝟙 _ = 𝟙 _
    erw [Category.comp_id,Category.comp_id]
    exact he
  · intro b
    have eq := hn h b
    erw [markedMapTotalCurveMap_comp,markedMapTotalCurveMap_ι,Category.assoc,
      ← Category.assoc (w y.1 b),eq,Category.assoc,← Category.assoc,he]
    rfl
end HodgeAtoms
