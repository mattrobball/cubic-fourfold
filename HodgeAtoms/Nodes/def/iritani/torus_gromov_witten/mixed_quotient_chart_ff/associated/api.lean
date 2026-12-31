module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_curve_arrow
public import HodgeAtoms.Nodes.Concepts.marked_map_total_curve_natural.api
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mixed_quotient_chart_ff
import all HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.mixed_quotient_chart_ff
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence

public noncomputable section

open TauCeti.AlgebraicGeometry CategoryTheory Limits Opposite AlgebraicGeometry HodgeAtoms.Stack MonoidalCategory
open SemiCartesianMonoidalCategory

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {S B : Scheme.{0}} (U X : Over S) (Y : Over B)
    (cover : (U ⊗ X).left ⟶ Y.left) {n : ℕ}
    (P : (markedMapSlicePseudofunctor X.hom n).ObjectProperty) [P.IsClosedUnderMapObj]
    (Q : (markedMapSlicePseudofunctor Y.hom n).ObjectProperty) [Q.IsClosedUnderMapObj]

open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map ι)

/-- The total comparison for the slice extension detects equations
between a fibre map and a prescribed arrow. -/
theorem sliceExtensionFibreMapEq {D : SchPseudofunctor.{0}}
    {Z : Scheme.{0}} (F : LocallyDiscrete (Over Z)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (g : D ⟶ sliceExtension F) (V : Scheme.{0}) {x y : D.obj ⟨op V⟩}
    (a : x ⟶ y) (r : (g.app ⟨op V⟩).toFunctor.obj x ⟶ (g.app ⟨op V⟩).toFunctor.obj y) :
    (map g ⋙ sliceExtensionTotalComparison F).map ((ι D V).map a) =
      (sliceExtensionTotalComparison F).map ((ι (sliceExtension F) V).map r) ↔
      (g.app ⟨op V⟩).toFunctor.map a = r := by
  have := sliceExtensionTotalComparison_isEquivalence F
  rw [Functor.comp_map, coGroth_map_ι]
  exact ⟨fun h => coGroth_ι_faithful V _ _ ((sliceExtensionTotalComparison F).map_injective h),
    fun h => congrArg (sliceExtensionTotalComparison F).map
      (congrArg (ι (sliceExtension F) V).map h)⟩


/-- A vertical arrow of a slice extension projects to the canonical
transport over the common test after total comparison. -/
theorem sliceExtensionFibreBase {Z : Scheme.{0}}
    (F : LocallyDiscrete (Over Z)ᵒᵖ ⥤ᵖ Cat.{0,1})
    {x y : (sliceExtension F).CoGrothendieck} (f : x ⟶ y) (V : Scheme.{0})
    (a : x.base = V) (b : y.base = V) (hf : f.base = eqToHom (a.trans b.symm))
    (hx : ((sliceExtensionTotalComparison F).obj x).base.left = V)
    (hy : ((sliceExtensionTotalComparison F).obj y).base.left = V) :
    ((sliceExtensionTotalComparison F).map f).base.left ≫ eqToHom hy = eqToHom hx := by
  have e := sliceExtensionTotalComparison_map_base_left F f
  rw [hf] at e
  have eq : eqToHom x.fiber.2.symm ≫ ((sliceExtensionTotalComparison F).map f).base.left ≫
      eqToHom hy = eqToHom a := by
    have t := congrArg (fun m => m ≫ eqToHom b) e
    simpa only [Category.assoc, eqToHom_trans] using t
  rw [← cancel_epi (eqToHom x.fiber.2.symm), eq, eqToHom_trans]

/-- Transfer unique lifting at the level of diagrams of marked curves. -/
theorem associatedDiagramLift {D : SchPseudofunctor.{0}} (π : U.left ⟶ B)
    (hsq : IsPullback cover (fst U X).left Y.hom π)
    (u : ∀ x : D.CoGrothendieck, x.base ⟶ U.left)
    (F : D.CoGrothendieck ⥤ P.fullsubcategory.CoGrothendieck)
    (G : D.CoGrothendieck ⥤ Q.fullsubcategory.CoGrothendieck) :
    ∀ (hx : ∀ x, (F.obj x).base.left = x.base) (hy : ∀ x, (G.obj x).base.left = x.base)
      (k : ∀ x, (G.obj x).fiber.obj.of.obj.curve.total ≅ (F.obj x).fiber.obj.of.obj.curve.total),
      MarkedMapTotalCurveNatural Q P G F k →
        (∀ x,
          let ξ := (F.obj x).fiber.obj.of.obj
          let ζ := (G.obj x).fiber.obj.of.obj
          (k x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hy x).trans (hx x).symm) ∧
          (∀ a, ζ.curve.marking a ≫ (k x).hom = eqToHom ((hy x).trans (hx x).symm) ≫ ξ.curve.marking a) ∧
          ∃ j : ξ.curve.total ⟶ (U ⊗ X).left,
            j ≫ (fst U X).left = ξ.curve.toBase ≫ eqToHom (hx x) ≫ u x ∧
            j ≫ (snd U X).left = ξ.map ≫ pullback.fst X.hom (F.obj x).base.hom ∧
            ζ.map ≫ pullback.fst Y.hom (G.obj x).base.hom = (k x).hom ≫ j ≫ cover) →
      ∀ (V : Scheme.{0}) (x y : D.obj ⟨op V⟩),
        u ⟨V,x⟩ = u ⟨V,y⟩ →
        (∀ m : F.obj ⟨V,x⟩ ⟶ F.obj ⟨V,y⟩,
          m.base.left ≫ eqToHom (hx ⟨V,y⟩) = eqToHom (hx ⟨V,x⟩) →
          ∃! a : x ⟶ y, F.map ((ι D V).map a) = m) →
        (∀ a : x ⟶ y, (F.map ((ι D V).map a)).base.left ≫ eqToHom (hx ⟨V,y⟩) = eqToHom (hx ⟨V,x⟩)) →
        (∀ a : x ⟶ y, (G.map ((ι D V).map a)).base.left ≫ eqToHom (hy ⟨V,y⟩) = eqToHom (hy ⟨V,x⟩)) →
        ∀ l : G.obj ⟨V,x⟩ ≅ G.obj ⟨V,y⟩,
          l.hom.base.left ≫ eqToHom (hy ⟨V,y⟩) = eqToHom (hy ⟨V,x⟩) →
          ∃! a : x ⟶ y, G.map ((ι D V).map a) = l.hom := by
  intro hx hy k hn hp V x y hu hf bf bg l hl
  let A : D.CoGrothendieck := ⟨V,x⟩
  let B' : D.CoGrothendieck := ⟨V,y⟩
  obtain ⟨hk,hm,j,ju,jx,jy⟩ := hp A
  obtain ⟨hk',hm',j',ju',jx',jy'⟩ := hp B'
  have hu' : u B' = u A := hu.symm
  rw [hu'] at ju'
  exact associatedCurveArrowLift U X Y cover P Q (u A) (hx A) (hx B') (hy A) (hy B')
    π hsq l hl (k A) (k B') hk hk' hm hm' j j' ju ju' jx jx' jy jy'
    (fun a : x ⟶ y => F.map ((ι D V).map a)) (fun a => G.map ((ι D V).map a))
    bf bg
    (fun a => (markedMapTotalCurveNatural_iff Q P G F k).mp hn A B' ((ι D V).map a)) hf

/-- Unique lifts for the total family over the identity give unique
lifts on the fibres for the associated family at the same parameter. -/
theorem associatedFamilyLift {D : SchPseudofunctor.{0}} (π : U.left ⟶ B)
    (hsq : IsPullback cover (fst U X).left Y.hom π)
    (u : ∀ x : D.CoGrothendieck, x.base ⟶ U.left)
    (f : D ⟶ sliceExtension P.fullsubcategory)
    (g : D ⟶ sliceExtension Q.fullsubcategory) :
    let F := map f ⋙ sliceExtensionTotalComparison P.fullsubcategory
    let G := map g ⋙ sliceExtensionTotalComparison Q.fullsubcategory
    ∀ (hx : ∀ x, (F.obj x).base.left = x.base) (hy : ∀ x, (G.obj x).base.left = x.base)
      (k : ∀ x, (G.obj x).fiber.obj.of.obj.curve.total ≅ (F.obj x).fiber.obj.of.obj.curve.total),
      MarkedMapTotalCurveNatural Q P G F k →
        (∀ x,
          let ξ := (F.obj x).fiber.obj.of.obj
          let ζ := (G.obj x).fiber.obj.of.obj
          (k x).hom ≫ ξ.curve.toBase = ζ.curve.toBase ≫ eqToHom ((hy x).trans (hx x).symm) ∧
          (∀ a, ζ.curve.marking a ≫ (k x).hom = eqToHom ((hy x).trans (hx x).symm) ≫ ξ.curve.marking a) ∧
          ∃ j : ξ.curve.total ⟶ (U ⊗ X).left,
            j ≫ (fst U X).left = ξ.curve.toBase ≫ eqToHom (hx x) ≫ u x ∧
            j ≫ (snd U X).left = ξ.map ≫ pullback.fst X.hom (F.obj x).base.hom ∧
            ζ.map ≫ pullback.fst Y.hom (G.obj x).base.hom = (k x).hom ≫ j ≫ cover) →
      ∀ (V : Scheme.{0}) (x y : D.obj ⟨op V⟩),
        u ⟨V,x⟩ = u ⟨V,y⟩ →
        (∀ m : F.obj ⟨V,x⟩ ⟶ F.obj ⟨V,y⟩,
          m.base.left ≫ eqToHom (hx ⟨V,y⟩) = eqToHom (hx ⟨V,x⟩) →
          ∃! a : x ⟶ y, F.map ((ι D V).map a) = m) →
        ∀ r : (g.app ⟨op V⟩).toFunctor.obj x ≅ (g.app ⟨op V⟩).toFunctor.obj y,
          ∃! a : x ⟶ y, (g.app ⟨op V⟩).toFunctor.map a = r.hom := by
  intro F G hx hy k hn hp V x y hu hf r
  let A : D.CoGrothendieck := ⟨V,x⟩
  let B' : D.CoGrothendieck := ⟨V,y⟩
  let L := sliceExtensionTotalComparison Q.fullsubcategory
  let J := ι (sliceExtension Q.fullsubcategory) V
  let l : G.obj A ≅ G.obj B' := L.mapIso (J.mapIso r)
  have hl : l.hom.base.left ≫ eqToHom (hy B') = eqToHom (hy A) := by
    exact sliceExtensionFibreBase Q.fullsubcategory (J.map r.hom) V rfl rfl rfl (hy A) (hy B')
  have hr := associatedDiagramLift U X Y cover P Q π hsq u F G hx hy k hn hp V x y hu hf
    (fun a => sliceExtensionFibreBase P.fullsubcategory ((map f).map ((ι D V).map a))
      V rfl rfl rfl (hx A) (hx B'))
    (fun a => sliceExtensionFibreBase Q.fullsubcategory ((map g).map ((ι D V).map a))
      V rfl rfl rfl (hy A) (hy B'))
    l hl
  have he (a : x ⟶ y) : G.map ((ι D V).map a) = l.hom ↔
      (g.app ⟨op V⟩).toFunctor.map a = r.hom :=
    sliceExtensionFibreMapEq Q.fullsubcategory g V a r.hom
  obtain ⟨a,ha,huq⟩ := hr
  exact ⟨a,(he a).mp ha,fun b hb => huq b ((he b).mpr hb)⟩

end HodgeAtoms
