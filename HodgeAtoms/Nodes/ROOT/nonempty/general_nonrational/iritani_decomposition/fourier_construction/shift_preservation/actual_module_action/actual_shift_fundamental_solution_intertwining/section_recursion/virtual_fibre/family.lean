module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

variable {X : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}} {n : ℕ}
  {B C D Y Z W : Scheme.{0}} {p : Y ⟶ B} {q : Z ⟶ C} {r : W ⟶ D}
  (P : (markedMapSlicePseudofunctor p n).ObjectProperty) [P.IsClosedUnderMapObj]
  (Q : (markedMapSlicePseudofunctor q n).ObjectProperty) [Q.IsClosedUnderMapObj]

/-- A natural identification of marked curves over the tests of X under which
the first family of maps is the second followed by u. -/
@[blueprint "HodgeAtoms.Stack.MarkedFamilyComparison"]
structure MarkedFamilyComparison (F : X ⟶ sliceExtension P.fullsubcategory)
    (G : X ⟶ sliceExtension Q.fullsubcategory) (u : Z ⟶ Y) : Prop where
  /-- The curve isomorphisms preserve projection, sections and target map. -/
  exists_curve :
    let A := CoGrothendieck.map F ⋙ sliceExtensionTotalComparison P.fullsubcategory
    let L := CoGrothendieck.map G ⋙ sliceExtensionTotalComparison Q.fullsubcategory
    ∃ e : ∀ x, (A.obj x).fiber.obj.of.obj.curve.total ≅ (L.obj x).fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap P (A.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap Q (L.map f)) ∧
      ∀ x, ∃ h : (A.obj x).base.left = (L.obj x).base.left,
           let a := eqToHom h
           (e x).hom ≫ (L.obj x).fiber.obj.of.obj.curve.toBase =
             (A.obj x).fiber.obj.of.obj.curve.toBase ≫ a ∧
           (∀ k, (A.obj x).fiber.obj.of.obj.curve.marking k ≫ (e x).hom =
             a ≫ (L.obj x).fiber.obj.of.obj.curve.marking k) ∧
           (A.obj x).fiber.obj.of.obj.map ≫ pullback.fst p (A.obj x).base.hom =
             (e x).hom ≫ (L.obj x).fiber.obj.of.obj.map ≫ pullback.fst q (L.obj x).base.hom ≫ u

variable {P Q} {R : (markedMapSlicePseudofunctor r n).ObjectProperty} [R.IsClosedUnderMapObj]
  {F : X ⟶ sliceExtension P.fullsubcategory} {G : X ⟶ sliceExtension Q.fullsubcategory}
  {H : X ⟶ sliceExtension R.fullsubcategory} {u : Z ⟶ Y} {v : W ⟶ Z} {w : W ⟶ Y}

theorem MarkedFamilyComparison.precomp (h : MarkedFamilyComparison P Q F G u)
    {X' : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}} (a : X' ⟶ X) :
    MarkedFamilyComparison P Q (a ≫ F) (a ≫ G) u := by
  obtain ⟨e, hn, hk⟩ := h.exists_curve
  constructor
  dsimp only
  rw [CoGrothendieck.map_comp_eq, CoGrothendieck.map_comp_eq]
  exact ⟨fun x => e ((CoGrothendieck.map a).obj x),
    fun f => hn ((CoGrothendieck.map a).map f), fun x => hk ((CoGrothendieck.map a).obj x)⟩

theorem MarkedFamilyComparison.comp (h : MarkedFamilyComparison P Q F G u)
    (k : MarkedFamilyComparison Q R G H v) (hw : v ≫ u = w) :
    MarkedFamilyComparison P R F H w := by
  obtain ⟨e, hn, hk⟩ := h.exists_curve
  obtain ⟨d, dn, dk⟩ := k.exists_curve
  constructor
  refine ⟨fun x => e x ≪≫ d x, ?_, ?_⟩
  · intro x y f
    simp only [Iso.trans_hom, ← Category.assoc, hn f]
    rw [Category.assoc, dn, Category.assoc]
  intro x
  obtain ⟨hx,a,b,c⟩ := hk x
  obtain ⟨hy,l,m,t⟩ := dk x
  refine ⟨hx.trans hy, ?_⟩
  dsimp only [Iso.trans_hom]
  refine ⟨?_, fun i => ?_, ?_⟩
  · rw [Category.assoc, l, ← Category.assoc, a, Category.assoc, eqToHom_trans]
  · rw [← Category.assoc, b, Category.assoc, m, ← Category.assoc, eqToHom_trans]
  · rw [c, ← hw]
    simpa only [Category.assoc] using congrArg (fun z => (e x).hom ≫ z ≫ u) t

theorem MarkedFamilyComparison.cancel (h : MarkedFamilyComparison P Q F G u)
    (k : MarkedFamilyComparison P R F H w) [Mono u] (hw : v ≫ u = w) :
    MarkedFamilyComparison Q R G H v := by
  obtain ⟨e, hn, hk⟩ := h.exists_curve
  obtain ⟨d, dn, dk⟩ := k.exists_curve
  constructor
  refine ⟨fun x => (e x).symm ≪≫ d x, ?_, ?_⟩
  · intro x y f
    apply (cancel_epi (e x).hom).mp
    simp only [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, ← hn f,
      Iso.hom_inv_id, Category.id_comp]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, dn]
  intro x
  obtain ⟨hx,a,b,c⟩ := hk x
  obtain ⟨hy,l,m,t⟩ := dk x
  refine ⟨hx.symm.trans hy, ?_⟩
  dsimp only [Iso.trans_hom, Iso.symm_hom]
  refine ⟨?_, fun i => ?_, ?_⟩
  · apply (cancel_epi (e x).hom).mp
    rw [← Category.assoc, Iso.hom_inv_id_assoc, l, ← Category.assoc, a,
      Category.assoc, eqToHom_trans]
  · have eq := congrArg (fun z => z ≫ (e x).inv ≫ (d x).hom) (b i)
    dsimp only at eq
    rw [Category.assoc, Iso.hom_inv_id_assoc, m] at eq
    have aux := congrArg (fun z => (eqToHom hx.symm) ≫ z) eq.symm
    simpa only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] using aux
  · apply (cancel_mono u).mp
    apply (cancel_epi (e x).hom).mp
    simp only [Category.assoc, hw, Iso.hom_inv_id_assoc]
    exact c.symm.trans t

end HodgeAtoms.Stack
