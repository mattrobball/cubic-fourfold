module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_stable_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.family
public import HodgeAtoms.Nodes.def.stack_layer.two_cell_of_faithful_total
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality_public.totalModificationComponent_naturality
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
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

theorem markedCurveIsoBase (m : Fin n) {x y : P.fullsubcategory.CoGrothendieck}
    (a : x.base.left = y.base.left)
    (e : x.fiber.obj.of.obj.curve.total ≅ y.fiber.obj.of.obj.curve.total)
    (hb : e.hom ≫ y.fiber.obj.of.obj.curve.toBase =
      x.fiber.obj.of.obj.curve.toBase ≫ eqToHom a)
    (hf : x.fiber.obj.of.obj.map ≫ pullback.fst p x.base.hom =
      e.hom ≫ y.fiber.obj.of.obj.map ≫ pullback.fst p y.base.hom ≫ 𝟙 Y) :
    x.base = y.base := by
  have h := congrArg (fun z => z ≫ p) hf
  dsimp only at h
  rw [Category.comp_id, Category.assoc, pullback.condition, ← Category.assoc,
    x.fiber.obj.of.obj.w, Category.assoc, Category.assoc, pullback.condition,
    ← Category.assoc y.fiber.obj.of.obj.map, y.fiber.obj.of.obj.w,
    ← Category.assoc, hb, Category.assoc] at h
  have t := congrArg (fun z => x.fiber.obj.of.obj.curve.marking m ≫ z) h
  have k : x.base.hom = eqToHom a ≫ y.base.hom := by
    simpa only [← Category.assoc, x.fiber.obj.of.obj.curve.marking_comp_toBase, Category.id_comp] using t
  suffices ∀ (A D : Over B) (a : A.left = D.left), A.hom = eqToHom a ≫ D.hom → A = D from
    this _ _ a k
  rintro ⟨L,⟨⟨⟩⟩,s⟩ ⟨R,⟨⟨⟩⟩,t⟩ h
  change L = R at h
  subst R
  change s = 𝟙 _ ≫ t → _
  rw [Category.id_comp]
  rintro rfl
  rfl

/-- A natural comparison over the identity target is exactly an isomorphism of families. -/
@[blueprint "HodgeAtoms.Stack.MarkedFamilyComparison.iso_iff"]
theorem MarkedFamilyComparison.iso_iff (m : Fin n)
    (F G : X ⟶ sliceExtension P.fullsubcategory) :
    MarkedFamilyComparison P P F G (𝟙 Y) ↔ Nonempty (F ≅ G) := by
  let A := CoGrothendieck.map F ⋙ sliceExtensionTotalComparison P.fullsubcategory
  let D := CoGrothendieck.map G ⋙ sliceExtensionTotalComparison P.fullsubcategory
  let t := sliceExtensionTotalComparisonProjection P.fullsubcategory
  constructor
  · intro h
    obtain ⟨e,hn,hk⟩ := h.exists_curve
    have lift (x : X.CoGrothendieck) : ∃ i : A.obj x ≅ D.obj x,
        i.hom.base.left ≫ t.hom.app ((CoGrothendieck.map G).obj x) =
          t.hom.app ((CoGrothendieck.map F).obj x) ∧
        markedMapTotalCurveMap P i.hom = (e x).hom := by
      obtain ⟨a,hb,hs,hf⟩ := hk x
      have ha := markedCurveIsoBase P m a (e x) hb hf
      obtain ⟨i,hi,hc⟩ := markedMapTotalCurveMap_lift P ha (e x)
        (by rw [Over.eqToHom_left]; exact hb) (by rw [Over.eqToHom_left]; exact hs)
        (by rw [Category.comp_id] at hf; exact hf.symm)
      refine ⟨i,?_,hc⟩
      rw [hi,Over.eqToHom_left]
      change eqToHom a ≫ eqToHom ((CoGrothendieck.map G).obj x).fiber.property =
        eqToHom ((CoGrothendieck.map F).obj x).fiber.property
      rw [eqToHom_trans]
    choose i hi hc using lift
    have nat : ∀ {x y} (f : x ⟶ y), A.map f ≫ (i y).hom = (i x).hom ≫ D.map f := by
      intro x y f
      apply markedMapTotalCurveMap_ext P
      · change (A.map f).base.left ≫ (i y).hom.base.left =
          (i x).hom.base.left ≫ (D.map f).base.left
        apply (cancel_mono (t.hom.app ((CoGrothendieck.map G).obj y))).mp
        have l : (A.map f).base.left ≫ t.hom.app ((CoGrothendieck.map F).obj y) =
            t.hom.app ((CoGrothendieck.map F).obj x) ≫ f.base :=
          t.hom.naturality ((CoGrothendieck.map F).map f)
        have r : (D.map f).base.left ≫ t.hom.app ((CoGrothendieck.map G).obj y) =
            t.hom.app ((CoGrothendieck.map G).obj x) ≫ f.base :=
          t.hom.naturality ((CoGrothendieck.map G).map f)
        rw [Category.assoc, hi, l, Category.assoc, r, ← Category.assoc, hi]
      · rw [markedMapTotalCurveMap_comp, markedMapTotalCurveMap_comp, hc, hc]
        exact hn f
    obtain ⟨τ,_⟩ := exists_strongTransIso_of_totalComparison F G (NatIso.ofComponents i nat)
      (by
        intro x
        apply IsHomLift.of_commsq _ _ _ ((CoGrothendieck.map F).obj x).fiber.property
          ((CoGrothendieck.map G).obj x).fiber.property
        exact (hi x).trans (Category.comp_id _).symm)
    exact ⟨τ⟩
  · rintro ⟨τ⟩
    let c : A ≅ D := Functor.isoWhiskerRight
      (NatIso.ofComponents (totalModificationComponent τ) (fun f =>
        totalModificationComponent_naturality τ f)) (sliceExtensionTotalComparison P.fullsubcategory)
    let L : P.fullsubcategory.CoGrothendieck ⥤ Scheme.{0} :=
      { obj := fun x => x.fiber.obj.of.obj.curve.total
        map := fun f => markedMapTotalCurveMap P f
        map_id := markedMapTotalCurveMap_id P
        map_comp := markedMapTotalCurveMap_comp P }
    constructor
    refine ⟨fun x => L.mapIso (c.app x), ?_, ?_⟩
    · intro x y f
      exact (Functor.isoWhiskerRight c L).hom.naturality f
    intro x
    let a := ((CoGrothendieck.map F).obj x).fiber.property.trans
      ((CoGrothendieck.map G).obj x).fiber.property.symm
    have ha : (c.hom.app x).base.left = eqToHom a := by
      apply (cancel_mono (eqToHom ((CoGrothendieck.map G).obj x).fiber.property)).mp
      rw [eqToHom_trans]
      have H := t.hom.naturality (totalModificationComponent τ x).hom
      exact H.trans (Category.comp_id _)
    have h := markedMapTotalCurveMap_comm P (c.hom.app x)
    rw [ha] at h
    refine ⟨a,h.1,h.2.1,?_⟩
    rw [Category.comp_id]
    exact h.2.2.symm

end HodgeAtoms.Stack
