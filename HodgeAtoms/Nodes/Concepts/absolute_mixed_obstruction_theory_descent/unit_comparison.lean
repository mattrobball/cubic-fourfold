module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.unit_triangle.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.section_triangle
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.labels.api

public section
open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u v w

attribute [local irreducible] pointedQuotientEvaluationFunctor coherentActionUnitLabelledDiagram

/-- Reconstruct the marked unit and the pointed diagram with the same chart. -/
theorem sectionUnitIso_of_chart {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (hc :
    ∃ Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A,
    ∀ {D : Type v} [Category.{w} D] (Y : D ⥤ StackActionQuotientTotal G A)
      (e : Dᵒᵖ ⥤ A.action.Grothendieck)
      (l : ∀ x, SchemeActionLabels G ((torsorTotalSpace G).obj (Y.obj x).base))
      (i : ∀ x, (Y.obj x).fiber.val.obj (l x) ≅ e.obj (op x)),
    (∀ x, IsIso ((l x).fiber.down.as ≫ (Y.obj x).base.fiber.π)) →
    (∀ {x y : D} (f : x ⟶ y), ∃ m : l y ⟶
        (schemeActionLabelsMap G ((torsorTotalSpace G).map (Y.map f).base)).obj (l x),
      ((i y).hom ≫ e.map f.op ≫ (i x).inv) ≫ totalFiberApp G (Y.map f) (l x) =
        (Y.obj y).fiber.val.map m) → Nonempty (e.rightOp ⋙ Φ ≅ Y))
    {D : Type v} [Category.{w} D] (Y : D ⥤ StackActionQuotientTotal G A) :
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let R := Y ⋙ Pseudofunctor.CoGrothendieck.forget _
    let B := R ⋙ Pseudofunctor.CoGrothendieck.forget H
    let E := R ⋙ torsorTotalSpace G ⋙ Mod.forget (D := Over S) G.X
    ∀ s : B ⟶ E,
      let e := pointedQuotientEvaluationFunctor G A X.property.1 Y s
      let d := coherentActionUnitLabelledDiagram A X.property.1 B e.val e.property.1
      let j := (stackActionQuotient_unit_marked_exists G X A).choose
      s ≫ Functor.whiskerLeft R (torsorTotalProjection G) = 𝟙 _ →
        Nonempty (d.val ⋙ Pseudofunctor.CoGrothendieck.map j ⋙
          (stackActionQuotientSlicePresentation G X A).2.val.functor ≅ Y) := by
  intro H R B E s e d j hs
  obtain ⟨Φ, chart⟩ := hc
  let l : ∀ x, SchemeActionLabels G ((torsorTotalSpace G).obj (Y.obj x).base) :=
    fun x => unitLabel (s.app x)
  have sec (x : D) : IsIso ((l x).fiber.down.as ≫ (Y.obj x).base.fiber.π) := by
    have h : (l x).fiber.down.as ≫ (Y.obj x).base.fiber.π = 𝟙 (B.obj x) :=
      NatTrans.congr_app hs x
    rw [h]
    exact (Iso.refl (B.obj x)).isIso_hom
  obtain ⟨left⟩ := chart Y e.val l (fun x => eqToIso (e.property.2.1 x).symm)
    sec (pointedSection_labelTriangle G A X.property.1 Y s)
  obtain ⟨N, θ, k, i, hk, ht⟩ := unitSection_labelTriangle G X A
  obtain ⟨right⟩ := chart (d.val ⋙ N) (d.val.op ⋙ actionSectionFunctor A X.property.1)
    (fun x => k (d.val.obj x)) (fun x => i (d.val.obj x))
    (fun x => hk (d.val.obj x)) (fun f => ht (d.val.map f))
  have he : d.val.op ⋙ actionSectionFunctor A X.property.1 = e.val :=
    unitLabelledDiagram_actionSection A X.property.1 B e.val e.property.1
  rw [he] at right
  exact ⟨Functor.isoWhiskerLeft d.val θ ≪≫ right.symm ≪≫ left⟩

end HodgeAtoms.Stack
