module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torsor_section_translator_over_equivariant_map
public import HodgeAtoms.Nodes.Concepts.torsor_total_projection

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Two natural diagrams of lifts over the same point have a single
natural group change. Each component is the inverse-shear coordinate. -/
@[blueprint "torsor_diagram_section_translator"]
def torsorDiagramSectionTranslator {S : Scheme.{u}} (G : Grp (Over S))
    {D : Type*} [Category* D] (V : D ⥤ Over S)
    (R : D ⥤ (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck) :
    let Q := R ⋙ torsorTotalSpace G
    let E := Q ⋙ Mod.forget (D := Over S) G.X
    let π := Functor.whiskerLeft R (torsorTotalProjection G)
    ∀ s₀ s₁ : V ⟶ E, s₀ ≫ π = s₁ ≫ π →
      {g : V ⟶ (Functor.const D).obj G.X // ∀ x,
        let r : QuotientStackObj G.X (Over.mk (𝟙 S)) (R.obj x).base := (R.obj x).fiber
        letI := r.act
        let a : V.obj x ⟶ r.E := s₀.app x
        let b : V.obj x ⟶ r.E := s₁.app x
        let m : V.obj x ⟶ G.X := g.app x
        m • a = b ∧ ∀ h : V.obj x ⟶ G.X, h • a = b → h = m} := by
  intro Q E π s₀ s₁ same
  let r (x : D) : QuotientStackObj G.X (Over.mk (𝟙 S)) (R.obj x).base := (R.obj x).fiber
  let τ (x : D) :=
    letI := (r x).act
    letI := (r x).isTorsor
    fppfTorsorSectionTranslator (G := G.X) (r x).π (s₀.app x) (s₁.app x) (NatTrans.congr_app same x)
  refine ⟨{ app := fun x => (τ x).val, naturality := ?_ }, fun x => (τ x).property⟩
  intro x y f
  change V.map f ≫ (τ y).val = (τ x).val ≫ 𝟙 _
  rw [Category.comp_id]
  let := (r x).act
  let := (r y).act
  let := (r x).isTorsor
  let := (r y).isTorsor
  let m := (Q.map f).hom
  let : IsModHom G.X m := (Q.map f).isModHom
  exact (torsorSectionTranslatorOverEquivariantMap (G := G.X) (r x).π (r y).π m (V.map f)
    (s₀.app x) (s₁.app x) (s₀.app y) (s₁.app y) (NatTrans.congr_app same x)
    (NatTrans.congr_app same y) (s₀.naturality f) (s₁.naturality f)).symm

end HodgeAtoms.Stack
