module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.torsor_label_projection_fully_faithful
import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.SchemeActionLabels

public section

open CategoryTheory Opposite AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The total space of an fppf torsor covers the base in the fppf topology of the slice. -/
private theorem torsor_mem_fppfTopology {S : Scheme.{u}} {G T T' E : Over S} [GrpObj G]
    [ModObj G E] (π : E ⟶ T) [IsFppfGTorsor (G := G) π] (e : T = T') :
    Sieve.generate (Presieve.singleton (π ≫ eqToHom e)) ∈ Scheme.fppfTopology.over S T' := by
  subst e
  have := IsFppfGTorsor.isFlat (G := G) (π := π)
  have := IsFppfGTorsor.isSurjective (G := G) (π := π)
  have := IsFppfGTorsor.locallyOfFinitePresentation (G := G) (π := π)
  rw [eqToHom_refl, Category.comp_id, Scheme.fppfTopology.mem_over_iff]
  refine GrothendieckTopology.superset_covering _ ?_
    (Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage π.left))
  rintro W k ⟨V, l, _, ⟨⟩, rfl⟩
  rw [Sieve.overEquiv_iff]
  exact ⟨E, Over.homMk l (by simp), π, ⟨⟩, by ext; rfl⟩

/-- The base arrows of a cocone on the labelled points of a torsor cover the base. -/
theorem torsorLabels_mem_fppfTopology {S : Scheme.{u}} (H : Grp (Over S)) {T U : Over S}
    (q : QuotientStackObj H.X (Over.mk (𝟙 S)) T) (e : T = U)
    (W : SchemeActionLabels H { X := q.E, mod := q.act } ⥤ (Over S)ᵒᵖ)
    (w : W ≅ Grothendieck.forget _ ⋙ Grothendieck.forget _)
    (b : ∀ l, op U ⟶ W.obj l)
    (hb : ∀ l, b l = ((show l.base.base.unop ⟶ q.E from l.fiber.down.as) ≫
      q.π ≫ eqToHom e).op ≫ w.inv.app l) :
    Sieve.ofArrows (fun l => (W.obj l).unop) (fun l => (b l).unop) ∈
      Scheme.fppfTopology.over S U := by
  refine GrothendieckTopology.superset_covering _ ?_
    (torsor_mem_fppfTopology (G := H.X) q.π e)
  rintro V k ⟨V', l, _, ⟨⟩, rfl⟩
  let m : SchemeActionLabels H { X := q.E, mod := q.act } :=
    ⟨(yonedaGrp.obj H).singleObjSection.toFunctor.obj (op q.E), ⟨⟨𝟙 q.E⟩⟩⟩
  let j : q.E ⟶ (W.obj m).unop := (w.hom.app m).unop
  refine ⟨_, l ≫ j, (b m).unop, ⟨m⟩, ?_⟩
  let i : (W.obj m).unop ⟶ q.E := (w.inv.app m).unop
  have hu : j ≫ i = 𝟙 _ :=
    congrArg Quiver.Hom.unop (w.inv_hom_id_app m)
  have hm : (b m).unop = i ≫ 𝟙 q.E ≫ q.π ≫ eqToHom e :=
    congrArg Quiver.Hom.unop (hb m)
  rw [hm, Category.assoc, reassoc_of% hu, Category.id_comp]

/-- Two labelled points of a torsor whose base arrows agree on a test object are compared by a
labelled point over that test object. -/
theorem torsorLabels_exists_comparison {S : Scheme.{u}} (H : Grp (Over S)) {T U : Over S}
    (q : QuotientStackObj H.X (Over.mk (𝟙 S)) T) (e : T = U)
    (W : SchemeActionLabels H { X := q.E, mod := q.act } ⥤ (Over S)ᵒᵖ)
    (w : W ≅ Grothendieck.forget _ ⋙ Grothendieck.forget _)
    (b : ∀ l, op U ⟶ W.obj l)
    (hb : ∀ l, b l = ((show l.base.base.unop ⟶ q.E from l.fiber.down.as) ≫
      q.π ≫ eqToHom e).op ≫ w.inv.app l)
    (l₁ l₂ : SchemeActionLabels H { X := q.E, mod := q.act }) (Y : Over S)
    (k₁ : Y ⟶ (W.obj l₁).unop) (k₂ : Y ⟶ (W.obj l₂).unop)
    (h : k₁ ≫ (b l₁).unop = k₂ ≫ (b l₂).unop) :
    ∃ (m : _) (a₁ : l₁ ⟶ m) (a₂ : l₂ ⟶ m) (j : Y ⟶ (W.obj m).unop),
      j ≫ (W.map a₁).unop = k₁ ∧ j ≫ (W.map a₂).unop = k₂ := by
  let Q : Mod (Over S) H.X := { X := q.E, mod := q.act }
  let v₁ : (W.obj l₁).unop ⟶ l₁.base.base.unop := (w.inv.app l₁).unop
  let v₂ : (W.obj l₂).unop ⟶ l₂.base.base.unop := (w.inv.app l₂).unop
  let y₁ : Y ⟶ l₁.base.base.unop := k₁ ≫ v₁
  let y₂ : Y ⟶ l₂.base.base.unop := k₂ ≫ v₂
  let s₁ : l₁.base.base.unop ⟶ q.E := l₁.fiber.down.as
  let s₂ : l₂.base.base.unop ⟶ q.E := l₂.fiber.down.as
  have h' : (y₁ ≫ s₁) ≫ q.π = (y₂ ≫ s₂) ≫ q.π := by
    have e₁ : (b l₁).unop = v₁ ≫ s₁ ≫ q.π ≫ eqToHom e :=
      congrArg Quiver.Hom.unop (hb l₁)
    have e₂ : (b l₂).unop = v₂ ≫ s₂ ≫ q.π ≫ eqToHom e :=
      congrArg Quiver.Hom.unop (hb l₂)
    rw [e₁, e₂] at h
    rw [← cancel_mono (eqToHom e)]
    simpa only [y₁, y₂, Category.assoc] using h
  let m : SchemeActionLabels H Q :=
    ⟨(yonedaGrp.obj H).singleObjSection.toFunctor.obj (op Y), ⟨⟨y₂ ≫ s₂⟩⟩⟩
  let p := actionLabelInvariantProjection H Q q.π
    (IsFppfGTorsor.actOver (G := H.X) (π := q.π))
  let ff : p.FullyFaithful := torsorLabelProjectionFullyFaithful H Q q.π
  let f₁ : p.obj l₁ ⟶ p.obj m := Quiver.Hom.op
    (Over.homMk y₁ ((Category.assoc _ _ _).symm.trans h') :
      Over.mk ((y₂ ≫ s₂) ≫ q.π) ⟶ Over.mk (s₁ ≫ q.π))
  let f₂ : p.obj l₂ ⟶ p.obj m := Quiver.Hom.op
    (Over.homMk y₂ (Category.assoc _ _ _).symm :
      Over.mk ((y₂ ≫ s₂) ≫ q.π) ⟶ Over.mk (s₂ ≫ q.π))
  let a₁ := ff.preimage f₁
  let a₂ := ff.preimage f₂
  have ha₁ : a₁.base.base = y₁.op :=
    congrArg (fun f => Quiver.Hom.op (Over.Hom.left (Quiver.Hom.unop f))) (ff.map_preimage f₁)
  have ha₂ : a₂.base.base = y₂.op :=
    congrArg (fun f => Quiver.Hom.op (Over.Hom.left (Quiver.Hom.unop f))) (ff.map_preimage f₂)
  let j : Y ⟶ (W.obj m).unop := (w.hom.app m).unop
  have hw {l : SchemeActionLabels H Q} (a : l ⟶ m)
      (y : Y ⟶ l.base.base.unop) (ha : a.base.base = y.op) :
      j ≫ (W.map a).unop = y ≫ (w.hom.app l).unop :=
    (congrArg Quiver.Hom.unop (w.hom.naturality a)).trans
      (congrArg (fun f => Quiver.Hom.unop f ≫ (w.hom.app l).unop) ha)
  have hi (l) : (w.inv.app l).unop ≫ (w.hom.app l).unop = 𝟙 _ :=
    congrArg Quiver.Hom.unop (w.hom_inv_id_app l)
  refine ⟨m, a₁, a₂, j, ?_, ?_⟩
  · exact (hw a₁ y₁ ha₁).trans ((Category.assoc _ _ _).trans
      ((congrArg (k₁ ≫ ·) (hi l₁)).trans (Category.comp_id k₁)))
  · exact (hw a₂ y₂ ha₂).trans ((Category.assoc _ _ _).trans
      ((congrArg (k₂ ≫ ·) (hi l₂)).trans (Category.comp_id k₂)))

end HodgeAtoms.Stack
