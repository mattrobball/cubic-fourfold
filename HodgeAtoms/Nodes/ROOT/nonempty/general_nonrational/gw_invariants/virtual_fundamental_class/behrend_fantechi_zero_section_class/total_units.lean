module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cg_hom_comp_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom

public section

open CategoryTheory Opposite MonoidalCategory Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u v w a b t s

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{a, b}}
  (L : StructureSheafLinearPicardStack J O P)

set_option backward.isDefEq.respectTransparency false in
/-- The monoidal units of restriction compose in the total category. -/
theorem totalUnitArrow_comp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    letI := L.monoidal
    letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete Cᵒᵖ} (h : c ⟶ d),
      (P.map h).toFunctor.Monoidal)
    let obj : C → P.CoGrothendieck := fun c => ⟨c, 𝟙_ (P.obj ⟨op c⟩)⟩
    let arrow : ∀ {c d : C}, (c ⟶ d) → (obj c ⟶ obj d) :=
      fun h => ⟨h, Functor.LaxMonoidal.ε (P.map h.op.toLoc).toFunctor⟩
    arrow (f ≫ g) = arrow f ≫ arrow g := by
    letI := L.monoidal
    letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete Cᵒᵖ} (h : c ⟶ d),
      (P.map h).toFunctor.Monoidal)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    letI := L.restrictionCompMonoidal g f
    have hu : Functor.LaxMonoidal.ε (P.map (g.op.toLoc ≫ f.op.toLoc)).toFunctor ≫
        (P.mapComp g.op.toLoc f.op.toLoc).hom.toNatTrans.app (𝟙_ (P.obj ⟨op z⟩)) =
        Functor.LaxMonoidal.ε ((P.map g.op.toLoc).toFunctor ⋙
          (P.map f.op.toLoc).toFunctor) := NatTrans.IsMonoidal.unit
    rw [Functor.LaxMonoidal.comp_ε] at hu
    change Functor.LaxMonoidal.ε (P.map (g.op.toLoc ≫ f.op.toLoc)).toFunctor =
      (Functor.LaxMonoidal.ε (P.map f.op.toLoc).toFunctor ≫
        (P.map f.op.toLoc).toFunctor.map (Functor.LaxMonoidal.ε (P.map g.op.toLoc).toFunctor) ≫
        (P.mapComp g.op.toLoc f.op.toLoc).inv.toNatTrans.app (𝟙_ (P.obj ⟨op z⟩))) ≫ 𝟙 _
    rw [Category.comp_id, ← Category.assoc, ← hu, Category.assoc,
      Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Any prescribed isomorphism of base functors lifts between two families
of Picard units. The fibre identifications must respect restriction. -/
theorem exists_iso_of_total_units {D : Type t} [Category.{s} D]
    (F G : D ⥤ P.CoGrothendieck)
    (α : F ⋙ Pseudofunctor.CoGrothendieck.forget P ≅
      G ⋙ Pseudofunctor.CoGrothendieck.forget P) :
    letI := L.monoidal
    letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete Cᵒᵖ} (f : c ⟶ d),
      (P.map f).toFunctor.Monoidal)
    let unit := fun (H : D ⥤ P.CoGrothendieck) =>
      ∃ i : ∀ x, (H.obj x).fiber ≅ 𝟙_ (P.obj ⟨op (H.obj x).base⟩),
        ∀ {x y} (f : x ⟶ y), (H.map f).fiber ≫
          (P.map (H.map f).base.op.toLoc).toFunctor.map (i y).hom =
          (i x).hom ≫ Functor.LaxMonoidal.ε (P.map (H.map f).base.op.toLoc).toFunctor
    unit F → unit G → ∃ e : F ≅ G, ∀ x, (e.hom.app x).base = α.hom.app x := by
  letI := L.monoidal
  letI := (L.restrictionMonoidal : ∀ {c d : LocallyDiscrete Cᵒᵖ} (f : c ⟶ d),
    (P.map f).toFunctor.Monoidal)
  intro unit hF hG
  let obj : C → P.CoGrothendieck := fun x => ⟨x, 𝟙_ (P.obj ⟨op x⟩)⟩
  let arrow : ∀ {x y : C}, (x ⟶ y) → (obj x ⟶ obj y) :=
    fun f => ⟨f, Functor.LaxMonoidal.ε (P.map f.op.toLoc).toFunctor⟩
  have hid (x : C) : arrow (𝟙 x) = 𝟙 (obj x) := by
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    letI := L.restrictionIdMonoidal x
    change Functor.LaxMonoidal.ε (P.map (𝟙 (LocallyDiscrete.mk (op x)))).toFunctor =
      (P.mapId ⟨op x⟩).inv.toNatTrans.app (𝟙_ (P.obj ⟨op x⟩)) ≫ 𝟙 _
    rw [Category.comp_id]
    apply (cancel_mono ((P.mapId ⟨op x⟩).hom.toNatTrans.app (𝟙_ (P.obj ⟨op x⟩)))).mp
    have hu : Functor.LaxMonoidal.ε (P.map (𝟙 (LocallyDiscrete.mk (op x)))).toFunctor ≫
        (P.mapId ⟨op x⟩).hom.toNatTrans.app (𝟙_ (P.obj ⟨op x⟩)) =
        Functor.LaxMonoidal.ε (𝟭 (P.obj ⟨op x⟩)) := NatTrans.IsMonoidal.unit
    rw [hu, Functor.LaxMonoidal.id_ε, Cat.Hom.inv_hom_id_toNatTrans_app]
    rfl
  have hcomp {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
      arrow (f ≫ g) = arrow f ≫ arrow g := totalUnitArrow_comp L f g
  let Z : C ⥤ P.CoGrothendieck :=
    { obj := obj, map := arrow, map_id := hid, map_comp := hcomp }
  have compare (H : D ⥤ P.CoGrothendieck) (h : unit H) :
      ∃ i : H ≅ (H ⋙ Pseudofunctor.CoGrothendieck.forget P) ⋙ Z,
        (∀ x, (i.hom.app x).base = 𝟙 (H.obj x).base) ∧
        (∀ x, (i.inv.app x).base = 𝟙 (H.obj x).base) := by
    obtain ⟨i, hi⟩ := h
    refine ⟨NatIso.ofComponents (fun x => (ι P (H.obj x).base).mapIso (i x)) ?_,
      fun _ => rfl, fun _ => rfl⟩
    intro x y f
    exact (cgHom_comp_ι_map (G := P) (H.map f).base (H.map f).fiber (i y).hom).trans
      ((congrArg (fun k => Pseudofunctor.CoGrothendieck.Hom.mk (F := P)
        (X := H.obj x) (Y := obj (H.obj y).base) (H.map f).base k) (hi f)).trans
        (ι_map_comp_cgHom (G := P) (H.map f).base (i x).hom
          (y := (obj (H.obj y).base).fiber)
          (Functor.LaxMonoidal.ε (P.map (H.map f).base.op.toLoc).toFunctor)).symm)
  obtain ⟨i, hi, _⟩ := compare F hF
  obtain ⟨j, _, hj⟩ := compare G hG
  refine ⟨i ≪≫ Functor.isoWhiskerRight α Z ≪≫ j.symm, fun x => ?_⟩
  change (i.hom.app x).base ≫ α.hom.app x ≫ (j.inv.app x).base = _
  rw [hi x, hj x, Category.id_comp]
  exact Category.comp_id (α.hom.app x)

end HodgeAtoms.Stack
