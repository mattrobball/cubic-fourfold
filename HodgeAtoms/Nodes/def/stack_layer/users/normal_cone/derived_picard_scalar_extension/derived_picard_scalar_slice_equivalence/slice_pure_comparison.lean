module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.reindexTransition
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.reindex_constraints

/-!
# The two restrictions of a scalar diagram to a slice

A diagram over the scalars of `O` can be restricted to `C/U` in two ways: first to the scalars of
`O|_{C/U}` and then to scalar one, or first to scalar one and then to `C/U`. Both give the same
categories and the same transition functors; this file records the comparison between them, with
identity components.
-/

public section

set_option linter.style.haveILetI false

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe u v w u' v'

private theorem comp_units {K : Type*} [Category* K] {a b : K} {f g : a ⟶ b} (h : g = f) :
    (𝟙 a ≫ 𝟙 a) ≫ g = f ≫ 𝟙 b ≫ 𝟙 b := by
  subst h
  simp only [Category.comp_id, Category.id_comp]

private theorem comp_units' {K : Type*} [Category* K] {a b : K} {f g : a ⟶ b} {n : b ⟶ b}
    (h : g = f) (hn : n = 𝟙 b) :
    (𝟙 a ≫ 𝟙 a) ≫ g = f ≫ 𝟙 b ≫ (𝟙 b ≫ 𝟙 b) ≫ 𝟙 b ≫ n ≫ 𝟙 b := by
  subst h hn
  simp only [Category.comp_id, Category.id_comp]

private theorem map_units {K L : Type*} [Category* K] [Category* L] (F : K ⥤ L) (a : K) :
    F.map (𝟙 a ≫ 𝟙 a) = 𝟙 (F.obj a) := by
  rw [Category.comp_id, CategoryTheory.Functor.map_id]

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (O : Sheaf J RingCat.{w})
  (U : C) (H : PicardStackDiagram.{_, _, u', v'} (Grothendieck (scalarMonoids O.obj)))

set_option quotPrecheck false in
local notation "pur" => (multiplicativeScalarRestrictionSection O.obj).toFunctor
set_option quotPrecheck false in
local notation "purU" => (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor
set_option quotPrecheck false in
local notation "kₛ" => Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op
set_option quotPrecheck false in
local notation "k" => (Over.forget U).op

private theorem slicePure_mapId (V : (Over U)ᵒᵖ) (z : H.diagram.obj ⟨(pur).obj ((k).obj V)⟩) :
    ((((H.reindex pur).reindex k).diagram.mapId ⟨V⟩).hom.toNatTrans.app z) =
      (((H.reindex kₛ).reindex purU).diagram.mapId ⟨V⟩).hom.toNatTrans.app z := by
  have h₁ := (reindex_mapId_hom_app k (H.reindex pur).diagram V z).trans
    (congrArg (_ ≫ ·) (reindex_mapId_hom_app pur H.diagram ((k).obj V) z))
  have h₂ := (reindex_mapId_hom_app purU (H.reindex kₛ).diagram V z).trans
    (congrArg (_ ≫ ·) (reindex_mapId_hom_app kₛ H.diagram ((purU).obj V) z))
  exact (h₁.trans (eqToHom_trans_assoc _ _ _)).trans
    (h₂.trans (eqToHom_trans_assoc _ _ _)).symm

private theorem slicePure_mapComp {V V' V'' : (Over U)ᵒᵖ} (f : V ⟶ V') (g : V' ⟶ V'')
    (z : H.diagram.obj ⟨(pur).obj ((k).obj V)⟩) :
    ((((H.reindex pur).reindex k).diagram.mapComp f.toLoc g.toLoc).hom.toNatTrans.app z) =
      (((H.reindex kₛ).reindex purU).diagram.mapComp f.toLoc g.toLoc).hom.toNatTrans.app z := by
  have h₁ := (reindex_mapComp_hom_app k (H.reindex pur).diagram f g z).trans
    (congrArg (_ ≫ ·) (reindex_mapComp_hom_app pur H.diagram ((k).map f) ((k).map g) z))
  have h₂ := (reindex_mapComp_hom_app purU (H.reindex kₛ).diagram f g z).trans
    (congrArg (_ ≫ ·) (reindex_mapComp_hom_app kₛ H.diagram ((purU).map f) ((purU).map g) z))
  exact (h₁.trans (eqToHom_trans_assoc _ _ _)).trans
    (h₂.trans (eqToHom_trans_assoc _ _ _)).symm

set_option backward.isDefEq.respectTransparency false in
/-- The transformation, with identity components, between the two restrictions of a scalar diagram
to a slice. -/
noncomputable abbrev slicePureTransformation :
    Pseudofunctor.StrongTrans ((H.reindex kₛ).reindex purU).diagram
      ((H.reindex pur).reindex k).diagram where
  app X := 𝟙 _
  naturality {X Y} f := Bicategory.rightUnitor (((H.reindex kₛ).reindex purU).diagram.map f) ≪≫
    (Bicategory.leftUnitor (((H.reindex pur).reindex k).diagram.map f)).symm
  naturality_naturality {X Y} {f g} θ := by
    obtain rfl := obj_ext_of_isDiscrete θ
    obtain rfl : θ = 𝟙 f := Subsingleton.elim _ _
    simp only [PrelaxFunctor.map₂_id]
    erw [Bicategory.id_whiskerRight, Bicategory.whiskerLeft_id]
    simp only [Category.id_comp, Category.comp_id]
  naturality_id X := by
    obtain ⟨V⟩ := X
    apply Cat.Hom₂.ext
    ext z
    exact comp_units (slicePure_mapId O U H V z)
  naturality_comp {X Y Z} f g := by
    obtain ⟨V⟩ := X
    obtain ⟨V'⟩ := Y
    obtain ⟨V''⟩ := Z
    obtain ⟨f⟩ := f
    obtain ⟨g⟩ := g
    apply Cat.Hom₂.ext
    ext z
    exact comp_units' (slicePure_mapComp O U H f g z)
      (map_units (((H.reindex pur).reindex k).diagram.map g.toLoc).toFunctor _)

variable (h : H.Transition)

/-- The comparison, with identity components, between the two restrictions of a scalar diagram to a
slice: first to the scalars of the slice and then to scalar one, or first to scalar one and then to
the slice. -/
@[blueprint "slice_pure_comparison"]
noncomputable abbrev slicePureComparison :
    ((H.reindex (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op)).reindex
        (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor).Hom
      ((H.reindex (multiplicativeScalarRestrictionSection O.obj).toFunctor).reindex
        (Over.forget U).op)
      (PicardStackDiagram.reindexTransition
        (multiplicativeScalarRestrictionSection (O.over U).obj).toFunctor
        (PicardStackDiagram.reindexTransition
          (Grothendieck.pre (scalarMonoids O.obj) (Over.forget U).op) h))
      (PicardStackDiagram.reindexTransition (Over.forget U).op
        (PicardStackDiagram.reindexTransition
          (multiplicativeScalarRestrictionSection O.obj).toFunctor h)) where
  toStrongTrans := slicePureTransformation O U H
  braided X := by
    letI := ((H.reindex kₛ).reindex purU).monoidal X
    letI := ((H.reindex kₛ).reindex purU).symmetric X
    exact (inferInstance : (𝟭 (((H.reindex kₛ).reindex purU).diagram.obj X)).Braided)
  naturalityMonoidal {X Y} f := by
    letI := ((H.reindex kₛ).reindex purU).monoidal X
    letI := ((H.reindex kₛ).reindex purU).monoidal Y
    letI := ((H.reindex kₛ).reindex purU).symmetric X
    letI := ((H.reindex kₛ).reindex purU).symmetric Y
    letI := PicardStackDiagram.reindexTransition purU
      (PicardStackDiagram.reindexTransition kₛ h) f
    exact (inferInstance : NatTrans.IsMonoidal
      ((((H.reindex kₛ).reindex purU).diagram.map f).toFunctor.rightUnitor.hom ≫
        (((H.reindex kₛ).reindex purU).diagram.map f).toFunctor.leftUnitor.inv))

/-- The naturality isomorphisms of the comparison are identities on objects. -/
theorem slicePureTransformation_naturality_inv_app {X Y : LocallyDiscrete (Over U)ᵒᵖ} (f : X ⟶ Y)
    (z : H.diagram.obj ⟨(pur).obj ((k).obj X.as)⟩) :
    ((slicePureTransformation O U H).naturality f).inv.toNatTrans.app z = 𝟙 _ :=
  Category.comp_id (𝟙 _)

end HodgeAtoms.Stack
