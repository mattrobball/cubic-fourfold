module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CatFiberedInGroupoids
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverBase
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverIso
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

-- Read the formula in an API equation without copying its object and morphism data.
local notation:max "formula% " h:arg => (fun {a b : _} (_ : a = b) => b) h

local notation "totalProjection" => (fun B S hS 𝒳 => formula% (toBigFppfProj_def B S hS 𝒳))
local notation "totalFunctor" => (fun B S hS {𝒳 𝒴} (p : StackOver.Hom 𝒳 𝒴) =>
  formula% (toBigFppfFunctor_def B S hS p))

/-- The explicit total-category actions commute with the projections to the site. -/
private theorem totalFunctor_comp_proj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {𝒳 𝒴 : StackOver S} (p : StackOver.Hom 𝒳 𝒴) :
    totalFunctor B S hS p ⋙ totalProjection B S hS 𝒴 = totalProjection B S hS 𝒳 := by
  simpa only [toBigFppfFunctor_def, toBigFppfProj_def] using toBigFppfFunctor_comp_proj B S hS p

set_option backward.isDefEq.respectTransparency false in
/-- The comparison isomorphism at `a`, for a big fppf site `B`, a scheme `S` with
`hS : B.Contains S`, stacks `𝒳, 𝒴, 𝒵` over `S` and morphisms `f : 𝒳 ⟶ 𝒵`,
`g : 𝒴 ⟶ 𝒵`. Here `a` is an object of the restricted total category of the project
2-fibre product `StackOver.twoFibreProduct f g`, with first projection
`StackOver.twoFibreProductFst f g` and second projection
`StackOver.twoFibreProductSnd f g`. The isomorphism in the restricted total category
of `𝒵` goes from the image of `a` under the functor induced by the first projection
followed by `f` to the image of `a` under the functor induced by the second projection
followed by `g`. Its forward morphism lies over `𝟙 a.base`, with fibre component
`a.fiber.iso.hom` followed by the component at `g_U(a.fiber.snd)` (where `U` underlies
`a.base` and `g_U` is the fibre functor of `g` over `U`) of the inverse of the unit
comparison of `𝒵`, namely `(Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId
(.mk (op a.base.left.obj)))).inv`. Its inverse lies over `𝟙 a.base`, with fibre
component `a.fiber.iso.inv` followed by the component at `f_U(a.fiber.fst)` of that
same inverse unit comparison. -/
private noncomputable def tfpCmpIsoAt (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 𝒵 : StackOver S} (f : StackOver.Hom 𝒳 𝒵) (g : StackOver.Hom 𝒴 𝒵)
    (a : ToBigFppfObj B S hS (StackOver.twoFibreProduct f g)) :
    (totalFunctor B S hS (StackOver.twoFibreProductFst f g) ⋙
        totalFunctor B S hS f).obj a ≅
      (totalFunctor B S hS (StackOver.twoFibreProductSnd f g) ⋙
        totalFunctor B S hS g).obj a where
  hom :=
    { base := 𝟙 a.base
      fiber := a.fiber.iso.hom ≫
        (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (.mk (op a.base.left.obj)))).inv.app
          ((g.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.snd) }
  inv :=
    { base := 𝟙 a.base
      fiber := a.fiber.iso.inv ≫
        (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (.mk (op a.base.left.obj)))).inv.app
          ((f.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.fst) }
  hom_inv_id := by
    let G := 𝒵.X.toSchPseudofunctor
    let a' : Pseudofunctor.CoGrothendieck G :=
      ⟨a.base.left.obj, (f.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.fst⟩
    let b' : Pseudofunctor.CoGrothendieck G :=
      ⟨a.base.left.obj, (g.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.snd⟩
    let h' : a' ⟶ b' :=
      ⟨𝟙 a.base.left.obj, a.fiber.iso.hom ≫ (Cat.Hom.toNatIso (G.mapId _)).inv.app _⟩
    let i' : b' ⟶ a' :=
      ⟨𝟙 a.base.left.obj, a.fiber.iso.inv ≫ (Cat.Hom.toNatIso (G.mapId _)).inv.app _⟩
    have key : h' ≫ i' = 𝟙 a' := by
      ext
      · show 𝟙 a.base.left.obj ≫ 𝟙 a.base.left.obj = 𝟙 a.base.left.obj; simp
      · simp only [h', i', a', b', Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
          Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber, Category.assoc,
          Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom, CategoryTheory.op_id,
          Quiver.Hom.id_toLoc]
        simp only [Functor.map_comp, Category.assoc, CategoryTheory.op_id,
          Quiver.Hom.id_toLoc]
        have hnat := (G.mapId (.mk (op a.base.left.obj))).inv.toNatTrans.naturality
          a.fiber.iso.inv
        simp only [Cat.Hom.id_toFunctor, Functor.id_map] at hnat
        erw [reassoc_of% hnat.symm]
        simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
        have hunit2 : (G.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.app
              ((f.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.fst) ≫
            (G.map (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).toFunctor.map
              ((G.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.app
                ((f.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.fst)) ≫
            (G.mapComp (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))
              (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).inv.toNatTrans.app
              ((f.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.fst) =
            (G.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.app
              ((f.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.fst) := by
          rw [G.mapComp_id_left_inv_app]
          simp [Category.assoc, ← Functor.map_comp, PrelaxFunctor.map₂_eqToHom,
            Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
            Cat.Hom.inv_hom_id_toNatTrans_app, PrelaxFunctor.map₂_id]
          erw [PrelaxFunctor.map₂_id]
          simp
        simp only [Category.assoc]
        erw [hunit2]
        simp
    have hfib : ∀ {u v : a' ⟶ a'} (h : u = v),
        u.fiber = v.fiber ≫ eqToHom (by rw [h]) := fun h => by subst h; simp
    refine ToBigFppfHom.ext (by change 𝟙 a.base ≫ 𝟙 a.base = 𝟙 a.base; simp) ?_
    dsimp only
    rw [toBigFppfObj_comp_fiber, toBigFppfObj_id_fiber]
    exact hfib key
  inv_hom_id := by
    let G := 𝒵.X.toSchPseudofunctor
    let a' : Pseudofunctor.CoGrothendieck G :=
      ⟨a.base.left.obj, (f.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.fst⟩
    let b' : Pseudofunctor.CoGrothendieck G :=
      ⟨a.base.left.obj, (g.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.snd⟩
    let h' : a' ⟶ b' :=
      ⟨𝟙 a.base.left.obj, a.fiber.iso.hom ≫ (Cat.Hom.toNatIso (G.mapId _)).inv.app _⟩
    let i' : b' ⟶ a' :=
      ⟨𝟙 a.base.left.obj, a.fiber.iso.inv ≫ (Cat.Hom.toNatIso (G.mapId _)).inv.app _⟩
    have key : i' ≫ h' = 𝟙 b' := by
      ext
      · show 𝟙 a.base.left.obj ≫ 𝟙 a.base.left.obj = 𝟙 a.base.left.obj; simp
      · simp only [h', i', a', b', Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
          Pseudofunctor.CoGrothendieck.categoryStruct_id_fiber, Category.assoc,
          Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom, CategoryTheory.op_id,
          Quiver.Hom.id_toLoc]
        simp only [Functor.map_comp, Category.assoc, CategoryTheory.op_id,
          Quiver.Hom.id_toLoc]
        have hnat := (G.mapId (.mk (op a.base.left.obj))).inv.toNatTrans.naturality
          a.fiber.iso.hom
        simp only [Cat.Hom.id_toFunctor, Functor.id_map] at hnat
        erw [reassoc_of% hnat.symm]
        simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        have hunit2 : (G.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.app
              ((g.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.snd) ≫
            (G.map (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).toFunctor.map
              ((G.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.app
                ((g.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.snd)) ≫
            (G.mapComp (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))
              (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).inv.toNatTrans.app
              ((g.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.snd) =
            (G.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.app
              ((g.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.snd) := by
          rw [G.mapComp_id_left_inv_app]
          simp [Category.assoc, ← Functor.map_comp, PrelaxFunctor.map₂_eqToHom,
            Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
            Cat.Hom.inv_hom_id_toNatTrans_app, PrelaxFunctor.map₂_id]
          erw [PrelaxFunctor.map₂_id]
          simp
        simp only [Category.assoc]
        erw [hunit2]
        simp
    have hfib : ∀ {u v : b' ⟶ b'} (h : u = v),
        u.fiber = v.fiber ≫ eqToHom (by rw [h]) := fun h => by subst h; simp
    refine ToBigFppfHom.ext (by change 𝟙 a.base ≫ 𝟙 a.base = 𝟙 a.base; simp) ?_
    dsimp only
    rw [toBigFppfObj_comp_fiber, toBigFppfObj_id_fiber]
    exact hfib key

set_option backward.isDefEq.respectTransparency false in
/-- The comparison natural isomorphism `fst ≫ f ≅ snd ≫ g` on restricted total
categories. For a big fppf site `B`, a scheme `S` with `hS : B.Contains S`, stacks
`𝒳, 𝒴, 𝒵` over `S` and morphisms `f : 𝒳 ⟶ 𝒵`, `g : 𝒴 ⟶ 𝒵`, this is the natural
isomorphism, with both functors defined using this site `B` and containment `hS`
(via `totalFunctor B S hS`), between the functor on the restricted total category
of `StackOver.twoFibreProduct f g` induced by its first projection
`StackOver.twoFibreProductFst f g` followed by `f` and that induced by its second
projection `StackOver.twoFibreProductSnd f g` followed by `g`, with components
`tfpCmpIsoAt B S hS f g`. -/
private noncomputable def tfpCmpNatIso (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 𝒵 : StackOver S} (f : StackOver.Hom 𝒳 𝒵) (g : StackOver.Hom 𝒴 𝒵) :
    totalFunctor B S hS (StackOver.twoFibreProductFst f g) ⋙ totalFunctor B S hS f ≅
      totalFunctor B S hS (StackOver.twoFibreProductSnd f g) ⋙
        totalFunctor B S hS g :=
  NatIso.ofComponents (tfpCmpIsoAt B S hS f g) (by
    intro a b m
    let G := 𝒵.X.toSchPseudofunctor
    let a' : Pseudofunctor.CoGrothendieck G :=
      ⟨a.base.left.obj, (f.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.fst⟩
    let bmid' : Pseudofunctor.CoGrothendieck G :=
      ⟨b.base.left.obj, (f.left.app (.mk (op b.base.left.obj))).toFunctor.obj b.fiber.fst⟩
    let amid' : Pseudofunctor.CoGrothendieck G :=
      ⟨a.base.left.obj, (g.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.snd⟩
    let b' : Pseudofunctor.CoGrothendieck G :=
      ⟨b.base.left.obj, (g.left.app (.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd⟩
    let h1 : a' ⟶ bmid' :=
      ⟨m.base.left.hom,
        ((totalFunctor B S hS (StackOver.twoFibreProductFst f g) ⋙
          totalFunctor B S hS f).map m).fiber⟩
    let h2 : bmid' ⟶ b' :=
      ⟨𝟙 b.base.left.obj, b.fiber.iso.hom ≫ (Cat.Hom.toNatIso (G.mapId _)).inv.app _⟩
    let h3 : a' ⟶ amid' :=
      ⟨𝟙 a.base.left.obj, a.fiber.iso.hom ≫ (Cat.Hom.toNatIso (G.mapId _)).inv.app _⟩
    let k1 : amid' ⟶ b' :=
      ⟨m.base.left.hom,
        ((totalFunctor B S hS (StackOver.twoFibreProductSnd f g) ⋙
          totalFunctor B S hS g).map m).fiber⟩
    have key : h1 ≫ h2 = h3 ≫ k1 := by
      ext
      · show m.base.left.hom ≫ 𝟙 b.base.left.obj = 𝟙 a.base.left.obj ≫ m.base.left.hom
        simp
      · simp only [h1, h2, h3, k1, a', bmid', amid', b',
          Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber, Category.assoc,
          Cat.Hom.toNatIso_inv, Cat.Hom.toNatIso_hom, CategoryTheory.op_id,
          Quiver.Hom.id_toLoc]
        simp only [Functor.comp_map, Functor.map_comp, Category.assoc]
        change ((f.left.app (.mk (op a.base.left.obj))).toFunctor.map m.fiber.fst ≫
            (f.left.app (.mk (op a.base.left.obj))).toFunctor.map
              (𝟙 ((𝒳.X.toSchPseudofunctor.map m.base.left.hom.op.toLoc).toFunctor.obj
                b.fiber.fst)) ≫
            (Cat.Hom.toNatIso (f.left.naturality m.base.left.hom.op.toLoc)).hom.app
              b.fiber.fst ≫
            (G.map m.base.left.hom.op.toLoc).toFunctor.map b.fiber.iso.hom ≫
            (G.map m.base.left.hom.op.toLoc).toFunctor.map
              ((G.mapId (LocallyDiscrete.mk (op b.base.left.obj))).inv.toNatTrans.app
                ((g.left.app (.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) ≫
            (G.mapComp (𝟙 (LocallyDiscrete.mk (op b.base.left.obj)))
              m.base.left.hom.op.toLoc).inv.toNatTrans.app
              ((g.left.app (.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) =
          (a.fiber.iso.hom ≫
            (G.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.app
              ((g.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.snd) ≫
            (G.map (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).toFunctor.map
              ((g.left.app (.mk (op a.base.left.obj))).toFunctor.map m.fiber.snd) ≫
            (G.map (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).toFunctor.map
              ((g.left.app (.mk (op a.base.left.obj))).toFunctor.map
                (𝟙 ((𝒴.X.toSchPseudofunctor.map m.base.left.hom.op.toLoc).toFunctor.obj
                  b.fiber.snd))) ≫
            (G.map (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).toFunctor.map
              ((Cat.Hom.toNatIso (g.left.naturality m.base.left.hom.op.toLoc)).hom.app
                b.fiber.snd) ≫
            (G.mapComp m.base.left.hom.op.toLoc
              (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).inv.toNatTrans.app
              ((g.left.app (.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd) ≫
            eqToHom (by simp))
        simp only [Cat.Hom.toNatIso_hom]
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          CategoryTheory.Functor.map_id]
        conv_lhs => rw [← Category.assoc, Category.comp_id]
        conv_rhs =>
          arg 2
          arg 2
          arg 2
          rw [Category.id_comp]
        have hw0 := m.fiber.w
        have hw1 := TauCeti.Stack.twoFiberProduct.map_iso_hom.{u + 1, u} f.left g.left
          m.base.left.hom.op.toLoc b.fiber
        have hw2 : (f.left.app (.mk (op a.base.left.obj))).toFunctor.map m.fiber.fst ≫
              (f.left.naturality m.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.fst ≫
              (G.map m.base.left.hom.op.toLoc).toFunctor.map b.fiber.iso.hom =
            a.fiber.iso.hom ≫
              (g.left.app (.mk (op a.base.left.obj))).toFunctor.map m.fiber.snd ≫
              (g.left.naturality m.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.snd := by
          erw [hw1, Cat.Hom.hom_inv_id_toNatTrans_app_assoc, reassoc_of% hw0]
          rfl
        have hnatR : (G.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.app
              ((g.left.app (.mk (op a.base.left.obj))).toFunctor.obj a.fiber.snd) ≫
            (G.map (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).toFunctor.map
              ((g.left.app (.mk (op a.base.left.obj))).toFunctor.map m.fiber.snd) ≫
            (G.map (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).toFunctor.map
              ((g.left.naturality m.base.left.hom.op.toLoc).hom.toNatTrans.app
                b.fiber.snd) =
          ((g.left.app (.mk (op a.base.left.obj))).toFunctor.map m.fiber.snd ≫
              (g.left.naturality m.base.left.hom.op.toLoc).hom.toNatTrans.app
                b.fiber.snd) ≫
            (G.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.app
              ((G.map m.base.left.hom.op.toLoc).toFunctor.obj
                ((g.left.app (.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) := by
          have h := (G.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.naturality
            ((g.left.app (.mk (op a.base.left.obj))).toFunctor.map m.fiber.snd ≫
              (g.left.naturality m.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.snd)
          simp only [Cat.Hom.id_toFunctor, Functor.id_map] at h
          erw [← CategoryTheory.Functor.map_comp, ← h]
          rfl
        have hLunit : (G.map m.base.left.hom.op.toLoc).toFunctor.map
              ((G.mapId (LocallyDiscrete.mk (op b.base.left.obj))).inv.toNatTrans.app
                ((g.left.app (.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) ≫
            (G.mapComp (𝟙 (LocallyDiscrete.mk (op b.base.left.obj)))
              m.base.left.hom.op.toLoc).inv.toNatTrans.app
              ((g.left.app (.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd) =
          (G.map₂ (Bicategory.leftUnitor m.base.left.hom.op.toLoc).inv).toNatTrans.app
            ((g.left.app (.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd) := by
          erw [G.mapComp_id_left_inv_app]
          simp [Category.assoc, ← CategoryTheory.Functor.map_comp, PrelaxFunctor.map₂_eqToHom,
            Bicategory.Strict.leftUnitor_eqToIso, Cat.Hom.inv_hom_id_toNatTrans_app]
        have hRunit : (G.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.app
              ((G.map m.base.left.hom.op.toLoc).toFunctor.obj
                ((g.left.app (.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) ≫
            (G.mapComp m.base.left.hom.op.toLoc
              (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).inv.toNatTrans.app
              ((g.left.app (.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd) =
          (G.map₂ (Bicategory.rightUnitor m.base.left.hom.op.toLoc).inv).toNatTrans.app
            ((g.left.app (.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd) := by
          erw [G.mapComp_id_right_inv_app]
          simp [Category.assoc, ← CategoryTheory.Functor.map_comp, PrelaxFunctor.map₂_eqToHom,
            Bicategory.Strict.rightUnitor_eqToIso, Cat.Hom.inv_hom_id_toNatTrans_app]
        erw [reassoc_of% hw2, reassoc_of% hnatR, hLunit, reassoc_of% hRunit]
        simp [Category.assoc, PrelaxFunctor.map₂_eqToHom,
          Bicategory.Strict.leftUnitor_eqToIso, Bicategory.Strict.rightUnitor_eqToIso,
          ← eqToHom_trans]
        erw [PrelaxFunctor.map₂_id]
    have hfib : ∀ {u v : a' ⟶ b'} (h : u = v),
        u.fiber = v.fiber ≫ eqToHom (by rw [h]) := fun h => by subst h; simp
    refine ToBigFppfHom.ext (by change m.base ≫ 𝟙 b.base = 𝟙 a.base ≫ m.base; simp) ?_
    dsimp only
    rw [toBigFppfObj_comp_fiber, toBigFppfObj_comp_fiber]
    exact hfib key)

/-- The comparison isomorphism is vertical over the identity of the base. -/
private theorem tfpCmpVert (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 𝒵 : StackOver S} (f : StackOver.Hom 𝒳 𝒵) (g : StackOver.Hom 𝒴 𝒵)
    (a : ToBigFppfObj B S hS (StackOver.twoFibreProduct f g)) :
    (totalProjection B S hS 𝒵).IsHomLift (𝟙 a.base) ((tfpCmpNatIso B S hS f g).hom.app a) := by
  show (totalProjection B S hS 𝒵).IsHomLift (𝟙 a.base) (tfpCmpIsoAt B S hS f g a).hom
  refine IsHomLift.of_fac' (totalProjection B S hS 𝒵) (𝟙 a.base) (tfpCmpIsoAt B S hS f g a).hom
    (rfl : a.base = a.base) (rfl : a.base = a.base) ?_
  show 𝟙 a.base = eqToHom _ ≫ 𝟙 a.base ≫ eqToHom _
  simp

/-- The comparison functor into the canonical 2-fibre product `TwoFibreProductOver`,
obtained from `CategoryTheory.TwoFibreProductOver.lift`. -/
private noncomputable def tfpCmpFun (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 𝒵 : StackOver S} (f : StackOver.Hom 𝒳 𝒵) (g : StackOver.Hom 𝒴 𝒵) :
    ToBigFppfObj B S hS (StackOver.twoFibreProduct f g) ⥤
      Stacks.CategoryTheory.TwoFibreProductOver (totalProjection B S hS 𝒳) (totalProjection B S hS 𝒴)
        (totalProjection B S hS 𝒵) (totalFunctor B S hS f) (totalFunctor B S hS g) :=
  Stacks.CategoryTheory.TwoFibreProductOver.lift (totalProjection B S hS 𝒳) (totalProjection B S hS 𝒴)
    (totalProjection B S hS 𝒵) (totalFunctor B S hS f) (totalFunctor B S hS g)
    (totalProjection B S hS (StackOver.twoFibreProduct f g))
    (totalFunctor B S hS (StackOver.twoFibreProductFst f g))
    (totalFunctor B S hS (StackOver.twoFibreProductSnd f g))
    (totalFunctor_comp_proj B S hS (StackOver.twoFibreProductFst f g))
    (totalFunctor_comp_proj B S hS (StackOver.twoFibreProductSnd f g))
    (tfpCmpNatIso B S hS f g) (tfpCmpVert B S hS f g)

/-- The comparison functor is faithful: a morphism of the project 2-fibre product is
determined by its two components. -/
private theorem tfpCmpFunFaithful (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 𝒵 : StackOver S} (f : StackOver.Hom 𝒳 𝒵) (g : StackOver.Hom 𝒴 𝒵) :
    (tfpCmpFun B S hS f g).Faithful := by
  have hHmap : ∀ {a b : ToBigFppfObj B S hS (StackOver.twoFibreProduct f g)} (m : a ⟶ b),
      (totalFunctor B S hS (StackOver.twoFibreProductFst f g)).map m =
        ⟨m.base, m.fiber.fst⟩ := by
    intro a b m
    have hleft : (StackOver.twoFibreProductFst f g).left =
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left g.left := rfl
    have hnapp : ∀ {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : X ⟶ Y)
        (Z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left g.left).obj X),
        (Cat.Hom.toNatIso
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left g.left).naturality u)).hom.app Z =
          𝟙 _ := fun u Z => rfl
    refine ToBigFppfHom.ext rfl ?_
    show m.fiber.fst ≫
        (Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left g.left).naturality
          m.base.left.hom.op.toLoc)).hom.app b.fiber = m.fiber.fst ≫ eqToHom _
    erw [hnapp]
    congr 1
  have hKmap : ∀ {a b : ToBigFppfObj B S hS (StackOver.twoFibreProduct f g)} (m : a ⟶ b),
      (totalFunctor B S hS (StackOver.twoFibreProductSnd f g)).map m =
        ⟨m.base, m.fiber.snd⟩ := by
    intro a b m
    have hleft : (StackOver.twoFibreProductSnd f g).left =
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left g.left := rfl
    have hnapp : ∀ {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : X ⟶ Y)
        (Z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left g.left).obj X),
        (Cat.Hom.toNatIso
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left g.left).naturality u)).hom.app Z =
          𝟙 _ := fun u Z => rfl
    refine ToBigFppfHom.ext rfl ?_
    show m.fiber.snd ≫
        (Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left g.left).naturality
          m.base.left.hom.op.toLoc)).hom.app b.fiber = m.fiber.snd ≫ eqToHom _
    erw [hnapp]
    congr 1
  refine ⟨?_⟩
  intro a b h h' he
  obtain ⟨hb1, hf1⟩ := h
  obtain ⟨hb2, hf2⟩ := h'
  have ha : (totalFunctor B S hS (StackOver.twoFibreProductFst f g)).map ⟨hb1, hf1⟩ =
      (totalFunctor B S hS (StackOver.twoFibreProductFst f g)).map ⟨hb2, hf2⟩ :=
    congrArg Stacks.CategoryTheory.TwoFibreProductOver.Hom.a he
  have hb : (totalFunctor B S hS (StackOver.twoFibreProductSnd f g)).map ⟨hb1, hf1⟩ =
      (totalFunctor B S hS (StackOver.twoFibreProductSnd f g)).map ⟨hb2, hf2⟩ :=
    congrArg Stacks.CategoryTheory.TwoFibreProductOver.Hom.b he
  rw [hHmap, hHmap] at ha
  rw [hKmap, hKmap] at hb
  injection ha with hbase hf1eq
  injection hb with _ hf2eq
  subst hbase
  refine ToBigFppfHom.ext rfl ?_
  apply Limits.CategoricalPullback.hom_ext
  · rw [eq_of_heq hf1eq]; simp
  · rw [eq_of_heq hf2eq]; simp

set_option backward.isDefEq.respectTransparency false in
/-- The comparison functor is full: a morphism of the canonical 2-fibre product between
two objects in the image comes from a morphism of the project 2-fibre product. -/
private theorem tfpCmpFunFull (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 𝒵 : StackOver S} (f : StackOver.Hom 𝒳 𝒵) (g : StackOver.Hom 𝒴 𝒵) :
    (tfpCmpFun B S hS f g).Full := by
  have hHmap : ∀ {a b : ToBigFppfObj B S hS (StackOver.twoFibreProduct f g)} (m : a ⟶ b),
      (totalFunctor B S hS (StackOver.twoFibreProductFst f g)).map m =
        ⟨m.base, m.fiber.fst⟩ := by
    intro a b m
    have hleft : (StackOver.twoFibreProductFst f g).left =
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left g.left := rfl
    have hnapp : ∀ {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : X ⟶ Y)
        (Z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left g.left).obj X),
        (Cat.Hom.toNatIso
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left g.left).naturality u)).hom.app Z =
          𝟙 _ := fun u Z => rfl
    refine ToBigFppfHom.ext rfl ?_
    show m.fiber.fst ≫
        (Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left g.left).naturality
          m.base.left.hom.op.toLoc)).hom.app b.fiber = m.fiber.fst ≫ eqToHom _
    erw [hnapp]
    congr 1
  have hKmap : ∀ {a b : ToBigFppfObj B S hS (StackOver.twoFibreProduct f g)} (m : a ⟶ b),
      (totalFunctor B S hS (StackOver.twoFibreProductSnd f g)).map m =
        ⟨m.base, m.fiber.snd⟩ := by
    intro a b m
    have hleft : (StackOver.twoFibreProductSnd f g).left =
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left g.left := rfl
    have hnapp : ∀ {X Y : LocallyDiscrete Scheme.{u}ᵒᵖ} (u : X ⟶ Y)
        (Z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left g.left).obj X),
        (Cat.Hom.toNatIso
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left g.left).naturality u)).hom.app Z =
          𝟙 _ := fun u Z => rfl
    refine ToBigFppfHom.ext rfl ?_
    show m.fiber.snd ≫
        (Cat.Hom.toNatIso ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left g.left).naturality
          m.base.left.hom.op.toLoc)).hom.app b.fiber = m.fiber.snd ≫ eqToHom _
    erw [hnapp]
    congr 1
  refine ⟨?_⟩
  intro a b Φ
  have ha_base : Φ.a.base = Φ.hbase := by
    haveI := Φ.ha
    show (totalProjection B S hS 𝒳).map Φ.a = Φ.hbase
    rw [IsHomLift.fac' (totalProjection B S hS 𝒳) Φ.hbase Φ.a]
    show 𝟙 a.base ≫ Φ.hbase ≫ 𝟙 b.base = Φ.hbase
    rw [Category.id_comp]
    exact Category.comp_id _
  have hb_base : Φ.b.base = Φ.hbase := by
    haveI := Φ.hb
    show (totalProjection B S hS 𝒴).map Φ.b = Φ.hbase
    rw [IsHomLift.fac' (totalProjection B S hS 𝒴) Φ.hbase Φ.b]
    show 𝟙 a.base ≫ Φ.hbase ≫ 𝟙 b.base = Φ.hbase
    rw [Category.id_comp]
    exact Category.comp_id _
  refine ⟨⟨Φ.hbase, ⟨Φ.a.fiber ≫ eqToHom (congrArg
      (fun k : a.base ⟶ b.base => (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj
        b.fiber.fst) ha_base),
    Φ.b.fiber ≫ eqToHom (congrArg
      (fun k : a.base ⟶ b.base => (𝒴.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj
        b.fiber.snd) hb_base), ?_⟩⟩, ?_⟩
  · have hw := Φ.w
    have hfib : ∀ {X Y : ToBigFppfObj B S hS 𝒵} {u v : X ⟶ Y} (h : u = v),
        u.fiber = v.fiber ≫ eqToHom (by rw [h]) := fun h => by subst h; simp
    have hf := hfib hw
    rw [toBigFppfObj_comp_fiber, toBigFppfObj_comp_fiber] at hf
    change ((totalFunctor B S hS f).map Φ.a).fiber ≫
        (𝒵.X.toSchPseudofunctor.map Φ.a.base.left.hom.op.toLoc).toFunctor.map
          (b.fiber.iso.hom ≫ (Cat.Hom.toNatIso
            (𝒵.X.toSchPseudofunctor.mapId (.mk (op b.base.left.obj)))).inv.app _) ≫
        (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapComp
          (𝟙 b.base.left.obj).op.toLoc Φ.a.base.left.hom.op.toLoc)).inv.app _ =
      ((a.fiber.iso.hom ≫ (Cat.Hom.toNatIso
          (𝒵.X.toSchPseudofunctor.mapId (.mk (op a.base.left.obj)))).inv.app _) ≫
        (𝒵.X.toSchPseudofunctor.map (𝟙 a.base.left.obj).op.toLoc).toFunctor.map
          ((totalFunctor B S hS g).map Φ.b).fiber ≫
        (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapComp Φ.b.base.left.hom.op.toLoc
          (𝟙 a.base.left.obj).op.toLoc)).inv.app _) ≫ eqToHom _ at hf
    change ((f.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map Φ.a.fiber ≫
        (f.left.naturality Φ.a.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.fst) ≫
      (𝒵.X.toSchPseudofunctor.map Φ.a.base.left.hom.op.toLoc).toFunctor.map
        (b.fiber.iso.hom ≫ (𝒵.X.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op b.base.left.obj))).inv.toNatTrans.app _) ≫
      (𝒵.X.toSchPseudofunctor.mapComp (𝟙 (LocallyDiscrete.mk (op b.base.left.obj)))
        Φ.a.base.left.hom.op.toLoc).inv.toNatTrans.app
        ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd) =
    ((a.fiber.iso.hom ≫ (𝒵.X.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.app _) ≫
      (𝒵.X.toSchPseudofunctor.map (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).toFunctor.map
        ((g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map Φ.b.fiber ≫
          (g.left.naturality Φ.b.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.snd) ≫
      (𝒵.X.toSchPseudofunctor.mapComp Φ.b.base.left.hom.op.toLoc
        (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).inv.toNatTrans.app
        ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) ≫ eqToHom _ at hf
    erw [𝒵.X.toSchPseudofunctor.mapComp_id_left_inv_app] at hf
    erw [𝒵.X.toSchPseudofunctor.mapComp_id_right_inv_app] at hf
    change ((f.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map Φ.a.fiber ≫
        (Cat.Hom.toNatIso (f.left.naturality Φ.a.base.left.hom.op.toLoc)).hom.app b.fiber.fst) ≫
      (𝒵.X.toSchPseudofunctor.map Φ.a.base.left.hom.op.toLoc).toFunctor.map
        (b.fiber.iso.hom ≫ (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op b.base.left.obj)))).inv.app
          ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) ≫
      (𝒵.X.toSchPseudofunctor.map Φ.a.base.left.hom.op.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op b.base.left.obj)))).hom.app
          ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) ≫
      (𝒵.X.toSchPseudofunctor.map₂ (Bicategory.leftUnitor Φ.a.base.left.hom.op.toLoc).inv).toNatTrans.app
        ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd) =
    ((a.fiber.iso.hom ≫ (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op a.base.left.obj)))).inv.app
        ((g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.obj a.fiber.snd)) ≫
      (𝒵.X.toSchPseudofunctor.map (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).toFunctor.map
        ((g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map Φ.b.fiber ≫
          (Cat.Hom.toNatIso (g.left.naturality Φ.b.base.left.hom.op.toLoc)).hom.app b.fiber.snd) ≫
      (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op a.base.left.obj)))).hom.app
        ((𝒵.X.toSchPseudofunctor.map Φ.b.base.left.hom.op.toLoc).toFunctor.obj
          ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) ≫
      (𝒵.X.toSchPseudofunctor.map₂ (Bicategory.rightUnitor Φ.b.base.left.hom.op.toLoc).inv).toNatTrans.app
        ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) ≫ eqToHom _ at hf
    have hnatR : (𝒵.X.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.app
          ((g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.obj a.fiber.snd) ≫
        (𝒵.X.toSchPseudofunctor.map (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).toFunctor.map
          ((g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map Φ.b.fiber) ≫
        (𝒵.X.toSchPseudofunctor.map (𝟙 (LocallyDiscrete.mk (op a.base.left.obj)))).toFunctor.map
          ((g.left.naturality Φ.b.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.snd) =
      ((g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map Φ.b.fiber ≫
          (g.left.naturality Φ.b.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.snd) ≫
        (𝒵.X.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.app
          ((𝒵.X.toSchPseudofunctor.map Φ.b.base.left.hom.op.toLoc).toFunctor.obj
            ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) := by
      have h := (𝒵.X.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op a.base.left.obj))).inv.toNatTrans.naturality
        ((g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map Φ.b.fiber ≫
          (g.left.naturality Φ.b.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.snd)
      simp only [Cat.Hom.id_toFunctor, Functor.id_map] at h
      erw [← CategoryTheory.Functor.map_comp, ← h]
      rfl
    simp only [Category.assoc, Functor.map_comp] at hf
    erw [reassoc_of% hnatR] at hf
    simp only [← Cat.Hom.toNatIso_inv, ← Cat.Hom.toNatIso_hom] at hf
    have hLunit : (𝒵.X.toSchPseudofunctor.map Φ.a.base.left.hom.op.toLoc).toFunctor.map
          ((𝒵.X.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op b.base.left.obj))).inv.toNatTrans.app
            ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) ≫
        (𝒵.X.toSchPseudofunctor.map Φ.a.base.left.hom.op.toLoc).toFunctor.map
          ((𝒵.X.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op b.base.left.obj))).hom.toNatTrans.app
            ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) ≫
        (𝒵.X.toSchPseudofunctor.map₂ (Bicategory.leftUnitor Φ.a.base.left.hom.op.toLoc).inv).toNatTrans.app
          ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd) =
      (𝒵.X.toSchPseudofunctor.map₂ (Bicategory.leftUnitor Φ.a.base.left.hom.op.toLoc).inv).toNatTrans.app
        ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd) := by
      simp [← CategoryTheory.Functor.map_comp, Cat.Hom.inv_hom_id_toNatTrans_app]
    erw [hLunit] at hf
    have hRunit : (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op a.base.left.obj)))).inv.app
          ((𝒵.X.toSchPseudofunctor.map Φ.b.base.left.hom.op.toLoc).toFunctor.obj
            ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) ≫
        (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (LocallyDiscrete.mk (op a.base.left.obj)))).hom.app
          ((𝒵.X.toSchPseudofunctor.map Φ.b.base.left.hom.op.toLoc).toFunctor.obj
            ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd)) ≫
        (𝒵.X.toSchPseudofunctor.map₂ (Bicategory.rightUnitor Φ.b.base.left.hom.op.toLoc).inv).toNatTrans.app
          ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd) =
      (𝒵.X.toSchPseudofunctor.map₂ (Bicategory.rightUnitor Φ.b.base.left.hom.op.toLoc).inv).toNatTrans.app
        ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj b.fiber.snd) := by
      simp [Cat.Hom.inv_hom_id_toNatTrans_app]
    erw [reassoc_of% hRunit] at hf
    simp only [Cat.Hom.toNatIso_hom] at hf
    have hmapEqF : ∀ {X Y : ↑(𝒳.X.toSchPseudofunctor.obj (.mk (op a.base.left.obj)))} (h : X = Y),
        ((f.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor).map (eqToHom h) =
          eqToHom (congrArg ((f.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.obj) h) := by
      intro X Y h
      cases h
      simp [eqToHom_refl]
    have hmapEqG : ∀ {X Y : ↑(𝒴.X.toSchPseudofunctor.obj (.mk (op a.base.left.obj)))} (h : X = Y),
        ((g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor).map (eqToHom h) =
          eqToHom (congrArg ((g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.obj) h) := by
      intro X Y h
      cases h
      simp [eqToHom_refl]
    change (f.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map
        (Φ.a.fiber ≫ eqToHom (congrArg
          (fun k : a.base ⟶ b.base =>
            (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj b.fiber.fst) ha_base)) ≫
      ((f.left.naturality Φ.hbase.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.fst ≫
        (𝒵.X.toSchPseudofunctor.map Φ.hbase.left.hom.op.toLoc).toFunctor.map b.fiber.iso.hom ≫
        (g.left.naturality Φ.hbase.left.hom.op.toLoc).inv.toNatTrans.app b.fiber.snd) =
    a.fiber.iso.hom ≫ (g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map
      (Φ.b.fiber ≫ eqToHom (congrArg
        (fun k : a.base ⟶ b.base =>
          (𝒴.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj b.fiber.snd) hb_base))
    simp only [Functor.map_comp, hmapEqF, hmapEqG]
    have key1 : ∀ {u v : a.base ⟶ b.base} (h : u = v),
        eqToHom (congrArg ((f.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.obj)
          (congrArg (fun k : a.base ⟶ b.base =>
            (𝒳.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj b.fiber.fst) h)) ≫
          (f.left.naturality v.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.fst =
        (f.left.naturality u.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.fst ≫
          eqToHom (congrArg (fun k : a.base ⟶ b.base =>
            (𝒵.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj
              ((f.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
                b.fiber.fst)) h) := by
      intro u v h
      cases h
      simp [eqToHom_refl]
    have key2 : ∀ {u v : a.base ⟶ b.base} (h : u = v),
        eqToHom (congrArg (fun k : a.base ⟶ b.base =>
          (𝒵.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj
            ((f.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
              b.fiber.fst)) h) ≫
          (𝒵.X.toSchPseudofunctor.map v.left.hom.op.toLoc).toFunctor.map b.fiber.iso.hom =
        (𝒵.X.toSchPseudofunctor.map u.left.hom.op.toLoc).toFunctor.map b.fiber.iso.hom ≫
          eqToHom (congrArg (fun k : a.base ⟶ b.base =>
            (𝒵.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj
              ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
                b.fiber.snd)) h) := by
      intro u v h
      cases h
      simp [eqToHom_refl]
    have key3 : ∀ {u v : a.base ⟶ b.base} (h : u = v),
        eqToHom (congrArg (fun k : a.base ⟶ b.base =>
          (𝒵.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj
            ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
              b.fiber.snd)) h) ≫
          (g.left.naturality v.left.hom.op.toLoc).inv.toNatTrans.app b.fiber.snd =
        (g.left.naturality u.left.hom.op.toLoc).inv.toNatTrans.app b.fiber.snd ≫
          eqToHom (congrArg ((g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.obj)
            (congrArg (fun k : a.base ⟶ b.base =>
              (𝒴.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj b.fiber.snd) h)) := by
      intro u v h
      cases h
      simp [eqToHom_refl]
    have key6 : ∀ {v w : a.base ⟶ b.base} (hv : v = w),
        eqToHom (congrArg ((g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.obj)
          (congrArg (fun k : a.base ⟶ b.base =>
            (𝒴.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj b.fiber.snd) hv)) ≫
          (g.left.naturality w.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.snd =
        (g.left.naturality v.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.snd ≫
          eqToHom (congrArg (fun k : a.base ⟶ b.base =>
            (𝒵.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj
              ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
                b.fiber.snd)) hv) := by
      intro v w hv
      cases hv
      simp [eqToHom_refl]
    simp only [Category.assoc]
    erw [reassoc_of% (key1 ha_base), reassoc_of% (key2 ha_base)]
    erw [key3 ha_base]
    erw [← cancel_mono ((g.left.naturality Φ.hbase.left.hom.op.toLoc).hom.toNatTrans.app
      b.fiber.snd)]
    simp only [Category.assoc]
    erw [key6 ha_base, key6 hb_base]
    simp only [Cat.Hom.inv_hom_id_toNatTrans_app_assoc]
    have step1 : (f.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map Φ.a.fiber ≫
          (f.left.naturality Φ.a.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.fst ≫
          (𝒵.X.toSchPseudofunctor.map Φ.a.base.left.hom.op.toLoc).toFunctor.map
            b.fiber.iso.hom ≫
        eqToHom (congrArg
          (fun k : a.base ⟶ b.base =>
            (𝒵.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj
              ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
                b.fiber.snd)) ha_base) =
      ((f.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map Φ.a.fiber ≫
          (f.left.naturality Φ.a.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.fst ≫
          (𝒵.X.toSchPseudofunctor.map Φ.a.base.left.hom.op.toLoc).toFunctor.map
            b.fiber.iso.hom ≫
          (𝒵.X.toSchPseudofunctor.map₂
            (Bicategory.leftUnitor Φ.a.base.left.hom.op.toLoc).inv).toNatTrans.app
            ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
              b.fiber.snd)) ≫
        eqToHom (congrArg
          (fun t => (𝒵.X.toSchPseudofunctor.map t).toFunctor.obj
            ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
              b.fiber.snd))
          ((Category.id_comp Φ.a.base.left.hom.op.toLoc).trans
            (congrArg (fun k : a.base ⟶ b.base => k.left.hom.op.toLoc) ha_base))) := by
      simp only [Category.assoc]
      congr 1
      simp only [PrelaxFunctor.map₂_eqToHom, eqToIso,
        Bicategory.Strict.leftUnitor_eqToIso, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app,
        eqToHom_trans]
      try congr 1
      try exact Subsingleton.elim _ _
    have hbaseeq : (𝟙 a.base ≫ Φ.b.base) = (Φ.a.base ≫ 𝟙 b.base) :=
      congrArg Pseudofunctor.CoGrothendieck.Hom.base hw.symm
    have step2 : ((f.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map Φ.a.fiber ≫
          (f.left.naturality Φ.a.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.fst ≫
          (𝒵.X.toSchPseudofunctor.map Φ.a.base.left.hom.op.toLoc).toFunctor.map
            b.fiber.iso.hom ≫
          (𝒵.X.toSchPseudofunctor.map₂
            (Bicategory.leftUnitor Φ.a.base.left.hom.op.toLoc).inv).toNatTrans.app
            ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
              b.fiber.snd)) ≫
        eqToHom (congrArg
          (fun t => (𝒵.X.toSchPseudofunctor.map t).toFunctor.obj
            ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
              b.fiber.snd))
          ((Category.id_comp Φ.a.base.left.hom.op.toLoc).trans
            (congrArg (fun k : a.base ⟶ b.base => k.left.hom.op.toLoc) ha_base))) =
      ((a.fiber.iso.hom ≫
          (g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map Φ.b.fiber ≫
          (g.left.naturality Φ.b.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.snd ≫
        (𝒵.X.toSchPseudofunctor.map₂
          (Bicategory.rightUnitor Φ.b.base.left.hom.op.toLoc).inv).toNatTrans.app
          ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
            b.fiber.snd) ≫
        eqToHom (congrArg
          (fun k : a.base ⟶ b.base =>
            (𝒵.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj
              ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
                b.fiber.snd))
          hbaseeq)) ≫
        eqToHom (congrArg
          (fun t => (𝒵.X.toSchPseudofunctor.map t).toFunctor.obj
            ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
              b.fiber.snd))
          ((Category.id_comp Φ.a.base.left.hom.op.toLoc).trans
            (congrArg (fun k : a.base ⟶ b.base => k.left.hom.op.toLoc) ha_base)))) :=
      congrArg (· ≫ _) hf
    have step3 : ((a.fiber.iso.hom ≫
          (g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map Φ.b.fiber ≫
          (g.left.naturality Φ.b.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.snd ≫
        (𝒵.X.toSchPseudofunctor.map₂
          (Bicategory.rightUnitor Φ.b.base.left.hom.op.toLoc).inv).toNatTrans.app
          ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
            b.fiber.snd) ≫
        eqToHom (congrArg
          (fun k : a.base ⟶ b.base =>
            (𝒵.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj
              ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
                b.fiber.snd))
          hbaseeq)) ≫
        eqToHom (congrArg
          (fun t => (𝒵.X.toSchPseudofunctor.map t).toFunctor.obj
            ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
              b.fiber.snd))
          ((Category.id_comp Φ.a.base.left.hom.op.toLoc).trans
            (congrArg (fun k : a.base ⟶ b.base => k.left.hom.op.toLoc) ha_base)))) =
      a.fiber.iso.hom ≫
        (g.left.app (LocallyDiscrete.mk (op a.base.left.obj))).toFunctor.map Φ.b.fiber ≫
        (g.left.naturality Φ.b.base.left.hom.op.toLoc).hom.toNatTrans.app b.fiber.snd ≫
        eqToHom (congrArg
          (fun k : a.base ⟶ b.base =>
            (𝒵.X.toSchPseudofunctor.map k.left.hom.op.toLoc).toFunctor.obj
              ((g.left.app (LocallyDiscrete.mk (op b.base.left.obj))).toFunctor.obj
                b.fiber.snd)) hb_base) := by
      simp only [Category.assoc]
      simp only [eqToHom_trans, PrelaxFunctor.map₂_eqToHom, eqToIso,
        Bicategory.Strict.rightUnitor_eqToIso, Cat.Hom₂.eqToHom_toNatTrans, eqToHom_app,
        PrelaxFunctor.map₂_id, Category.assoc]
      try congr 1
      try exact Subsingleton.elim _ _
    exact step1.trans (step2.trans step3)
  · apply Stacks.CategoryTheory.TwoFibreProductOver.Hom.ext'
    · show (totalFunctor B S hS (StackOver.twoFibreProductFst f g)).map _ = Φ.a
      rw [hHmap]
      refine ToBigFppfHom.ext ha_base.symm ?_
      congr 1
    · show (totalFunctor B S hS (StackOver.twoFibreProductSnd f g)).map _ = Φ.b
      rw [hKmap]
      refine ToBigFppfHom.ext hb_base.symm ?_
      congr 1

/-- The comparison functor is essentially surjective. -/
private theorem tfpCmpFunEssSurj (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 𝒵 : StackOver S} (f : StackOver.Hom 𝒳 𝒵) (g : StackOver.Hom 𝒴 𝒵) :
    (tfpCmpFun B S hS f g).EssSurj := by
  refine Stacks.CategoryTheory.TwoFibreProductOver.essSurj_lift _ _ _ _ _ _ _ _ _ _ _ _ ?_
  intro P
  obtain ⟨U, x, y, hx, hy, φ, hvert⟩ := P
  obtain ⟨⟨Ux, xf⟩, hxf⟩ := x
  obtain ⟨⟨Uy, yf⟩, hyf⟩ := y
  change Ux = U at hx
  change Uy = U at hy
  subst Ux
  subst Uy
  haveI := hvert
  have hbase : φ.hom.base = 𝟙 U :=
    IsHomLift.fac' (totalProjection B S hS 𝒵) (𝟙 U) φ.hom
  haveI : IsGroupoid (𝒵.X.toSchPseudofunctor.obj (.mk (op U.left.obj))) :=
    𝒵.X.isGroupoid _
  let e : (f.left.app (.mk (op U.left.obj))).toFunctor.obj xf ≅
      (g.left.app (.mk (op U.left.obj))).toFunctor.obj yf :=
    asIso (φ.hom.fiber ≫ eqToHom (by rw [hbase]; rfl) ≫
      (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (.mk (op U.left.obj)))).hom.app _)
  let w : ToBigFppfObj B S hS (StackOver.twoFibreProduct f g) := ⟨⟨U, ⟨xf, yf, e⟩⟩, hxf⟩
  refine ⟨w, Iso.refl _, Iso.refl _, ?_, ?_, ?_⟩
  · exact IsHomLift.id rfl
  · exact IsHomLift.id rfl
  · have key : φ.hom = (tfpCmpNatIso B S hS f g).hom.app w := by
      refine ToBigFppfHom.ext ?_ ?_
      · show φ.hom.base = 𝟙 U
        exact hbase
      · show φ.hom.fiber = (e.hom ≫
          (Cat.Hom.toNatIso (𝒵.X.toSchPseudofunctor.mapId (.mk (op U.left.obj)))).inv.app _) ≫
          eqToHom (by rw [hbase]; rfl)
        simp only [e, asIso_hom]
        erw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_app_assoc,
          eqToHom_trans]
        exact (Category.comp_id φ.hom.fiber).symm
    have h1 : (totalFunctor B S hS f).map (Iso.refl _).hom ≫ φ.hom = φ.hom := by
      rw [Iso.refl_hom, (totalFunctor B S hS f).map_id, Category.id_comp]
    have h2 : (tfpCmpNatIso B S hS f g).hom.app w ≫
        (totalFunctor B S hS g).map (Iso.refl _).hom =
        (tfpCmpNatIso B S hS f g).hom.app w := by
      rw [Iso.refl_hom, (totalFunctor B S hS g).map_id]
      exact Category.comp_id _
    exact h1.trans (key.trans h2.symm)

/-- **Comparison with the canonical 2-fibre product.** For morphisms `f : 𝒳 ⟶ 𝒵`,
`g : 𝒴 ⟶ 𝒵` of stacks over `S`, there is a 1-morphism `k` from the restriction of the project
2-fibre product `𝒳 ×_𝒵 𝒴` to the canonical 2-fibre product (`TwoFibreProductOver`) of the
restrictions of `f` and `g`, whose composites with the two canonical projections are isomorphic to
the restrictions of the two projections of `𝒳 ×_𝒵 𝒴`, and whose underlying functor is an
equivalence of categories. -/
@[blueprint "def.stack_layer.stacks_bridge.two_fibre_product_comparison"]
theorem exists_twoFibreProductComparison
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 𝒵 : StackOver S} (f : StackOver.Hom 𝒳 𝒵) (g : StackOver.Hom 𝒴 𝒵) :
    ∃ k : toCatFiberedInGroupoids B S hS (StackOver.twoFibreProduct f g) ⟶
        (Stacks.CategoryTheory.CatFiberedInGroupoids.twoFibreProductSquare.{u, u, u + 1, u + 1}
          (toCatFiberedInGroupoidsMap B S hS f) (toCatFiberedInGroupoidsMap B S hS g)).pt,
      Nonempty (toCatFiberedInGroupoidsMap B S hS (StackOver.twoFibreProductFst f g) ≅
        k ≫ (Stacks.CategoryTheory.CatFiberedInGroupoids.twoFibreProductSquare.{u, u, u + 1, u + 1}
          (toCatFiberedInGroupoidsMap B S hS f) (toCatFiberedInGroupoidsMap B S hS g)).fst) ∧
      Nonempty (toCatFiberedInGroupoidsMap B S hS (StackOver.twoFibreProductSnd f g) ≅
        k ≫ (Stacks.CategoryTheory.CatFiberedInGroupoids.twoFibreProductSquare.{u, u, u + 1, u + 1}
          (toCatFiberedInGroupoidsMap B S hS f) (toCatFiberedInGroupoidsMap B S hS g)).snd) ∧
      k.hom.toFunctor.IsEquivalence := by
  let C := Stacks.CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1} (Stacks.AlgebraicGeometry.BigFppfOver B S hS)
  let HasComparison (X Y Z W : C) (F : X ⟶ Z) (G : Y ⟶ Z) (H : W ⟶ X) (K : W ⟶ Y) :=
    let P := Stacks.CategoryTheory.CatFiberedInGroupoids.twoFibreProductSquare.{u, u, u + 1, u + 1} F G
    ∃ k : W ⟶ P.pt, Nonempty (H ≅ k ≫ P.fst) ∧ Nonempty (K ≅ k ≫ P.snd) ∧
      k.hom.toFunctor.IsEquivalence
  have transport {X Y Z W X' Y' Z' W' : C}
      {F : X ⟶ Z} {G : Y ⟶ Z} {H : W ⟶ X} {K : W ⟶ Y}
      {F' : X' ⟶ Z'} {G' : Y' ⟶ Z'} {H' : W' ⟶ X'} {K' : W' ⟶ Y'}
      (hX : X = X') (hY : Y = Y') (hZ : Z = Z') (hW : W = W')
      (hF : HEq F F') (hG : HEq G G') (hH : HEq H H') (hK : HEq K K')
      (h : HasComparison X' Y' Z' W' F' G' H' K') :
      HasComparison X Y Z W F G H K := by
    subst X'
    subst Y'
    subst Z'
    subst W'
    cases eq_of_heq hF
    cases eq_of_heq hG
    cases eq_of_heq hH
    cases eq_of_heq hK
    exact h
  change HasComparison (toCatFiberedInGroupoids B S hS 𝒳)
    (toCatFiberedInGroupoids B S hS 𝒴) (toCatFiberedInGroupoids B S hS 𝒵)
    (toCatFiberedInGroupoids B S hS (StackOver.twoFibreProduct f g))
    (toCatFiberedInGroupoidsMap B S hS f) (toCatFiberedInGroupoidsMap B S hS g)
    (toCatFiberedInGroupoidsMap B S hS (StackOver.twoFibreProductFst f g))
    (toCatFiberedInGroupoidsMap B S hS (StackOver.twoFibreProductSnd f g))
  refine transport
    (toCatFiberedInGroupoids_def B S hS 𝒳) (toCatFiberedInGroupoids_def B S hS 𝒴)
    (toCatFiberedInGroupoids_def B S hS 𝒵)
    (toCatFiberedInGroupoids_def B S hS (StackOver.twoFibreProduct f g))
    (toCatFiberedInGroupoidsMap_heq B S hS f) (toCatFiberedInGroupoidsMap_heq B S hS g)
    (toCatFiberedInGroupoidsMap_heq B S hS (StackOver.twoFibreProductFst f g))
    (toCatFiberedInGroupoidsMap_heq B S hS (StackOver.twoFibreProductSnd f g)) ?_
  exact ⟨Bicategory.InducedBicategory.mkHom
    { toFunctor := tfpCmpFun B S hS f g
      w := Stacks.CategoryTheory.TwoFibreProductOver.lift_comp_structureFunctor
        (totalProjection B S hS 𝒳) (totalProjection B S hS 𝒴) (totalProjection B S hS 𝒵)
        (totalFunctor B S hS f) (totalFunctor B S hS g)
        (totalProjection B S hS (StackOver.twoFibreProduct f g))
        (totalFunctor B S hS (StackOver.twoFibreProductFst f g))
        (totalFunctor B S hS (StackOver.twoFibreProductSnd f g))
        (totalFunctor_comp_proj B S hS (StackOver.twoFibreProductFst f g))
        (totalFunctor_comp_proj B S hS (StackOver.twoFibreProductSnd f g))
        (tfpCmpNatIso B S hS f g) (tfpCmpVert B S hS f g) },
    ⟨Bicategory.InducedBicategory.isoMk (BasedNatIso.mkNatIso
      (Stacks.CategoryTheory.TwoFibreProductOver.liftCompFst
        (totalProjection B S hS 𝒳) (totalProjection B S hS 𝒴) (totalProjection B S hS 𝒵)
        (totalFunctor B S hS f) (totalFunctor B S hS g)
        (totalProjection B S hS (StackOver.twoFibreProduct f g))
        (totalFunctor B S hS (StackOver.twoFibreProductFst f g))
        (totalFunctor B S hS (StackOver.twoFibreProductSnd f g))
        (totalFunctor_comp_proj B S hS (StackOver.twoFibreProductFst f g))
        (totalFunctor_comp_proj B S hS (StackOver.twoFibreProductSnd f g))
        (tfpCmpNatIso B S hS f g) (tfpCmpVert B S hS f g)).symm
      (fun a => IsHomLift.id
        (Functor.congr_obj (totalFunctor_comp_proj B S hS
          (StackOver.twoFibreProductFst f g)) a)))⟩,
    ⟨Bicategory.InducedBicategory.isoMk (BasedNatIso.mkNatIso
      (Stacks.CategoryTheory.TwoFibreProductOver.liftCompSnd
        (totalProjection B S hS 𝒳) (totalProjection B S hS 𝒴) (totalProjection B S hS 𝒵)
        (totalFunctor B S hS f) (totalFunctor B S hS g)
        (totalProjection B S hS (StackOver.twoFibreProduct f g))
        (totalFunctor B S hS (StackOver.twoFibreProductFst f g))
        (totalFunctor B S hS (StackOver.twoFibreProductSnd f g))
        (totalFunctor_comp_proj B S hS (StackOver.twoFibreProductFst f g))
        (totalFunctor_comp_proj B S hS (StackOver.twoFibreProductSnd f g))
        (tfpCmpNatIso B S hS f g) (tfpCmpVert B S hS f g)).symm
      (fun a => IsHomLift.id
        (Functor.congr_obj (totalFunctor_comp_proj B S hS
          (StackOver.twoFibreProductSnd f g)) a)))⟩,
    { faithful := tfpCmpFunFaithful B S hS f g
      full := tfpCmpFunFull B S hS f g
      essSurj := tfpCmpFunEssSurj B S hS f g }⟩


end HodgeAtoms.Stack.StacksBridge
