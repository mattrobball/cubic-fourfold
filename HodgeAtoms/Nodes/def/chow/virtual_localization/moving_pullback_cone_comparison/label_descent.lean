module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_total
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_extension
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_lift
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_effective
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_map_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/-- The product of the group with the atlas. -/
local notation "Prod[" G ", " F "]" => StackOver.X (groupSchemeActionProduct G F)
/-- The projection of the product to the atlas. -/
local notation "pr[" G ", " F "]" => groupSchemeActionProjectionPseudofunctor G F
/-- The points of the group over a test of the atlas. -/
local notation "Label[" G ", " F ", " x "]" =>
  Σ g, ((schemeOverStack G).toBase.app ⟨op (x).base⟩).toFunctor.obj g ≅
    ((StackOver.toBase F).app ⟨op (x).base⟩).toFunctor.obj (x).fiber
/-- The test of the product given by a point of the group. -/
local notation "pt[" G ", " F ", " x ", " g "]" =>
  (⟨(x).base, ⟨(g).1, (x).fiber, (g).2⟩⟩ :
    (Prod[G, F]).toSchPseudofunctor.CoGrothendieck)
/-- The component of the cell at a point of the group. -/
local notation "comp[" G ", " Y ", " t ", " cell ", " x ", " g "]" =>
  squareCellComponent (W := Prod[G, Y]) (F := StackOver.X Y) (Z := StackOver.X Y) (X := _)
    pr[G, Y] t pr[G, Y] t cell pt[G, Y, x, g]
/-- The pullback of a bundle on the atlas to the product. -/
local notation "pull[" G ", " A ", " E "]" =>
  stackFiniteLocallyFree_pullback (Z := Prod[G, A]) (Y := StackOver.X A) pr[G, A] E
/-- The pullback of a map of bundles on the atlas to the product. -/
local notation "pullMap[" G ", " A ", " f "]" =>
  stackFiniteLocallyFree_pullbackMap (W := Prod[G, A]) (Z := StackOver.X A) pr[G, A] f
/-- The endomorphism of the sections of a bundle over a test which a map of its pullback to the
product gives at a point of the group. -/
local notation "act[" G ", " A ", " E ", " c ", " x ", " g ", " v "]" =>
  (show (StackFiniteLocallyFreeModule.carrier E).val.obj (op x) from
    (SheafOfModules.Hom.val c).app (op pt[G, A, x, g])
      (show (StackFiniteLocallyFreeModule.carrier pull[G, A, E]).val.obj (op pt[G, A, x, g]) from v))

variable {S : Scheme.{u}} (G : Over S) (F : StackOver S) {Q : StackInGroupoids.{u}}
  (t : StackInGroupoids.Hom F.X Q)
  (cell : (pr[G, F] ≫ t : (Prod[G, F]).toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ pr[G, F] ≫ t)

/-- A point of the group over the target of an arrow of the atlas pulls back to its source,
compatibly with the cell and with every map of modules on the product. -/
theorem exists_label_pullback (E : StackFiniteLocallyFreeModule F.X)
    (c : (pull[G, F, E]).carrier ⟶ (pull[G, F, E]).carrier)
    {x y : F.X.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y) (h : Label[G, F, y]) :
    ∃ g : Label[G, F, x],
      (map t).map f ≫ comp[G, F, t, cell, y, h] = comp[G, F, t, cell, x, g] ≫ (map t).map f ∧
      ∀ v : E.carrier.val.obj (op y),
        E.carrier.val.map f.op act[G, F, E, c, y, h, v] =
          act[G, F, E, c, x, g, E.carrier.val.map f.op v] := by
  obtain ⟨g, l, hl⟩ := exists_lift_actionProjection G F f h
  refine ⟨g, ?_, fun v => ?_⟩
  · have he := squareCellComponent_naturality (W := Prod[G, F]) (F := F.X) (Z := F.X) (X := Q)
      pr[G, F] t pr[G, F] t cell l
    rw [hl] at he
    exact he
  · subst hl
    exact (PresheafOfModules.naturality_apply c.val l.op v).symm

/-- In a Cartesian self-intersection square, every arrow between tests of the atlas is uniquely
the component of the cell at a point of the group followed by an arrow of the atlas. -/
theorem label_bijective_of_cartesian
    (cart : IsTwoCartesianWithCell (F := F.X) (X := Q) (X' := F.X) (F' := Prod[G, F])
      t t pr[G, F] pr[G, F] cell)
    (x y : F.X.toSchPseudofunctor.CoGrothendieck) :
    Function.Bijective (fun v : Label[G, F, x] × (x ⟶ y) =>
      (show (map t).obj x ⟶ (map t).obj x from
        comp[G, F, t, cell, x, v.1]) ≫ (map t).map v.2) := by
  have hb := (isTwoCartesianWithCell_iff_label_bijective G F t cell).mp cart
  have h := label_bijective_total t
    (fun U b => Σ g, ((schemeOverStack G).toBase.app ⟨op U⟩).toFunctor.obj g ≅
      (F.toBase.app ⟨op U⟩).toFunctor.obj b)
    (fun U b g => cellAt cell.hom ⟨op U⟩ ⟨g.1, b, g.2⟩) hb x y
  have he (v : Label[G, F, x] × (x ⟶ y)) :
      (show (map t).obj x ⟶ (map t).obj x from
        comp[G, F, t, cell, x, v.1]) ≫ (map t).map v.2 =
      (ι Q.toSchPseudofunctor x.base).map
        (cellAt cell.hom ⟨op x.base⟩ ⟨v.1.1, x.fiber, v.1.2⟩) ≫ (map t).map v.2 :=
    congrArg (fun m => m ≫ (map t).map v.2)
      (squareCellComponent_eq_fibre (P := Prod[G, F]) (F := F.X) (Q := Q)
        t pr[G, F] pr[G, F] cell pt[G, F, x, v.1])
  rwa [show (fun v : Label[G, F, x] × (x ⟶ y) => _) = _ from funext he]

/-- Descend a bundle of constant rank through a covering atlas whose self-intersection is the
product with a group and has both maps equal to the projection. The unit and product laws are
tested at the points of the group over each test of the atlas. -/
theorem exists_bundle_of_label_laws_of_rank
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.X.toSchPseudofunctor.CoGrothendieck) (f : (map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (E : StackFiniteLocallyFreeModule F.X) (r : ℕ) (hr : ∀ y s, (E.pullback y).rank s = r)
    (c : (pull[G, F, E]).carrier ⟶ (pull[G, F, E]).carrier)
    (cart : IsTwoCartesianWithCell (F := F.X) (X := Q) (X' := F.X) (F' := Prod[G, F])
      t t pr[G, F] pr[G, F] cell)
    (unit : ∀ x : F.X.toSchPseudofunctor.CoGrothendieck, ∃ g : Label[G, F, x],
      comp[G, F, t, cell, x, g] = 𝟙 ((map t).obj x) ∧
        ∀ v : E.carrier.val.obj (op x), act[G, F, E, c, x, g, v] = v)
    (mul : ∀ (x : F.X.toSchPseudofunctor.CoGrothendieck) (g h : Label[G, F, x]),
      ∃ l : Label[G, F, x],
        comp[G, F, t, cell, x, l] =
          comp[G, F, t, cell, x, g] ≫ comp[G, F, t, cell, x, h] ∧
        ∀ v : E.carrier.val.obj (op x), act[G, F, E, c, x, l, v] =
          act[G, F, E, c, x, g, act[G, F, E, c, x, h, v]]) :
    ∃ (D : StackFiniteLocallyFreeModule Q)
      (e : E.carrier ≅ (stackFiniteLocallyFree_pullback t D).carrier),
      pullMap[G, F, e.hom] ≫
        stackModuleCellMap (W := Prod[G, F]) (F := F.X) (Z := F.X) (X := Q)
          pr[G, F] t pr[G, F] t cell D =
      c ≫ pullMap[G, F, e.hom] := by
  let R := (TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)).obj
  let d (x : F.X.toSchPseudofunctor.CoGrothendieck) (g : Label[G, F, x]) :
      (map t).obj x ⟶ (map t).obj x := comp[G, F, t, cell, x, g]
  let ρ (x : F.X.toSchPseudofunctor.CoGrothendieck) (g : Label[G, F, x]) :
      E.carrier.val.obj (op x) ⟶ E.carrier.val.obj (op x) := c.val.app (op pt[G, F, x, g])
  have base (x) (g : Label[G, F, x]) : R.map (d x g).op = 𝟙 _ := by
    have h : (d x g).base = 𝟙 x.base := squareCellComponent_base (W := Prod[G, F]) (F := F.X)
      (Z := F.X) (X := Q) pr[G, F] t pr[G, F] t cell pt[G, F, x, g]
    exact (congrArg (fun k : x.base ⟶ x.base =>
      (Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map k.op) h).trans
        ((Scheme.Γ ⋙ forget₂ CommRingCat RingCat).map_id (op x.base))
  have bij := label_bijective_of_cartesian G F t cell cart
  obtain ⟨N, i, hi⟩ := exists_module_of_label_factorization (map t) R E.carrier.val
    (fun x => Label[G, F, x]) d ρ base
    (fun x => (unit x).imp fun g h => ⟨h.1, ModuleCat.hom_ext (LinearMap.ext h.2)⟩)
    (fun x g h => (mul x g h).imp fun l h => ⟨h.1, ModuleCat.hom_ext (LinearMap.ext h.2)⟩)
    (fun f h => exists_label_pullback G F t cell E c f h)
    (fun {x y} k => by
      obtain ⟨⟨g, f⟩, hf⟩ := (bij x y).surjective k
      exact ⟨g, f, hf.symm⟩)
    (fun {x y} g h f l eq => by
      have he : (g, f) = (h, l) := (bij x y).injective eq
      exact ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩)
  apply exists_bundle_of_inducedAtlas (F := F.X) (P := Prod[G, F]) (Q := Q)
    t pr[G, F] pr[G, F] cell cover E r hr c N i
  rintro ⟨U, ⟨g, x, e⟩⟩ v
  exact hi ⟨U, x⟩ ⟨g, e⟩ v

end HodgeAtoms.Stack
