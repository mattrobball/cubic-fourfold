module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.padding_chern
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.padding_retraction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.summand_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_pullback_map_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_pullback_exact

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

/-- Extend an endomorphism of a direct summand by the identity of the complement: the inclusion
and the projector commute with it. -/
theorem summand_extension_comm {C : Type*} [Category* C] [Preadditive C] {E P : C} (i : E ⟶ P)
    (q : P ⟶ E) (h : i ≫ q = 𝟙 _) (c : E ⟶ E) :
    i ≫ (q ≫ c ≫ i + (𝟙 P - q ≫ i)) = c ≫ i ∧
      (q ≫ i) ≫ (q ≫ c ≫ i + (𝟙 P - q ≫ i)) = (q ≫ c ≫ i + (𝟙 P - q ≫ i)) ≫ q ≫ i := by
  have h1 : i ≫ (q ≫ c ≫ i + (𝟙 P - q ≫ i)) = c ≫ i := by
    rw [Preadditive.comp_add, Preadditive.comp_sub, ← Category.assoc, h, Category.id_comp,
      Category.comp_id, ← Category.assoc, h, Category.id_comp, sub_self, add_zero]
  refine ⟨h1, ?_⟩
  rw [Category.assoc, h1, Preadditive.add_comp, Preadditive.sub_comp, Category.id_comp]
  simp only [Category.assoc, reassoc_of% h, sub_self, add_zero]

/-- The action at a point of the group of the extension of a map of a summand by the identity of
the complement. -/
theorem summand_extension_action {S : Scheme.{u}} (G : Over S) (F : StackOver S)
    (E E' : StackFiniteLocallyFreeModule F.X) (i : E.carrier ⟶ E'.carrier)
    (q : E'.carrier ⟶ E.carrier)
    (c : (pull[G, F, E]).carrier ⟶ (pull[G, F, E]).carrier)
    (c' : (pull[G, F, E']).carrier ⟶ (pull[G, F, E']).carrier)
    (hc' : c' = pullMap[G, F, q] ≫ c ≫ pullMap[G, F, i] +
      (𝟙 _ - pullMap[G, F, q] ≫ pullMap[G, F, i]))
    (x : F.X.toSchPseudofunctor.CoGrothendieck) (g : Label[G, F, x])
    (v : E'.carrier.val.obj (op x)) :
    act[G, F, E', c', x, g, v] =
      i.val.app (op x) act[G, F, E, c, x, g, q.val.app (op x) v] +
        (v - i.val.app (op x) (q.val.app (op x) v)) := by
  have hI := stackFiniteLocallyFree_pullbackMap_val (W := Prod[G, F]) (Z := F.X) pr[G, F] i
  have hK := stackFiniteLocallyFree_pullbackMap_val (W := Prod[G, F]) (Z := F.X) pr[G, F] q
  have hsub (a b : (pull[G, F, E']).carrier ⟶ (pull[G, F, E']).carrier) :
      (a - b).val = a.val - b.val :=
    eq_sub_of_add_eq ((SheafOfModules.add_val _ (a - b) b).symm.trans
      (congrArg SheafOfModules.Hom.val (sub_add_cancel a b)))
  subst hc'
  rw [SheafOfModules.add_val, hsub, SheafOfModules.comp_val,
    SheafOfModules.comp_val, SheafOfModules.comp_val, hI, hK]
  rfl

/-- Descend a bundle of bounded rank through a covering atlas whose self-intersection is the
product with a group and has both maps equal to the projection. Pad the bundle to constant rank,
let the group act by the identity on the complement, descend, and split off the summand. -/
theorem exists_bundle_of_label_laws {S : Scheme.{u}} (G : Over S) (F : StackOver S)
    {Q : StackInGroupoids.{u}} (t : StackInGroupoids.Hom F.X Q)
    (cover : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : F.X.toSchPseudofunctor.CoGrothendieck) (f : (map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (E : StackFiniteLocallyFreeModule F.X) (n : ℕ) (hn : ∀ y s, (E.pullback y).rank s ≤ n)
    (cell : (pr[G, F] ≫ t : (Prod[G, F]).toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ pr[G, F] ≫ t)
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
  obtain ⟨i, q, hi⟩ := exists_stackPadding_retraction E n
  have hIK : pullMap[G, F, i] ≫ pullMap[G, F, q] = 𝟙 (pull[G, F, E]).carrier := by
    rw [← stackFiniteLocallyFree_pullbackMap_comp, hi, stackFiniteLocallyFree_pullbackMap_id]
  obtain ⟨c', hc'⟩ : ∃ c' : (pull[G, F, stackPadding E n]).carrier ⟶
      (pull[G, F, stackPadding E n]).carrier, c' = pullMap[G, F, q] ≫ c ≫ pullMap[G, F, i] +
        (𝟙 _ - pullMap[G, F, q] ≫ pullMap[G, F, i]) := ⟨_, rfl⟩
  have hc := summand_extension_comm pullMap[G, F, i] pullMap[G, F, q] hIK c
  rw [← hc'] at hc
  have hiq (x : F.X.toSchPseudofunctor.CoGrothendieck) (v : E.carrier.val.obj (op x)) :
      q.val.app (op x) (i.val.app (op x) v) = v :=
    ConcreteCategory.congr_hom (congrArg (fun f => f.val.app (op x)) hi) v
  have happ := summand_extension_action G F E (stackPadding E n) i q c c' hc'
  obtain ⟨D', e', he'⟩ := exists_bundle_of_label_laws_of_rank G F t cell cover (stackPadding E n) n
    (stackPadding_rank_of_bound E n hn) c' cart
    (fun x => (unit x).imp fun g h => ⟨h.1, fun v => by rw [happ, h.2, add_sub_cancel]⟩)
    (fun x g h => (mul x g h).imp fun l hl => ⟨hl.1, fun v => by
      rw [happ x l, happ x h, happ x g, hl.2]
      simp only [map_add, map_sub, hiq, sub_self, add_zero]
      abel⟩)
  exact exists_bundle_of_summand_descent (P := Prod[G, F]) (F := F.X) (Q := Q) t pr[G, F] cell cart
    cover E (stackPadding E n) i q hi c c' hc.1 hc.2 D' e' he'

end HodgeAtoms.Stack
