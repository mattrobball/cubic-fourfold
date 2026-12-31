module
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.transport
public import HodgeAtoms.Nodes.Concepts.dm_action_cartesian_squares
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_comodule_action_2cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_transport_point
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u

set_option quotPrecheck false
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "pr[" G "," M "]" => groupSchemeActionProjectionPseudofunctor G M


/-- At any object isomorphic to a strictly fixed one, the normalized
action cell and the projection cell have the same prestable comparison. -/
theorem Stack.bigJFixed_path_object {M B T W : SchPseudofunctor.{0}}
    {g p : M ⟶ B} (ψ : g ≅ p) (a b : T ⟶ M) (hi : a ≫ p = b ≫ p)
    (m : W ⟶ T) (r : W ⟶ M) (ep : r ≅ m ≫ b) (ea : r ≅ m ≫ a)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (y w : W.obj V) (u : y ≅ w)
    (hp : ∃ e, cellAt ep.inv V w = eqToHom e)
    (ha : ∃ e, cellAt ea.inv V w = eqToHom e) :
    let c := Bicategory.whiskerLeftIso b ψ ≪≫ eqToIso hi.symm ≪≫ Bicategory.whiskerLeftIso a ψ.symm
    (g.app V).toFunctor.map (cellAt ep.inv V y) =
      cellAt c.hom V ((m.app V).toFunctor.obj y) ≫ (g.app V).toFunctor.map (cellAt ea.inv V y) := by
  intro c
  let L := (α_ m b g).inv ≫ ep.inv ▷ g
  let R := m ◁ c.hom ≫ (α_ m a g).inv ≫ ea.inv ▷ g
  have test (v : W.obj V) :
      cellAt L V v = (g.app V).toFunctor.map (cellAt ep.inv V v) ∧
      cellAt R V v = cellAt c.hom V ((m.app V).toFunctor.obj v) ≫ (g.app V).toFunctor.map (cellAt ea.inv V v) := by
    constructor
    · exact Category.id_comp _
    · exact congrArg (cellAt c.hom V ((m.app V).toFunctor.obj v) ≫ ·) (Category.id_comp _)
  rw [← (test y).1, ← (test y).2]
  apply (cancel_mono (((r ≫ g).app V).toFunctor.map u.hom)).mp
  have step (d : m ≫ b ≫ g ⟶ r ≫ g) :
      cellAt d V y ≫ ((r ≫ g).app V).toFunctor.map u.hom =
        ((m ≫ b ≫ g).app V).toFunctor.map u.hom ≫ cellAt d V w :=
    ((d.as.app V).toNatTrans.naturality u.hom).symm
  change cellAt L V y ≫ ((r ≫ g).app V).toFunctor.map u.hom =
    cellAt R V y ≫ ((r ≫ g).app V).toFunctor.map u.hom
  rw [step L,step R,(test w).1,(test w).2]
  apply congrArg
  obtain ⟨hu,hpu⟩ := hp
  obtain ⟨hv,hav⟩ := ha
  let z := (m.app V).toFunctor.obj w
  have aux {A D : Type 1} [Category.{0} A] [Category.{0} D]
      (G P : A ⥤ D) (e : ∀ z, G.obj z ≅ P.obj z) {s t r : A}
      (u : s = r) (v : t = r) (w : P.obj s = P.obj t) :
      G.map (eqToHom u) =
        ((e s).hom ≫ eqToHom w ≫ (e t).inv) ≫ G.map (eqToHom v) := by
    subst s t
    simp

  rw [hpu,hav]
  have hw := congrArg (fun f => (f.app V).toFunctor.obj z) hi.symm
  change _ = (cellAt ψ.hom V ((b.app V).toFunctor.obj z) ≫ cellAt (eqToHom hi.symm) V z ≫
    cellAt ψ.inv V ((a.app V).toFunctor.obj z)) ≫ _
  rw [show cellAt (eqToHom hi.symm) V z = eqToHom hw from eqToHom_strongTrans_app hi.symm V z]
  exact aux (g.app V).toFunctor (p.app V).toFunctor
    (fun z => ⟨cellAt ψ.hom V z,cellAt ψ.inv V z,
      congrArg (fun m => cellAt m V z) ψ.hom_inv_id,
      congrArg (fun m => cellAt m V z) ψ.inv_hom_id⟩) hu hv hw
end HodgeAtoms
