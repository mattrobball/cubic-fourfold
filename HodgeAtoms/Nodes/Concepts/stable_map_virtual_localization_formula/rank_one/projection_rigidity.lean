module

public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.torus_cell_rigidity
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.atlas_map_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.Tensor

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}
local notation "Tov" => (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
local notation "ProdT" F:max => StackOver.X (groupSchemeActionProduct Tov F)

/-- An atlas loop on the torus product which is trivial at the unit acts trivially on any
bundle pulled back from a separated Deligne–Mumford stack. -/
theorem stackModuleCellMap_pullback_eq_id_of_unit
    (F : StackOver (Spec (CommRingCat.of k)))
    (action : DmStackGroupAction (G := Tov) F.X F.toBase)
    {Q : StackInGroupoids.{0}} (t : StackInGroupoids.Hom F.X Q)
    (p : StackInGroupoids.Hom (ProdT F) F.X)
    (cell : (p ≫ t : (ProdT F).toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ p ≫ t)
    (hu : ∀ x : F.X.toSchPseudofunctor.CoGrothendieck,
      squareCellComponent (W := ProdT F) (F := F.X) (Z := F.X) (X := Q) p t p t cell
        ((Pseudofunctor.CoGrothendieck.map action.unitMap).obj x) = 𝟙 _)
    (Z : StackOver (Spec (CommRingCat.of k))) (hD : IsDeligneMumford Z.X)
    (hS : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    (q : StackInGroupoids.Hom Q Z.X) (B : StackFiniteLocallyFreeModule Z.X) :
    stackModuleCellMap (W := ProdT F) (F := F.X) (Z := F.X) (X := Q)
      p t p t cell (stackFiniteLocallyFree_pullback q B) = 𝟙 _ := by
  let α := Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) cell q
  have hα : α = Iso.refl _ := by
    apply torus_cell_eq_of_unit (Z := Z) action hD hS
    apply strongTrans_iso_ext (A := F.X) (B := Z.X)
    rintro ⟨⟨V⟩⟩ x
    have h := hu ⟨V, x⟩
    rw [squareCellComponent_eq_fibre] at h
    let y := (action.unitMap.app ⟨op V⟩).toFunctor.obj x
    have : (Pseudofunctor.CoGrothendieck.ι Q.toSchPseudofunctor V).Faithful :=
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful (F := Q.toSchPseudofunctor) V
    have hm : cellAt cell.hom ⟨op V⟩ y = 𝟙 _ :=
      (Pseudofunctor.CoGrothendieck.ι Q.toSchPseudofunctor V).map_injective
        (h.trans ((Pseudofunctor.CoGrothendieck.ι Q.toSchPseudofunctor V).map_id _).symm)
    exact (congrArg (q.app ⟨op V⟩).toFunctor.map hm).trans ((q.app ⟨op V⟩).toFunctor.map_id _)
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  rintro ⟨x⟩
  rw [stackModuleCellMap_val_app]
  let y := (cellAt cell.hom ⟨op x.base⟩ x.fiber)
  have hf : (q.app ⟨op x.base⟩).toFunctor.map y = 𝟙 _ :=
    congrArg (fun a => cellAt a.hom ⟨op x.base⟩ x.fiber) hα
  have hq : (Pseudofunctor.CoGrothendieck.map q).map
      (squareCellComponent (W := ProdT F) (F := F.X) (Z := F.X) (X := Q) p t p t cell x) = 𝟙 _ := by
    rw [squareCellComponent_eq_fibre, Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
    exact (congrArg (Pseudofunctor.CoGrothendieck.ι _ x.base).map hf).trans
      ((Pseudofunctor.CoGrothendieck.ι _ x.base).map_id _)
  ext m
  exact (congrArg (fun a => B.carrier.val.map a.op m) hq).trans
    (Stacks.PresheafOfModules.map_id_apply B.carrier.val _ m)

end HodgeAtoms
