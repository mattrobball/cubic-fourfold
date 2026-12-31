module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.is_normal_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import Mathlib.Algebra.Category.Ring.Topology
import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.RingTheory.Valuation.ValuationRing

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

open Classical in
/-- Every point of a separated finite-type Deligne-Mumford stack over a field
admits a field-valued representative. -/
@[blueprint "stack_chart_field_rep"]
theorem stack_chart_field_rep {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (η : StackPoints X.X) :
    ∃ (F : Type u) (hF : Field F),
      letI := hF
      ∃ r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X.X,
        StackPoints.ofScheme r (IsLocalRing.closedPoint F) = η := by
  obtain ⟨⟨S, hS, x⟩, rfl⟩ := Quot.exists_rep η
  obtain ⟨K', hK', ⟨eS⟩⟩ := hS
  let F : Type u := K'
  let hF : Field F := hK'.toField
  refine ⟨F, hF, ?_⟩
  let _ : Field F := hF
  let eR : K' ≅ CommRingCat.of F :=
    { hom := CommRingCat.ofHom
        { toFun := id
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      inv := CommRingCat.ofHom
        { toFun := id
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      hom_inv_id := by ext; rfl
      inv_hom_id := by ext; rfl }
  let U : Scheme.{u} := Spec (CommRingCat.of F)
  let eF : U ⟶ S := Scheme.Spec.map eR.hom.op ≫ eS.inv
  let xF : X.X.toSchPseudofunctor.obj (.mk (op U)) :=
    (X.X.toSchPseudofunctor.map eF.op.toLoc).toFunctor.obj x
  let r : StackInGroupoids.Hom (schemeStack U) X.X :=
    { app := fun b =>
        Cat.Hom.ofFunctor
          { obj := fun u => (X.X.toSchPseudofunctor.map u.down.as.op.toLoc).toFunctor.obj xF
            map := fun {u v} h =>
              eqToHom (by
                have heq : u.down.as = v.down.as := Discrete.eq_of_hom h
                rw [heq])
            map_id := fun _ => by simp
            map_comp := fun _ _ => by simp }
      naturality := fun {a b} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun v => (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp v.down.as.op.toLoc u)).app xF)
          (fun {v w} h => by
            cases v with | up v =>
            cases w with | up w =>
            cases v with | mk v =>
            cases w with | mk w =>
            obtain rfl : v = w := Discrete.eq_of_hom h
            change eqToHom rfl ≫ _ = _ ≫ (X.X.toSchPseudofunctor.map u).toFunctor.map (eqToHom rfl)
            simp only [eqToHom_refl, CategoryTheory.Functor.map_id]
            exact (Category.id_comp _).trans (Category.comp_id _).symm))
      naturality_naturality := fun {a b u v} η => by
        obtain rfl : u = v := LocallyDiscrete.eq_of_hom η
        obtain rfl : η = 𝟙 _ := Subsingleton.elim _ _
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext w
        simp
      naturality_id := fun a => by
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext w
        have hru := congrArg (fun t => t.toNatTrans.app xF)
          (X.X.toSchPseudofunctor.map₂_right_unitor w.down.as.op.toLoc)
        rw [Bicategory.Strict.rightUnitor_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom] at hru
        dsimp [Cat.Hom.isoMk] at hru ⊢
        simp only [Category.comp_id] at hru ⊢
        exact hru.symm
      naturality_comp := fun {a b c} u v => by
        apply Cat.Hom₂.ext
        apply NatTrans.ext
        funext w
        have hass := congrArg (fun t => t.toNatTrans.app xF)
          (X.X.toSchPseudofunctor.map₂_associator w.down.as.op.toLoc u v)
        rw [Bicategory.Strict.associator_eqToIso, eqToIso.hom, PrelaxFunctor.map₂_eqToHom] at hass
        dsimp [Cat.Hom.isoMk] at hass ⊢
        have hinv1 : (X.X.toSchPseudofunctor.mapComp w.down.as.op.toLoc (u ≫ v)).inv.toNatTrans.app xF ≫
            (X.X.toSchPseudofunctor.mapComp w.down.as.op.toLoc (u ≫ v)).hom.toNatTrans.app xF = 𝟙 _ :=
          Cat.Hom.inv_hom_id_toNatTrans_app _ _
        have hinv2 : (X.X.toSchPseudofunctor.mapComp u v).inv.toNatTrans.app
              ((X.X.toSchPseudofunctor.map w.down.as.op.toLoc).toFunctor.obj xF) ≫
            (X.X.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app
              ((X.X.toSchPseudofunctor.map w.down.as.op.toLoc).toFunctor.obj xF) = 𝟙 _ :=
          Cat.Hom.inv_hom_id_toNatTrans_app _ _
        have h1 := congrArg (· ≫
          (X.X.toSchPseudofunctor.mapComp w.down.as.op.toLoc (u ≫ v)).hom.toNatTrans.app xF ≫
          (X.X.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app
            ((X.X.toSchPseudofunctor.map w.down.as.op.toLoc).toFunctor.obj xF)) hass
        dsimp at h1
        simp only [Category.assoc] at h1
        rw [← Category.assoc ((X.X.toSchPseudofunctor.mapComp w.down.as.op.toLoc (u ≫ v)).inv.toNatTrans.app xF),
          hinv1] at h1
        erw [Category.id_comp, Category.id_comp, Category.id_comp, hinv2, Category.comp_id] at h1
        simp only [Category.id_comp, Category.comp_id]
        exact show
            (X.X.toSchPseudofunctor.mapComp w.down.as.op.toLoc (u ≫ v)).hom.toNatTrans.app xF ≫
              (X.X.toSchPseudofunctor.mapComp u v).hom.toNatTrans.app
                ((X.X.toSchPseudofunctor.map w.down.as.op.toLoc).toFunctor.obj xF) =
            eqToHom rfl ≫
              (X.X.toSchPseudofunctor.mapComp (w.down.as.op.toLoc ≫ u) v).hom.toNatTrans.app xF ≫
              (X.X.toSchPseudofunctor.map v).toFunctor.map
                ((X.X.toSchPseudofunctor.mapComp w.down.as.op.toLoc u).hom.toNatTrans.app xF) by
          rw [eqToHom_refl, Category.id_comp]
          exact h1 }
  refine ⟨r, ?_⟩
  let p : U := IsLocalRing.closedPoint F
  refine Quot.sound ⟨Spec (U.residueField p),
    ⟨U.residueField p, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    𝟙 _, U.fromSpecResidueField p ≫ eF, ⟨?_⟩⟩
  exact (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId _)).app _ ≪≫
    (X.X.toSchPseudofunctor.map (U.fromSpecResidueField p).op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId (.mk (op U)))).app xF) ≪≫
    ((Cat.Hom.toNatIso
      (X.X.toSchPseudofunctor.mapComp eF.op.toLoc (U.fromSpecResidueField p).op.toLoc)).app x).symm

end HodgeAtoms.Stack
