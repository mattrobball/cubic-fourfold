module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core
public section
open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (map ι)
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Unique lifting on each slice fibre passes to the extension. -/
theorem bigJFixed_extension_lift_unique {S : Scheme.{0}}
    {X M : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}} (α : X ⟶ M) :
    let G := map α
    ∀ P : ∀ x y, (G.obj x ⟶ G.obj y) → Prop,
    (∀ (U : Over S) (x y : X.obj ⟨op U⟩),
      let F := (α.app ⟨op U⟩).toFunctor
      ∀ l : F.obj x ⟶ F.obj y,
      P ((ι X U).obj x) ((ι X U).obj y) ((ι M U).map l) → ∃! h : x ⟶ y, F.map h = l) →
    ∀ V : Scheme.{0},
    let g := ((sliceExtensionMap α).app ⟨op V⟩).toFunctor
    ∀ (x y : (sliceExtension X).obj ⟨op V⟩) (l : g.obj x ⟶ g.obj y),
      ∃ l' : G.obj x.1 ⟶ G.obj y.1, HEq l' l.1 ∧ (P x.1 y.1 l' → ∃! h : x ⟶ y, g.map h = l) := by
  intro G P lift V g x y l
  refine ⟨l.1, HEq.rfl, ?_⟩
  intro hl
  obtain ⟨a,x,rfl⟩ := exists_inclFibre_obj_eq (F := X) x
  obtain ⟨b,y,rfl⟩ := exists_inclFibre_obj_eq (F := X) y
  have eq : a = b := by
    have e := Stack.SliceExtension.g_eq_of_hom (F := M) l
    change SliceExtension.g (SliceExtension.mk a ((α.app _).toFunctor.obj x)) =
      SliceExtension.g (SliceExtension.mk b ((α.app _).toFunctor.obj y)) at e
    simpa only [SliceExtension.mk_g] using e
  subst b
  let U := Over.mk a
  let J := inclFibre (F := X) V a
  let K := inclFibre (F := M) V a
  let F := (α.app ⟨op U⟩).toFunctor
  change K.obj (F.obj x) ⟶ K.obj (F.obj y) at l
  let r := K.preimage l
  have hr : K.map r = l := K.map_preimage l
  have hP : P ((ι X U).obj x) ((ι X U).obj y) ((ι M U).map r) := by
    change P (J.obj x).1 (J.obj y).1 (K.map r).1
    rw [hr]
    exact hl
  obtain ⟨h,hh,uniq⟩ := lift U x y r hP
  have comm (f : x ⟶ y) : g.map (J.map f) = K.map (F.map f) := by
    have e := Functor.congr_hom (sliceMap_inclFibre_eq α V a) f
    erw [eqToHom_refl,eqToHom_refl,Category.id_comp,Category.comp_id] at e
    exact e
  refine ⟨J.map h, (comm h).trans ((congrArg K.map hh).trans hr), ?_⟩
  intro u hu
  have eu : J.map (J.preimage u) = u := J.map_preimage u
  rw [← eu]
  apply congrArg J.map
  apply uniq
  apply K.map_injective
  rw [← comm,eu,hr]
  exact hu
end HodgeAtoms
