module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.Basic
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.comp_left_hom
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.hom_ext
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.id_left_hom
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.ofScheme_map_comp_hom
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# The pseudofunctor of genus-zero marked prestable curve families

For a natural number `n`, the pseudofunctor on all schemes (over `ℤ`, no base field) sending a
scheme `T` to the groupoid of genus-zero `n`-marked prestable curve families over `T` with
algebraic-space total spaces (`Stack.MarkedCurveFamily`, the owner's middle form) and their
isomorphisms; restriction along `h : T' ⟶ T` is base change (`MarkedCurveFamily.pullback`), with
the canonical comparison isomorphisms of fibre products of presheaves.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms

namespace Stack

universe u

/-- The functor of points of a morphism of schemes, as a morphism of presheaves. -/
local notation "Y⟪" f "⟫" => InducedCategory.Hom.hom (AlgSpace.ofScheme.map f)

/-- A morphism of marked curve families over `T` from a morphism of the underlying presheaves
over `T` that carries the markings of the source to those of the target. -/
def MarkedCurveFamily.homMk {T : Scheme.{u}} {n : ℕ} {F G : MarkedCurveFamily T n}
    (f : F.space.left.obj ⟶ G.space.left.obj) (w : f ≫ G.space.hom.hom = F.space.hom.hom)
    (hm : ∀ i, (F.marking i).hom ≫ f = (G.marking i).hom) : F ⟶ G :=
  ⟨Over.homMk (InducedCategory.Hom.mk f) (by ext1; exact w), fun i => by ext1; exact hm i⟩




/-- Base change of `n`-marked prestable curve families along a morphism of schemes
`h : T' ⟶ T`, as a functor: on objects `MarkedCurveFamily.pullback h`, on a morphism `φ` the
morphism of fibre products `φ ×_T T'`. -/
def MarkedCurveFamily.pullbackFunctor {T T' : Scheme.{u}} (h : T' ⟶ T) (n : ℕ) :
    MarkedCurveFamily T n ⥤ MarkedCurveFamily T' n where
  obj F := F.pullback h
  map {F G} φ := MarkedCurveFamily.homMk
      (pullback.map F.space.hom.hom Y⟪h⟫ G.space.hom.hom Y⟪h⟫ φ.1.left.hom (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id]; exact (congrArg InducedCategory.Hom.hom (Over.w φ.1)).symm)
        ((Category.comp_id _).trans (Category.id_comp _).symm))
      ((pullback.lift_snd _ _ _).trans (Category.comp_id _))
      (fun i => by
        apply pullback.hom_ext
        · simp [MarkedCurveFamily.pullback]
          exact congrArg (yoneda.map h ≫ ·) (congrArg (·.hom) (φ.2 i))
        · simp [MarkedCurveFamily.pullback])
  map_id F := by
    ((apply MarkedCurveFamily.hom_ext); (dsimp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom, MarkedCurveFamily.homMk, Over.homMk_left, Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj]))
    apply pullback.hom_ext <;> simp [MarkedCurveFamily.pullback]
  map_comp f g := by
    ((apply MarkedCurveFamily.hom_ext); (dsimp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom, MarkedCurveFamily.homMk, Over.homMk_left, Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj]))
    apply pullback.hom_ext <;> simp [MarkedCurveFamily.pullback]

/-- Base change along the identity is isomorphic to the identity functor: on total spaces the
first projection `C ×_T T ⟶ C`. -/
def MarkedCurveFamily.pullbackIdIso (T : Scheme.{u}) (n : ℕ) :
    pullbackFunctor (𝟙 T) n ≅ 𝟭 _ :=
  NatIso.ofComponents (fun F =>
    { hom := MarkedCurveFamily.homMk (F := (pullbackFunctor (𝟙 T) n).obj F) (G := F) (pullback.fst F.space.hom.hom Y⟪𝟙 T⟫)
        (by simp [MarkedCurveFamily.pullback, pullbackFunctor, pullback.condition])
        (fun i => by simp [MarkedCurveFamily.pullback, pullbackFunctor])
      inv := MarkedCurveFamily.homMk (F := F) (G := (pullbackFunctor (𝟙 T) n).obj F)
        (pullback.lift (𝟙 _) F.space.hom.hom (by simp))
        (by simp [MarkedCurveFamily.pullback, pullbackFunctor])
        (fun i => by
          apply pullback.hom_ext
          · simp [MarkedCurveFamily.pullback, pullbackFunctor]
          · simpa [MarkedCurveFamily.pullback, pullbackFunctor] using congrArg (·.hom) (F.marking_comp_hom i))
      hom_inv_id := by
        ((apply MarkedCurveFamily.hom_ext); (dsimp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom, MarkedCurveFamily.homMk, Over.homMk_left, Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj]))
        apply pullback.hom_ext <;> simp [MarkedCurveFamily.pullback, pullbackFunctor,
          pullback.condition]
      inv_hom_id := by
        ((apply MarkedCurveFamily.hom_ext); (dsimp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom, MarkedCurveFamily.homMk, Over.homMk_left, Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj]))
        simp [MarkedCurveFamily.pullback, pullbackFunctor] })
    (fun {F G} φ => by
      dsimp only [pullbackFunctor]
      ((apply MarkedCurveFamily.hom_ext); (dsimp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom, MarkedCurveFamily.homMk, Over.homMk_left, Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj]))
      simp [MarkedCurveFamily.pullback])


set_option maxHeartbeats 400000 in
/-- Base change along a composite is isomorphic to the composite of the base changes: on total
spaces the canonical isomorphism `C ×_T T'' ≅ (C ×_T T') ×_{T'} T''`. -/
def MarkedCurveFamily.pullbackCompIso {T T' T'' : Scheme.{u}} (a : T' ⟶ T) (b : T'' ⟶ T')
    (n : ℕ) : pullbackFunctor (b ≫ a) n ≅ pullbackFunctor a n ⋙ pullbackFunctor b n :=
  NatIso.ofComponents (fun F =>
    have c1 : pullback.fst F.space.hom.hom Y⟪b ≫ a⟫ ≫ F.space.hom.hom =
        (pullback.snd F.space.hom.hom Y⟪b ≫ a⟫ ≫ Y⟪b⟫) ≫ Y⟪a⟫ := by
      rw [pullback.condition, ofScheme_map_comp_hom, Category.assoc]
    have c2 : (pullback.fst (pullback.snd F.space.hom.hom Y⟪a⟫) Y⟪b⟫ ≫
          pullback.fst F.space.hom.hom Y⟪a⟫) ≫ F.space.hom.hom =
        pullback.snd (pullback.snd F.space.hom.hom Y⟪a⟫) Y⟪b⟫ ≫ Y⟪b ≫ a⟫ := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
        ofScheme_map_comp_hom, Category.assoc]
    { hom := MarkedCurveFamily.homMk (F := (pullbackFunctor (b ≫ a) n).obj F)
        (G := (pullbackFunctor a n ⋙ pullbackFunctor b n).obj F)
        (pullback.lift
          (pullback.lift (pullback.fst F.space.hom.hom Y⟪b ≫ a⟫)
            (pullback.snd F.space.hom.hom Y⟪b ≫ a⟫ ≫ Y⟪b⟫) c1)
          (pullback.snd F.space.hom.hom Y⟪b ≫ a⟫) (pullback.lift_snd _ _ _))
        (by ((dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, MarkedCurveFamily.homMk, Over.homMk_left, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, pullback.map]); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp [ofScheme_map_comp_hom]); (try (first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm | exact (Category.id_comp _).trans (Category.comp_id _).symm | exact (Category.comp_id _).trans (Category.id_comp _).symm | exact pullback.condition | exact pullback.condition.symm))))
        (fun i => by
          apply pullback.hom_ext
          · apply pullback.hom_ext
            · ((dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, MarkedCurveFamily.homMk, Over.homMk_left, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, pullback.map]); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp [ofScheme_map_comp_hom]); (try (first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm | exact (Category.id_comp _).trans (Category.comp_id _).symm | exact (Category.comp_id _).trans (Category.id_comp _).symm | exact pullback.condition | exact pullback.condition.symm)))
            · ((dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, MarkedCurveFamily.homMk, Over.homMk_left, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, pullback.map]); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp [ofScheme_map_comp_hom]); (try (first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm | exact (Category.id_comp _).trans (Category.comp_id _).symm | exact (Category.comp_id _).trans (Category.id_comp _).symm | exact pullback.condition | exact pullback.condition.symm)))
          · ((dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, MarkedCurveFamily.homMk, Over.homMk_left, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, pullback.map]); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp [ofScheme_map_comp_hom]); (try (first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm | exact (Category.id_comp _).trans (Category.comp_id _).symm | exact (Category.comp_id _).trans (Category.id_comp _).symm | exact pullback.condition | exact pullback.condition.symm))))
      inv := MarkedCurveFamily.homMk (F := (pullbackFunctor a n ⋙ pullbackFunctor b n).obj F)
        (G := (pullbackFunctor (b ≫ a) n).obj F)
        (pullback.lift
          (pullback.fst (pullback.snd F.space.hom.hom Y⟪a⟫) Y⟪b⟫ ≫
            pullback.fst F.space.hom.hom Y⟪a⟫)
          (pullback.snd (pullback.snd F.space.hom.hom Y⟪a⟫) Y⟪b⟫) c2)
        (by ((dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, MarkedCurveFamily.homMk, Over.homMk_left, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, pullback.map]); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp [ofScheme_map_comp_hom]); (try (first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm | exact (Category.id_comp _).trans (Category.comp_id _).symm | exact (Category.comp_id _).trans (Category.id_comp _).symm | exact pullback.condition | exact pullback.condition.symm))))
        (fun i => by
          apply pullback.hom_ext
          · ((dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, MarkedCurveFamily.homMk, Over.homMk_left, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, pullback.map]); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp [ofScheme_map_comp_hom]); (try (first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm | exact (Category.id_comp _).trans (Category.comp_id _).symm | exact (Category.comp_id _).trans (Category.id_comp _).symm | exact pullback.condition | exact pullback.condition.symm)))
          · ((dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, MarkedCurveFamily.homMk, Over.homMk_left, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, pullback.map]); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp [ofScheme_map_comp_hom]); (try (first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm | exact (Category.id_comp _).trans (Category.comp_id _).symm | exact (Category.comp_id _).trans (Category.id_comp _).symm | exact pullback.condition | exact pullback.condition.symm))))
      hom_inv_id := by
        ((apply MarkedCurveFamily.hom_ext); (dsimp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom, MarkedCurveFamily.homMk, Over.homMk_left, Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj]))
        apply pullback.hom_ext <;> ((dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, MarkedCurveFamily.homMk, Over.homMk_left, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, pullback.map]); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp [ofScheme_map_comp_hom]); (try (first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm | exact (Category.id_comp _).trans (Category.comp_id _).symm | exact (Category.comp_id _).trans (Category.id_comp _).symm | exact pullback.condition | exact pullback.condition.symm)))
      inv_hom_id := by
        ((apply MarkedCurveFamily.hom_ext); (dsimp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom, MarkedCurveFamily.homMk, Over.homMk_left, Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj]))
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · ((dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, MarkedCurveFamily.homMk, Over.homMk_left, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, pullback.map]); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp [ofScheme_map_comp_hom]); (try (first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm | exact (Category.id_comp _).trans (Category.comp_id _).symm | exact (Category.comp_id _).trans (Category.id_comp _).symm | exact pullback.condition | exact pullback.condition.symm)))
          · ((dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, MarkedCurveFamily.homMk, Over.homMk_left, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, pullback.map]); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp [ofScheme_map_comp_hom]); (try (first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm | exact (Category.id_comp _).trans (Category.comp_id _).symm | exact (Category.comp_id _).trans (Category.id_comp _).symm | exact pullback.condition | exact pullback.condition.symm)))
        · dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor,
            Functor.comp_obj]
          simp only [Category.assoc]
          erw [pullback.lift_snd, pullback.lift_snd]
          exact (Category.id_comp _).symm })
    (fun {F G} φ => by
      dsimp only [pullbackFunctor]
      ((apply MarkedCurveFamily.hom_ext); (dsimp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom, MarkedCurveFamily.homMk, Over.homMk_left, Functor.id_map, Functor.comp_map, Functor.id_obj, Functor.comp_obj]))
      apply pullback.hom_ext
      · apply pullback.hom_ext
        · ((dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, MarkedCurveFamily.homMk, Over.homMk_left, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, pullback.map]); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp [ofScheme_map_comp_hom]); (try (first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm | exact (Category.id_comp _).trans (Category.comp_id _).symm | exact (Category.comp_id _).trans (Category.id_comp _).symm | exact pullback.condition | exact pullback.condition.symm)))
        · ((dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, MarkedCurveFamily.homMk, Over.homMk_left, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, pullback.map]); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp [ofScheme_map_comp_hom]); (try (first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm | exact (Category.id_comp _).trans (Category.comp_id _).symm | exact (Category.comp_id _).trans (Category.id_comp _).symm | exact pullback.condition | exact pullback.condition.symm)))
      · ((dsimp only [MarkedCurveFamily.pullback, MarkedCurveFamily.pullbackFunctor, Functor.comp_obj, ObjectProperty.FullSubcategory.comp_hom, MarkedCurveFamily.homMk, Over.homMk_left, NatIso.ofComponents_hom_app, NatIso.ofComponents_inv_app, pullback.map]); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp only [Category.assoc]); (repeat (first | erw [pullback.lift_fst_assoc] | erw [pullback.lift_snd_assoc] | erw [pullback.lift_fst] | erw [pullback.lift_snd])); (try simp [ofScheme_map_comp_hom]); (try (first | exact Category.assoc _ _ _ | exact (Category.assoc _ _ _).symm | exact (Category.id_comp _).trans (Category.comp_id _).symm | exact (Category.comp_id _).trans (Category.id_comp _).symm | exact pullback.condition | exact pullback.condition.symm))))




end Stack

end HodgeAtoms
