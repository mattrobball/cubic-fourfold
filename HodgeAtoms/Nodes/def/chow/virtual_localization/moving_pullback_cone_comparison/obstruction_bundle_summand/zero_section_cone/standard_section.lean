module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_function_algebra_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_augmentation

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v₁ v₂ u₁ u₂ w

/-- Restriction along an equality of objects does not change a section. -/
theorem presheaf_map_eqToHom_heq {C : Type u₁} [Category.{v₁} C] (F : Cᵒᵖ ⥤ Type w) {a b : C} (h : a = b)
    (s : F.obj (op b)) : HEq (F.map (eqToHom h).op s) s := by
  subst h
  exact heq_of_eq (ConcreteCategory.congr_hom (F.map_id _) s)

/-- A representing universal section transports along an equality of the represented presheaves. -/
theorem exists_universal_of_presheaf_eq {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (p : C ⥤ D) {F G : D ⥤ AddCommGrpCat.{w}} (h : F = G)
    (s : (p ⋙ F ⋙ CategoryTheory.forget AddCommGrpCat).sections)
    (hs : (sectionElementsPrecomp p (F ⋙ CategoryTheory.forget AddCommGrpCat) s).IsEquivalence) :
    ∃ t : (p ⋙ G ⋙ CategoryTheory.forget AddCommGrpCat).sections,
      (sectionElementsPrecomp p (G ⋙ CategoryTheory.forget AddCommGrpCat) t).IsEquivalence ∧
      (∀ c, s.1 c = (0 : F.obj (p.obj c)) → t.1 c = (0 : G.obj (p.obj c))) ∧
      ∀ c, HEq (t.1 c) (s.1 c) := by
  subst h
  exact ⟨s, hs, fun _ => id, fun _ => HEq.rfl⟩

/-- The total space of a bundle can be given the universal section which records the section
defining each point. -/
theorem exists_totalSpace_standardSection {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X)
    (hE : ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (E.pullback x).rank t = r) :
    ∃ V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E,
      ∀ {Y : StackInGroupoids.{u}} (f : Y.toSchPseudofunctor ⟶ V.total.toSchPseudofunctor)
        (y : Y.toSchPseudofunctor.CoGrothendieck),
        HEq (V.universal.1 (op ((map f).obj y)))
          (cartesianBundleSectionStack_sec (bundleSectionSheaf X E) f y) := by
  obtain ⟨G₀⟩ := bundleGeometry_totalStackExists X hX r E hE
  obtain ⟨s, h1, -, h3, h4⟩ := cartesianBundleSectionStack_represents_explicit X (bundleSectionSheaf X E)
  obtain ⟨t, ht, ht0, hts⟩ := exists_universal_of_presheaf_eq _ (bundleSectionSheaf_obj X E) s (by
    rw [sectionElementsPrecomp_def]
    exact h1)
  let G : BundleTotalGeography X hX r E :=
    { total_is_dm := G₀.total_is_dm
      proj_zero := G₀.proj_zero
      rank_const := G₀.rank_const
      universal := t
      represents := ht
      zero_universal := fun x => ht0 _ (h3 x) }
  obtain ⟨A⟩ := bundleGeometry_functionAlgebraExists G
  obtain ⟨B⟩ := bundleGeometry_augmentationExists A
  refine ⟨
    { total_is_dm := G.total_is_dm
      proj_zero := G.proj_zero
      rank_const := G.rank_const
      universal := G.universal
      represents := G.represents
      zero_universal := G.zero_universal
      algebra := A.algebra
      evaluate := A.evaluate
      isDirectImage := A.isDirectImage
      unit := A.unit
      unit_evaluate := A.unit_evaluate
      augmentation := B.augmentation
      augmentation_zero := B.augmentation_zero
      augmentation_unit := B.augmentation_unit
      chartAlgebra := B.chartAlgebra }, fun f y => ?_⟩
  exact (hts _).trans ((heq_of_eq (h4 f y)).trans (presheaf_map_eqToHom_heq _ _ _))

/-- A point of the total space of a bundle at which the universal section vanishes is a point of the
zero section. -/
theorem nonempty_iso_zero_of_universal_eq_zero {X : StackInGroupoids.{0}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X} (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E)
    {T : Scheme.{0}} (y : V.total.toSchPseudofunctor.obj ⟨op T⟩)
    (h : V.universal.1 (op (⟨T, y⟩ : V.total.toSchPseudofunctor.CoGrothendieck)) =
      (0 : E.carrier.val.obj (op ((map V.proj).obj ⟨T, y⟩)))) :
    Nonempty ((V.zero.app ⟨op T⟩).toFunctor.obj ((V.proj.app ⟨op T⟩).toFunctor.obj y) ≅ y) := by
  let F := E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let a : V.total.toSchPseudofunctor.CoGrothendieck := ⟨T, y⟩
  let b : V.total.toSchPseudofunctor.CoGrothendieck := (map V.zero).obj ((map V.proj).obj a)
  have hb : (map V.proj).obj b = (map V.proj).obj a :=
    congrArg (fun q => (map q).obj ((map V.proj).obj a)) V.proj_zero |>.trans
      (Functor.congr_obj (map_id_eq X.toSchPseudofunctor) _)
  have hr := V.represents
  rw [sectionElementsPrecomp_def] at hr
  let L : V.total.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ F.Elements :=
    { obj := fun c => F.elementsMk ((map V.proj).op.obj c) (V.universal.1 c)
      map := fun q => Functor.Elements.homMk ((map V.proj).op.map q) (V.universal.2 q) }
  have : L.IsEquivalence := hr
  have ho : ∀ {c d : X.toSchPseudofunctor.CoGrothendieck} (_ : c = d) (s : F.obj (op c)) (t : F.obj (op d)),
      s = (0 : E.carrier.val.obj (op c)) → t = (0 : E.carrier.val.obj (op d)) →
      ∃ m : F.elementsMk (op d) t ⟶ F.elementsMk (op c) s, m.hom.unop.base = eqToHom (by simp_all) := by
    rintro c _ rfl s t rfl rfl
    exact ⟨𝟙 _, rfl⟩
  obtain ⟨m, hm⟩ := ho hb _ _ (V.zero_universal ((map V.proj).obj a)) h
  obtain ⟨θ, hθ⟩ := L.map_surjective (X := op a) (Y := op b) m
  have hbase : θ.unop.base = 𝟙 T := by
    have := congrArg (fun q => q.hom.unop.base) hθ
    exact this.trans hm
  exact nonempty_fiber_iso_of_base_eq_id (X := V.total) θ.unop hbase

end HodgeAtoms.Stack
