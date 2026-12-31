module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.stacks_keel_mori_bridge
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_quotient_separated
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_quotient_finite_type.compact_base
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.stack_etale_descent_to_alg_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_surjective_geom_point_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation.SourceDescent
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Stack.Yoneda
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_isom_space_of_separated_dm

/-!
# Hodge-layer bridge to the Keel–Mori coarse moduli space theorem

Connects `HodgeAtoms.Stack.StackOver` / `IsDeligneMumford` / `dmFiniteTypeProperStacks` to the
pure-Mathlib Keel–Mori bridge `StacksKeelMoriBridge.keelMori_of_etaleGroupoidScheme`:
1. `etaleGroupoidScheme_of_etaleAtlas`: turns any étale surjective atlas `h_U ⟶ X` of a separated
   Deligne–Mumford stack `X` over an arbitrary base `S` into an étale groupoid scheme
   `(U, R, s, t, comp, id, inv)` over `S` with finite diagonal `(t, s) : R ⟶ U ×_S U`.
2. `coarseModuliSpace_exists_of_compact_locallyNoetherian`: produces a separated finite-type coarse
   moduli space `(M, π)` for any separated finite-type Deligne–Mumford stack over a quasi-compact
   locally Noetherian base scheme `S` (no separatedness assumption on `S`).
-/

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksKeelMoriHodgeBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

private def catPullbackIsoMk {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ E} {G : D ⥤ E} {c₁ c₂ : CategoricalPullback F G}
    (e₁ : c₁.fst ≅ c₂.fst) (e₂ : c₁.snd ≅ c₂.snd)
    (w : F.map e₁.hom ≫ c₂.iso.hom = c₁.iso.hom ≫ G.map e₂.hom) : c₁ ≅ c₂ where
  hom := ⟨e₁.hom, e₂.hom, w⟩
  inv := ⟨e₁.inv, e₂.inv, by
    rw [← cancel_epi (F.map e₁.hom), ← Functor.map_comp_assoc, e₁.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc, w, Category.assoc,
      ← Functor.map_comp, e₂.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]⟩
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

private lemma map_discrete_comp_eq {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {x y z : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩}
    (φ : x ⟶ y) (ψ : y ⟶ z) (h : x = z) :
    F.map φ ≫ F.map ψ = F.map (eqToHom h) := by
  have : IsDiscrete ((schemeStack U).toSchPseudofunctor.obj ⟨W⟩) := isDiscrete_ulift _
  rw [← F.map_comp, F.map_eq_eqToHom_of_isDiscrete, eqToHom_map]

private lemma map_discrete_comp3_eq {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {x y z w : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩}
    (φ : x ⟶ y) (ψ : y ⟶ z) (χ : z ⟶ w) (h : x = w) :
    F.map φ ≫ F.map ψ ≫ F.map χ = F.map (eqToHom h) := by
  have : IsDiscrete ((schemeStack U).toSchPseudofunctor.obj ⟨W⟩) := isDiscrete_ulift _
  rw [← F.map_comp, ← F.map_comp, F.map_eq_eqToHom_of_isDiscrete, eqToHom_map]

private lemma map_eqToHom_symm_comp {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {x y : C} (h : x = y) : F.map (eqToHom h.symm) ≫ F.map (eqToHom h) = 𝟙 _ := by
  subst h; simp

private lemma map_eqToHom_comp_symm {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {x y : C} (h : x = y) : F.map (eqToHom h) ≫ F.map (eqToHom h.symm) = 𝟙 _ := by
  subst h; simp

private lemma map_discrete_endo {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {x : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩} (φ : x ⟶ x) :
    F.map φ = 𝟙 (F.obj x) := by
  rcases φ with ⟨⟨_⟩⟩; exact F.map_id x

private lemma map_discrete_comp {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {x y z : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩}
    (φ : x ⟶ y) (ψ : y ⟶ z) :
    F.map φ ≫ F.map ψ = F.map (φ ≫ ψ) :=
  (F.map_comp φ ψ).symm

private lemma map_discrete_comp_assoc {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {x y z : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩} {w : C}
    (φ : x ⟶ y) (ψ : y ⟶ z) (f : F.obj z ⟶ w) :
    F.map φ ≫ F.map ψ ≫ f = F.map (φ ≫ ψ) ≫ f := by
  rw [← Category.assoc, ← F.map_comp]

private lemma map_discrete_subsingleton {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {x y : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩} (φ ψ : x ⟶ y) :
    F.map φ = F.map ψ := by
  rcases x with ⟨⟨_⟩⟩; rcases y with ⟨⟨_⟩⟩
  rcases φ with ⟨⟨_⟩⟩; rcases ψ with ⟨⟨_⟩⟩; rfl

private lemma iso_inv_of_hom_eq5 {C : Type*} [Category C] {X₁ X₂ X₃ X₄ X₅ X₆ : C}
    (e : X₁ ≅ X₆) (a : X₁ ≅ X₂) (b : X₂ ≅ X₃) (c : X₃ ≅ X₄) (d : X₄ ≅ X₅) (f : X₅ ≅ X₆)
    (h : e.hom = a.hom ≫ b.hom ≫ c.hom ≫ d.hom ≫ f.hom) :
    e.inv = f.inv ≫ d.inv ≫ c.inv ≫ b.inv ≫ a.inv := by
  have he : e = a ≪≫ b ≪≫ c ≪≫ d ≪≫ f := Iso.ext (by simpa [Category.assoc] using h)
  rw [he]; simp [Category.assoc]

private lemma discrete_collapse_ends {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {a₁ a₂ a₃ b₁ b₂ b₃ : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩}
    {Y₁ Y₂ : C}
    (e₁ : a₁ ⟶ a₂) (e₂ : a₂ ⟶ a₃) (f : F.obj a₃ ⟶ Y₁) (g : Y₁ ⟶ Y₂) (h : Y₂ ⟶ F.obj b₁)
    (e₃ : b₁ ⟶ b₂) (e₄ : b₂ ⟶ b₃) (e₁' : a₁ ⟶ a₃) (e₃' : b₁ ⟶ b₃) :
    F.map e₁ ≫ (F.map e₂ ≫ f ≫ g ≫ h ≫ F.map e₃) ≫ F.map e₄ =
      F.map e₁' ≫ f ≫ g ≫ h ≫ F.map e₃' := by
  rcases a₁ with ⟨⟨_⟩⟩; rcases a₂ with ⟨⟨_⟩⟩; rcases a₃ with ⟨⟨_⟩⟩
  rcases b₁ with ⟨⟨_⟩⟩; rcases b₂ with ⟨⟨_⟩⟩; rcases b₃ with ⟨⟨_⟩⟩
  cases e₁.eq; cases e₂.eq; cases e₃.eq; cases e₄.eq
  rw [map_discrete_endo F e₁, map_discrete_endo F e₂, map_discrete_endo F e₃,
    map_discrete_endo F e₄, map_discrete_endo F e₁', map_discrete_endo F e₃']
  simp only [Category.id_comp, Category.comp_id]

private lemma discrete_collapse_ends2 {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩}
    {Y₁ Y₂ : C}
    (e₁ : a₁ ⟶ a₂) (e₂ : a₂ ⟶ a₃) (f : F.obj a₃ ⟶ Y₁) (g : Y₁ ⟶ Y₂) (h : Y₂ ⟶ F.obj b₁)
    (e₃ : b₁ ⟶ b₂) (e₄ : b₂ ⟶ b₃)
    (r₁ : a₁ ⟶ a₄) (r₂ : a₄ ⟶ a₃) (r₃ : b₁ ⟶ b₄) (r₄ : b₄ ⟶ b₃) :
    F.map e₁ ≫ F.map e₂ ≫ f ≫ g ≫ h ≫ F.map e₃ ≫ F.map e₄ =
      F.map r₁ ≫ F.map r₂ ≫ (f ≫ g ≫ h ≫ F.map r₃) ≫ F.map r₄ := by
  rcases a₁ with ⟨⟨_⟩⟩; rcases a₂ with ⟨⟨_⟩⟩; rcases a₃ with ⟨⟨_⟩⟩; rcases a₄ with ⟨⟨_⟩⟩
  rcases b₁ with ⟨⟨_⟩⟩; rcases b₂ with ⟨⟨_⟩⟩; rcases b₃ with ⟨⟨_⟩⟩; rcases b₄ with ⟨⟨_⟩⟩
  cases e₁.eq; cases e₂.eq; cases e₃.eq; cases e₄.eq; cases r₁.eq; cases r₃.eq
  rw [map_discrete_endo F e₁, map_discrete_endo F e₂, map_discrete_endo F e₃,
    map_discrete_endo F e₄, map_discrete_endo F r₁, map_discrete_endo F r₂,
    map_discrete_endo F r₃, map_discrete_endo F r₄]
  simp only [Category.id_comp, Category.comp_id]

private lemma discrete_comp_ends2 {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩}
    {Y₁ Y₂ Z₁ Z₂ : C}
    (e₁ : a₁ ⟶ a₂) (e₂ : a₂ ⟶ a₃) (f₁ : F.obj a₃ ⟶ Y₁) (f₂ : Y₁ ⟶ Y₂) (f₃ : Y₂ ⟶ F.obj b₁)
    (em : b₁ ⟶ b₂) (g₁ : F.obj b₂ ⟶ Z₁) (g₂ : Z₁ ⟶ Z₂) (g₃ : Z₂ ⟶ F.obj c₁)
    (e₃ : c₁ ⟶ c₂) (e₄ : c₂ ⟶ c₃)
    (r₁ : a₁ ⟶ a₄) (r₂ : a₄ ⟶ a₃)
    (r₃ : b₁ ⟶ b₃) (r₄ : b₃ ⟶ b₄) (r₅ : b₄ ⟶ b₂)
    (r₆ : c₁ ⟶ c₄) (r₇ : c₄ ⟶ c₃) :
    F.map e₁ ≫ F.map e₂ ≫ f₁ ≫ f₂ ≫ f₃ ≫ F.map em ≫ g₁ ≫ g₂ ≫ g₃ ≫ F.map e₃ ≫ F.map e₄ =
      F.map r₁ ≫ F.map r₂ ≫ (f₁ ≫ f₂ ≫ f₃ ≫ F.map r₃) ≫ F.map r₄ ≫ F.map r₅ ≫
        (g₁ ≫ g₂ ≫ g₃ ≫ F.map r₆) ≫ F.map r₇ := by
  rcases a₁ with ⟨⟨_⟩⟩; rcases a₂ with ⟨⟨_⟩⟩; rcases a₃ with ⟨⟨_⟩⟩; rcases a₄ with ⟨⟨_⟩⟩
  rcases b₁ with ⟨⟨_⟩⟩; rcases b₂ with ⟨⟨_⟩⟩; rcases b₃ with ⟨⟨_⟩⟩; rcases b₄ with ⟨⟨_⟩⟩
  rcases c₁ with ⟨⟨_⟩⟩; rcases c₂ with ⟨⟨_⟩⟩; rcases c₃ with ⟨⟨_⟩⟩; rcases c₄ with ⟨⟨_⟩⟩
  cases e₁.eq; cases e₂.eq; cases em.eq; cases e₃.eq; cases e₄.eq
  cases r₁.eq; cases r₃.eq; cases r₄.eq; cases r₆.eq
  rw [map_discrete_endo F e₁, map_discrete_endo F e₂, map_discrete_endo F em,
    map_discrete_endo F e₃, map_discrete_endo F e₄, map_discrete_endo F r₁,
    map_discrete_endo F r₂, map_discrete_endo F r₃, map_discrete_endo F r₄,
    map_discrete_endo F r₅, map_discrete_endo F r₆, map_discrete_endo F r₇]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]

private lemma discrete_comp4_eq {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {a₁ a₂ a₃ a₄ a₅ : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩}
    (e₁ : a₁ ⟶ a₂) (e₂ : a₂ ⟶ a₃) (e₃ : a₃ ⟶ a₄) (e₄ : a₄ ⟶ a₅) (e' : a₁ ⟶ a₅) :
    F.map e₁ ≫ F.map e₂ ≫ F.map e₃ ≫ F.map e₄ = F.map e' := by
  rcases a₁ with ⟨⟨_⟩⟩; rcases a₂ with ⟨⟨_⟩⟩; rcases a₃ with ⟨⟨_⟩⟩
  rcases a₄ with ⟨⟨_⟩⟩; rcases a₅ with ⟨⟨_⟩⟩
  cases e₁.eq; cases e₂.eq; cases e₃.eq; cases e₄.eq
  rw [map_discrete_endo F e₁, map_discrete_endo F e₂, map_discrete_endo F e₃,
    map_discrete_endo F e₄, map_discrete_endo F e']
  simp only [Category.id_comp]

private lemma discrete_chain2_eq {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {a₁ a₂ a₃ b₁ b₂ b₃ b₄ c₁ c₂ c₃ : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩}
    (e₁ : a₁ ⟶ a₂) (e₂ : a₂ ⟶ a₃) (f : F.obj a₃ ⟶ F.obj b₁)
    (e₃ : b₁ ⟶ b₂) (e₄ : b₂ ⟶ b₃) (e₅ : b₃ ⟶ b₄) (g : F.obj b₄ ⟶ F.obj c₁)
    (e₆ : c₁ ⟶ c₂) (e₇ : c₂ ⟶ c₃)
    (e₁' : a₁ ⟶ a₃) (e₃' : b₁ ⟶ b₄) (e₆' : c₁ ⟶ c₃) :
    F.map e₁ ≫ (F.map e₂ ≫ f ≫ F.map e₃) ≫ F.map e₄ ≫ (F.map e₅ ≫ g ≫ F.map e₆) ≫ F.map e₇ =
      F.map e₁' ≫ f ≫ F.map e₃' ≫ g ≫ F.map e₆' := by
  rcases a₁ with ⟨⟨_⟩⟩; rcases a₂ with ⟨⟨_⟩⟩; rcases a₃ with ⟨⟨_⟩⟩
  rcases b₁ with ⟨⟨_⟩⟩; rcases b₂ with ⟨⟨_⟩⟩; rcases b₃ with ⟨⟨_⟩⟩; rcases b₄ with ⟨⟨_⟩⟩
  rcases c₁ with ⟨⟨_⟩⟩; rcases c₂ with ⟨⟨_⟩⟩; rcases c₃ with ⟨⟨_⟩⟩
  cases e₁.eq; cases e₂.eq; cases e₃.eq; cases e₄.eq
  cases e₅.eq; cases e₆.eq; cases e₇.eq
  rw [map_discrete_endo F e₁, map_discrete_endo F e₂, map_discrete_endo F e₃,
    map_discrete_endo F e₄, map_discrete_endo F e₅, map_discrete_endo F e₆,
    map_discrete_endo F e₇, map_discrete_endo F e₁', map_discrete_endo F e₃',
    map_discrete_endo F e₆']
  simp only [Category.id_comp, Category.comp_id]

private lemma discrete_left_id_eq {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩}
    (eL : a₁ ⟶ a₆) (e₁ : a₁ ⟶ a₂) (e₂ : a₂ ⟶ a₃) (e₃ : a₃ ⟶ a₄) (e₄ : a₄ ⟶ a₅) (e₅ : a₅ ⟶ a₆)
    (f : F.obj a₆ ⟶ F.obj b₁) (e₆ : b₁ ⟶ b₂) (e₇ : b₂ ⟶ b₁) :
    F.map eL ≫ f =
      (F.map e₁ ≫ (F.map e₂ ≫ F.map e₃ ≫ F.map e₄) ≫ F.map e₅ ≫ f ≫ F.map e₆) ≫ F.map e₇ := by
  rcases a₁ with ⟨⟨_⟩⟩; rcases a₂ with ⟨⟨_⟩⟩; rcases a₃ with ⟨⟨_⟩⟩
  rcases a₄ with ⟨⟨_⟩⟩; rcases a₅ with ⟨⟨_⟩⟩; rcases a₆ with ⟨⟨_⟩⟩
  rcases b₁ with ⟨⟨_⟩⟩; rcases b₂ with ⟨⟨_⟩⟩
  cases e₁.eq; cases e₂.eq; cases e₃.eq; cases e₄.eq
  cases e₅.eq; cases e₆.eq
  rw [map_discrete_endo F eL, map_discrete_endo F e₁, map_discrete_endo F e₂,
    map_discrete_endo F e₃, map_discrete_endo F e₄, map_discrete_endo F e₅,
    map_discrete_endo F e₆, map_discrete_endo F e₇]
  simp only [Category.id_comp, Category.comp_id]

private lemma discrete_right_id_eq {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {a₁ a₂ b₁ b₂ b₃ b₄ b₅ b₆ : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩}
    (eL : a₁ ⟶ a₂) (e₁ : a₁ ⟶ a₂) (f : F.obj a₂ ⟶ F.obj b₁)
    (e₂ : b₁ ⟶ b₂) (e₃ : b₂ ⟶ b₃) (e₄ : b₃ ⟶ b₄) (e₅ : b₄ ⟶ b₅) (e₆ : b₅ ⟶ b₆) (e₇ : b₆ ⟶ b₁) :
    F.map eL ≫ f =
      (F.map e₁ ≫ f ≫ F.map e₂ ≫ (F.map e₃ ≫ F.map e₄ ≫ F.map e₅) ≫ F.map e₆) ≫ F.map e₇ := by
  rcases a₁ with ⟨⟨_⟩⟩; rcases a₂ with ⟨⟨_⟩⟩
  rcases b₁ with ⟨⟨_⟩⟩; rcases b₂ with ⟨⟨_⟩⟩; rcases b₃ with ⟨⟨_⟩⟩
  rcases b₄ with ⟨⟨_⟩⟩; rcases b₅ with ⟨⟨_⟩⟩; rcases b₆ with ⟨⟨_⟩⟩
  cases e₁.eq; cases e₂.eq; cases e₃.eq; cases e₄.eq
  cases e₅.eq; cases e₆.eq
  rw [map_discrete_endo F eL, map_discrete_endo F e₁, map_discrete_endo F e₂,
    map_discrete_endo F e₃, map_discrete_endo F e₄, map_discrete_endo F e₅,
    map_discrete_endo F e₆, map_discrete_endo F e₇]
  simp only [Category.id_comp, Category.comp_id]

private lemma discrete_left_inv_eq {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ c₁ c₂ c₃ c₄ : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩}
    (e : F.obj b₁ ≅ F.obj a₄)
    (h₁ : a₁ ⟶ c₁) (h₂ : c₁ ⟶ c₂) (h₃ : c₂ ⟶ c₃) (h₄ : c₃ ⟶ c₄)
    (e₁ : a₁ ⟶ a₂) (e₂ : a₂ ⟶ a₃) (e₃ : a₃ ⟶ a₄)
    (e₄ : b₁ ⟶ b₂) (e₅ : b₂ ⟶ b₃) (e₆ : b₃ ⟶ b₁)
    (e₇ : a₄ ⟶ b₄) (e₈ : b₄ ⟶ c₄) :
    F.map h₁ ≫ (F.map h₂ ≫ F.map h₃ ≫ F.map h₄) =
      (F.map e₁ ≫ (F.map e₂ ≫ (F.map e₃ ≫ e.inv ≫ F.map e₄) ≫ F.map e₅) ≫
        F.map e₆ ≫ e.hom ≫ F.map e₇) ≫ F.map e₈ := by
  rcases a₁ with ⟨⟨_⟩⟩; rcases a₂ with ⟨⟨_⟩⟩; rcases a₃ with ⟨⟨_⟩⟩; rcases a₄ with ⟨⟨_⟩⟩
  rcases b₁ with ⟨⟨_⟩⟩; rcases b₂ with ⟨⟨_⟩⟩; rcases b₃ with ⟨⟨_⟩⟩; rcases b₄ with ⟨⟨_⟩⟩
  rcases c₁ with ⟨⟨_⟩⟩; rcases c₂ with ⟨⟨_⟩⟩; rcases c₃ with ⟨⟨_⟩⟩; rcases c₄ with ⟨⟨_⟩⟩
  cases h₁.eq; cases h₂.eq; cases h₃.eq; cases h₄.eq
  cases e₁.eq; cases e₂.eq; cases e₃.eq; cases e₄.eq
  cases e₅.eq; cases e₇.eq
  rw [map_discrete_endo F h₁, map_discrete_endo F h₂, map_discrete_endo F h₃,
    map_discrete_endo F h₄, map_discrete_endo F e₁, map_discrete_endo F e₂,
    map_discrete_endo F e₃, map_discrete_endo F e₄, map_discrete_endo F e₅,
    map_discrete_endo F e₆, map_discrete_endo F e₇, map_discrete_endo F e₈]
  simp only [Category.id_comp, Category.comp_id, Iso.inv_hom_id]

private lemma discrete_right_inv_eq {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {a₁ a₂ b₁ b₂ b₃ b₄ b₅ c₁ c₂ c₃ c₄ c₅ : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩}
    (e : F.obj a₂ ≅ F.obj b₁)
    (h₁ : a₁ ⟶ c₁) (h₂ : c₁ ⟶ c₂) (h₃ : c₂ ⟶ c₃) (h₄ : c₃ ⟶ c₄)
    (e₁ : a₁ ⟶ a₂)
    (e₂ : b₁ ⟶ b₂) (e₃ : b₂ ⟶ b₃) (e₄ : b₃ ⟶ b₁)
    (e₅ : a₂ ⟶ b₄) (e₆ : b₄ ⟶ b₅) (e₇ : b₅ ⟶ c₅) (e₈ : c₅ ⟶ c₄) :
    F.map h₁ ≫ (F.map h₂ ≫ F.map h₃ ≫ F.map h₄) =
      (F.map e₁ ≫ e.hom ≫ F.map e₂ ≫
        (F.map e₃ ≫ (F.map e₄ ≫ e.inv ≫ F.map e₅) ≫ F.map e₆) ≫ F.map e₇) ≫ F.map e₈ := by
  rcases a₁ with ⟨⟨_⟩⟩; rcases a₂ with ⟨⟨_⟩⟩
  rcases b₁ with ⟨⟨_⟩⟩; rcases b₂ with ⟨⟨_⟩⟩; rcases b₃ with ⟨⟨_⟩⟩; rcases b₄ with ⟨⟨_⟩⟩; rcases b₅ with ⟨⟨_⟩⟩
  rcases c₁ with ⟨⟨_⟩⟩; rcases c₂ with ⟨⟨_⟩⟩; rcases c₃ with ⟨⟨_⟩⟩; rcases c₄ with ⟨⟨_⟩⟩; rcases c₅ with ⟨⟨_⟩⟩
  cases h₁.eq; cases h₂.eq; cases h₃.eq; cases h₄.eq
  cases e₁.eq; cases e₂.eq; cases e₃.eq
  cases e₅.eq; cases e₆.eq; cases e₇.eq
  rw [map_discrete_endo F h₁, map_discrete_endo F h₂, map_discrete_endo F h₃,
    map_discrete_endo F h₄, map_discrete_endo F e₁, map_discrete_endo F e₂,
    map_discrete_endo F e₃, map_discrete_endo F e₄, map_discrete_endo F e₅,
    map_discrete_endo F e₆, map_discrete_endo F e₇, map_discrete_endo F e₈]
  simp only [Category.id_comp, Category.comp_id, Iso.hom_inv_id]

private lemma discrete_assoc_eq {U : Scheme.{u}} {C : Type*} [Category C]
    {W : Scheme.{u}ᵒᵖ} (F : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩ ⥤ C)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ c₁ c₂ c₃ d₁ d₂ d₃ d₄ : (schemeStack U).toSchPseudofunctor.obj ⟨W⟩}
    (f : F.obj a₃ ⟶ F.obj b₁) (g : F.obj b₃ ⟶ F.obj c₁) (h : F.obj c₂ ⟶ F.obj d₁)
    (e₁ : a₁ ⟶ a₂) (e₂ : a₂ ⟶ a₃) (e₃ : b₁ ⟶ b₂) (e₄ : b₂ ⟶ b₃)
    (e₅ : c₁ ⟶ c₂) (e₆ : d₁ ⟶ d₂) (e₇ : d₂ ⟶ d₃)
    (k₁ : a₁ ⟶ a₄) (k₂ : a₄ ⟶ a₃) (k₃ : b₁ ⟶ b₃) (k₄ : c₁ ⟶ c₃)
    (k₅ : c₃ ⟶ c₂) (k₆ : d₁ ⟶ d₄) (k₇ : d₄ ⟶ d₃) :
    F.map e₁ ≫ (F.map e₂ ≫ f ≫ F.map e₃ ≫ (F.map e₄ ≫ g ≫ F.map e₅ ≫ h ≫ F.map e₆) ≫ F.map e₇) =
      (F.map k₁ ≫ (F.map k₂ ≫ f ≫ F.map k₃ ≫ g ≫ F.map k₄) ≫ F.map k₅ ≫ h ≫ F.map k₆) ≫ F.map k₇ := by
  rcases a₁ with ⟨⟨_⟩⟩; rcases a₂ with ⟨⟨_⟩⟩; rcases a₃ with ⟨⟨_⟩⟩; rcases a₄ with ⟨⟨_⟩⟩
  rcases b₁ with ⟨⟨_⟩⟩; rcases b₂ with ⟨⟨_⟩⟩; rcases b₃ with ⟨⟨_⟩⟩
  rcases c₁ with ⟨⟨_⟩⟩; rcases c₂ with ⟨⟨_⟩⟩; rcases c₃ with ⟨⟨_⟩⟩
  rcases d₁ with ⟨⟨_⟩⟩; rcases d₂ with ⟨⟨_⟩⟩; rcases d₃ with ⟨⟨_⟩⟩; rcases d₄ with ⟨⟨_⟩⟩
  cases e₁.eq; cases e₂.eq; cases e₃.eq; cases e₄.eq
  cases e₅.eq; cases e₆.eq; cases e₇.eq
  cases k₁.eq; cases k₄.eq; cases k₆.eq
  rw [map_discrete_endo F e₁, map_discrete_endo F e₂, map_discrete_endo F e₃,
    map_discrete_endo F e₄, map_discrete_endo F e₅, map_discrete_endo F e₆,
    map_discrete_endo F e₇, map_discrete_endo F k₁, map_discrete_endo F k₂,
    map_discrete_endo F k₃, map_discrete_endo F k₄, map_discrete_endo F k₅,
    map_discrete_endo F k₆, map_discrete_endo F k₇]
  simp only [Category.id_comp, Category.comp_id, Category.assoc]

private lemma comp_eq_assoc {C : Type*} [Category C] {W X Y Z : C}
    {f₁ : W ⟶ X} {f₂ : X ⟶ Y} {g : W ⟶ Y} (h : f₁ ≫ f₂ = g) (k : Y ⟶ Z) :
    f₁ ≫ f₂ ≫ k = g ≫ k := by
  rw [← Category.assoc, h]

private lemma comp_eq_assoc2 {C : Type*} [Category C] {W X₁ X₂ Y Z : C}
    {f₁ : W ⟶ X₁} {f₂ : X₁ ⟶ X₂} {f₃ : X₂ ⟶ Y} {g : W ⟶ Y} (h : f₁ ≫ f₂ ≫ f₃ = g) (k : Y ⟶ Z) :
    f₁ ≫ f₂ ≫ f₃ ≫ k = g ≫ k := by
  rw [← Category.assoc, ← Category.assoc, Category.assoc f₁ f₂ f₃, h]

private lemma pt_ofPresheafHom {F G : SchemePresheaf.{u}} (φ : F ⟶ G) (W : Scheme.{u})
    (x : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} F).obj ⟨op W⟩) :
    pt G (((HodgeAtoms.Stack.ofPresheafHom φ).app ⟨op W⟩).toFunctor.obj x) =
      φ.app (op W) (pt F x) := by
  rcases x with ⟨⟨x'⟩⟩
  rfl

/-- Two objects in a categorical pullback of discrete-domain functors `h_A ⟶ G ⟵ h_B` are
isomorphic if and only if their components agree and their structure isomorphisms match. -/
private lemma categoricalPullback_iso_iff {A B : Scheme.{u}} {G : SchPseudofunctor.{u}}
    {f : (schemeStack A).toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack B).toSchPseudofunctor.StrongTrans G}
    {W : Scheme.{u}}
    (c₁ c₂ : CategoricalPullback (f.app ⟨op W⟩).toFunctor (t.app ⟨op W⟩).toFunctor)
    (e : c₁ ≅ c₂) :
    ∃ (h1 : c₁.fst = c₂.fst) (h2 : c₁.snd = c₂.snd),
      (f.app ⟨op W⟩).toFunctor.map (eqToHom h1) ≫ c₂.iso.hom =
        c₁.iso.hom ≫ (t.app ⟨op W⟩).toFunctor.map (eqToHom h2) := by
  have h1 : c₁.fst = c₂.fst := pt_injective (hom_eq (yoneda.obj A) e.hom.fst)
  have h2 : c₁.snd = c₂.snd := pt_injective (hom_eq (yoneda.obj B) e.hom.snd)
  have hdisA : ∀ {x y : (schemeStack A).toSchPseudofunctor.obj ⟨op W⟩} (h : x = y) (φ : x ⟶ y),
      φ = eqToHom h := by
    rintro x _ rfl φ; rcases φ with ⟨⟨_⟩⟩; rfl
  have hdisB : ∀ {x y : (schemeStack B).toSchPseudofunctor.obj ⟨op W⟩} (h : x = y) (φ : x ⟶ y),
      φ = eqToHom h := by
    rintro x _ rfl φ; rcases φ with ⟨⟨_⟩⟩; rfl
  refine ⟨h1, h2, ?_⟩
  have hw := e.hom.w
  rw [hdisA h1 e.hom.fst, hdisB h2 e.hom.snd] at hw
  exact hw

/-- Canonical comparison isomorphism `R_pp.space ≅ R_ab.isomSpace` between the absolute
self-2-fibre-product `U ×_X U` and the relative-over-`S` isomorphism space
`Isom_{U ×_S U}(p ∘ pr₁, p ∘ pr₂)`. -/
private lemma spaceRep_pp_iso_isomSpace {S : Scheme.{u}} (X : StackOver S)
    (U : Over S)
    (pL : (schemeStack U.left).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor)
    (hp_str : ∀ (W : Scheme.{u}) (x : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩),
      X.str ((pL.app ⟨op W⟩).toFunctor.obj x) = pt (yoneda.obj U.left) x ≫ U.hom)
    (R_pp : SpaceRep pL pL)
    (R_ab : SpaceRep
      ((schemeStackMap (pullback.fst U.hom U.hom)).vcomp pL)
      ((schemeStackMap (pullback.snd U.hom U.hom)).vcomp pL)) :
    ∃ e : R_pp.space ≅ R_ab.isomSpace,
      e.hom ≫ R_ab.isomToBase ≫ yoneda.map (pullback.fst U.hom U.hom) = R_pp.toSource ∧
      e.hom ≫ R_ab.isomToBase ≫ yoneda.map (pullback.snd U.hom U.hom) = R_pp.toBase := by
  classical
  have : ∀ (V : Scheme.{u}ᵒᵖ), IsDiscrete ((schemeStack U.left).toSchPseudofunctor.obj ⟨V⟩) :=
    fun _ => isDiscrete_ulift _
  let T := pullback U.hom U.hom
  let p₁ : T ⟶ U.left := pullback.fst U.hom U.hom
  let p₂ : T ⟶ U.left := pullback.snd U.hom U.hom
  let a : (schemeStack T).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor :=
    (schemeStackMap p₁).vcomp pL
  let b : (schemeStack T).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor :=
    (schemeStackMap p₂).vcomp pL
  let m : R_ab.isomSpace ⟶ R_ab.space := equalizer.ι R_ab.toSource R_ab.toBase
  have huniq_pp : ∀ {W : Scheme.{u}} {x₁ x₂ : R_pp.space.obj (op W)},
      Nonempty ((R_pp.equiv (op W)).obj ⟨⟨x₁⟩⟩ ≅ (R_pp.equiv (op W)).obj ⟨⟨x₂⟩⟩) → x₁ = x₂ := by
    intro W x₁ x₂ ⟨e⟩
    have := R_pp.isEquivalence (op W)
    have hpre := (R_pp.equiv (op W)).preimage e.hom
    exact hom_eq R_pp.space hpre
  have huniq_ab : ∀ {W : Scheme.{u}} {y₁ y₂ : R_ab.space.obj (op W)},
      Nonempty ((R_ab.equiv (op W)).obj ⟨⟨y₁⟩⟩ ≅ (R_ab.equiv (op W)).obj ⟨⟨y₂⟩⟩) → y₁ = y₂ := by
    intro W y₁ y₂ ⟨e⟩
    have := R_ab.isEquivalence (op W)
    have hpre := (R_ab.equiv (op W)).preimage e.hom
    exact hom_eq R_ab.space hpre
  have hstr_of_iso : ∀ {W : Scheme.{u}ᵒᵖ} {u₁ u₂ : W.unop ⟶ U.left},
      Nonempty ((pL.app ⟨W⟩).toFunctor.obj ⟨⟨u₁⟩⟩ ≅
        (pL.app ⟨W⟩).toFunctor.obj ⟨⟨u₂⟩⟩) →
      u₁ ≫ U.hom = u₂ ≫ U.hom := by
    intro W u₁ u₂ ⟨e⟩
    have h1 : X.str ((pL.app ⟨op W.unop⟩).toFunctor.obj ⟨⟨u₁⟩⟩) = u₁ ≫ U.hom := hp_str W.unop ⟨⟨u₁⟩⟩
    have h2 : X.str ((pL.app ⟨op W.unop⟩).toFunctor.obj ⟨⟨u₂⟩⟩) = u₂ ≫ U.hom := hp_str W.unop ⟨⟨u₂⟩⟩
    have h3 : X.str ((pL.app ⟨op W.unop⟩).toFunctor.obj ⟨⟨u₁⟩⟩) =
        X.str ((pL.app ⟨op W.unop⟩).toFunctor.obj ⟨⟨u₂⟩⟩) :=
      hom_eq (yoneda.obj S) ((X.toBase.app ⟨W⟩).toFunctor.map e.hom)
    exact h1.symm.trans (h3.trans h2)
  let toAbObj : ∀ {W : Scheme.{u}ᵒᵖ},
      CategoricalPullback (pL.app ⟨W⟩).toFunctor (pL.app ⟨W⟩).toFunctor →
      CategoricalPullback (a.app ⟨W⟩).toFunctor (b.app ⟨W⟩).toFunctor :=
    fun {W} c =>
      let u₁ : W.unop ⟶ U.left := pt (yoneda.obj U.left) c.fst
      let u₂ : W.unop ⟶ U.left := pt (yoneda.obj U.left) c.snd
      have h1 : (⟨⟨u₁⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨W⟩) = c.fst :=
        pt_injective rfl
      have h2 : (⟨⟨u₂⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨W⟩) = c.snd :=
        pt_injective rfl
      have hstr : u₁ ≫ U.hom = u₂ ≫ U.hom :=
        hstr_of_iso ⟨(pL.app ⟨W⟩).toFunctor.mapIso (eqToIso h1) ≪≫ c.iso ≪≫
          (pL.app ⟨W⟩).toFunctor.mapIso (eqToIso h2).symm⟩
      let w : W.unop ⟶ T := pullback.lift u₁ u₂ hstr
      have hw1 : (⟨⟨w ≫ p₁⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨W⟩) = c.fst := by
        rw [pullback.lift_fst]; exact h1
      have hw2 : (⟨⟨w ≫ p₂⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨W⟩) = c.snd := by
        rw [pullback.lift_snd]; exact h2
      ⟨⟨⟨w⟩⟩, ⟨⟨w⟩⟩,
        (pL.app ⟨W⟩).toFunctor.mapIso (eqToIso hw1) ≪≫ c.iso ≪≫
          (pL.app ⟨W⟩).toFunctor.mapIso (eqToIso hw2).symm⟩
  have toAb_fst {W : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (pL.app ⟨W⟩).toFunctor (pL.app ⟨W⟩).toFunctor) :
      pt (yoneda.obj T) (toAbObj c).fst ≫ p₁ = pt (yoneda.obj U.left) c.fst := by
    change pullback.lift _ _ _ ≫ pullback.fst U.hom U.hom = _
    exact pullback.lift_fst _ _ _
  have toAb_snd {W : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (pL.app ⟨W⟩).toFunctor (pL.app ⟨W⟩).toFunctor) :
      pt (yoneda.obj T) (toAbObj c).snd ≫ p₂ = pt (yoneda.obj U.left) c.snd := by
    change pullback.lift _ _ _ ≫ pullback.snd U.hom U.hom = _
    exact pullback.lift_snd _ _ _
  let toPpObj : ∀ {W : Scheme.{u}ᵒᵖ}
      (c : CategoricalPullback (a.app ⟨W⟩).toFunctor (b.app ⟨W⟩).toFunctor),
      CategoricalPullback (pL.app ⟨W⟩).toFunctor (pL.app ⟨W⟩).toFunctor :=
    fun {W} c =>
      let w₁ : W.unop ⟶ T := pt (yoneda.obj T) c.fst
      let w₂ : W.unop ⟶ T := pt (yoneda.obj T) c.snd
      have h1 : (⟨⟨w₁⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩) = c.fst :=
        pt_injective rfl
      have h2 : (⟨⟨w₂⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩) = c.snd :=
        pt_injective rfl
      ⟨⟨⟨w₁ ≫ p₁⟩⟩, ⟨⟨w₂ ≫ p₂⟩⟩,
        (a.app ⟨W⟩).toFunctor.mapIso (eqToIso h1) ≪≫ c.iso ≪≫
          (b.app ⟨W⟩).toFunctor.mapIso (eqToIso h2).symm⟩
  have ha_nat : ∀ {W W' : Scheme.{u}ᵒᵖ} (g : W ⟶ W') (w : W.unop ⟶ T),
      (a.naturality g.toLoc).hom.toNatTrans.app ⟨⟨w⟩⟩ =
        (pL.app ⟨W'⟩).toFunctor.map
          (eqToHom (show (⟨⟨(g.unop ≫ w) ≫ p₁⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨W'⟩) = ⟨⟨g.unop ≫ w ≫ p₁⟩⟩ by
            rw [Category.assoc])) ≫
        (pL.naturality g.toLoc).hom.toNatTrans.app ⟨⟨w ≫ p₁⟩⟩ := by
    intro W W' g w
    have hv : (a.naturality g.toLoc).hom.toNatTrans.app ⟨⟨w⟩⟩ =
        (pL.app ⟨W'⟩).toFunctor.map
          (((schemeStackMap p₁).naturality g.toLoc).hom.toNatTrans.app ⟨⟨w⟩⟩) ≫
        (pL.naturality g.toLoc).hom.toNatTrans.app ⟨⟨w ≫ p₁⟩⟩ := by
      change 𝟙 _ ≫ ((pL.app ⟨W'⟩).toFunctor.map
          (((schemeStackMap p₁).naturality g.toLoc).hom.toNatTrans.app ⟨⟨w⟩⟩) ≫
        (𝟙 _ ≫ ((pL.naturality g.toLoc).hom.toNatTrans.app ⟨⟨w ≫ p₁⟩⟩ ≫ 𝟙 _))) = _
      simp only [Category.id_comp]
      exact congrArg (_ ≫ ·) (Category.comp_id _)
    rw [hv]
    congr 1
  have hb_nat : ∀ {W W' : Scheme.{u}ᵒᵖ} (g : W ⟶ W') (w : W.unop ⟶ T),
      (b.naturality g.toLoc).inv.toNatTrans.app ⟨⟨w⟩⟩ =
        (pL.naturality g.toLoc).inv.toNatTrans.app ⟨⟨w ≫ p₂⟩⟩ ≫
        (pL.app ⟨W'⟩).toFunctor.map
          (eqToHom (show (⟨⟨g.unop ≫ w ≫ p₂⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨W'⟩) = ⟨⟨(g.unop ≫ w) ≫ p₂⟩⟩ by
            rw [Category.assoc])) := by
    intro W W' g w
    have hhom : (b.naturality g.toLoc).hom.toNatTrans.app ⟨⟨w⟩⟩ =
        (pL.app ⟨W'⟩).toFunctor.map
          (eqToHom (show (⟨⟨(g.unop ≫ w) ≫ p₂⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨W'⟩) = ⟨⟨g.unop ≫ w ≫ p₂⟩⟩ by
            rw [Category.assoc])) ≫
        (pL.naturality g.toLoc).hom.toNatTrans.app ⟨⟨w ≫ p₂⟩⟩ := by
      have hv : (b.naturality g.toLoc).hom.toNatTrans.app ⟨⟨w⟩⟩ =
          (pL.app ⟨W'⟩).toFunctor.map
            (((schemeStackMap p₂).naturality g.toLoc).hom.toNatTrans.app ⟨⟨w⟩⟩) ≫
          (pL.naturality g.toLoc).hom.toNatTrans.app ⟨⟨w ≫ p₂⟩⟩ := by
        change 𝟙 _ ≫ ((pL.app ⟨W'⟩).toFunctor.map
            (((schemeStackMap p₂).naturality g.toLoc).hom.toNatTrans.app ⟨⟨w⟩⟩) ≫
          (𝟙 _ ≫ ((pL.naturality g.toLoc).hom.toNatTrans.app ⟨⟨w ≫ p₂⟩⟩ ≫ 𝟙 _))) = _
        simp only [Category.id_comp]
        exact congrArg (_ ≫ ·) (Category.comp_id _)
      rw [hv]
      congr 1
    have hIso : (Cat.Hom.toNatIso (b.naturality g.toLoc)).app ⟨⟨w⟩⟩ =
        (pL.app ⟨W'⟩).toFunctor.mapIso
          (eqToIso (show (⟨⟨(g.unop ≫ w) ≫ p₂⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨W'⟩) = ⟨⟨g.unop ≫ w ≫ p₂⟩⟩ by
            rw [Category.assoc])) ≪≫
        (Cat.Hom.toNatIso (pL.naturality g.toLoc)).app ⟨⟨w ≫ p₂⟩⟩ :=
      Iso.ext hhom
    exact congrArg Iso.inv hIso
  -- Forward natural transformation `φ₀ : R_pp.space ⟶ R_ab.space`.
  let φ₀_app : ∀ (W : Scheme.{u}ᵒᵖ), R_pp.space.obj W → R_ab.space.obj W := fun W x =>
    haveI := R_ab.isEquivalence W
    pt R_ab.space ((R_ab.equiv W).objPreimage (toAbObj ((R_pp.equiv W).obj ⟨⟨x⟩⟩)))
  have hφ₀_spec : ∀ (W : Scheme.{u}ᵒᵖ) (x : R_pp.space.obj W),
      Nonempty ((R_ab.equiv W).obj ⟨⟨φ₀_app W x⟩⟩ ≅ toAbObj ((R_pp.equiv W).obj ⟨⟨x⟩⟩)) := by
    intro W x
    have := R_ab.isEquivalence W
    let o := (R_ab.equiv W).objPreimage (toAbObj ((R_pp.equiv W).obj ⟨⟨x⟩⟩))
    have ho : (⟨⟨φ₀_app W x⟩⟩ : (Pseudofunctor.ofPresheaf.{u + 1} R_ab.space).obj ⟨W⟩) = o :=
      pt_injective rfl
    exact ⟨(R_ab.equiv W).mapIso (eqToIso ho) ≪≫ (R_ab.equiv W).objObjPreimageIso _⟩
  let φ₀ : R_pp.space ⟶ R_ab.space :=
    { app := fun W => TypeCat.ofHom (φ₀_app W)
      naturality := fun {W W'} g => by
        rcases W with ⟨W⟩; rcases W' with ⟨W'⟩
        ext x
        apply huniq_ab
        obtain ⟨e₁⟩ := hφ₀_spec (op W') (R_pp.space.map g x)
        obtain ⟨e₂⟩ := hφ₀_spec (op W) x
        have hnat_ab : (R_ab.equiv (op W')).obj ⟨⟨R_ab.space.map g (φ₀_app (op W) x)⟩⟩ ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b g).obj
              ((R_ab.equiv (op W)).obj ⟨⟨φ₀_app (op W) x⟩⟩) :=
          (R_ab.naturality g).app ⟨⟨φ₀_app (op W) x⟩⟩
        have hnat_pp : (R_pp.equiv (op W')).obj ⟨⟨R_pp.space.map g x⟩⟩ ≅
            (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pL pL g).obj
              ((R_pp.equiv (op W)).obj ⟨⟨x⟩⟩) :=
          (R_pp.naturality g).app ⟨⟨x⟩⟩
        have hcomm : Nonempty ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b g).obj
              (toAbObj ((R_pp.equiv (op W)).obj ⟨⟨x⟩⟩)) ≅
            toAbObj ((R_pp.equiv (op W')).obj ⟨⟨R_pp.space.map g x⟩⟩)) := by
          obtain ⟨hpf1, hpf2, hpfw⟩ := categoricalPullback_iso_iff _ _ hnat_pp
          let c := (R_pp.equiv (op W)).obj ⟨⟨x⟩⟩
          let c' := (R_pp.equiv (op W')).obj ⟨⟨R_pp.space.map g x⟩⟩
          let tab := toAbObj c
          let tab' := toAbObj c'
          have hfst_eq : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b g).obj tab).fst = tab'.fst := by
            apply pt_injective
            change g.unop ≫ pullback.lift _ _ _ = pullback.lift _ _ _
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]
              exact (congrArg (pt (yoneda.obj U.left)) hpf1).symm
            · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd]
              exact (congrArg (pt (yoneda.obj U.left)) hpf2).symm
          have hsnd_eq : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b g).obj tab).snd = tab'.snd :=
            hfst_eq
          refine ⟨catPullbackIsoMk (eqToIso hfst_eq) (eqToIso hsnd_eq) ?_⟩
          simp only [TauCeti.Stack.twoFiberProduct.map_obj_iso,
            TauCeti.Stack.twoFiberProduct.mapIso_hom, eqToIso.hom]
          dsimp only [toAbObj]
          rw [ha_nat g, hb_nat g]
          have hc1 : (⟨⟨g.unop ≫ pt (yoneda.obj U.left) c.fst⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) = c'.fst := hpf1.symm
          have hc2 : (⟨⟨g.unop ≫ pt (yoneda.obj U.left) c.snd⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) = c'.snd := hpf2.symm
          have htab_fst : (⟨⟨pt (yoneda.obj T) tab.fst ≫ p₁⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = c.fst := by
            apply pt_injective
            exact toAb_fst c
          have htab_snd : (⟨⟨pt (yoneda.obj T) tab.snd ≫ p₂⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = c.snd := by
            apply pt_injective
            exact toAb_snd c
          have htab'_fst : (⟨⟨pt (yoneda.obj T) tab'.fst ≫ p₁⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) = c'.fst := by
            apply pt_injective
            exact toAb_fst c'
          have htab'_snd : (⟨⟨pt (yoneda.obj T) tab'.snd ≫ p₂⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) = c'.snd := by
            apply pt_injective
            exact toAb_snd c'
          have hassoc1 : (⟨⟨(g.unop ≫ pt (yoneda.obj T) tab.fst) ≫ p₁⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) =
              ⟨⟨g.unop ≫ pt (yoneda.obj T) tab.fst ≫ p₁⟩⟩ := by rw [Category.assoc]
          have hlift1 : (⟨⟨g.unop ≫ pt (yoneda.obj T) tab.fst ≫ p₁⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) =
              ⟨⟨g.unop ≫ pt (yoneda.obj U.left) c.fst⟩⟩ := by
            apply pt_injective
            exact congrArg (g.unop ≫ ·) (toAb_fst c)
          have hlift2 : (⟨⟨g.unop ≫ pt (yoneda.obj U.left) c.snd⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) =
              ⟨⟨g.unop ≫ pt (yoneda.obj T) tab.snd ≫ p₂⟩⟩ := by
            apply pt_injective
            exact (congrArg (g.unop ≫ ·) (toAb_snd c)).symm
          have hassoc2 : (⟨⟨g.unop ≫ pt (yoneda.obj T) tab.snd ≫ p₂⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) =
              ⟨⟨(g.unop ≫ pt (yoneda.obj T) tab.snd) ≫ p₂⟩⟩ := by rw [Category.assoc]
          have hnat1 := ((pL.naturality g.toLoc).hom.toNatTrans).naturality (eqToHom htab_fst)
          have hnat2 := ((pL.naturality g.toLoc).inv.toNatTrans).naturality (eqToHom htab_snd.symm)
          have hnat1' : (pL.naturality g.toLoc).hom.toNatTrans.app ⟨⟨pt (yoneda.obj T) tab.fst ≫ p₁⟩⟩ ≫
              (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map
                ((pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_fst)) =
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hlift1) ≫
              (pL.naturality g.toLoc).hom.toNatTrans.app c.fst := by
            have h := hnat1.symm
            change _ = (pL.app ⟨op W'⟩).toFunctor.map _ ≫ _ at h
            exact h.trans (congrArg (· ≫ _)
              (((pL.app ⟨op W'⟩).toFunctor.map_eq_eqToHom_of_isDiscrete _).trans
                (eqToHom_map (pL.app ⟨op W'⟩).toFunctor hlift1).symm))
          have hnat2' : (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map
                ((pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_snd.symm)) ≫
              (pL.naturality g.toLoc).inv.toNatTrans.app ⟨⟨pt (yoneda.obj T) tab.snd ≫ p₂⟩⟩ =
              (pL.naturality g.toLoc).inv.toNatTrans.app c.snd ≫
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hlift2) := by
            have h := hnat2
            change _ = _ ≫ (pL.app ⟨op W'⟩).toFunctor.map _ at h
            exact h.trans (congrArg (_ ≫ ·)
              (((pL.app ⟨op W'⟩).toFunctor.map_eq_eqToHom_of_isDiscrete _).trans
                (eqToHom_map (pL.app ⟨op W'⟩).toFunctor hlift2).symm))
          have hpfw' : (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc1) ≫ c'.iso.hom =
              (pL.naturality g.toLoc).hom.toNatTrans.app c.fst ≫
                (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫
                (pL.naturality g.toLoc).inv.toNatTrans.app c.snd ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc2) := by
            have h := congrArg (fun k => (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf1.symm) ≫ k ≫
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf2.symm)) hpfw
            simp only [TauCeti.Stack.twoFiberProduct.map_obj_iso,
              TauCeti.Stack.twoFiberProduct.mapIso_hom, Category.assoc] at h
            change (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf1.symm) ≫
                ((pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf1) ≫
                  (pL.naturality g.toLoc).hom.toNatTrans.app c.fst ≫
                  (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫
                  (pL.naturality g.toLoc).inv.toNatTrans.app c.snd) ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf2.symm) =
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf1.symm) ≫
                c'.iso.hom ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf2) ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf2.symm) at h
            have h1 := map_eqToHom_symm_comp (pL.app ⟨op W'⟩).toFunctor hpf1
            have h2 := map_eqToHom_comp_symm (pL.app ⟨op W'⟩).toFunctor hpf2
            have hL_eq : (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf1.symm) ≫
                ((pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf1) ≫
                  (pL.naturality g.toLoc).hom.toNatTrans.app c.fst ≫
                  (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫
                  (pL.naturality g.toLoc).inv.toNatTrans.app c.snd) ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf2.symm) =
                (pL.naturality g.toLoc).hom.toNatTrans.app c.fst ≫
                  (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫
                  (pL.naturality g.toLoc).inv.toNatTrans.app c.snd ≫
                  (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc2) := by
              have hb : ((pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf1.symm) ≫
                  (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf1)) ≫
                  ((pL.naturality g.toLoc).hom.toNatTrans.app c.fst ≫
                    (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫
                    (pL.naturality g.toLoc).inv.toNatTrans.app c.snd) ≫
                  (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf2.symm) =
                  (pL.naturality g.toLoc).hom.toNatTrans.app c.fst ≫
                    (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫
                    (pL.naturality g.toLoc).inv.toNatTrans.app c.snd ≫
                    (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc2) := by
                rw [h1, Category.id_comp]
                exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
              exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).symm.trans hb)
            have hR_eq : (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf1.symm) ≫
                c'.iso.hom ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf2) ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hpf2.symm) =
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc1) ≫ c'.iso.hom := by
              rw [h2, Category.comp_id]; rfl
            exact hR_eq.symm.trans (h.symm.trans hL_eq)
          have hL : (a.app ⟨op W'⟩).toFunctor.map (eqToHom hfst_eq) ≫
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom htab'_fst) =
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc1) ≫
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hlift1) ≫
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc1) := by
            have hmid : (⟨⟨(g.unop ≫ pt (yoneda.obj T) tab.fst) ≫ p₁⟩⟩ :
                (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) = c'.fst :=
              hassoc1.trans (hlift1.trans hc1)
            change (pL.app ⟨op W'⟩).toFunctor.map _ ≫ _ = _
            exact (map_discrete_comp_eq (pL.app ⟨op W'⟩).toFunctor _ _ hmid).trans
              (map_discrete_comp3_eq (pL.app ⟨op W'⟩).toFunctor _ _ _ hmid).symm
          let f_hsnd : (pL.app ⟨op W'⟩).toFunctor.obj
                ⟨⟨(g.unop ≫ pt (yoneda.obj T) tab.snd) ≫ p₂⟩⟩ ⟶
              (b.app ⟨op W'⟩).toFunctor.obj tab'.snd :=
            (b.app ⟨op W'⟩).toFunctor.map (eqToHom hsnd_eq)
          have hR : (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc2) ≫
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom htab'_snd.symm) =
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hlift2) ≫
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc2) ≫ f_hsnd := by
            have hmid : (⟨⟨g.unop ≫ pt (yoneda.obj U.left) c.snd⟩⟩ :
                (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) =
                ⟨⟨pt (yoneda.obj T) tab'.snd ≫ p₂⟩⟩ := hc2.trans htab'_snd.symm
            change _ = _ ≫ _ ≫ (pL.app ⟨op W'⟩).toFunctor.map _
            exact (map_discrete_comp_eq (pL.app ⟨op W'⟩).toFunctor _ _ hmid).trans
              (map_discrete_comp3_eq (pL.app ⟨op W'⟩).toFunctor _ _ _ hmid).symm
          dsimp only [tab, tab', toAbObj]
          have step1 : (a.app ⟨op W'⟩).toFunctor.map (eqToHom hfst_eq) ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom htab'_fst) ≫ c'.iso.hom ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom htab'_snd.symm) =
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc1) ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hlift1) ≫
                ((pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc1) ≫ c'.iso.hom) ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom htab'_snd.symm) :=
            (comp_eq_assoc hL _).trans
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm))))
          have step2 : (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc1) ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hlift1) ≫
                ((pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc1) ≫ c'.iso.hom) ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom htab'_snd.symm) =
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc1) ≫
                ((pL.app ⟨op W'⟩).toFunctor.map (eqToHom hlift1) ≫
                  (pL.naturality g.toLoc).hom.toNatTrans.app c.fst) ≫
                (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫
                (pL.naturality g.toLoc).inv.toNatTrans.app c.snd ≫
                ((pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc2) ≫
                  (pL.app ⟨op W'⟩).toFunctor.map (eqToHom htab'_snd.symm)) := by
            have h2a := congrArg (fun k =>
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc1) ≫
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hlift1) ≫ k ≫
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom htab'_snd.symm)) hpfw'
            exact h2a.trans (congrArg (_ ≫ ·)
              ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))).trans
                (Category.assoc _ _ _).symm))
          have step3 : (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc1) ≫
                ((pL.app ⟨op W'⟩).toFunctor.map (eqToHom hlift1) ≫
                  (pL.naturality g.toLoc).hom.toNatTrans.app c.fst) ≫
                (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫
                (pL.naturality g.toLoc).inv.toNatTrans.app c.snd ≫
                ((pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc2) ≫
                  (pL.app ⟨op W'⟩).toFunctor.map (eqToHom htab'_snd.symm)) =
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc1) ≫
                (pL.naturality g.toLoc).hom.toNatTrans.app ⟨⟨pt (yoneda.obj T) tab.fst ≫ p₁⟩⟩ ≫
                (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map
                  ((pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_fst)) ≫
                (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫
                ((pL.naturality g.toLoc).inv.toNatTrans.app c.snd ≫
                  (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hlift2)) ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc2) ≫ f_hsnd := by
            have h3a := congrArg (fun k =>
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc1) ≫ k ≫
              (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫
              (pL.naturality g.toLoc).inv.toNatTrans.app c.snd ≫
              ((pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc2) ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom htab'_snd.symm))) hnat1'.symm
            have h3b := congrArg (fun k =>
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc1) ≫
              ((pL.naturality g.toLoc).hom.toNatTrans.app ⟨⟨pt (yoneda.obj T) tab.fst ≫ p₁⟩⟩ ≫
                (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map
                  ((pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_fst))) ≫
              (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫
              (pL.naturality g.toLoc).inv.toNatTrans.app c.snd ≫ k) hR
            exact h3a.trans (h3b.trans (congrArg (_ ≫ ·)
              ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
                (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm))))))
          have h4_tail :
              ((pL.naturality g.toLoc).inv.toNatTrans.app c.snd ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hlift2)) ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc2) ≫ f_hsnd =
              (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map
                ((pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_snd.symm)) ≫
              (pL.naturality g.toLoc).inv.toNatTrans.app ⟨⟨pt (yoneda.obj T) tab.snd ≫ p₂⟩⟩ ≫
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc2) ≫ f_hsnd :=
            (congrArg (· ≫ _) hnat2'.symm).trans (Category.assoc _ _ _)
          have step4 := congrArg (fun k =>
            (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc1) ≫
              (pL.naturality g.toLoc).hom.toNatTrans.app ⟨⟨pt (yoneda.obj T) tab.fst ≫ p₁⟩⟩ ≫
              (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map
                ((pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_fst)) ≫
              (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫ k) h4_tail
          have step5 :
              (((pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc1) ≫
                (pL.naturality g.toLoc).hom.toNatTrans.app ⟨⟨pt (yoneda.obj T) tab.fst ≫ p₁⟩⟩) ≫
              (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map
                ((pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_fst) ≫ c.iso.hom ≫
                  (pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_snd.symm)) ≫
              ((pL.naturality g.toLoc).inv.toNatTrans.app ⟨⟨pt (yoneda.obj T) tab.snd ≫ p₂⟩⟩ ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc2))) ≫ f_hsnd =
              (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc1) ≫
                (pL.naturality g.toLoc).hom.toNatTrans.app ⟨⟨pt (yoneda.obj T) tab.fst ≫ p₁⟩⟩ ≫
                (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map
                  ((pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_fst)) ≫
                (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫
                (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map
                  ((pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_snd.symm)) ≫
                (pL.naturality g.toLoc).inv.toNatTrans.app ⟨⟨pt (yoneda.obj T) tab.snd ≫ p₂⟩⟩ ≫
                (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc2) ≫ f_hsnd := by
            have hmc : (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map
                ((pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_fst) ≫ c.iso.hom ≫
                  (pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_snd.symm)) =
                (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map
                  ((pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_fst)) ≫
                (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map c.iso.hom ≫
                (X.X.toSchPseudofunctor.map g.toLoc).toFunctor.map
                  ((pL.app ⟨op W⟩).toFunctor.map (eqToHom htab_snd.symm)) :=
              (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))
            have h5a := congrArg (fun k =>
              (((pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc1) ≫
                (pL.naturality g.toLoc).hom.toNatTrans.app ⟨⟨pt (yoneda.obj T) tab.fst ≫ p₁⟩⟩) ≫
                k ≫
                ((pL.naturality g.toLoc).inv.toNatTrans.app ⟨⟨pt (yoneda.obj T) tab.snd ≫ p₂⟩⟩ ≫
                  (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hassoc2))) ≫ f_hsnd) hmc
            refine h5a.trans ?_
            exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
              (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
                (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
                  (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))))))
          exact step1.trans (step2.trans (step3.trans (step4.trans step5.symm)))
        obtain ⟨hcomm⟩ := hcomm
        exact ⟨e₁ ≪≫ hcomm.symm ≪≫
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} a b g).mapIso e₂.symm ≪≫
          hnat_ab.symm⟩ }
  -- `φ₀` equalizes `R_ab.toSource` and `R_ab.toBase`.
  have hφ₀_eq : φ₀ ≫ R_ab.toSource = φ₀ ≫ R_ab.toBase := by
    ext W x
    obtain ⟨e⟩ := hφ₀_spec W x
    have h1 : R_ab.toSource.app W (φ₀_app W x) = pt (yoneda.obj T) (toAbObj ((R_pp.equiv W).obj ⟨⟨x⟩⟩)).fst :=
      hom_eq (yoneda.obj T) e.hom.fst
    have h2 : R_ab.toBase.app W (φ₀_app W x) = pt (yoneda.obj T) (toAbObj ((R_pp.equiv W).obj ⟨⟨x⟩⟩)).snd :=
      hom_eq (yoneda.obj T) e.hom.snd
    exact h1.trans h2.symm
  let φ : R_pp.space ⟶ R_ab.isomSpace := equalizer.lift φ₀ hφ₀_eq
  -- Backward map `ψ : R_ab.isomSpace ⟶ R_pp.space`.
  let ψ_app : ∀ (W : Scheme.{u}ᵒᵖ), R_ab.isomSpace.obj W → R_pp.space.obj W := fun W z =>
    haveI := R_pp.isEquivalence W
    pt R_pp.space ((R_pp.equiv W).objPreimage (toPpObj ((R_ab.equiv W).obj ⟨⟨m.app W z⟩⟩)))
  have hψ_spec : ∀ (W : Scheme.{u}ᵒᵖ) (z : R_ab.isomSpace.obj W),
      Nonempty ((R_pp.equiv W).obj ⟨⟨ψ_app W z⟩⟩ ≅ toPpObj ((R_ab.equiv W).obj ⟨⟨m.app W z⟩⟩)) := by
    intro W z
    have := R_pp.isEquivalence W
    let o := (R_pp.equiv W).objPreimage (toPpObj ((R_ab.equiv W).obj ⟨⟨m.app W z⟩⟩))
    have ho : (⟨⟨ψ_app W z⟩⟩ : (Pseudofunctor.ofPresheaf.{u + 1} R_pp.space).obj ⟨W⟩) = o :=
      pt_injective rfl
    exact ⟨(R_pp.equiv W).mapIso (eqToIso ho) ≪≫ (R_pp.equiv W).objObjPreimageIso _⟩
  -- The two inverse identities transport a square across the same pair of projections.
  have transport_square (W : Scheme.{u}ᵒᵖ)
      {A B C D E F G H : X.X.toSchPseudofunctor.obj ⟨W⟩}
      {l : A ⟶ B} {v : B ⟶ C} {r : C ⟶ D} {s : D ⟶ E} {i : C ⟶ F} {j : F ⟶ E}
      {k : B ⟶ G} {m : G ⟶ H} {w : H ⟶ E} {n : E ⟶ F} {p : A ⟶ H}
      (hr : r ≫ s = i ≫ j) (hl : l ≫ k ≫ m = p) (hc : n ≫ j = 𝟙 E)
      (hw : v ≫ i = k ≫ m ≫ w ≫ n) : p ≫ w = (l ≫ v ≫ r) ≫ s := by
    rw [← hl, Category.assoc l (v ≫ r) s, Category.assoc v r s, hr,
      ← Category.assoc v i j, hw]
    simp only [Category.assoc, hc, Category.comp_id]
  have hφψ_pt : ∀ (W : Scheme.{u}ᵒᵖ) (x : R_pp.space.obj W), ψ_app W (φ.app W x) = x := by
    intro W x
    apply huniq_pp
    obtain ⟨e1⟩ := hψ_spec W (φ.app W x)
    have hmφ : m.app W (φ.app W x) = φ₀_app W x :=
      congrArg (fun η : R_pp.space ⟶ R_ab.space => η.app W x) (equalizer.lift_ι φ₀ hφ₀_eq)
    obtain ⟨e2⟩ := hφ₀_spec W x
    rw [hmφ] at e1
    have hto : Nonempty (toPpObj ((R_ab.equiv W).obj ⟨⟨φ₀_app W x⟩⟩) ≅
        (R_pp.equiv W).obj ⟨⟨x⟩⟩) := by
      obtain ⟨h1, h2, hw⟩ := categoricalPullback_iso_iff _ _ e2
      let c := (R_pp.equiv W).obj ⟨⟨x⟩⟩
      let cab := (R_ab.equiv W).obj ⟨⟨φ₀_app W x⟩⟩
      have hf : (toPpObj cab).fst = c.fst := by
        apply pt_injective
        change pt (yoneda.obj T) cab.fst ≫ p₁ = pt (yoneda.obj U.left) c.fst
        rw [congrArg (pt (yoneda.obj T)) h1]
        exact toAb_fst c
      have hs : (toPpObj cab).snd = c.snd := by
        apply pt_injective
        change pt (yoneda.obj T) cab.snd ≫ p₂ = pt (yoneda.obj U.left) c.snd
        rw [congrArg (pt (yoneda.obj T)) h2]
        exact toAb_snd c
      refine ⟨catPullbackIsoMk (eqToIso hf) (eqToIso hs) ?_⟩
      have hdis : ∀ {x y : (schemeStack U.left).toSchPseudofunctor.obj ⟨W⟩}
          (h : x = y) (φ : x ⟶ y), φ = eqToHom h := by
        rintro x _ rfl φ; rcases φ with ⟨⟨_⟩⟩; rfl
      have hcf : (⟨⟨pt (yoneda.obj T) cab.fst⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩) = cab.fst :=
        pt_injective rfl
      have hcs : (⟨⟨pt (yoneda.obj T) cab.snd⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩) = cab.snd :=
        pt_injective rfl
      have htf : (⟨⟨pt (yoneda.obj T) (toAbObj c).fst ≫ p₁⟩⟩ :
          (schemeStack U.left).toSchPseudofunctor.obj ⟨W⟩) = c.fst := by
        apply pt_injective
        exact toAb_fst c
      have hts : (⟨⟨pt (yoneda.obj T) (toAbObj c).snd ≫ p₂⟩⟩ :
          (schemeStack U.left).toSchPseudofunctor.obj ⟨W⟩) = c.snd := by
        apply pt_injective
        exact toAb_snd c
      have hw0 : cab.iso.hom ≫ (b.app ⟨W⟩).toFunctor.map (eqToHom h2) =
          (a.app ⟨W⟩).toFunctor.map (eqToHom h1) ≫ (toAbObj c).iso.hom := hw.symm
      change (pL.app ⟨W⟩).toFunctor.map (eqToHom hf) ≫ c.iso.hom =
          ((a.app ⟨W⟩).toFunctor.map (eqToHom hcf) ≫ cab.iso.hom ≫
            (b.app ⟨W⟩).toFunctor.map (eqToHom hcs.symm)) ≫
          (pL.app ⟨W⟩).toFunctor.map (eqToHom hs)
      have hR : (b.app ⟨W⟩).toFunctor.map (eqToHom hcs.symm) ≫
          (pL.app ⟨W⟩).toFunctor.map (eqToHom hs) =
          (b.app ⟨W⟩).toFunctor.map (eqToHom h2) ≫
          (pL.app ⟨W⟩).toFunctor.map (eqToHom hts) := by
        have hmid : ((schemeStackMap p₂).app ⟨W⟩).toFunctor.obj cab.snd = c.snd := by
          rw [← hs]; exact congrArg (((schemeStackMap p₂).app ⟨W⟩).toFunctor.obj) hcs.symm
        change (pL.app ⟨W⟩).toFunctor.map _ ≫ _ = (pL.app ⟨W⟩).toFunctor.map _ ≫ _
        exact (map_discrete_comp_eq (pL.app ⟨W⟩).toFunctor _ _ hmid).trans
          (map_discrete_comp_eq (pL.app ⟨W⟩).toFunctor _ _ hmid).symm
      have hL : (a.app ⟨W⟩).toFunctor.map (eqToHom hcf) ≫
          (a.app ⟨W⟩).toFunctor.map (eqToHom h1) ≫
          (pL.app ⟨W⟩).toFunctor.map (eqToHom htf) =
          (pL.app ⟨W⟩).toFunctor.map (eqToHom hf) := by
        change (pL.app ⟨W⟩).toFunctor.map _ ≫ (pL.app ⟨W⟩).toFunctor.map _ ≫ _ = _
        exact map_discrete_comp3_eq (pL.app ⟨W⟩).toFunctor _ _ _ hf
      have hC := map_eqToHom_symm_comp (pL.app ⟨W⟩).toFunctor hts
      exact transport_square W (w := c.iso.hom) hR hL hC hw0
    obtain ⟨hto⟩ := hto
    exact ⟨e1 ≪≫ hto⟩
  have hψφ_pt : ∀ (W : Scheme.{u}ᵒᵖ) (z : R_ab.isomSpace.obj W), φ.app W (ψ_app W z) = z := by
    intro W z
    have hmono : Function.Injective (m.app W) := by
      have : Mono m := inferInstanceAs (Mono (equalizer.ι R_ab.toSource R_ab.toBase))
      intro z₁ z₂ hz
      have h1 : yonedaEquiv.symm z₁ ≫ m = yonedaEquiv.symm z₂ ≫ m := by
        apply yonedaEquiv.injective
        change m.app W (yonedaEquiv (yonedaEquiv.symm z₁)) = m.app W (yonedaEquiv (yonedaEquiv.symm z₂))
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hz
      have h2 := (cancel_mono m).1 h1
      exact yonedaEquiv.symm.injective h2
    apply hmono
    have hmφ : m.app W (φ.app W (ψ_app W z)) = φ₀_app W (ψ_app W z) :=
      congrArg (fun η : R_pp.space ⟶ R_ab.space => η.app W (ψ_app W z)) (equalizer.lift_ι φ₀ hφ₀_eq)
    rw [hmφ]
    apply huniq_ab
    obtain ⟨e1⟩ := hφ₀_spec W (ψ_app W z)
    obtain ⟨e2⟩ := hψ_spec W z
    have heq_src_base : R_ab.toSource.app W (m.app W z) = R_ab.toBase.app W (m.app W z) :=
      congrArg (fun η : R_ab.isomSpace ⟶ yoneda.obj T => η.app W z) (equalizer.condition _ _)
    have hto : Nonempty (toAbObj ((R_pp.equiv W).obj ⟨⟨ψ_app W z⟩⟩) ≅
        (R_ab.equiv W).obj ⟨⟨m.app W z⟩⟩) := by
      obtain ⟨h1, h2, hw⟩ := categoricalPullback_iso_iff _ _ e2
      let cab := (R_ab.equiv W).obj ⟨⟨m.app W z⟩⟩
      let cpp := (R_pp.equiv W).obj ⟨⟨ψ_app W z⟩⟩
      have hfs_cab : cab.fst = cab.snd := pt_injective heq_src_base
      have hf : (toAbObj cpp).fst = cab.fst := by
        apply pt_injective
        change pullback.lift (pt (yoneda.obj U.left) cpp.fst) (pt (yoneda.obj U.left) cpp.snd) _ =
          pt (yoneda.obj T) cab.fst
        apply pullback.hom_ext
        · rw [pullback.lift_fst]
          exact congrArg (pt (yoneda.obj U.left)) h1
        · rw [pullback.lift_snd]
          exact (congrArg (pt (yoneda.obj U.left)) h2).trans
            (congrArg (· ≫ p₂) (congrArg (pt (yoneda.obj T)) hfs_cab.symm))
      have hs : (toAbObj cpp).snd = cab.snd := hf.trans hfs_cab
      refine ⟨catPullbackIsoMk (eqToIso hf) (eqToIso hs) ?_⟩
      have hdis : ∀ {x y : (schemeStack U.left).toSchPseudofunctor.obj ⟨W⟩}
          (h : x = y) (φ : x ⟶ y), φ = eqToHom h := by
        rintro x _ rfl φ; rcases φ with ⟨⟨_⟩⟩; rfl
      have hcf : (⟨⟨pt (yoneda.obj T) cab.fst⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩) = cab.fst :=
        pt_injective rfl
      have hcs : (⟨⟨pt (yoneda.obj T) cab.snd⟩⟩ : (schemeStack T).toSchPseudofunctor.obj ⟨W⟩) = cab.snd :=
        pt_injective rfl
      have htf : (⟨⟨pt (yoneda.obj T) (toAbObj cpp).fst ≫ p₁⟩⟩ :
          (schemeStack U.left).toSchPseudofunctor.obj ⟨W⟩) = cpp.fst := by
        apply pt_injective
        exact toAb_fst cpp
      have hts : (⟨⟨pt (yoneda.obj T) (toAbObj cpp).snd ≫ p₂⟩⟩ :
          (schemeStack U.left).toSchPseudofunctor.obj ⟨W⟩) = cpp.snd := by
        apply pt_injective
        exact toAb_snd cpp
      have hw0 : cpp.iso.hom ≫ (pL.app ⟨W⟩).toFunctor.map (eqToHom h2) =
          (pL.app ⟨W⟩).toFunctor.map (eqToHom h1) ≫ (toPpObj cab).iso.hom := hw.symm
      change (a.app ⟨W⟩).toFunctor.map (eqToHom hf) ≫ cab.iso.hom =
          ((pL.app ⟨W⟩).toFunctor.map (eqToHom htf) ≫ cpp.iso.hom ≫
            (pL.app ⟨W⟩).toFunctor.map (eqToHom hts.symm)) ≫
          (b.app ⟨W⟩).toFunctor.map (eqToHom hs)
      have hR : (pL.app ⟨W⟩).toFunctor.map (eqToHom hts.symm) ≫
          (b.app ⟨W⟩).toFunctor.map (eqToHom hs) =
          (pL.app ⟨W⟩).toFunctor.map (eqToHom h2) ≫
          (b.app ⟨W⟩).toFunctor.map (eqToHom hcs) := by
        have hmid : cpp.snd = ((schemeStackMap p₂).app ⟨W⟩).toFunctor.obj cab.snd := by
          rw [hts.symm]; exact congrArg (((schemeStackMap p₂).app ⟨W⟩).toFunctor.obj) hs
        change _ ≫ (pL.app ⟨W⟩).toFunctor.map _ = _ ≫ (pL.app ⟨W⟩).toFunctor.map _
        exact (map_discrete_comp_eq (pL.app ⟨W⟩).toFunctor _ _ hmid).trans
          (map_discrete_comp_eq (pL.app ⟨W⟩).toFunctor _ _ hmid).symm
      have hL : (pL.app ⟨W⟩).toFunctor.map (eqToHom htf) ≫
          (pL.app ⟨W⟩).toFunctor.map (eqToHom h1) ≫
          (a.app ⟨W⟩).toFunctor.map (eqToHom hcf) =
          (a.app ⟨W⟩).toFunctor.map (eqToHom hf) := by
        have hmid : ((schemeStackMap p₁).app ⟨W⟩).toFunctor.obj (toAbObj cpp).fst =
            ((schemeStackMap p₁).app ⟨W⟩).toFunctor.obj cab.fst :=
          congrArg (((schemeStackMap p₁).app ⟨W⟩).toFunctor.obj) hf
        change _ ≫ _ ≫ (pL.app ⟨W⟩).toFunctor.map _ = (pL.app ⟨W⟩).toFunctor.map _
        exact (map_discrete_comp3_eq (pL.app ⟨W⟩).toFunctor _ _ _ hmid).trans
          ((eqToHom_map (pL.app ⟨W⟩).toFunctor hmid).trans
            ((pL.app ⟨W⟩).toFunctor.map_eq_eqToHom_of_isDiscrete _).symm)
      have hC := map_eqToHom_symm_comp (b.app ⟨W⟩).toFunctor hcs
      exact transport_square W (w := cab.iso.hom) hR hL hC hw0
    obtain ⟨hto⟩ := hto
    exact ⟨e1 ≪≫ hto⟩
  -- Since `φ.app W` is bijective for every `W`, `φ` is a natural isomorphism!
  have : IsIso φ := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro W
    rw [isIso_iff_bijective]
    exact Function.bijective_iff_has_inverse.2 ⟨ψ_app W, hφψ_pt W, hψφ_pt W⟩
  refine ⟨asIso φ, ?_, ?_⟩
  · ext W x
    have hmφ : m.app W (φ.app W x) = φ₀_app W x :=
      congrArg (fun η : R_pp.space ⟶ R_ab.space => η.app W x) (equalizer.lift_ι φ₀ hφ₀_eq)
    obtain ⟨e⟩ := hφ₀_spec W x
    change R_ab.toBase.app W (m.app W (φ.app W x)) ≫ p₁ = R_pp.toSource.app W x
    rw [hmφ]
    have h1 : R_ab.toBase.app W (φ₀_app W x) = pt (yoneda.obj T) (toAbObj ((R_pp.equiv W).obj ⟨⟨x⟩⟩)).snd :=
      hom_eq (yoneda.obj T) e.hom.snd
    rw [h1]
    exact toAb_fst ((R_pp.equiv W).obj ⟨⟨x⟩⟩)
  · ext W x
    have hmφ : m.app W (φ.app W x) = φ₀_app W x :=
      congrArg (fun η : R_pp.space ⟶ R_ab.space => η.app W x) (equalizer.lift_ι φ₀ hφ₀_eq)
    obtain ⟨e⟩ := hφ₀_spec W x
    change R_ab.toBase.app W (m.app W (φ.app W x)) ≫ p₂ = R_pp.toBase.app W x
    rw [hmφ]
    have h1 : R_ab.toBase.app W (φ₀_app W x) = pt (yoneda.obj T) (toAbObj ((R_pp.equiv W).obj ⟨⟨x⟩⟩)).snd :=
      hom_eq (yoneda.obj T) e.hom.snd
    rw [h1]
    exact toAb_snd ((R_pp.equiv W).obj ⟨⟨x⟩⟩)

/-- Pull back a presheaf property along an isomorphism onto a representable target. -/
private lemma property_of_presheaf_comp_iso {P : MorphismProperty Scheme.{u}}
    {U R : Scheme.{u}} {F : SchemePresheaf.{u}}
    (a : yoneda.obj U ⟶ F) (hP : MorphismProperty.presheaf P a)
    (e : F ≅ yoneda.obj R) (q : U ⟶ R) (hq : yoneda.map q = a ≫ e.hom) :
    P q := by
  have hcomm : 𝟙 (yoneda.obj U) ≫ a = yoneda.map q ≫ e.inv := by
    rw [Category.id_comp, hq, Category.assoc, e.hom_inv_id, Category.comp_id]
  have hpb : IsPullback (𝟙 (yoneda.obj U)) (yoneda.map q) a e.inv := by
    refine IsPullback.of_isLimit
      (PullbackCone.isLimitAux' (PullbackCone.mk (𝟙 (yoneda.obj U)) (yoneda.map q) hcomm) fun c => ?_)
    refine ⟨c.fst, Category.comp_id c.fst, ?_, fun hm _ => (Category.comp_id _).symm.trans hm⟩
    dsimp only [PullbackCone.mk_snd]
    apply (cancel_mono e.inv).1
    rw [Category.assoc, ← hcomm, Category.id_comp]
    exact c.condition
  exact hP.property e.inv (𝟙 (yoneda.obj U)) q hpb

private lemma etaleGroupoidScheme_of_strongTrans {S : Scheme.{u}} (X : StackOver S)
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (U : Over S)
    (pL : (schemeStack U.left).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor)
    (hp_str : ∀ (W : Scheme.{u}) (x : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩),
      X.str ((pL.app ⟨op W⟩).toFunctor.obj x) = pt (yoneda.obj U.left) x ≫ U.hom)
    (hp_et : IsRepresentableWith (HoldsViaSome @Etale) pL) :
    ∃ (R : Over S) (s t : R ⟶ U)
      (comp : pullback s t ⟶ R) (id : U ⟶ R) (inv : R ⟶ R)
      (isoOfR : ∀ {W : Scheme.{u}} (r : W ⟶ R.left),
        (pL.app ⟨op W⟩).toFunctor.obj ⟨⟨r ≫ t.left⟩⟩ ≅
          (pL.app ⟨op W⟩).toFunctor.obj ⟨⟨r ≫ s.left⟩⟩),
      (id ≫ s = 𝟙 U) ∧ (id ≫ t = 𝟙 U) ∧
      (inv ≫ s = t) ∧ (inv ≫ t = s) ∧
      (comp ≫ s = pullback.snd s t ≫ s) ∧ (comp ≫ t = pullback.fst s t ≫ t) ∧
      (∀ (T : Over S) (f : T ⟶ R) (w : (f ≫ t ≫ id) ≫ s = f ≫ t),
        pullback.lift (f ≫ t ≫ id) f w ≫ comp = f) ∧
      (∀ (T : Over S) (f : T ⟶ R) (w : f ≫ s = (f ≫ s ≫ id) ≫ t),
        pullback.lift f (f ≫ s ≫ id) w ≫ comp = f) ∧
      (∀ (T : Over S) (f : T ⟶ R) (w : (f ≫ inv) ≫ s = f ≫ t),
        pullback.lift (f ≫ inv) f w ≫ comp = f ≫ s ≫ id) ∧
      (∀ (T : Over S) (f : T ⟶ R) (w : f ≫ s = (f ≫ inv) ≫ t),
        pullback.lift f (f ≫ inv) w ≫ comp = f ≫ t ≫ id) ∧
      (∀ (T : Over S) (f g h : T ⟶ R)
        (wfg : f ≫ s = g ≫ t) (wgh : g ≫ s = h ≫ t)
        (w₁ : (pullback.lift f g wfg ≫ comp) ≫ s = h ≫ t)
        (w₂ : f ≫ s = (pullback.lift g h wgh ≫ comp) ≫ t),
        pullback.lift (pullback.lift f g wfg ≫ comp) h w₁ ≫ comp =
          pullback.lift f (pullback.lift g h wgh ≫ comp) w₂ ≫ comp) ∧
      Etale s.left ∧ Etale t.left ∧
      IsFinite (pullback.lift t.left s.left (t.w.trans s.w.symm) :
        R.left ⟶ pullback U.hom U.hom) ∧
      (∀ {W' W : Scheme.{u}} (g : W' ⟶ W) (r : W ⟶ R.left),
        (isoOfR (g ≫ r)).hom =
          (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩))
            (Category.assoc g r t.left))) ≫
          (pL.naturality g.op.toLoc).hom.toNatTrans.app ⟨⟨r ≫ t.left⟩⟩ ≫
          (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (isoOfR r).hom ≫
          (pL.naturality g.op.toLoc).inv.toNatTrans.app ⟨⟨r ≫ s.left⟩⟩ ≫
          (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩))
            (Category.assoc g r s.left).symm))) ∧
      (∀ {W : Scheme.{u}} (u₁ u₂ : W ⟶ U.left)
        (e : (pL.app ⟨op W⟩).toFunctor.obj ⟨⟨u₁⟩⟩ ≅
          (pL.app ⟨op W⟩).toFunctor.obj ⟨⟨u₂⟩⟩),
        ∃ r : W ⟶ R.left, ∃ (ht : r ≫ t.left = u₁) (hs : r ≫ s.left = u₂),
          (isoOfR r).hom =
            (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
                (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) ht)) ≫ e.hom ≫
            (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
                (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) hs.symm))) ∧
      (∀ {W : Scheme.{u}} {r₁ r₂ : W ⟶ R.left}
        (ht : r₁ ≫ t.left = r₂ ≫ t.left) (hs : r₁ ≫ s.left = r₂ ≫ s.left),
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
            (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) ht)) ≫ (isoOfR r₂).hom =
          (isoOfR r₁).hom ≫ (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u =>
            (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) hs)) →
        r₁ = r₂) ∧
      (∀ {W : Scheme.{u}} (u : W ⟶ U.left)
        (hidt : id.left ≫ t.left = 𝟙 U.left) (hids : id.left ≫ s.left = 𝟙 U.left),
        (isoOfR (u ≫ id.left)).hom =
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
            (show (u ≫ id.left) ≫ t.left = (u ≫ id.left) ≫ s.left by
              rw [Category.assoc, hidt, Category.comp_id, Category.assoc, hids,
                Category.comp_id])))) ∧
      (∀ {W : Scheme.{u}} (f : W ⟶ R.left)
        (hinvt : inv.left ≫ t.left = s.left) (hinvs : inv.left ≫ s.left = t.left),
        (isoOfR (f ≫ inv.left)).hom =
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
            (show (f ≫ inv.left) ≫ t.left = f ≫ s.left by
              rw [Category.assoc, hinvt]))) ≫
          (isoOfR f).inv ≫
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
            (show f ≫ t.left = (f ≫ inv.left) ≫ s.left by
              rw [Category.assoc, hinvs])))) ∧
      (∀ (T : Over S) (f g : T ⟶ R) (w : f ≫ s = g ≫ t)
        (ht : (pullback.lift f g w ≫ comp).left ≫ t.left = f.left ≫ t.left)
        (hs : (pullback.lift f g w ≫ comp).left ≫ s.left = g.left ≫ s.left),
        (isoOfR ((pullback.lift f g w ≫ comp).left)).hom =
          (pL.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun v : T.left ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T.left⟩)) ht)) ≫
          (isoOfR f.left).hom ≫
          (pL.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun v : T.left ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T.left⟩))
            (congrArg Over.Hom.left w))) ≫
          (isoOfR g.left).hom ≫
          (pL.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun v : T.left ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T.left⟩)) hs.symm))) := by
  classical
  have : ∀ (V : Scheme.{u}ᵒᵖ), IsDiscrete ((schemeStack U.left).toSchPseudofunctor.obj ⟨V⟩) :=
    fun _ => isDiscrete_ulift _
  -- Step 1: Represent `U ×_X U` by a scheme `R_sch` finite over `T = U ×_S U`.
  let T : Scheme.{u} := pullback U.hom U.hom
  let p₁ : T ⟶ U.left := pullback.fst U.hom U.hom
  let p₂ : T ⟶ U.left := pullback.snd U.hom U.hom
  let a : (schemeStack T).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor :=
    (schemeStackMap p₁).vcomp pL
  let b : (schemeStack T).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor :=
    (schemeStackMap p₂).vcomp pL
  have hstr_ab : X.str ((a.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
      X.str ((b.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
    have ha : X.str ((a.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) = p₁ ≫ U.hom := by
      have h := hp_str T ⟨⟨𝟙 T ≫ p₁⟩⟩
      rw [Category.id_comp] at h; exact h
    have hb : X.str ((b.app (.mk (op T))).toFunctor.obj ⟨⟨𝟙 T⟩⟩) = p₂ ≫ U.hom := by
      have h := hp_str T ⟨⟨𝟙 T ≫ p₂⟩⟩
      rw [Category.id_comp] at h; exact h
    rw [ha, hb]; exact pullback.condition
  obtain ⟨R_ab, -⟩ := (hDM.isAlgebraicStack.diagonal T a).2.2 T b
  obtain ⟨R_sch, f_ts, isoR, hf_fin, hisoR⟩ :=
    finite_isomSpace_of_separated_dm X hDM hSep T a b hstr_ab R_ab
  obtain ⟨R_pp, π_pp, hEt_pp⟩ := hp_et.2.2 U.left pL
  obtain ⟨e_pp, he_src, he_base⟩ := spaceRep_pp_iso_isomSpace X U pL hp_str R_pp R_ab
  let isoR_pp : yoneda.obj R_sch ≅ R_pp.space := isoR ≪≫ e_pp.symm
  let R : Over S := Over.mk (f_ts ≫ p₁ ≫ U.hom)
  let t : R ⟶ U := Over.homMk (f_ts ≫ p₁) rfl
  let s : R ⟶ U := Over.homMk (f_ts ≫ p₂) (by
    change (f_ts ≫ p₂) ≫ U.hom = f_ts ≫ p₁ ≫ U.hom
    rw [Category.assoc, pullback.condition])
  have hiso_t : isoR_pp.hom ≫ R_pp.toSource = yoneda.map t.left := by
    change (isoR.hom ≫ e_pp.inv) ≫ R_pp.toSource = yoneda.map (f_ts ≫ p₁)
    rw [Category.assoc, ← he_src, Iso.inv_hom_id_assoc, ← Category.assoc, hisoR, Functor.map_comp]
  have hiso_s : isoR_pp.hom ≫ R_pp.toBase = yoneda.map s.left := by
    change (isoR.hom ≫ e_pp.inv) ≫ R_pp.toBase = yoneda.map (f_ts ≫ p₂)
    rw [Category.assoc, ← he_base, Iso.inv_hom_id_assoc, ← Category.assoc, hisoR, Functor.map_comp]
  -- Step 2: Exact bijection between `r : W ⟶ R.left` and `(u₁, u₂, e : p(u₁) ≅ p(u₂))`, natural in `W`.
  let rIso : ∀ {W : Scheme.{u}} (r : W ⟶ R.left),
      (pL.app ⟨op W⟩).toFunctor.obj ⟨⟨r ≫ t.left⟩⟩ ≅ (pL.app ⟨op W⟩).toFunctor.obj ⟨⟨r ≫ s.left⟩⟩ :=
    fun {W} r =>
      let c := (R_pp.equiv (op W)).obj ⟨⟨isoR_pp.hom.app (op W) r⟩⟩
      have h1 : (⟨⟨r ≫ t.left⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = c.fst := by
        apply pt_injective
        have h := congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left => η.app (op W) r) hiso_t
        exact h.symm
      have h2 : (⟨⟨r ≫ s.left⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = c.snd := by
        apply pt_injective
        have h := congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left => η.app (op W) r) hiso_s
        exact h.symm
      (pL.app ⟨op W⟩).toFunctor.mapIso (eqToIso h1) ≪≫ c.iso ≪≫
        (pL.app ⟨op W⟩).toFunctor.mapIso (eqToIso h2).symm
  -- Injectivity of `r ↦ (r ≫ t.left, r ≫ s.left, rIso r)`.
  have hr_ext : ∀ {W : Scheme.{u}} {r₁ r₂ : W ⟶ R.left}
      (ht : r₁ ≫ t.left = r₂ ≫ t.left) (hs : r₁ ≫ s.left = r₂ ≫ s.left),
      (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
          (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) ht)) ≫ (rIso r₂).hom =
        (rIso r₁).hom ≫ (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
          (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) hs)) →
      r₁ = r₂ := by
    intro W r₁ r₂ ht hs hiso
    have hinj : Function.Injective (isoR_pp.hom.app (op W)) :=
      (isIso_iff_bijective (isoR_pp.hom.app (op W))).1 inferInstance |>.1
    apply hinj
    have := R_pp.isEquivalence (op W)
    let c₁ := (R_pp.equiv (op W)).obj ⟨⟨isoR_pp.hom.app (op W) r₁⟩⟩
    let c₂ := (R_pp.equiv (op W)).obj ⟨⟨isoR_pp.hom.app (op W) r₂⟩⟩
    have hf1 : (⟨⟨r₁ ≫ t.left⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = c₁.fst := by
      apply pt_injective
      exact (congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left => η.app (op W) r₁) hiso_t).symm
    have hs1 : (⟨⟨r₁ ≫ s.left⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = c₁.snd := by
      apply pt_injective
      exact (congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left => η.app (op W) r₁) hiso_s).symm
    have hf2 : (⟨⟨r₂ ≫ t.left⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = c₂.fst := by
      apply pt_injective
      exact (congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left => η.app (op W) r₂) hiso_t).symm
    have hs2 : (⟨⟨r₂ ≫ s.left⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = c₂.snd := by
      apply pt_injective
      exact (congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left => η.app (op W) r₂) hiso_s).symm
    have hc_fst : c₁.fst = c₂.fst :=
      hf1.symm.trans ((congrArg (fun u : W ⟶ U.left =>
        (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) ht).trans hf2)
    have hc_snd : c₁.snd = c₂.snd :=
      hs1.symm.trans ((congrArg (fun u : W ⟶ U.left =>
        (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) hs).trans hs2)
    have he : c₁ ≅ c₂ := by
      refine catPullbackIsoMk (eqToIso hc_fst) (eqToIso hc_snd) ?_
      have h := congrArg (fun k => (pL.app ⟨op W⟩).toFunctor.map (eqToHom hf1.symm) ≫ k ≫
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom hs2)) hiso
      change (pL.app ⟨op W⟩).toFunctor.map (eqToHom hf1.symm) ≫
          ((pL.app ⟨op W⟩).toFunctor.map (eqToHom _) ≫
            ((pL.app ⟨op W⟩).toFunctor.map (eqToHom hf2) ≫ c₂.iso.hom ≫
              (pL.app ⟨op W⟩).toFunctor.map (eqToHom hs2.symm))) ≫
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom hs2) =
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom hf1.symm) ≫
          (((pL.app ⟨op W⟩).toFunctor.map (eqToHom hf1) ≫ c₁.iso.hom ≫
              (pL.app ⟨op W⟩).toFunctor.map (eqToHom hs1.symm)) ≫
            (pL.app ⟨op W⟩).toFunctor.map (eqToHom _)) ≫
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom hs2) at h
      simp only [Category.assoc] at h
      have hL : (pL.app ⟨op W⟩).toFunctor.map (eqToHom hf1.symm) ≫
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u : W ⟶ U.left =>
            (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) ht)) ≫
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom hf2) =
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom hc_fst) :=
        map_discrete_comp3_eq (pL.app ⟨op W⟩).toFunctor _ _ _ hc_fst
      have hR1 := map_eqToHom_symm_comp (pL.app ⟨op W⟩).toFunctor hf1
      have hR2 : (pL.app ⟨op W⟩).toFunctor.map (eqToHom hs1.symm) ≫
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u : W ⟶ U.left =>
            (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) hs)) ≫
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom hs2) =
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom hc_snd) :=
        map_discrete_comp3_eq (pL.app ⟨op W⟩).toFunctor _ _ _ hc_snd
      have hL2 := map_eqToHom_symm_comp (pL.app ⟨op W⟩).toFunctor hs2
      rw [hL2, Category.comp_id, ← Category.assoc _ ((pL.app ⟨op W⟩).toFunctor.map (eqToHom hf2)),
        ← Category.assoc ((pL.app ⟨op W⟩).toFunctor.map (eqToHom hf1.symm)), hL] at h
      rw [← Category.assoc ((pL.app ⟨op W⟩).toFunctor.map (eqToHom hf1.symm)), hR1,
        Category.id_comp, hR2] at h
      exact h
    exact hom_eq R_pp.space ((R_pp.equiv (op W)).preimage he.hom)
  -- Surjectivity: given `(u₁, u₂, e)`, produce `r : W ⟶ R.left` with `r ≫ t = u₁`, `r ≫ s = u₂`, `rIso r = e`.
  have hr_exists : ∀ {W : Scheme.{u}} (u₁ u₂ : W ⟶ U.left)
      (e : (pL.app ⟨op W⟩).toFunctor.obj ⟨⟨u₁⟩⟩ ≅ (pL.app ⟨op W⟩).toFunctor.obj ⟨⟨u₂⟩⟩),
      ∃ r : W ⟶ R.left, ∃ (ht : r ≫ t.left = u₁) (hs : r ≫ s.left = u₂),
        (rIso r).hom =
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) ht)) ≫ e.hom ≫
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) hs.symm)) := by
    intro W u₁ u₂ e
    have := R_pp.isEquivalence (op W)
    let c₀ : CategoricalPullback (pL.app ⟨op W⟩).toFunctor (pL.app ⟨op W⟩).toFunctor :=
      ⟨⟨⟨u₁⟩⟩, ⟨⟨u₂⟩⟩, e⟩
    let o := (R_pp.equiv (op W)).objPreimage c₀
    let x : R_pp.space.obj (op W) := pt R_pp.space o
    let r : W ⟶ R.left := isoR_pp.inv.app (op W) x
    have hx_eq : isoR_pp.hom.app (op W) r = x :=
      congrArg (fun η : R_pp.space ⟶ R_pp.space => η.app (op W) x) isoR_pp.inv_hom_id
    have ho : (⟨⟨isoR_pp.hom.app (op W) r⟩⟩ :
        (Pseudofunctor.ofPresheaf.{u + 1} R_pp.space).obj ⟨op W⟩) = o := by
      rw [hx_eq]; rcases o with ⟨⟨_⟩⟩; rfl
    have he_c : (R_pp.equiv (op W)).obj ⟨⟨isoR_pp.hom.app (op W) r⟩⟩ ≅ c₀ :=
      (R_pp.equiv (op W)).mapIso (eqToIso ho) ≪≫ (R_pp.equiv (op W)).objObjPreimageIso c₀
    obtain ⟨h1, h2, hw⟩ := categoricalPullback_iso_iff _ _ he_c
    have ht : r ≫ t.left = u₁ := by
      have h := congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left => η.app (op W) r) hiso_t
      exact h.symm.trans (congrArg (pt (yoneda.obj U.left)) h1)
    have hs : r ≫ s.left = u₂ := by
      have h := congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left => η.app (op W) r) hiso_s
      exact h.symm.trans (congrArg (pt (yoneda.obj U.left)) h2)
    refine ⟨r, ht, hs, ?_⟩
    simp only [rIso, Iso.trans_hom]
    have hr_fst : (⟨⟨r ≫ t.left⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) =
        ((R_pp.equiv (op W)).obj ⟨⟨isoR_pp.hom.app (op W) r⟩⟩).fst := by
      apply pt_injective
      exact (congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left => η.app (op W) r) hiso_t).symm
    have hstep := congrArg (fun k =>
      (pL.app ⟨op W⟩).toFunctor.map (eqToHom hr_fst) ≫
      k ≫
      (pL.app ⟨op W⟩).toFunctor.map (eqToHom (by
        exact (congrArg (fun u => (⟨⟨u⟩⟩ :
          (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) hs.symm)))) hw
    simp only [c₀, Category.assoc] at hstep
    have hL : (pL.app ⟨op W⟩).toFunctor.map (eqToHom hr_fst) ≫
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom h1) =
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
          (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) ht)) :=
      map_discrete_comp_eq (pL.app ⟨op W⟩).toFunctor _ _ _
    have hR : (pL.app ⟨op W⟩).toFunctor.map (eqToHom h2) ≫
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
          (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) hs.symm)) =
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (by
          apply pt_injective
          exact congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left => η.app (op W) r) hiso_s)) :=
      map_discrete_comp_eq (pL.app ⟨op W⟩).toFunctor _ _ _
    rw [← Category.assoc, hL] at hstep
    rw [hR] at hstep
    exact hstep.symm
  -- Pullback formula for `rIso (g ≫ r)`.
  have hr_pull : ∀ {W' W : Scheme.{u}} (g : W' ⟶ W) (r : W ⟶ R.left),
      (rIso (g ≫ r)).hom =
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
            (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩)) (Category.assoc g r t.left))) ≫
        (pL.naturality g.op.toLoc).hom.toNatTrans.app ⟨⟨r ≫ t.left⟩⟩ ≫
        (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (rIso r).hom ≫
        (pL.naturality g.op.toLoc).inv.toNatTrans.app ⟨⟨r ≫ s.left⟩⟩ ≫
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
            (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩)) (Category.assoc g r s.left).symm)) := by
    intro W' W g r
    have hnat_iso : isoR_pp.hom.app (op W') (g ≫ r) = R_pp.space.map g.op (isoR_pp.hom.app (op W) r) :=
      congrArg (fun φ => φ r) (isoR_pp.hom.naturality g.op)
    have hnat_pp := (R_pp.naturality g.op).app ⟨⟨isoR_pp.hom.app (op W) r⟩⟩
    have hnat_pp' : (R_pp.equiv (op W')).obj ⟨⟨isoR_pp.hom.app (op W') (g ≫ r)⟩⟩ ≅
        (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pL pL g.op).obj
          ((R_pp.equiv (op W)).obj ⟨⟨isoR_pp.hom.app (op W) r⟩⟩) :=
      (R_pp.equiv (op W')).mapIso (eqToIso (congrArg (fun x =>
        (⟨⟨x⟩⟩ : (Pseudofunctor.ofPresheaf.{u + 1} R_pp.space).obj ⟨op W'⟩)) hnat_iso)) ≪≫ hnat_pp
    obtain ⟨h1, h2, hw⟩ := categoricalPullback_iso_iff _ _ hnat_pp'
    let c := (R_pp.equiv (op W)).obj ⟨⟨isoR_pp.hom.app (op W) r⟩⟩
    let c' := (R_pp.equiv (op W')).obj ⟨⟨isoR_pp.hom.app (op W') (g ≫ r)⟩⟩
    have hct : (⟨⟨r ≫ t.left⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = c.fst := by
      apply pt_injective
      exact (congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left => η.app (op W) r) hiso_t).symm
    have hcs : (⟨⟨r ≫ s.left⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = c.snd := by
      apply pt_injective
      exact (congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left => η.app (op W) r) hiso_s).symm
    have hnat1 := ((pL.naturality g.op.toLoc).hom.toNatTrans).naturality (eqToHom hct)
    have hnat2 := ((pL.naturality g.op.toLoc).inv.toNatTrans).naturality (eqToHom hcs.symm)
    dsimp only [rIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv,
      eqToIso.hom, eqToIso.inv] at hnat1 hnat2 hw ⊢
    simp only [Functor.map_comp, Category.assoc] at hnat1 hnat2 hw ⊢
    -- Eliminate `c'.iso.hom` using `hw` and push `eqToHom` through `pL.naturality`.
    have hstep := congrArg (fun k =>
      (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (show (⟨⟨(g ≫ r) ≫ t.left⟩⟩ :
          (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) = c'.fst by
        apply pt_injective
        exact (congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left =>
          η.app (op W') (g ≫ r)) hiso_t).symm)) ≫
      k ≫
      (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (show
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pL pL g.op).obj c).snd =
          ⟨⟨(g ≫ r) ≫ s.left⟩⟩ by
        apply pt_injective
        have h := congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left =>
          η.app (op W') (g ≫ r)) hiso_s
        have h' := congrArg (pt (yoneda.obj U.left)) h2
        exact h'.symm.trans h))) hw.symm
    simp only [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso,
      Iso.trans_hom, Iso.symm_hom, Cat.Hom.toNatIso, Functor.mapIso_hom, Category.assoc] at hstep
    have hnat1' : (pL.naturality g.op.toLoc).hom.toNatTrans.app ⟨⟨r ≫ t.left⟩⟩ ≫
        (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((pL.app ⟨op W⟩).toFunctor.map (eqToHom hct)) =
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (by
          apply pt_injective
          change g ≫ r ≫ t.left = g ≫ pt (yoneda.obj U.left) c.fst
          rw [← congrArg (pt (yoneda.obj U.left)) hct]; rfl)) ≫
        (pL.naturality g.op.toLoc).hom.toNatTrans.app c.fst := by
      have h := hnat1.symm
      change _ = (pL.app ⟨op W'⟩).toFunctor.map _ ≫ _ at h
      exact h.trans (congrArg (· ≫ _)
        (((pL.app ⟨op W'⟩).toFunctor.map_eq_eqToHom_of_isDiscrete _).trans
          (eqToHom_map (pL.app ⟨op W'⟩).toFunctor _).symm))
    have hnat2' : (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map
          ((pL.app ⟨op W⟩).toFunctor.map (eqToHom hcs.symm)) ≫
        (pL.naturality g.op.toLoc).inv.toNatTrans.app ⟨⟨r ≫ s.left⟩⟩ =
        (pL.naturality g.op.toLoc).inv.toNatTrans.app c.snd ≫
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (by
          apply pt_injective
          change g ≫ pt (yoneda.obj U.left) c.snd = g ≫ r ≫ s.left
          rw [← congrArg (pt (yoneda.obj U.left)) hcs]; rfl)) := by
      have h := hnat2
      change _ = _ ≫ (pL.app ⟨op W'⟩).toFunctor.map _ at h
      exact h.trans (congrArg (_ ≫ ·)
        (((pL.app ⟨op W'⟩).toFunctor.map_eq_eqToHom_of_isDiscrete _).trans
          (eqToHom_map (pL.app ⟨op W'⟩).toFunctor _).symm))
    have hL1 : (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (congrArg (fun u : W' ⟶ U.left =>
            (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩)) (Category.assoc g r t.left))) ≫
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (by
          apply pt_injective
          change g ≫ r ≫ t.left = g ≫ pt (yoneda.obj U.left) c.fst
          rw [← congrArg (pt (yoneda.obj U.left)) hct]; rfl)) =
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (show (⟨⟨(g ≫ r) ≫ t.left⟩⟩ :
            (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) = c'.fst by
          apply pt_injective
          exact (congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left =>
            η.app (op W') (g ≫ r)) hiso_t).symm)) ≫
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom h1) := by
      have hmid : (⟨⟨(g ≫ r) ≫ t.left⟩⟩ :
          (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) =
          ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pL pL g.op).obj c).fst := by
        apply pt_injective
        change (g ≫ r) ≫ t.left = g ≫ pt (yoneda.obj U.left) c.fst
        rw [Category.assoc, ← congrArg (pt (yoneda.obj U.left)) hct]; rfl
      exact (map_discrete_comp_eq (pL.app ⟨op W'⟩).toFunctor _ _ hmid).trans
        (map_discrete_comp_eq (pL.app ⟨op W'⟩).toFunctor _ _ hmid).symm
    have hR1 : (pL.app ⟨op W'⟩).toFunctor.map (eqToHom h2) ≫
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (show
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pL pL g.op).obj c).snd =
            ⟨⟨(g ≫ r) ≫ s.left⟩⟩ by
          apply pt_injective
          have h := congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left =>
            η.app (op W') (g ≫ r)) hiso_s
          have h' := congrArg (pt (yoneda.obj U.left)) h2
          exact h'.symm.trans h)) =
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (by
          apply pt_injective
          exact congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left =>
            η.app (op W') (g ≫ r)) hiso_s)) :=
      map_discrete_comp_eq (pL.app ⟨op W'⟩).toFunctor _ _ _
    have hR2 : (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (by
          apply pt_injective
          change g ≫ pt (yoneda.obj U.left) c.snd = g ≫ r ≫ s.left
          rw [← congrArg (pt (yoneda.obj U.left)) hcs]; rfl)) ≫
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (congrArg (fun u : W' ⟶ U.left =>
            (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩)) (Category.assoc g r s.left).symm)) =
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (show
            ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pL pL g.op).obj c).snd =
            ⟨⟨(g ≫ r) ≫ s.left⟩⟩ by
          apply pt_injective
          have h := congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left =>
            η.app (op W') (g ≫ r)) hiso_s
          have h' := congrArg (pt (yoneda.obj U.left)) h2
          exact h'.symm.trans h)) :=
      map_discrete_comp_eq (pL.app ⟨op W'⟩).toFunctor _ _ _
    have hc'_fst : (⟨⟨(g ≫ r) ≫ t.left⟩⟩ :
        (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) = c'.fst := by
      apply pt_injective
      exact (congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left =>
        η.app (op W') (g ≫ r)) hiso_t).symm
    have hc'_snd : c'.snd = (⟨⟨(g ≫ r) ≫ s.left⟩⟩ :
        (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) := by
      apply pt_injective
      exact congrArg (fun η : yoneda.obj R.left ⟶ yoneda.obj U.left =>
        η.app (op W') (g ≫ r)) hiso_s
    have hcm_snd : ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} pL pL g.op).obj c).snd =
        (⟨⟨(g ≫ r) ≫ s.left⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩) :=
      h2.symm.trans hc'_snd
    have hstep' : (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc'_fst) ≫ c'.iso.hom ≫
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc'_snd) =
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc'_fst) ≫
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom h1) ≫
        (pL.naturality g.op.toLoc).hom.toNatTrans.app c.fst ≫
        (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map c.iso.hom ≫
        (pL.naturality g.op.toLoc).inv.toNatTrans.app c.snd ≫
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hcm_snd) := by
      change (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc'_fst) ≫ c'.iso.hom ≫
          (pL.app ⟨op W'⟩).toFunctor.map (eqToHom h2) ≫
          (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hcm_snd) =
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc'_fst) ≫
          ((pL.app ⟨op W'⟩).toFunctor.map (eqToHom h1) ≫
            (pL.naturality g.op.toLoc).hom.toNatTrans.app c.fst ≫
            (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map c.iso.hom ≫
            (pL.naturality g.op.toLoc).inv.toNatTrans.app c.snd) ≫
          (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hcm_snd) at hstep
      have hL_s := congrArg (fun k =>
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc'_fst) ≫ c'.iso.hom ≫ k) hR1
      exact hL_s.symm.trans (hstep.trans (congrArg (_ ≫ ·)
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))))
    have hstep_rhs :
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (congrArg (fun u : W' ⟶ U.left =>
            (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩)) (Category.assoc g r t.left))) ≫
        (pL.naturality g.op.toLoc).hom.toNatTrans.app ⟨⟨r ≫ t.left⟩⟩ ≫
        (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map ((pL.app ⟨op W⟩).toFunctor.map (eqToHom hct)) ≫
        (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map c.iso.hom ≫
        (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map ((pL.app ⟨op W⟩).toFunctor.map (eqToHom hcs.symm)) ≫
        (pL.naturality g.op.toLoc).inv.toNatTrans.app ⟨⟨r ≫ s.left⟩⟩ ≫
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom (congrArg (fun u : W' ⟶ U.left =>
            (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩)) (Category.assoc g r s.left).symm)) =
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hc'_fst) ≫
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom h1) ≫
        (pL.naturality g.op.toLoc).hom.toNatTrans.app c.fst ≫
        (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map c.iso.hom ≫
        (pL.naturality g.op.toLoc).inv.toNatTrans.app c.snd ≫
        (pL.app ⟨op W'⟩).toFunctor.map (eqToHom hcm_snd) := by
      refine (congrArg (_ ≫ ·) (comp_eq_assoc hnat1' _)).trans ?_
      simp only [Category.assoc]
      refine (congrArg (fun k => _ ≫ _ ≫ _ ≫ _ ≫ k) (comp_eq_assoc hnat2' _)).trans ?_
      simp only [Category.assoc]
      exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hL1).trans
        (Category.assoc _ _ _))).trans (congrArg (fun k => _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ k) hR2)
    exact hstep'.trans hstep_rhs.symm
  -- Step 3: Construct `id : U ⟶ R`, `inv : R ⟶ R`, `comp : pullback s t ⟶ R` and verify all 11 axioms.
  obtain ⟨id_sch, hid_t, hid_s, hid_iso⟩ := hr_exists (𝟙 U.left) (𝟙 U.left) (Iso.refl _)
  let id_m : U ⟶ R := Over.homMk id_sch (by
    rw [show R.hom = t.left ≫ U.hom from t.w.symm, ← Category.assoc, hid_t, Category.id_comp])
  have h_src_id : id_m ≫ s = 𝟙 U := Over.OverMorphism.ext hid_s
  have h_tgt_id : id_m ≫ t = 𝟙 U := Over.OverMorphism.ext hid_t
  obtain ⟨inv_sch, hinv_t, hinv_s, hinv_iso⟩ := hr_exists s.left t.left
    ((pL.app ⟨op R.left⟩).toFunctor.mapIso (eqToIso (by simp; rfl)) ≪≫
      (rIso (𝟙 R.left)).symm ≪≫
      (pL.app ⟨op R.left⟩).toFunctor.mapIso (eqToIso (by simp; rfl)))
  let inv_m : R ⟶ R := Over.homMk inv_sch (by
    change inv_sch ≫ t.left ≫ U.hom = R.hom
    rw [← Category.assoc, hinv_t, s.w])
  have h_src_inv : inv_m ≫ s = t := Over.OverMorphism.ext hinv_s
  have h_tgt_inv : inv_m ≫ t = s := Over.OverMorphism.ext hinv_t
  let P_st : Over S := pullback s t
  let q₁ : P_st ⟶ R := pullback.fst s t
  let q₂ : P_st ⟶ R := pullback.snd s t
  have hq_cond : q₁.left ≫ s.left = q₂.left ≫ t.left := congrArg Over.Hom.left pullback.condition
  obtain ⟨comp_sch, hcomp_t, hcomp_s, hcomp_iso⟩ :=
    hr_exists (q₁.left ≫ t.left) (q₂.left ≫ s.left)
      (rIso q₁.left ≪≫ (pL.app ⟨op P_st.left⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun u : P_st.left ⟶ U.left =>
          (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op P_st.left⟩)) hq_cond)) ≪≫
        rIso q₂.left)
  let comp_m : P_st ⟶ R := Over.homMk comp_sch (by
    rw [show R.hom = t.left ≫ U.hom from t.w.symm, ← Category.assoc, hcomp_t,
      Category.assoc, t.w, q₁.w])
  have h_src_comp : comp_m ≫ s = q₂ ≫ s := Over.OverMorphism.ext hcomp_s
  have h_tgt_comp : comp_m ≫ t = q₁ ≫ t := Over.OverMorphism.ext hcomp_t
  have hid_t' : id_m.left ≫ t.left = 𝟙 U.left := hid_t
  have hid_s' : id_m.left ≫ s.left = 𝟙 U.left := hid_s
  have hinv_t' : inv_m.left ≫ t.left = s.left := hinv_t
  have hinv_s' : inv_m.left ≫ s.left = t.left := hinv_s
  have hcomp_t' : comp_m.left ≫ t.left = q₁.left ≫ t.left := hcomp_t
  have hcomp_s' : comp_m.left ≫ s.left = q₂.left ≫ s.left := hcomp_s
  have hid_iso' : (rIso id_m.left).hom =
      (pL.app ⟨op U.left⟩).toFunctor.map (eqToHom (congrArg (fun u : U.left ⟶ U.left =>
        (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op U.left⟩)) hid_t')) ≫
      (Iso.refl _).hom ≫
      (pL.app ⟨op U.left⟩).toFunctor.map (eqToHom (congrArg (fun u : U.left ⟶ U.left =>
        (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op U.left⟩)) hid_s'.symm)) := hid_iso
  have hinv_iso' : (rIso inv_m.left).hom =
      (pL.app ⟨op R.left⟩).toFunctor.map (eqToHom (congrArg (fun u : R.left ⟶ U.left =>
        (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩)) hinv_t')) ≫
      ((pL.app ⟨op R.left⟩).toFunctor.mapIso (eqToIso (by simp; rfl)) ≪≫
        (rIso (𝟙 R.left)).symm ≪≫
        (pL.app ⟨op R.left⟩).toFunctor.mapIso (eqToIso (by simp; rfl))).hom ≫
      (pL.app ⟨op R.left⟩).toFunctor.map (eqToHom (congrArg (fun u : R.left ⟶ U.left =>
        (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩)) hinv_s'.symm)) := hinv_iso
  have hcomp_iso' : (rIso comp_m.left).hom =
      (pL.app ⟨op P_st.left⟩).toFunctor.map (eqToHom (congrArg (fun u : P_st.left ⟶ U.left =>
        (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op P_st.left⟩)) hcomp_t')) ≫
      (rIso q₁.left ≪≫ (pL.app ⟨op P_st.left⟩).toFunctor.mapIso
        (eqToIso (congrArg (fun u : P_st.left ⟶ U.left =>
          (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op P_st.left⟩)) hq_cond)) ≪≫
        rIso q₂.left).hom ≫
      (pL.app ⟨op P_st.left⟩).toFunctor.map (eqToHom (congrArg (fun u : P_st.left ⟶ U.left =>
        (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op P_st.left⟩)) hcomp_s'.symm)) := hcomp_iso
  -- Derived `rIso` formulas for congruence, `u ≫ id_m.left`, `f ≫ inv_m.left`, `lift f g ≫ comp_m.left`.
  have hrIso_congr : ∀ {W : Scheme.{u}} {r₁ r₂ : W ⟶ R.left} (h : r₁ = r₂),
      (rIso r₁).hom =
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
          (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) (congrArg (· ≫ t.left) h))) ≫
        (rIso r₂).hom ≫
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
          (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) (congrArg (· ≫ s.left) h.symm))) := by
    rintro W r _ rfl
    exact (Category.id_comp _).symm.trans
      ((congrArg (· ≫ _) (map_discrete_endo (pL.app ⟨op W⟩).toFunctor _).symm).trans
        (congrArg (_ ≫ ·) ((Category.comp_id _).symm.trans
          (congrArg (_ ≫ ·) (map_discrete_endo (pL.app ⟨op W⟩).toFunctor _).symm))))
  have hrIso_id : ∀ {W : Scheme.{u}} (u : W ⟶ U.left),
      (rIso (u ≫ id_m.left)).hom =
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
          (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
          (by rw [Category.assoc, hid_t', Category.comp_id, Category.assoc, hid_s', Category.comp_id]))) := by
    intro W u
    rw [hr_pull u id_m.left, hid_iso']
    simp only [Iso.refl_hom, Category.id_comp, Functor.map_comp, Category.assoc]
    have hnat1 := ((pL.naturality u.op.toLoc).hom.toNatTrans).naturality
      (eqToHom (congrArg (fun v : U.left ⟶ U.left =>
        (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op U.left⟩)) hid_t'))
    have hnat2 := ((pL.naturality u.op.toLoc).inv.toNatTrans).naturality
      (eqToHom (congrArg (fun v : U.left ⟶ U.left =>
        (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op U.left⟩)) hid_s'.symm))
    have h1 : (pL.naturality u.op.toLoc).hom.toNatTrans.app ⟨⟨id_m.left ≫ t.left⟩⟩ ≫
        (X.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map
          ((pL.app ⟨op U.left⟩).toFunctor.map (eqToHom (congrArg (fun v : U.left ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op U.left⟩)) hid_t'))) =
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (show (⟨⟨u ≫ id_m.left ≫ t.left⟩⟩ :
            (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = ⟨⟨u ≫ 𝟙 U.left⟩⟩ by
          rw [hid_t'])) ≫
        (pL.naturality u.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 U.left⟩⟩ := by
      have h := hnat1.symm
      change _ = (pL.app ⟨op W⟩).toFunctor.map _ ≫ _ at h
      exact h.trans (congrArg (· ≫ _)
        (((pL.app ⟨op W⟩).toFunctor.map_eq_eqToHom_of_isDiscrete _).trans
          (eqToHom_map (pL.app ⟨op W⟩).toFunctor _).symm))
    have h2 : (X.X.toSchPseudofunctor.map u.op.toLoc).toFunctor.map
          ((pL.app ⟨op U.left⟩).toFunctor.map (eqToHom (congrArg (fun v : U.left ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op U.left⟩)) hid_s'.symm))) ≫
        (pL.naturality u.op.toLoc).inv.toNatTrans.app ⟨⟨id_m.left ≫ s.left⟩⟩ =
        (pL.naturality u.op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 U.left⟩⟩ ≫
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (show (⟨⟨u ≫ 𝟙 U.left⟩⟩ :
            (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = ⟨⟨u ≫ id_m.left ≫ s.left⟩⟩ by
          rw [hid_s'])) := by
      have h := hnat2
      change _ = _ ≫ (pL.app ⟨op W⟩).toFunctor.map _ at h
      exact h.trans (congrArg (_ ≫ ·)
        (((pL.app ⟨op W⟩).toFunctor.map_eq_eqToHom_of_isDiscrete _).trans
          (eqToHom_map (pL.app ⟨op W⟩).toFunctor _).symm))
    have hinv : (pL.naturality u.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 U.left⟩⟩ ≫
        (pL.naturality u.op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 U.left⟩⟩ = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app ⟨⟨𝟙 U.left⟩⟩) (pL.naturality u.op.toLoc).hom_inv_id
    refine (congrArg (_ ≫ ·) (comp_eq_assoc h1 _)).trans ?_
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (comp_eq_assoc h2 _)))).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _)))).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (comp_eq_assoc hinv _))).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.id_comp _))).trans ?_
    exact discrete_comp4_eq (pL.app ⟨op W⟩).toFunctor _ _ _ _ _
  have hrIso_inv : ∀ {W : Scheme.{u}} (f : W ⟶ R.left),
      (rIso (f ≫ inv_m.left)).hom =
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
          (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
          (by rw [Category.assoc, hinv_t']))) ≫
        (rIso f).inv ≫
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
          (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
          (by rw [Category.assoc, hinv_s']))) := by
    intro W f
    have hpf := hr_pull f (𝟙 R.left)
    have hpf_iso : (rIso f).inv =
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
          (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
          (by simp))) ≫
        (pL.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 R.left ≫ s.left⟩⟩ ≫
        (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (rIso (𝟙 R.left)).inv ≫
        (pL.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 R.left ≫ t.left⟩⟩ ≫
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
          (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
          (by simp))) := by
      have hhom : (rIso f).hom =
          ((pL.app ⟨op W⟩).toFunctor.mapIso (eqToIso (show (⟨⟨f ≫ t.left⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) =
              ((schemeStack U.left).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨𝟙 R.left ≫ t.left⟩⟩ by
            simp; rfl))).hom ≫
          ((Cat.Hom.toNatIso (pL.naturality f.op.toLoc)).app ⟨⟨𝟙 R.left ≫ t.left⟩⟩).hom ≫
          ((X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso (rIso (𝟙 R.left))).hom ≫
          (((Cat.Hom.toNatIso (pL.naturality f.op.toLoc)).app ⟨⟨𝟙 R.left ≫ s.left⟩⟩).symm).hom ≫
          ((pL.app ⟨op W⟩).toFunctor.mapIso (eqToIso (show
              ((schemeStack U.left).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ⟨⟨𝟙 R.left ≫ s.left⟩⟩ =
              (⟨⟨f ≫ s.left⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) by
            simp; rfl))).hom := by
        have hc := hrIso_congr (Category.comp_id f).symm
        rw [hc, hpf]
        exact discrete_collapse_ends (pL.app ⟨op W⟩).toFunctor _ _
          ((pL.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 R.left ≫ t.left⟩⟩)
          ((X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map (rIso (𝟙 R.left)).hom)
          ((pL.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 R.left ≫ s.left⟩⟩) _ _ _ _
      exact iso_inv_of_hom_eq5 (rIso f)
        ((pL.app ⟨op W⟩).toFunctor.mapIso (eqToIso (by simp; rfl)))
        ((Cat.Hom.toNatIso (pL.naturality f.op.toLoc)).app ⟨⟨𝟙 R.left ≫ t.left⟩⟩)
        ((X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.mapIso (rIso (𝟙 R.left)))
        (((Cat.Hom.toNatIso (pL.naturality f.op.toLoc)).app ⟨⟨𝟙 R.left ≫ s.left⟩⟩).symm)
        ((pL.app ⟨op W⟩).toFunctor.mapIso (eqToIso (by simp; rfl))) hhom
    rw [hr_pull f inv_m.left, hinv_iso', hpf_iso]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc]
    have hnat1 := ((pL.naturality f.op.toLoc).hom.toNatTrans).naturality
      (eqToHom (show (⟨⟨inv_m.left ≫ t.left⟩⟩ :
          (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩) = ⟨⟨𝟙 R.left ≫ s.left⟩⟩ by
        rw [hinv_t', Category.id_comp]))
    have hnat2 := ((pL.naturality f.op.toLoc).inv.toNatTrans).naturality
      (eqToHom (show (⟨⟨𝟙 R.left ≫ t.left⟩⟩ :
          (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩) = ⟨⟨inv_m.left ≫ s.left⟩⟩ by
        rw [hinv_s', Category.id_comp]))
    have h1 : (pL.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨inv_m.left ≫ t.left⟩⟩ ≫
        (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((pL.app ⟨op R.left⟩).toFunctor.map (eqToHom (show (⟨⟨inv_m.left ≫ t.left⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩) = ⟨⟨s.left⟩⟩ by rw [hinv_t']))) ≫
        (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((pL.app ⟨op R.left⟩).toFunctor.map (eqToHom (show (⟨⟨s.left⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩) = ⟨⟨𝟙 R.left ≫ s.left⟩⟩ by simp))) =
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (show (⟨⟨f ≫ inv_m.left ≫ t.left⟩⟩ :
            (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = ⟨⟨f ≫ 𝟙 R.left ≫ s.left⟩⟩ by
          rw [hinv_t', Category.id_comp])) ≫
        (pL.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 R.left ≫ s.left⟩⟩ := by
      have hm : (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((pL.app ⟨op R.left⟩).toFunctor.map (eqToHom (show (⟨⟨inv_m.left ≫ t.left⟩⟩ :
                (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩) = ⟨⟨s.left⟩⟩ by rw [hinv_t']))) ≫
          (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((pL.app ⟨op R.left⟩).toFunctor.map (eqToHom (show (⟨⟨s.left⟩⟩ :
                (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩) = ⟨⟨𝟙 R.left ≫ s.left⟩⟩ by simp))) =
          (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((pL.app ⟨op R.left⟩).toFunctor.map (eqToHom (show (⟨⟨inv_m.left ≫ t.left⟩⟩ :
                (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩) = ⟨⟨𝟙 R.left ≫ s.left⟩⟩ by
              rw [hinv_t', Category.id_comp]))) :=
        (Functor.map_comp _ _ _).symm.trans (congrArg ((X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map)
          (map_discrete_comp_eq (pL.app ⟨op R.left⟩).toFunctor _ _ _))
      rw [hm]
      have h := hnat1.symm
      change _ = (pL.app ⟨op W⟩).toFunctor.map _ ≫ _ at h
      exact h.trans (congrArg (· ≫ _)
        (((pL.app ⟨op W⟩).toFunctor.map_eq_eqToHom_of_isDiscrete _).trans
          (eqToHom_map (pL.app ⟨op W⟩).toFunctor _).symm))
    have h2 : (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((pL.app ⟨op R.left⟩).toFunctor.map (eqToHom (show (⟨⟨𝟙 R.left ≫ t.left⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩) = ⟨⟨t.left⟩⟩ by simp))) ≫
        (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
          ((pL.app ⟨op R.left⟩).toFunctor.map (eqToHom (show (⟨⟨t.left⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩) = ⟨⟨inv_m.left ≫ s.left⟩⟩ by rw [hinv_s']))) ≫
        (pL.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨inv_m.left ≫ s.left⟩⟩ =
        (pL.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨𝟙 R.left ≫ t.left⟩⟩ ≫
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (show (⟨⟨f ≫ 𝟙 R.left ≫ t.left⟩⟩ :
            (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = ⟨⟨f ≫ inv_m.left ≫ s.left⟩⟩ by
          rw [hinv_s', Category.id_comp])) := by
      have hm : (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((pL.app ⟨op R.left⟩).toFunctor.map (eqToHom (show (⟨⟨𝟙 R.left ≫ t.left⟩⟩ :
                (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩) = ⟨⟨t.left⟩⟩ by simp))) ≫
          (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((pL.app ⟨op R.left⟩).toFunctor.map (eqToHom (show (⟨⟨t.left⟩⟩ :
                (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩) = ⟨⟨inv_m.left ≫ s.left⟩⟩ by rw [hinv_s']))) =
          (X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map
            ((pL.app ⟨op R.left⟩).toFunctor.map (eqToHom (show (⟨⟨𝟙 R.left ≫ t.left⟩⟩ :
                (schemeStack U.left).toSchPseudofunctor.obj ⟨op R.left⟩) = ⟨⟨inv_m.left ≫ s.left⟩⟩ by
              rw [hinv_s', Category.id_comp]))) :=
        (Functor.map_comp _ _ _).symm.trans (congrArg ((X.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map)
          (map_discrete_comp_eq (pL.app ⟨op R.left⟩).toFunctor _ _ _))
      rw [← Category.assoc, hm]
      have h := hnat2
      change _ = _ ≫ (pL.app ⟨op W⟩).toFunctor.map _ at h
      exact h.trans (congrArg (_ ≫ ·)
        (((pL.app ⟨op W⟩).toFunctor.map_eq_eqToHom_of_isDiscrete _).trans
          (eqToHom_map (pL.app ⟨op W⟩).toFunctor _).symm))
    refine (congrArg (_ ≫ ·) (comp_eq_assoc2 h1 _)).trans ?_
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (comp_eq_assoc2 h2 _))))).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (Category.assoc _ _ _))))).trans ?_
    exact discrete_collapse_ends2 (pL.app ⟨op W⟩).toFunctor _ _ _ _ _ _ _ _ _ _ _
  have hrIso_comp : ∀ {W : Scheme.{u}} (k : W ⟶ P_st.left),
      (rIso (k ≫ comp_m.left)).hom =
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
          (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
          (by rw [Category.assoc, hcomp_t', ← Category.assoc]))) ≫
        (rIso (k ≫ q₁.left)).hom ≫
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
          (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
          (by rw [Category.assoc, Category.assoc, hq_cond]))) ≫
        (rIso (k ≫ q₂.left)).hom ≫
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
          (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
          (show (k ≫ q₂.left) ≫ s.left = (k ≫ comp_m.left) ≫ s.left by
            rw [Category.assoc, Category.assoc, hcomp_s']))) := by
    intro W k
    rw [hr_pull k comp_m.left, hcomp_iso', hr_pull k q₁.left, hr_pull k q₂.left]
    simp only [Iso.trans_hom, Functor.map_comp, Category.assoc]
    let embP : (P_st.left ⟶ U.left) → (schemeStack U.left).toSchPseudofunctor.obj ⟨op P_st.left⟩ :=
      fun v => ⟨⟨v⟩⟩
    have hnat1 := ((pL.naturality k.op.toLoc).hom.toNatTrans).naturality (eqToHom (congrArg embP hcomp_t'))
    have hnat_mid := ((pL.naturality k.op.toLoc).hom.toNatTrans).naturality (eqToHom (congrArg embP hq_cond))
    have hnat2 := ((pL.naturality k.op.toLoc).inv.toNatTrans).naturality (eqToHom (congrArg embP hcomp_s'.symm))
    have h1 : (pL.naturality k.op.toLoc).hom.toNatTrans.app ⟨⟨comp_m.left ≫ t.left⟩⟩ ≫
        (X.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.map
          ((pL.app ⟨op P_st.left⟩).toFunctor.map (eqToHom (congrArg embP hcomp_t'))) =
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (show (⟨⟨k ≫ comp_m.left ≫ t.left⟩⟩ :
            (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = ⟨⟨k ≫ q₁.left ≫ t.left⟩⟩ by
          rw [hcomp_t'])) ≫
        (pL.naturality k.op.toLoc).hom.toNatTrans.app ⟨⟨q₁.left ≫ t.left⟩⟩ := by
      have h := hnat1.symm
      change _ = (pL.app ⟨op W⟩).toFunctor.map _ ≫ _ at h
      exact h.trans (congrArg (· ≫ _)
        (((pL.app ⟨op W⟩).toFunctor.map_eq_eqToHom_of_isDiscrete _).trans
          (eqToHom_map (pL.app ⟨op W⟩).toFunctor _).symm))
    have h2 : (X.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.map
          ((pL.app ⟨op P_st.left⟩).toFunctor.map (eqToHom (congrArg embP hcomp_s'.symm))) ≫
        (pL.naturality k.op.toLoc).inv.toNatTrans.app ⟨⟨comp_m.left ≫ s.left⟩⟩ =
        (pL.naturality k.op.toLoc).inv.toNatTrans.app ⟨⟨q₂.left ≫ s.left⟩⟩ ≫
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (show (⟨⟨k ≫ q₂.left ≫ s.left⟩⟩ :
            (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = ⟨⟨k ≫ comp_m.left ≫ s.left⟩⟩ by
          rw [hcomp_s'])) := by
      have h := hnat2
      change _ = _ ≫ (pL.app ⟨op W⟩).toFunctor.map _ at h
      exact h.trans (congrArg (_ ≫ ·)
        (((pL.app ⟨op W⟩).toFunctor.map_eq_eqToHom_of_isDiscrete _).trans
          (eqToHom_map (pL.app ⟨op W⟩).toFunctor _).symm))
    have hmid : (pL.naturality k.op.toLoc).inv.toNatTrans.app ⟨⟨q₁.left ≫ s.left⟩⟩ ≫
        (pL.app ⟨op W⟩).toFunctor.map (eqToHom (show (⟨⟨k ≫ q₁.left ≫ s.left⟩⟩ :
            (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = ⟨⟨k ≫ q₂.left ≫ t.left⟩⟩ by
          rw [hq_cond])) ≫
        (pL.naturality k.op.toLoc).hom.toNatTrans.app ⟨⟨q₂.left ≫ t.left⟩⟩ =
        (X.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.map
          ((pL.app ⟨op P_st.left⟩).toFunctor.map (eqToHom (congrArg embP hq_cond))) := by
      have hm := congrArg (fun l =>
        (pL.naturality k.op.toLoc).inv.toNatTrans.app ⟨⟨q₁.left ≫ s.left⟩⟩ ≫ l) hnat_mid
      have hcancel : (pL.naturality k.op.toLoc).inv.toNatTrans.app ⟨⟨q₁.left ≫ s.left⟩⟩ ≫
          (pL.naturality k.op.toLoc).hom.toNatTrans.app ⟨⟨q₁.left ≫ s.left⟩⟩ = 𝟙 _ :=
        congrArg (fun η => η.toNatTrans.app ⟨⟨q₁.left ≫ s.left⟩⟩) (pL.naturality k.op.toLoc).inv_hom_id
      dsimp only [embP] at hm
      have hm_eq : (pL.naturality k.op.toLoc).inv.toNatTrans.app ⟨⟨q₁.left ≫ s.left⟩⟩ ≫
          (pL.app ⟨op W⟩).toFunctor.map (eqToHom (show (⟨⟨k ≫ q₁.left ≫ s.left⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = ⟨⟨k ≫ q₂.left ≫ t.left⟩⟩ by
            rw [hq_cond])) ≫
          (pL.naturality k.op.toLoc).hom.toNatTrans.app ⟨⟨q₂.left ≫ t.left⟩⟩ =
          ((pL.naturality k.op.toLoc).inv.toNatTrans.app ⟨⟨q₁.left ≫ s.left⟩⟩ ≫
            (pL.naturality k.op.toLoc).hom.toNatTrans.app ⟨⟨q₁.left ≫ s.left⟩⟩) ≫
          (X.X.toSchPseudofunctor.map k.op.toLoc).toFunctor.map
            ((pL.app ⟨op P_st.left⟩).toFunctor.map (eqToHom (congrArg embP hq_cond))) := by
        have hm1 : (pL.naturality k.op.toLoc).inv.toNatTrans.app ⟨⟨q₁.left ≫ s.left⟩⟩ ≫
            (pL.app ⟨op W⟩).toFunctor.map (eqToHom (show (⟨⟨k ≫ q₁.left ≫ s.left⟩⟩ :
                (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = ⟨⟨k ≫ q₂.left ≫ t.left⟩⟩ by
              rw [hq_cond])) ≫
            (pL.naturality k.op.toLoc).hom.toNatTrans.app ⟨⟨q₂.left ≫ t.left⟩⟩ =
            (pL.naturality k.op.toLoc).inv.toNatTrans.app ⟨⟨q₁.left ≫ s.left⟩⟩ ≫
            (pL.app ⟨op W⟩).toFunctor.map
              (((schemeStack U.left).toSchPseudofunctor.map k.op.toLoc).toFunctor.map
                (eqToHom (congrArg embP hq_cond))) ≫
            (pL.naturality k.op.toLoc).hom.toNatTrans.app ⟨⟨q₂.left ≫ t.left⟩⟩ :=
          congrArg (_ ≫ ·) (congrArg (· ≫ _)
            ((eqToHom_map (pL.app ⟨op W⟩).toFunctor _).trans
              ((pL.app ⟨op W⟩).toFunctor.map_eq_eqToHom_of_isDiscrete _).symm))
        exact hm1.trans (hm.trans (Category.assoc _ _ _).symm)
      rw [hcancel, Category.id_comp] at hm_eq
      exact hm_eq
    refine (congrArg (_ ≫ ·) (comp_eq_assoc h1 _)).trans ?_
    refine (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (comp_eq_assoc h2 _))))))).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.assoc _ _ _))))))).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (congrArg (· ≫ _) hmid.symm))))).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (Category.assoc _ _ _))))).trans ?_
    refine (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
      (congrArg (_ ≫ ·) (Category.assoc _ _ _)))))).trans ?_
    exact discrete_comp_ends2 (pL.app ⟨op W⟩).toFunctor _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have hlift_t : ∀ {W : Over S} (f g : W ⟶ R) (w : f ≫ s = g ≫ t),
      (pullback.lift f g w ≫ comp_m) ≫ t = f ≫ t := fun f g w => by
    rw [Category.assoc, h_tgt_comp, ← Category.assoc]
    exact congrArg (· ≫ t) (pullback.lift_fst f g w)
  have hlift_s : ∀ {W : Over S} (f g : W ⟶ R) (w : f ≫ s = g ≫ t),
      (pullback.lift f g w ≫ comp_m) ≫ s = g ≫ s := fun f g w => by
    rw [Category.assoc, h_src_comp, ← Category.assoc]
    exact congrArg (· ≫ s) (pullback.lift_snd f g w)
  have hrIso_lift_comp : ∀ {W : Over S} (f g : W ⟶ R) (w : f ≫ s = g ≫ t),
      (rIso ((pullback.lift f g w ≫ comp_m).left)).hom =
        (pL.app ⟨op W.left⟩).toFunctor.map (eqToHom (congrArg (fun v : W.left ⟶ U.left =>
          (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W.left⟩))
          (congrArg Over.Hom.left (hlift_t f g w)))) ≫
        (rIso f.left).hom ≫
        (pL.app ⟨op W.left⟩).toFunctor.map (eqToHom (congrArg (fun v : W.left ⟶ U.left =>
          (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W.left⟩))
          (congrArg Over.Hom.left w))) ≫
        (rIso g.left).hom ≫
        (pL.app ⟨op W.left⟩).toFunctor.map (eqToHom (congrArg (fun v : W.left ⟶ U.left =>
          (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W.left⟩))
          (congrArg Over.Hom.left (hlift_s f g w)).symm)) := by
    intro W f g w
    have h1 : (pullback.lift f g w).left ≫ q₁.left = f.left :=
      congrArg Over.Hom.left (pullback.lift_fst f g w)
    have h2 : (pullback.lift f g w).left ≫ q₂.left = g.left :=
      congrArg Over.Hom.left (pullback.lift_snd f g w)
    have hr := hrIso_comp (pullback.lift f g w).left
    change (rIso ((pullback.lift f g w).left ≫ comp_m.left)).hom = _
    rw [hr, hrIso_congr h1, hrIso_congr h2]
    exact discrete_chain2_eq (pL.app ⟨op W.left⟩).toFunctor _ _ (rIso f.left).hom _ _ _
      (rIso g.left).hom _ _ _ _ _
  -- Verify the 5 remaining groupoid axioms using `hr_ext`!
  have h_left_id : ∀ (W : Over S) (f : W ⟶ R) (w : (f ≫ t ≫ id_m) ≫ s = f ≫ t),
      pullback.lift (f ≫ t ≫ id_m) f w ≫ comp_m = f := by
    intro W f w
    apply Over.OverMorphism.ext
    have ht : (pullback.lift (f ≫ t ≫ id_m) f w ≫ comp_m).left ≫ t.left = f.left ≫ t.left :=
      congrArg Over.Hom.left (show (pullback.lift (f ≫ t ≫ id_m) f w ≫ comp_m) ≫ t = f ≫ t by
        rw [hlift_t, Category.assoc, Category.assoc, h_tgt_id, Category.comp_id])
    have hs : (pullback.lift (f ≫ t ≫ id_m) f w ≫ comp_m).left ≫ s.left = f.left ≫ s.left :=
      congrArg Over.Hom.left (hlift_s _ _ _)
    apply hr_ext ht hs
    rw [hrIso_lift_comp, hrIso_congr (show (f ≫ t ≫ id_m).left = (f.left ≫ t.left) ≫ id_m.left by
      simp [Category.assoc]), hrIso_id]
    exact discrete_left_id_eq (pL.app ⟨op W.left⟩).toFunctor _ _ _ _ _ _ (rIso f.left).hom _ _
  have h_right_id : ∀ (W : Over S) (f : W ⟶ R) (w : f ≫ s = (f ≫ s ≫ id_m) ≫ t),
      pullback.lift f (f ≫ s ≫ id_m) w ≫ comp_m = f := by
    intro W f w
    apply Over.OverMorphism.ext
    have ht : (pullback.lift f (f ≫ s ≫ id_m) w ≫ comp_m).left ≫ t.left = f.left ≫ t.left :=
      congrArg Over.Hom.left (hlift_t _ _ _)
    have hs : (pullback.lift f (f ≫ s ≫ id_m) w ≫ comp_m).left ≫ s.left = f.left ≫ s.left :=
      congrArg Over.Hom.left (show (pullback.lift f (f ≫ s ≫ id_m) w ≫ comp_m) ≫ s = f ≫ s by
        rw [hlift_s, Category.assoc, Category.assoc, h_src_id, Category.comp_id])
    apply hr_ext ht hs
    rw [hrIso_lift_comp, hrIso_congr (show (f ≫ s ≫ id_m).left = (f.left ≫ s.left) ≫ id_m.left by
      simp [Category.assoc]), hrIso_id]
    exact discrete_right_id_eq (pL.app ⟨op W.left⟩).toFunctor _ _ (rIso f.left).hom _ _ _ _ _ _
  have h_left_inv : ∀ (W : Over S) (f : W ⟶ R) (w : (f ≫ inv_m) ≫ s = f ≫ t),
      pullback.lift (f ≫ inv_m) f w ≫ comp_m = f ≫ s ≫ id_m := by
    intro W f w
    apply Over.OverMorphism.ext
    have ht : (pullback.lift (f ≫ inv_m) f w ≫ comp_m).left ≫ t.left = (f ≫ s ≫ id_m).left ≫ t.left :=
      congrArg Over.Hom.left (show (pullback.lift (f ≫ inv_m) f w ≫ comp_m) ≫ t = (f ≫ s ≫ id_m) ≫ t by
        rw [hlift_t, Category.assoc, h_tgt_inv, Category.assoc, Category.assoc, h_tgt_id, Category.comp_id])
    have hs : (pullback.lift (f ≫ inv_m) f w ≫ comp_m).left ≫ s.left = (f ≫ s ≫ id_m).left ≫ s.left :=
      congrArg Over.Hom.left (show (pullback.lift (f ≫ inv_m) f w ≫ comp_m) ≫ s = (f ≫ s ≫ id_m) ≫ s by
        rw [hlift_s, Category.assoc, Category.assoc, h_src_id, Category.comp_id])
    apply hr_ext ht hs
    rw [hrIso_lift_comp, hrIso_congr (show (f ≫ inv_m).left = f.left ≫ inv_m.left from rfl), hrIso_inv,
      hrIso_congr (show (f ≫ s ≫ id_m).left = (f.left ≫ s.left) ≫ id_m.left by simp [Category.assoc]),
      hrIso_id]
    exact discrete_left_inv_eq (pL.app ⟨op W.left⟩).toFunctor (rIso f.left) _ _ _ _ _ _ _ _ _ _ _ _
  have h_right_inv : ∀ (W : Over S) (f : W ⟶ R) (w : f ≫ s = (f ≫ inv_m) ≫ t),
      pullback.lift f (f ≫ inv_m) w ≫ comp_m = f ≫ t ≫ id_m := by
    intro W f w
    apply Over.OverMorphism.ext
    have ht : (pullback.lift f (f ≫ inv_m) w ≫ comp_m).left ≫ t.left = (f ≫ t ≫ id_m).left ≫ t.left :=
      congrArg Over.Hom.left (show (pullback.lift f (f ≫ inv_m) w ≫ comp_m) ≫ t = (f ≫ t ≫ id_m) ≫ t by
        rw [hlift_t, Category.assoc, Category.assoc, h_tgt_id, Category.comp_id])
    have hs : (pullback.lift f (f ≫ inv_m) w ≫ comp_m).left ≫ s.left = (f ≫ t ≫ id_m).left ≫ s.left :=
      congrArg Over.Hom.left (show (pullback.lift f (f ≫ inv_m) w ≫ comp_m) ≫ s = (f ≫ t ≫ id_m) ≫ s by
        rw [hlift_s, Category.assoc, h_src_inv, Category.assoc, Category.assoc, h_src_id, Category.comp_id])
    apply hr_ext ht hs
    rw [hrIso_lift_comp, hrIso_congr (show (f ≫ inv_m).left = f.left ≫ inv_m.left from rfl), hrIso_inv,
      hrIso_congr (show (f ≫ t ≫ id_m).left = (f.left ≫ t.left) ≫ id_m.left by simp [Category.assoc]),
      hrIso_id]
    exact discrete_right_inv_eq (pL.app ⟨op W.left⟩).toFunctor (rIso f.left) _ _ _ _ _ _ _ _ _ _ _ _
  have h_assoc : ∀ (W : Over S) (f g h : W ⟶ R)
      (wfg : f ≫ s = g ≫ t) (wgh : g ≫ s = h ≫ t)
      (w₁ : (pullback.lift f g wfg ≫ comp_m) ≫ s = h ≫ t)
      (w₂ : f ≫ s = (pullback.lift g h wgh ≫ comp_m) ≫ t),
      pullback.lift (pullback.lift f g wfg ≫ comp_m) h w₁ ≫ comp_m =
        pullback.lift f (pullback.lift g h wgh ≫ comp_m) w₂ ≫ comp_m := by
    intro W f g h wfg wgh w₁ w₂
    apply Over.OverMorphism.ext
    have ht : (pullback.lift (pullback.lift f g wfg ≫ comp_m) h w₁ ≫ comp_m).left ≫ t.left =
        (pullback.lift f (pullback.lift g h wgh ≫ comp_m) w₂ ≫ comp_m).left ≫ t.left :=
      congrArg Over.Hom.left (show (pullback.lift (pullback.lift f g wfg ≫ comp_m) h w₁ ≫ comp_m) ≫ t =
          (pullback.lift f (pullback.lift g h wgh ≫ comp_m) w₂ ≫ comp_m) ≫ t by
        rw [hlift_t, hlift_t, hlift_t])
    have hs : (pullback.lift (pullback.lift f g wfg ≫ comp_m) h w₁ ≫ comp_m).left ≫ s.left =
        (pullback.lift f (pullback.lift g h wgh ≫ comp_m) w₂ ≫ comp_m).left ≫ s.left :=
      congrArg Over.Hom.left (show (pullback.lift (pullback.lift f g wfg ≫ comp_m) h w₁ ≫ comp_m) ≫ s =
          (pullback.lift f (pullback.lift g h wgh ≫ comp_m) w₂ ≫ comp_m) ≫ s by
        rw [hlift_s, hlift_s, hlift_s])
    apply hr_ext ht hs
    rw [hrIso_lift_comp, hrIso_lift_comp, hrIso_lift_comp, hrIso_lift_comp]
    exact discrete_assoc_eq (pL.app ⟨op W.left⟩).toFunctor (rIso f.left).hom (rIso g.left).hom
      (rIso h.left).hom _ _ _ _ _ _ _ _ _ _ _ _ _ _
  -- Step 4: Prove `Etale s.left`, `Etale t.left`, and `IsFinite (pullback.lift t.left s.left _)`.
  let q_R : π_pp.U ⟶ R.left := yoneda.preimage (π_pp.a ≫ isoR_pp.inv)
  have hq_R : yoneda.map q_R = π_pp.a ≫ isoR_pp.inv := yoneda.map_preimage _
  have hEt_qR : Etale q_R :=
    property_of_presheaf_comp_iso π_pp.a π_pp.isEtaleAtlas.1 isoR_pp.symm q_R hq_R
  have hSurj_qR : Surjective q_R :=
    property_of_presheaf_comp_iso π_pp.a π_pp.isEtaleAtlas.2 isoR_pp.symm q_R hq_R
  have hqR_s : q_R ≫ s.left = yoneda.preimage (π_pp.a ≫ R_pp.toBase) := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hq_R, Category.assoc, ← hiso_s, Iso.inv_hom_id_assoc, yoneda.map_preimage]
  have hEt_comp : Etale (q_R ≫ s.left) := by rw [hqR_s]; exact hEt_pp
  have hLFP_s : LocallyOfFinitePresentation s.left :=
    LocallyOfFinitePresentation.of_comp_surjective q_R s.left
  have hEt_s : Etale s.left := Etale.of_comp_surjective q_R s.left
  have hinv_inv : inv_m.left ≫ inv_m.left = 𝟙 R.left := by
    have h_ov : inv_m ≫ inv_m = 𝟙 R := by
      have hw1 : (inv_m ≫ inv_m) ≫ s = ((inv_m ≫ inv_m) ≫ s ≫ id_m) ≫ t := by
        simp only [Category.assoc, h_tgt_id, Category.comp_id]
      have h1 : inv_m ≫ inv_m =
          pullback.lift (inv_m ≫ inv_m) ((inv_m ≫ inv_m) ≫ s ≫ id_m) hw1 ≫ comp_m :=
        (h_right_id R (inv_m ≫ inv_m) hw1).symm
      have hw2 : (𝟙 R ≫ inv_m) ≫ s = 𝟙 R ≫ t := by
        rw [Category.id_comp, Category.id_comp, h_src_inv]
      have h2 : (inv_m ≫ inv_m) ≫ s ≫ id_m =
          pullback.lift (𝟙 R ≫ inv_m) (𝟙 R) hw2 ≫ comp_m := by
        rw [h_left_inv R (𝟙 R) hw2, Category.id_comp, Category.assoc,
          ← Category.assoc inv_m s, h_src_inv, ← Category.assoc inv_m t, h_tgt_inv]
      have hw3 : inv_m ≫ s = 𝟙 R ≫ t := by rw [h_src_inv, Category.id_comp]
      have hw4 : (inv_m ≫ inv_m) ≫ s = (pullback.lift inv_m (𝟙 R) hw3 ≫ comp_m) ≫ t := by
        rw [hlift_t, Category.assoc, h_src_inv, h_tgt_inv]
      have h3 : pullback.lift (inv_m ≫ inv_m) ((inv_m ≫ inv_m) ≫ s ≫ id_m) hw1 ≫ comp_m =
          pullback.lift (inv_m ≫ inv_m)
            (pullback.lift inv_m (𝟙 R) hw3 ≫ comp_m) hw4 ≫ comp_m := by
        congr 1; apply pullback.hom_ext
        · simp
        · simp only [pullback.lift_snd]
          rw [h2]
          exact congrArg (· ≫ comp_m) (by apply pullback.hom_ext <;> simp)
      have hw5 : (inv_m ≫ inv_m) ≫ s = inv_m ≫ t := by
        rw [Category.assoc, h_src_inv, h_tgt_inv]
      have hw6 : (pullback.lift (inv_m ≫ inv_m) inv_m hw5 ≫ comp_m) ≫ s = 𝟙 R ≫ t := by
        rw [hlift_s, h_src_inv, Category.id_comp]
      have h4 := (h_assoc R (inv_m ≫ inv_m) inv_m (𝟙 R) hw5 hw3 hw6 hw4).symm
      have h5 : pullback.lift (inv_m ≫ inv_m) inv_m hw5 ≫ comp_m = 𝟙 R ≫ t ≫ id_m := by
        rw [Category.id_comp, h_left_inv R inv_m hw5, ← Category.assoc, h_src_inv]
      have hw7 : (𝟙 R ≫ t ≫ id_m) ≫ s = 𝟙 R ≫ t := by
        rw [Category.id_comp, Category.assoc, h_src_id, Category.comp_id, Category.id_comp]
      have h6 : pullback.lift (pullback.lift (inv_m ≫ inv_m) inv_m hw5 ≫ comp_m) (𝟙 R) hw6 ≫ comp_m =
          pullback.lift (𝟙 R ≫ t ≫ id_m) (𝟙 R) hw7 ≫ comp_m := by
        congr 1; apply pullback.hom_ext
        · simp only [pullback.lift_fst]; exact h5
        · simp
      rw [h1, h3, h4, h6, h_left_id R (𝟙 R) hw7]
    exact congrArg Over.Hom.left h_ov
  have : IsIso inv_m.left := ⟨⟨inv_m.left, hinv_inv, hinv_inv⟩⟩
  have hEt_t : Etale t.left := by
    rw [← hinv_s']
    infer_instance
  have hfin_ts : IsFinite (pullback.lift t.left s.left (t.w.trans s.w.symm) :
      R.left ⟶ pullback U.hom U.hom) := by
    have heq : (pullback.lift t.left s.left (t.w.trans s.w.symm) : R.left ⟶ T) = f_ts := by
      apply pullback.hom_ext
      · exact pullback.lift_fst _ _ _
      · exact pullback.lift_snd _ _ _
    rw [heq]; exact hf_fin
  refine ⟨R, s, t, comp_m, id_m, inv_m, rIso,
    h_src_id, h_tgt_id, h_src_inv, h_tgt_inv, h_src_comp, h_tgt_comp,
    h_left_id, h_right_id, h_left_inv, h_right_inv, h_assoc,
    hEt_s, hEt_t, hfin_ts,
    hr_pull, hr_exists, hr_ext,
    fun {W} (u : W ⟶ U.left) _ _ => hrIso_id u,
    fun {W} (f : W ⟶ R.left) _ _ => hrIso_inv f,
    fun _T f g w _ _ => hrIso_lift_comp f g w⟩

public section

/-- Given a separated Deligne–Mumford stack `X` over an arbitrary base scheme `S` and an étale
surjective atlas `p : h_U ⟶ X` over `S`, there exists an étale groupoid scheme
`(U, R, s, t, comp, id, inv)` over `S` with finite diagonal `(t, s) : R ⟶ U ×_S U` representing
`U ×_X U`: each `r : W ⟶ R` carries a specified isomorphism between the images of its target and
source in `X(W)`, natural in `W` and compatible with `id`, `inv` and `comp`, and every specified
isomorphism between images of two `W`-points of `U` arises from a unique such `r`. -/
public theorem etaleGroupoidScheme_of_etaleAtlas {S : Scheme.{u}} (X : StackOver S)
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (U : Over S)
    (p : StackOver.Hom ⟨schemeStack U.left, schemeStackMap U.hom⟩ X)
    (hp_et : IsRepresentableWith (HoldsViaSome @Etale) p.left) :
    ∃ (R : Over S) (s t : R ⟶ U)
      (comp : pullback s t ⟶ R) (id : U ⟶ R) (inv : R ⟶ R)
      (isoOfR : ∀ {W : Scheme.{u}} (r : W ⟶ R.left),
        (p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨r ≫ t.left⟩⟩ ≅
          (p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨r ≫ s.left⟩⟩),
      (id ≫ s = 𝟙 U) ∧ (id ≫ t = 𝟙 U) ∧
      (inv ≫ s = t) ∧ (inv ≫ t = s) ∧
      (comp ≫ s = pullback.snd s t ≫ s) ∧ (comp ≫ t = pullback.fst s t ≫ t) ∧
      (∀ (T : Over S) (f : T ⟶ R) (w : (f ≫ t ≫ id) ≫ s = f ≫ t),
        pullback.lift (f ≫ t ≫ id) f w ≫ comp = f) ∧
      (∀ (T : Over S) (f : T ⟶ R) (w : f ≫ s = (f ≫ s ≫ id) ≫ t),
        pullback.lift f (f ≫ s ≫ id) w ≫ comp = f) ∧
      (∀ (T : Over S) (f : T ⟶ R) (w : (f ≫ inv) ≫ s = f ≫ t),
        pullback.lift (f ≫ inv) f w ≫ comp = f ≫ s ≫ id) ∧
      (∀ (T : Over S) (f : T ⟶ R) (w : f ≫ s = (f ≫ inv) ≫ t),
        pullback.lift f (f ≫ inv) w ≫ comp = f ≫ t ≫ id) ∧
      (∀ (T : Over S) (f g h : T ⟶ R)
        (wfg : f ≫ s = g ≫ t) (wgh : g ≫ s = h ≫ t)
        (w₁ : (pullback.lift f g wfg ≫ comp) ≫ s = h ≫ t)
        (w₂ : f ≫ s = (pullback.lift g h wgh ≫ comp) ≫ t),
        pullback.lift (pullback.lift f g wfg ≫ comp) h w₁ ≫ comp =
          pullback.lift f (pullback.lift g h wgh ≫ comp) w₂ ≫ comp) ∧
      Etale s.left ∧ Etale t.left ∧
      IsFinite (pullback.lift t.left s.left (t.w.trans s.w.symm) :
        R.left ⟶ pullback U.hom U.hom) ∧
      (∀ {W' W : Scheme.{u}} (g : W' ⟶ W) (r : W ⟶ R.left),
        (isoOfR (g ≫ r)).hom =
          (p.left.app ⟨op W'⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩))
            (Category.assoc g r t.left))) ≫
          (p.left.naturality g.op.toLoc).hom.toNatTrans.app ⟨⟨r ≫ t.left⟩⟩ ≫
          (X.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.map (isoOfR r).hom ≫
          (p.left.naturality g.op.toLoc).inv.toNatTrans.app ⟨⟨r ≫ s.left⟩⟩ ≫
          (p.left.app ⟨op W'⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
              (schemeStack U.left).toSchPseudofunctor.obj ⟨op W'⟩))
            (Category.assoc g r s.left).symm))) ∧
      (∀ {W : Scheme.{u}} (u₁ u₂ : W ⟶ U.left)
        (e : (p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨u₁⟩⟩ ≅
          (p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨u₂⟩⟩),
        ∃ r : W ⟶ R.left, ∃ (ht : r ≫ t.left = u₁) (hs : r ≫ s.left = u₂),
          (isoOfR r).hom =
            (p.left.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
                (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) ht)) ≫ e.hom ≫
            (p.left.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
                (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) hs.symm))) ∧
      (∀ {W : Scheme.{u}} {r₁ r₂ : W ⟶ R.left}
        (ht : r₁ ≫ t.left = r₂ ≫ t.left) (hs : r₁ ≫ s.left = r₂ ≫ s.left),
        (p.left.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u => (⟨⟨u⟩⟩ :
            (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) ht)) ≫ (isoOfR r₂).hom =
          (isoOfR r₁).hom ≫ (p.left.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun u =>
            (⟨⟨u⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩)) hs)) →
        r₁ = r₂) ∧
      (∀ {W : Scheme.{u}} (u : W ⟶ U.left)
        (hidt : id.left ≫ t.left = 𝟙 U.left) (hids : id.left ≫ s.left = 𝟙 U.left),
        (isoOfR (u ≫ id.left)).hom =
          (p.left.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
            (show (u ≫ id.left) ≫ t.left = (u ≫ id.left) ≫ s.left by
              rw [Category.assoc, hidt, Category.comp_id, Category.assoc, hids,
                Category.comp_id])))) ∧
      (∀ {W : Scheme.{u}} (f : W ⟶ R.left)
        (hinvt : inv.left ≫ t.left = s.left) (hinvs : inv.left ≫ s.left = t.left),
        (isoOfR (f ≫ inv.left)).hom =
          (p.left.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
            (show (f ≫ inv.left) ≫ t.left = f ≫ s.left by
              rw [Category.assoc, hinvt]))) ≫
          (isoOfR f).inv ≫
          (p.left.app ⟨op W⟩).toFunctor.map (eqToHom (congrArg (fun v : W ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩))
            (show f ≫ t.left = (f ≫ inv.left) ≫ s.left by
              rw [Category.assoc, hinvs])))) ∧
      (∀ (T : Over S) (f g : T ⟶ R) (w : f ≫ s = g ≫ t)
        (ht : (pullback.lift f g w ≫ comp).left ≫ t.left = f.left ≫ t.left)
        (hs : (pullback.lift f g w ≫ comp).left ≫ s.left = g.left ≫ s.left),
        (isoOfR ((pullback.lift f g w ≫ comp).left)).hom =
          (p.left.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun v : T.left ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T.left⟩)) ht)) ≫
          (isoOfR f.left).hom ≫
          (p.left.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun v : T.left ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T.left⟩))
            (congrArg Over.Hom.left w))) ≫
          (isoOfR g.left).hom ≫
          (p.left.app ⟨op T.left⟩).toFunctor.map (eqToHom (congrArg (fun v : T.left ⟶ U.left =>
            (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T.left⟩)) hs.symm))) :=
  etaleGroupoidScheme_of_strongTrans X hDM hSep U p.left p.str_app hp_et

/-- Existence of a separated finite-type coarse moduli space for a separated finite-type
Deligne–Mumford stack over a quasi-compact locally Noetherian base scheme `S` (without assuming
`S` is separated). -/
public theorem coarseModuliSpace_exists_of_compact_locallyNoetherian
    {S : Scheme.{u}} [CompactSpace S] [IsLocallyNoetherian S] (X : StackOver S)
    (hDM : IsDeligneMumford X.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    ∃ (M : Over (AlgSpace.ofScheme.obj S)) (π : StackOver.Hom X (StackOver.ofAlgSpace M)),
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M) ∧
      coarseModuliSpaceDMStack X hDM hSep hFT M.left π.left := by
  classical
  -- Step 1: Obtain an affine finite-type étale atlas `p : h_U ⟶ X` over `S`.
  obtain ⟨U, p, _hU_aff, hU_lft, hp_et, hp_surj⟩ := exists_affine_etale_atlas X hDM hFT
  -- Step 2: Build the finite-diagonal étale groupoid scheme `(U, R, s, t, comp, id, inv)`.
  obtain ⟨R, s, t, comp, id_m, inv_m, isoOfR,
    h_src_id, h_tgt_id, h_src_inv, h_tgt_inv, h_src_comp, h_tgt_comp,
    h_left_id, h_right_id, h_left_inv, h_right_inv, h_assoc,
    hEt_s, hEt_t, hfin, _hr_nat, hr_surj_spec, _hr_inj, _hr_id, _hr_inv, _hr_comp⟩ :=
    etaleGroupoidScheme_of_etaleAtlas X hDM hSep U p hp_et
  have hr_iso : ∀ (W : Scheme.{u}) (r : W ⟶ R.left),
      Nonempty ((p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨r ≫ t.left⟩⟩ ≅
        (p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨r ≫ s.left⟩⟩) :=
    fun W r => ⟨isoOfR r⟩
  have hr_surj : ∀ (W : Scheme.{u}) (u₁ u₂ : W ⟶ U.left),
      Nonempty ((p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨u₁⟩⟩ ≅
        (p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨u₂⟩⟩) →
      ∃ r : W ⟶ R.left, r ≫ t.left = u₁ ∧ r ≫ s.left = u₂ := by
    intro W u₁ u₂ ⟨e⟩
    obtain ⟨r, ht, hs, -⟩ := hr_surj_spec u₁ u₂ e
    exact ⟨r, ht, hs⟩
  -- Step 3: Invoke the Stacks Keel–Mori bridge.
  obtain ⟨M, M_to_S, U_M, R_M, s_M, t_M, q_M, p_U,
    hM_sh, hM_diag, hM_to_S, hq_et, hq_surj, hq_pb,
    hEq_M, hEt_sM, hEt_tM, hClosed_M, hLFT_M, hpU_to_S, hpU_inv,
    hInit, hPts⟩ :=
    StacksKeelMoriBridge.keelMori_of_etaleGroupoidScheme U R s t comp id_m inv_m
      h_src_id h_tgt_id h_src_inv h_tgt_inv h_src_comp h_tgt_comp
      h_left_id h_right_id h_left_inv h_right_inv h_assoc hfin
  -- Step 4: Package `M` as an `AlgSpace` over `S`.
  have hAtlas_M : EtaleAtlas q_M := ⟨hq_et, hq_surj⟩
  let M_alg : AlgSpace.{u} :=
    ⟨M, ⟨hM_sh, representableDiagonal_iff_diag.2 hM_diag, ⟨U_M.left, q_M, hAtlas_M⟩⟩⟩
  let M_ov : Over (AlgSpace.ofScheme.obj S) :=
    Over.mk (ObjectProperty.homMk M_to_S : M_alg ⟶ AlgSpace.ofScheme.obj S)
  let q_ov : (Over.post AlgSpace.ofScheme).obj U_M ⟶ M_ov :=
    Over.homMk (ObjectProperty.homMk q_M) (ObjectProperty.hom_ext _ hM_to_S)
  have hRel_M : EtaleEquivRel s_M.left t_M.left := ⟨hEq_M, hEt_sM, hEt_tM⟩
  have hUM_lft : LocallyOfFiniteType U_M.hom := hLFT_M inferInstance hU_lft
  -- Step 5: Descend `p_U : h_U ⟶ M` along `p.left : h_U ⟶ X` via étale descent.
  let pU_stack : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_ov.left) :=
    HodgeAtoms.Stack.ofPresheafHom p_U
  have hpU_overlap :
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left).vcomp pU_stack =
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left).vcomp pU_stack := by
    apply strongTrans_eq_of_pt
    intro W z
    let u₁ : W ⟶ U.left := pt (yoneda.obj U.left) z.fst
    let u₂ : W ⟶ U.left := pt (yoneda.obj U.left) z.snd
    have h1 : (⟨⟨u₁⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = z.fst :=
      pt_injective rfl
    have h2 : (⟨⟨u₂⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = z.snd :=
      pt_injective rfl
    have he : Nonempty ((p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨u₁⟩⟩ ≅
        (p.left.app ⟨op W⟩).toFunctor.obj ⟨⟨u₂⟩⟩) :=
      ⟨(p.left.app ⟨op W⟩).toFunctor.mapIso (eqToIso h1) ≪≫ z.iso ≪≫
        (p.left.app ⟨op W⟩).toFunctor.mapIso (eqToIso h2).symm⟩
    obtain ⟨r, hrt, hrs⟩ := hr_surj W u₁ u₂ he
    change p_U.app (op W) u₁ = p_U.app (op W) u₂
    rw [← hrt, ← hrs]
    exact congrArg (fun η : yoneda.obj R.left ⟶ M => η.app (op W) r) hpU_inv
  obtain ⟨π_left, hπ_left, hπ_uniq⟩ :=
    stackEtaleDescent_toAlgSpace p.left hp_et hp_surj M_ov.left pU_stack hpU_overlap
  -- Upgrade `π_left` to `π : StackOver.Hom X (StackOver.ofAlgSpace M_ov)`.
  have hπ_str_eq : π_left.vcomp (StackOver.ofAlgSpace M_ov).toBase = X.toBase := by
    have hp_toBase : p.left.vcomp (π_left.vcomp (StackOver.ofAlgSpace M_ov).toBase) =
        p.left.vcomp X.toBase := by
      apply strongTrans_eq_of_pt
      intro W x
      have h1 : pt (yoneda.obj S)
          (((p.left.vcomp (π_left.vcomp (StackOver.ofAlgSpace M_ov).toBase)).app ⟨op W⟩).toFunctor.obj x) =
          (p_U ≫ M_to_S).app (op W) (pt (yoneda.obj U.left) x) := by
        have hfac := congrArg (fun φ : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_ov.left) =>
          M_to_S.app (op W) (pt M ((φ.app ⟨op W⟩).toFunctor.obj x))) hπ_left
        exact (pt_ofPresheafHom M_to_S W _).trans
          (hfac.trans (congrArg (M_to_S.app (op W)) (pt_ofPresheafHom p_U W x)))
      have h2 : pt (yoneda.obj S) (((p.left.vcomp X.toBase).app ⟨op W⟩).toFunctor.obj x) =
          pt (yoneda.obj U.left) x ≫ U.hom := p.str_app W x
      rw [h1, h2, hpU_to_S]; rfl
    have hS_overlap :
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left).vcomp (p.left.vcomp X.toBase) =
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left).vcomp (p.left.vcomp X.toBase) := by
      apply strongTrans_eq_of_pt
      intro W z
      exact hom_eq (yoneda.obj S) ((X.toBase.app ⟨op W⟩).toFunctor.map z.iso.hom)
    obtain ⟨k, -, hk_uniq⟩ :=
      stackEtaleDescent_toAlgSpace p.left hp_et hp_surj (AlgSpace.ofScheme.obj S)
        (p.left.vcomp X.toBase) hS_overlap
    exact (hk_uniq _ hp_toBase).trans (hk_uniq _ rfl).symm
  let π : StackOver.Hom X (StackOver.ofAlgSpace M_ov) :=
    StackOver.Hom.mk' π_left (fun T x =>
      congrArg (fun φ : StackInGroupoids.Hom X.X (schemeStack S) =>
        pt (yoneda.obj S) ((φ.app ⟨op T⟩).toFunctor.obj x)) hπ_str_eq)
  -- Step 6: Separatedness of `M_ov` over `S`.
  have hSepM : dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M_ov) :=
    chartDescent_etaleQuotientSeparated U_M R_M s_M t_M hRel_M hClosed_M M_ov q_ov hAtlas_M hq_pb
  -- Step 7: Geometric-point bijection (and surjectivity on `Spec K` for finite type).
  have hSurj_obj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (m : M_ov.left.obj.obj (op (Spec (.of K)))),
      ∃ x : X.X.toSchPseudofunctor.obj (.mk (op (Spec (.of K)))),
        pt M_ov.left.obj ((π.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) = m := by
    intro K _ _ m
    obtain ⟨u, hu⟩ := (hPts K).1 m
    refine ⟨(p.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨u⟩⟩, ?_⟩
    have hfac := congrArg (fun φ : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_ov.left) =>
      pt M_ov.left.obj ((φ.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨u⟩⟩)) hπ_left
    exact hfac.trans hu
  have hInj_obj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      {x₁ x₂ : X.X.toSchPseudofunctor.obj (.mk (op (Spec (.of K))))},
      pt M_ov.left.obj ((π.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₁) =
        pt M_ov.left.obj ((π.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x₂) →
      Nonempty (x₁ ≅ x₂) := by
    intro K _ _ x₁ x₂ heq
    let T_K := Spec (.of K)
    let E := StackInGroupoids.yonedaEquiv T_K X.X
    obtain ⟨y₁, ⟨ey₁⟩⟩ := etaleSurjective_geomPointLift p.left hp_et hp_surj K (E.inverse.obj x₁)
    obtain ⟨y₂, ⟨ey₂⟩⟩ := etaleSurjective_geomPointLift p.left hp_et hp_surj K (E.inverse.obj x₂)
    let u₁ : T_K ⟶ U.left := pt (yoneda.obj U.left) ((y₁.app ⟨op T_K⟩).toFunctor.obj ⟨⟨𝟙 T_K⟩⟩)
    let u₂ : T_K ⟶ U.left := pt (yoneda.obj U.left) ((y₂.app ⟨op T_K⟩).toFunctor.obj ⟨⟨𝟙 T_K⟩⟩)
    have hu₁_eq : (⟨⟨u₁⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T_K⟩) =
        (y₁.app ⟨op T_K⟩).toFunctor.obj ⟨⟨𝟙 T_K⟩⟩ := pt_injective rfl
    have hu₂_eq : (⟨⟨u₂⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T_K⟩) =
        (y₂.app ⟨op T_K⟩).toFunctor.obj ⟨⟨𝟙 T_K⟩⟩ := pt_injective rfl
    let _ : Category (StackInGroupoids.Hom (schemeStack T_K) X.X) :=
      Pseudofunctor.StrongTrans.homCategory
    let α₁ : (p.left.app ⟨op T_K⟩).toFunctor.obj ⟨⟨u₁⟩⟩ ≅ x₁ :=
      (p.left.app ⟨op T_K⟩).toFunctor.mapIso (eqToIso hu₁_eq) ≪≫
        E.functor.mapIso ey₁ ≪≫ E.counitIso.app x₁
    let α₂ : (p.left.app ⟨op T_K⟩).toFunctor.obj ⟨⟨u₂⟩⟩ ≅ x₂ :=
      (p.left.app ⟨op T_K⟩).toFunctor.mapIso (eqToIso hu₂_eq) ≪≫
        E.functor.mapIso ey₂ ≪≫ E.counitIso.app x₂
    have hp₁ : p_U.app (op T_K) u₁ = pt M_ov.left.obj ((π.left.app ⟨op T_K⟩).toFunctor.obj x₁) := by
      have hfac := congrArg (fun φ : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_ov.left) =>
        pt M_ov.left.obj ((φ.app ⟨op T_K⟩).toFunctor.obj ⟨⟨u₁⟩⟩)) hπ_left.symm
      exact hfac.trans (hom_eq M_ov.left.obj ((π.left.app ⟨op T_K⟩).toFunctor.map α₁.hom))
    have hp₂ : p_U.app (op T_K) u₂ = pt M_ov.left.obj ((π.left.app ⟨op T_K⟩).toFunctor.obj x₂) := by
      have hfac := congrArg (fun φ : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_ov.left) =>
        pt M_ov.left.obj ((φ.app ⟨op T_K⟩).toFunctor.obj ⟨⟨u₂⟩⟩)) hπ_left.symm
      exact hfac.trans (hom_eq M_ov.left.obj ((π.left.app ⟨op T_K⟩).toFunctor.map α₂.hom))
    obtain ⟨r, hrt, hrs⟩ := (hPts K).2 u₁ u₂ (hp₁.trans (heq.trans hp₂.symm))
    obtain ⟨β⟩ := hr_iso T_K r
    exact ⟨α₁.symm ≪≫
      (p.left.app ⟨op T_K⟩).toFunctor.mapIso (eqToIso (congrArg (fun v : T_K ⟶ U.left =>
        (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T_K⟩)) hrt.symm)) ≪≫
      β ≪≫
      (p.left.app ⟨op T_K⟩).toFunctor.mapIso (eqToIso (congrArg (fun v : T_K ⟶ U.left =>
        (⟨⟨v⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op T_K⟩)) hrs)) ≪≫
      α₂⟩
  have hBij : IsGeometricPointBijection X.X M_ov.left π.left :=
    IsGeometricPointBijection.of_obj hSurj_obj hInj_obj
  -- Step 8: Finite type of `M_ov` over `S`.
  have hSurj_hom : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (m : M_ov.left.obj.obj (op (Spec (.of K)))),
      ∃ (x : StackInGroupoids.Hom (schemeStack (Spec (.of K))) X.X),
        pt M_ov.left.obj ((π.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          ((x.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (.of K) ⟶ Spec (.of K))) from
              ULift.up (Discrete.mk (𝟙 (Spec (.of K))))))) = m := by
    intro K _ _ m
    obtain ⟨u, hu⟩ := (hPts K).1 m
    refine ⟨(schemeStackMap u).vcomp p.left, ?_⟩
    have hfac := congrArg (fun φ : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_ov.left) =>
      pt M_ov.left.obj ((φ.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨𝟙 (Spec (.of K)) ≫ u⟩⟩)) hπ_left
    rw [Category.id_comp] at hfac
    exact hfac.trans hu
  have hFTM : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M_ov) :=
    chartDescent_etaleQuotientFiniteType_of_compactSpace X hFT U_M M_ov q_ov hAtlas_M π hSurj_hom
  -- Step 9: Initiality among morphisms from `X` to algebraic spaces.
  refine ⟨M_ov, π, hSepM, hFTM, ?_, hBij⟩
  intro A g
  let pg : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace A) := p.left.vcomp g
  let φ : yoneda.obj U.left ⟶ A.obj :=
    yonedaEquiv.symm (pt A.obj ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩))
  have hφ_app : ∀ (W : Scheme.{u}) (u : W ⟶ U.left),
      φ.app (op W) u = pt A.obj ((pg.app ⟨op W⟩).toFunctor.obj ⟨⟨u⟩⟩) := by
    intro W u
    have hnat : pt A.obj ((pg.app ⟨op W⟩).toFunctor.obj
        (((schemeStack U.left).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) =
        pt A.obj (((ofAlgSpace A).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
        ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) :=
      hom_eq A.obj ((pg.naturality u.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 U.left⟩⟩)
    change A.obj.map u.op (pt A.obj ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) = _
    have h1 : pt A.obj (((ofAlgSpace A).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
        ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) =
        A.obj.map u.op (pt A.obj ((pg.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩)) :=
      pt_map A.obj u _
    have h2 : ((schemeStack U.left).toSchPseudofunctor.map u.op.toLoc).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩ =
        ⟨⟨u⟩⟩ := by
      change (⟨⟨u ≫ 𝟙 U.left⟩⟩ : (schemeStack U.left).toSchPseudofunctor.obj ⟨op W⟩) = ⟨⟨u⟩⟩
      rw [Category.comp_id]
    rw [h2] at hnat
    exact h1.symm.trans hnat.symm
  have hφ_inv : yoneda.map t.left ≫ φ = yoneda.map s.left ≫ φ := by
    apply yonedaEquiv.injective
    change φ.app (op R.left) (𝟙 R.left ≫ t.left) = φ.app (op R.left) (𝟙 R.left ≫ s.left)
    rw [hφ_app, hφ_app]
    obtain ⟨e⟩ := hr_iso R.left (𝟙 R.left)
    exact hom_eq A.obj ((g.app ⟨op R.left⟩).toFunctor.map e.hom)
  obtain ⟨U_A, q_A, hqA⟩ := A.property.exists_etaleAtlas
  obtain ⟨h, hh, hh_uniq⟩ := hInit A.obj A.property.isSheaf
    (representableDiagonal_iff_diag.1 A.property.representableDiagonal)
    ⟨U_A, q_A, hqA.1, hqA.2⟩ φ hφ_inv
  have hpg_overlap :
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left).vcomp pg =
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left).vcomp pg := by
    apply strongTrans_eq_of_pt
    intro W z
    exact hom_eq A.obj ((g.app ⟨op W⟩).toFunctor.map z.iso.hom)
  obtain ⟨_, _, hg_uniq⟩ :=
    stackEtaleDescent_toAlgSpace p.left hp_et hp_surj A pg hpg_overlap
  let f : M_ov.left ⟶ A := ObjectProperty.homMk h
  have hf_eq : π.left.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom) = g := by
    have hcomp : p.left.vcomp (π.left.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom)) = pg := by
      apply strongTrans_eq_of_pt
      intro W x
      have hfac := congrArg (fun k : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_ov.left) =>
        h.app (op W) (pt M ((k.app ⟨op W⟩).toFunctor.obj x))) hπ_left
      have h1 : pt A.obj
          (((p.left.vcomp (π.left.vcomp (HodgeAtoms.Stack.ofPresheafHom f.hom))).app ⟨op W⟩).toFunctor.obj x) =
          (p_U ≫ h).app (op W) (pt (yoneda.obj U.left) x) :=
        (pt_ofPresheafHom h W _).trans
          (hfac.trans (congrArg (h.app (op W)) (pt_ofPresheafHom p_U W x)))
      rw [h1, hh, hφ_app]
      rcases x with ⟨⟨_⟩⟩; rfl
    exact (hg_uniq _ hcomp).trans (hg_uniq g rfl).symm
  refine ⟨f, ?_, fun f' hf' => ?_⟩
  · have hmod : ∀ {η θ : StackInGroupoids.Hom X.X (ofAlgSpace A)},
        η = θ → Nonempty (Pseudofunctor.StrongTrans.Modification η θ) := by
      rintro η _ rfl; exact ⟨Pseudofunctor.StrongTrans.Modification.id η⟩
    exact hmod hf_eq
  · have hf'_eq : π.left.vcomp (HodgeAtoms.Stack.ofPresheafHom f'.hom) = g :=
      strongTrans_eq_of_modification_ofAlgSpace hf'
    apply ObjectProperty.hom_ext
    apply hh_uniq f'.hom
    apply yonedaEquiv.injective
    change f'.hom.app (op U.left) (p_U.app (op U.left) (𝟙 U.left)) = φ.app (op U.left) (𝟙 U.left)
    have hfac := congrArg (fun k : StackInGroupoids.Hom (schemeStack U.left) (ofAlgSpace M_ov.left) =>
      f'.hom.app (op U.left) (pt M ((k.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩))) hπ_left.symm
    have h2 := congrArg (fun k : StackInGroupoids.Hom X.X (ofAlgSpace A) =>
      pt A.obj ((k.app ⟨op U.left⟩).toFunctor.obj
        ((p.left.app ⟨op U.left⟩).toFunctor.obj ⟨⟨𝟙 U.left⟩⟩))) hf'_eq
    exact hfac.trans (h2.trans (hφ_app U.left (𝟙 U.left)).symm)

end

end HodgeAtoms.Stack.StacksKeelMoriHodgeBridge
