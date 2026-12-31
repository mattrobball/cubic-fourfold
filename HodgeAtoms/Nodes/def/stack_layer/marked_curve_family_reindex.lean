module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Reindexing the markings of a marked prestable curve family by a permutation:
same total space, markings precomposed with the permutation. -/
@[blueprint "HodgeAtoms.Stack.MarkedCurveFamily.reindex"]
abbrev MarkedCurveFamily.reindex {T : Scheme.{u}} {n : ℕ} (σ : Equiv.Perm (Fin n))
    (F : MarkedCurveFamily T n) : MarkedCurveFamily T n where
  space := F.space
  marking i := F.marking (σ i)
  marking_comp_hom i := F.marking_comp_hom (σ i)
  etaleLocally := by
    obtain ⟨𝒰, h𝒰⟩ := F.etaleLocally
    refine ⟨𝒰, fun i => ?_⟩
    obtain ⟨P, e, he, hm⟩ := h𝒰 i
    refine ⟨P.reindex σ.toEmbedding, e, he, fun j => ?_⟩
    exact hm (σ j)

/-- The total space of a reindexed family is the original total space. -/
@[blueprint "HodgeAtoms.Stack.MarkedCurveFamily.reindex_space"]
theorem MarkedCurveFamily.reindex_space {T : Scheme.{u}} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (F : MarkedCurveFamily T n) :
    (F.reindex σ).space = F.space :=
  rfl

/-- The `i`-th marking of a reindexed family is the `σ i`-th marking of the original. -/
@[blueprint "HodgeAtoms.Stack.MarkedCurveFamily.reindex_marking"]
theorem MarkedCurveFamily.reindex_marking {T : Scheme.{u}} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (F : MarkedCurveFamily T n) (i : Fin n) :
    (F.reindex σ).marking i = F.marking (σ i) :=
  rfl

/-- Reindexing markings as a functor on marked prestable curve families over a fixed
base: the identity on underlying morphisms of total spaces. -/
@[blueprint "HodgeAtoms.Stack.MarkedCurveFamily.reindexFunctor"]
abbrev MarkedCurveFamily.reindexFunctor {T : Scheme.{u}} {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MarkedCurveFamily T n ⥤ MarkedCurveFamily T n where
  obj F := F.reindex σ
  map φ := ⟨φ.1, fun i => φ.2 (σ i)⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

/-- The underlying morphism of total spaces of a reindexed family morphism is the
original morphism. -/
@[blueprint "HodgeAtoms.Stack.MarkedCurveFamily.reindexFunctor_map_val"]
theorem MarkedCurveFamily.reindexFunctor_map_val {T : Scheme.{u}} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) {F G : MarkedCurveFamily T n} (φ : F ⟶ G) :
    ((MarkedCurveFamily.reindexFunctor σ).map φ).1 = φ.1 :=
  rfl

/-- Base change commutes with reindexing markings: both sides have the same total
space (the fibre product) and the same pulled-back markings. -/
@[blueprint "HodgeAtoms.Stack.MarkedCurveFamily.pullback_reindex"]
theorem MarkedCurveFamily.pullback_reindex {T T' : Scheme.{u}} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (h : T' ⟶ T) (F : MarkedCurveFamily T n) :
    (F.reindex σ).pullback h = (F.pullback h).reindex σ :=
  rfl

/-- Reindexing by a permutation and then by its inverse is the identity on marked
families. -/
@[blueprint "HodgeAtoms.Stack.MarkedCurveFamily.reindex_symm_reindex"]
theorem MarkedCurveFamily.reindex_symm_reindex {T : Scheme.{u}} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (F : MarkedCurveFamily T n) :
    (F.reindex σ).reindex σ.symm = F := by
  obtain ⟨s, m, hm, he⟩ := F
  simp only [MarkedCurveFamily.reindex]
  congr 1
  funext i
  exact congrArg m (Equiv.apply_symm_apply σ i)

/-- The identity-total-space isomorphism between the reindex of a pullback and the
pullback of a reindex, which are equal as families. -/
@[blueprint "HodgeAtoms.Stack.MarkedCurveFamily.reindexRestrictIso"]
abbrev MarkedCurveFamily.reindexRestrictIso {T T' : Scheme.{u}} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (h : T' ⟶ T) (F : MarkedCurveFamily T n) :
    (F.pullback h).reindex σ ≅ (F.reindex σ).pullback h where
  hom := MarkedCurveFamily.homMk (𝟙 _) (by simp [MarkedCurveFamily.pullback])
    (fun i => by simp [MarkedCurveFamily.pullback, MarkedCurveFamily.reindex])
  inv := MarkedCurveFamily.homMk (𝟙 _) (by simp [MarkedCurveFamily.pullback])
    (fun i => by simp [MarkedCurveFamily.pullback, MarkedCurveFamily.reindex])
  hom_inv_id := by
    apply MarkedCurveFamily.hom_ext
    simp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.homMk, Over.homMk_left,
      MarkedCurveFamily.id_left_hom, MarkedCurveFamily.pullback, MarkedCurveFamily.reindex,
      Category.comp_id]
  inv_hom_id := by
    apply MarkedCurveFamily.hom_ext
    simp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.homMk, Over.homMk_left,
      MarkedCurveFamily.id_left_hom, MarkedCurveFamily.pullback, MarkedCurveFamily.reindex,
      Category.comp_id]

/-- The underlying morphism of total spaces of `reindexRestrictIso` is the identity. -/
@[blueprint "HodgeAtoms.Stack.MarkedCurveFamily.reindexRestrictIso_hom_left"]
theorem MarkedCurveFamily.reindexRestrictIso_hom_left {T T' : Scheme.{u}} {n : ℕ}
    (σ : Equiv.Perm (Fin n)) (h : T' ⟶ T) (F : MarkedCurveFamily T n) :
    ((MarkedCurveFamily.reindexRestrictIso σ h F).hom).1.left.hom =
      𝟙 (((F.pullback h).reindex σ).space.left.obj) :=
  rfl

end Stack

end HodgeAtoms
