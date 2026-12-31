module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

/-- The object over a restricted point. -/
abbrev restrictPoint (x : X.toSchPseudofunctor.CoGrothendieck) {T : Scheme.{0}} (f : T ⟶ x.base) :
    X.toSchPseudofunctor.CoGrothendieck :=
  ⟨T, (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x.fiber⟩

/-- The map from a restricted point. -/
abbrev restrictPointMap (x : X.toSchPseudofunctor.CoGrothendieck) {T : Scheme.{0}} (f : T ⟶ x.base) :
    restrictPoint x f ⟶ x := ⟨f, 𝟙 _⟩

/-- A map to a point factors through each restriction which its base factors through. -/
theorem exists_restrictPoint_lift {x z : X.toSchPseudofunctor.CoGrothendieck} (θ : z ⟶ x) {T : Scheme.{0}}
    (f : T ⟶ x.base) (h : z.base ⟶ T) (hh : h ≫ f = θ.base) :
    ∃ σ : z ⟶ restrictPoint x f, σ ≫ restrictPointMap x f = θ := by
  obtain ⟨x, a⟩ := x
  let h₁ : (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj z ⟶ T := h
  have : (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).IsHomLift (h₁ ≫ f) θ := by
    rw [show h₁ ≫ f = (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map θ from hh]
    exact IsHomLift.map (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) θ
  exact ((Pseudofunctor.CoGrothendieck.isStronglyCartesian_homCartesianLift
    (F := X.toSchPseudofunctor) a f).universal_property' h₁ θ).exists.imp fun _ hσ => hσ.2

/-- The restriction of a point along the base of a map from a second point maps to the second point. -/
theorem exists_restrictPoint_section {x z : X.toSchPseudofunctor.CoGrothendieck} (θ : z ⟶ x) :
    ∃ σ : restrictPoint x θ.base ⟶ z, σ ≫ θ = restrictPointMap x θ.base := by
  let σ : z ⟶ restrictPoint x θ.base :=
    Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor z.base |>.map θ.fiber
  have hσ : σ ≫ restrictPointMap x θ.base = θ := by
    refine (HodgeAtoms.Stack.ι_map_comp_cartesianLift _ _).trans ?_
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp
  have : IsIso θ.fiber := (X.isGroupoid _).all_isIso θ.fiber
  have : IsIso σ := Functor.map_isIso _ θ.fiber
  exact ⟨inv σ, by rw [IsIso.inv_comp_eq, hσ]⟩

/-- The maps to the base of a point along which the equation of the cone holds in some frame. -/
def conePointSieve {N₀ N : StackFiniteLocallyFreeModule X} (δ : N₀.carrier ⟶ N.carrier)
    (Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → N.carrier.val.obj (op c.point)), Prop)
    (x : X.toSchPseudofunctor.CoGrothendieck) (m : N.carrier.val.obj (op x)) : Sieve x.base where
  arrows T f := ∃ c n w s, Good c n w s ∧
    ∃ φ : restrictPoint x f ⟶ c.point, ConePointEquationAt c w δ s φ (N.carrier.val.map (restrictPointMap x f).op m)
  downward_closed := by
    rintro T T' f ⟨c, n, w, s, hG, φ, h⟩ h'
    obtain ⟨σ, hσ⟩ := exists_restrictPoint_lift (restrictPointMap x (h' ≫ f)) f h' rfl
    refine ⟨c, n, w, s, hG, σ ≫ φ, ?_⟩
    have := h.restrict σ
    rwa [← PresheafOfModules.map_comp_apply, ← op_comp, hσ] at this

/-- The arrows of the sieve of the equation of the cone. -/
theorem conePointSieve_apply {N₀ N : StackFiniteLocallyFreeModule X} {δ : N₀.carrier ⟶ N.carrier}
    {Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → N.carrier.val.obj (op c.point)), Prop}
    {x : X.toSchPseudofunctor.CoGrothendieck} {m : N.carrier.val.obj (op x)} {T : Scheme.{0}} (f : T ⟶ x.base) :
    (conePointSieve δ Good x m).arrows f ↔ ∃ c n w s, Good c n w s ∧
      ∃ φ : restrictPoint x f ⟶ c.point, ConePointEquationAt c w δ s φ (N.carrier.val.map (restrictPointMap x f).op m) :=
  Iff.rfl

/-- An equation at a point over a second point gives an arrow of the sieve. -/
theorem conePointSieve_of_hom {N₀ N : StackFiniteLocallyFreeModule X} {δ : N₀.carrier ⟶ N.carrier}
    {Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → N.carrier.val.obj (op c.point)), Prop}
    {x z : X.toSchPseudofunctor.CoGrothendieck} (θ : z ⟶ x) {m : N.carrier.val.obj (op x)}
    {c n w s} (hG : Good c n w s) {φ : z ⟶ c.point}
    (h : ConePointEquationAt c w δ s φ (N.carrier.val.map θ.op m)) :
    conePointSieve δ Good x m θ.base := by
  obtain ⟨σ, hσ⟩ := exists_restrictPoint_section θ
  refine ⟨c, n, w, s, hG, σ ≫ φ, ?_⟩
  have := h.restrict σ
  rwa [← PresheafOfModules.map_comp_apply, ← op_comp, hσ] at this

/-- The sieve depends only on the point and the section. -/
theorem conePointSieve_mem_congr {N₀ N : StackFiniteLocallyFreeModule X} {δ : N₀.carrier ⟶ N.carrier}
    {Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → N.carrier.val.obj (op c.point)), Prop}
    {x x' : X.toSchPseudofunctor.CoGrothendieck} (h : x = x') {m : N.carrier.val.obj (op x)}
    {m' : N.carrier.val.obj (op x')} (hm : HEq m m') :
    conePointSieve δ Good x m ∈ Scheme.fppfTopology x.base ↔ conePointSieve δ Good x' m' ∈ Scheme.fppfTopology x'.base := by
  subst h; rw [eq_of_heq hm]

end HodgeAtoms.Stack
