module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.normal_cone_section_value.api
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.co_grothendieck_hom_is_iso_of_components
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api

/-!
# Points given by maps to embedding charts
-/

public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

/-- The point of the stack given by a map to the scheme of an embedding chart. -/
abbrev RelativeConeEmbeddingChart.pointAt (c : RelativeConeEmbeddingChart p) {T : Scheme.{0}} (u : T ⟶ c.U) :
    X.toSchPseudofunctor.CoGrothendieck :=
  ⟨T, (c.toSource.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk u))⟩

/-- The point given by a map to a chart maps to the point of the chart. -/
abbrev RelativeConeEmbeddingChart.pointAtHom (c : RelativeConeEmbeddingChart p) {T : Scheme.{0}} (u : T ⟶ c.U) :
    c.pointAt u ⟶ c.point :=
  ⟨u, (c.toSource.app ⟨op T⟩).toFunctor.map (eqToHom (congrArg (fun q => ULift.up (Discrete.mk q))
      (Category.comp_id u).symm)) ≫
      (c.toSource.naturality u.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 c.U)))⟩

/-- The restriction of a point along the base of a map from a second point is isomorphic to the second point, over the
identity of the base. -/
theorem exists_restrictPoint_iso {x z : X.toSchPseudofunctor.CoGrothendieck} (θ : z ⟶ x) :
    ∃ σ : restrictPoint x θ.base ≅ z, σ.hom ≫ θ = restrictPointMap x θ.base ∧ σ.hom.base = 𝟙 z.base := by
  have : IsIso θ.fiber := (X.isGroupoid _).all_isIso θ.fiber
  let σ : z ≅ restrictPoint x θ.base :=
    (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor z.base).mapIso (asIso θ.fiber)
  have hσ : σ.hom ≫ restrictPointMap x θ.base = θ := by
    refine (HodgeAtoms.Stack.ι_map_comp_cartesianLift _ _).trans ?_
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp
  exact ⟨σ.symm, by rw [Iso.symm_hom, Iso.inv_comp_eq, hσ], rfl⟩

/-- A point with a map to the point of a chart is isomorphic to the point given by the underlying map of schemes, over
the identity of the base. -/
theorem RelativeConeEmbeddingChart.exists_pointAt_iso (c : RelativeConeEmbeddingChart p)
    {x : X.toSchPseudofunctor.CoGrothendieck} (φ : x ⟶ c.point) :
    ∃ σ : c.pointAt (c.pointBase φ) ≅ x, σ.hom ≫ φ = c.pointAtHom (c.pointBase φ) ∧ σ.hom.base = 𝟙 x.base := by
  obtain ⟨σ₁, h₁, k₁⟩ := exists_restrictPoint_iso φ
  have : IsIso (c.pointAtHom (c.pointBase φ)).fiber := (X.isGroupoid _).all_isIso _
  let σ₂ : c.pointAt (c.pointBase φ) ≅ restrictPoint c.point (c.pointBase φ) :=
    (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor x.base).mapIso (asIso (c.pointAtHom (c.pointBase φ)).fiber)
  have h₂ : σ₂.hom ≫ restrictPointMap c.point (c.pointBase φ) = c.pointAtHom (c.pointBase φ) := by
    refine (HodgeAtoms.Stack.ι_map_comp_cartesianLift _ _).trans ?_
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    simp
  refine ⟨σ₂ ≪≫ σ₁, by rw [Iso.trans_hom, Category.assoc, h₁]; exact h₂, ?_⟩
  exact (congrArg (𝟙 x.base ≫ ·) k₁).trans (Category.comp_id _)

/-- Two points over a scheme with a map over the identity between them are isomorphic in the fibre. -/
theorem nonempty_fiber_iso_of_base_eq_id {T : Scheme.{0}} {x y : X.toSchPseudofunctor.obj ⟨op T⟩}
    (g : (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T, y⟩) (hg : g.base = 𝟙 T) : Nonempty (x ≅ y) := by
  obtain ⟨b, g⟩ := g
  obtain rfl : b = 𝟙 T := hg
  have : IsIso g := (X.isGroupoid _).all_isIso g
  exact ⟨asIso g ≪≫ (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op T⟩)).app y⟩

/-- A solution of the equation of the cone after a restriction. -/
theorem conePointEquationAt_of_lift {c : RelativeConeEmbeddingChart p} {n : ℕ}
    {w : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)}
    {N₀ N : StackFiniteLocallyFreeModule X} {δ : N₀.carrier ⟶ N.carrier} {s : Fin n → N.carrier.val.obj (op c.point)}
    {x y : X.toSchPseudofunctor.CoGrothendieck} {φ : x ⟶ c.point} {m : N.carrier.val.obj (op x)}
    (ν : letI := c.isClosedImmersion; Over.mk (c.pointBase φ) ⟶ Over.mk c.i.normalConeToBase) (f : y ⟶ x)
    (a : N₀.carrier.val.obj (op y))
    (ha : letI := c.isClosedImmersion; δ.val.app (op y) a = N.carrier.val.map f.op
      (-(∑ k, (show (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
        X.isGroupoid)).obj.obj (op x) from normalConeSectionValue c.i (Over.mk (c.pointBase φ)) ν (w k)) •
            (show N.carrier.val.obj (op x) from N.carrier.val.map φ.op (s k))) - m)) :
    ConePointEquationAt c w δ s (f ≫ φ) (N.carrier.val.map f.op m) := by
  letI := c.isClosedImmersion
  let b : Over.mk (c.pointBase (f ≫ φ)) ⟶ Over.mk (c.pointBase φ) := Over.homMk f.base rfl
  refine (conePointEquationAt_iff c w δ s _ _).2 ⟨b ≫ ν, a, ha.trans ?_⟩
  rw [map_sub, map_neg, map_sum]
  refine congrArg (fun t => -t - N.carrier.val.map f.op m) (Finset.sum_congr rfl fun k _ => ?_)
  refine (PresheafOfModules.map_smul N.carrier.val f.op _ _).trans ?_
  refine congrArg₂ (fun (r : (ringCatSheaf (StackBigFlatSite.structureSheaf X.toSchPseudofunctor
    X.isGroupoid)).obj.obj (op y)) (t : N.carrier.val.obj (op y)) => r • t)
    (normalConeSectionValue_comp c.i b ν (w k)).symm ?_
  exact (PresheafOfModules.map_comp_apply N.carrier.val φ.op f.op (s k)).symm

/-- The sieve of a point which maps to a second point is the pullback of the sieve of the second point. -/
theorem conePointSieve_pullback {N₀ N : StackFiniteLocallyFreeModule X} {δ : N₀.carrier ⟶ N.carrier}
    {Good : ∀ (c : RelativeConeEmbeddingChart p) (n : ℕ)
      (_ : letI := c.isClosedImmersion; Fin n → Γ(c.i.conormal.obj, ⊤)) (_ : Fin n → N.carrier.val.obj (op c.point)), Prop}
    {x z : X.toSchPseudofunctor.CoGrothendieck} (θ : z ⟶ x) (m : N.carrier.val.obj (op x)) :
    conePointSieve δ Good z (N.carrier.val.map θ.op m) = (conePointSieve δ Good x m).pullback θ.base := by
  refine Sieve.ext fun Y f => ⟨?_, ?_⟩
  · intro h₀
    obtain ⟨c, n, w, s, hG, φ, h⟩ := (conePointSieve_apply f).1 h₀
    exact conePointSieve_of_hom (restrictPointMap z f ≫ θ) (m := m) hG (φ := φ) (by
      rw [op_comp, PresheafOfModules.map_comp_apply]; exact h)
  · intro h₀
    obtain ⟨c, n, w, s, hG, φ, h⟩ := (conePointSieve_apply (x := x) (f ≫ θ.base)).1 h₀
    obtain ⟨σ, hσ⟩ := exists_restrictPoint_lift (restrictPointMap z f ≫ θ) (f ≫ θ.base) (𝟙 Y) (Category.id_comp _)
    refine (conePointSieve_apply f).2 ⟨c, n, w, s, hG, σ ≫ φ, ?_⟩
    have h' := h.restrict σ
    rwa [← PresheafOfModules.map_comp_apply, ← op_comp, hσ, op_comp, PresheafOfModules.map_comp_apply] at h'

end HodgeAtoms.Stack
