module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.atlas_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_dimension_any_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fibre_dimension_helpers
import StacksFrontier.Topology.Dimension.Krull
import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.DimensionFormula
import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point.api

/-! # Uniqueness of the dimension of an algebraic stack at a geometric point

The dimension `dim_x(𝒳)` computed from any smooth atlas and lift is independent of
the choices: two such computations through a common smooth refinement of the two
atlases give the same value, by the dimension formula for the smooth maps from the
refinement to each atlas.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms.Stack

/-- Stacks' local Krull dimension and TauCeti's agree: both are the infimum of the
dimensions of open neighbourhoods. -/
private lemma dimAt_stacks_eq_tauceti {X : Type*} [TopologicalSpace X] (x : X) :
    Stacks.topologicalKrullDimAt X x = TauCeti.topologicalKrullDimAt X x := by
  rw [TauCeti.topologicalKrullDimAt_eq_iInf]
  apply le_antisymm
  · refine le_iInf fun ⟨U, hUo, hxU⟩ => ?_
    exact iInf_le_of_le ⟨U, hxU, hUo⟩ le_rfl
  · refine le_iInf fun ⟨U, hxU, hUo⟩ => ?_
    exact iInf_le_of_le ⟨U, hUo, hxU⟩ le_rfl

/-- The local dimension at a point of a pullback along a field-valued point is the local
dimension at the corresponding point of the scheme-theoretic fibre. -/
private lemma dimAt_isPullback_eq_fibre {X Y P : Scheme.{u}} (f : X ⟶ Y)
    [LocallyOfFiniteType f] {E : Type u} [Field E]
    (α : Spec (CommRingCat.of E) ⟶ Y) (q : P ⟶ X)
    (s : P ⟶ Spec (CommRingCat.of E)) (hpb : IsPullback q s f α) (t : P) :
    TauCeti.topologicalKrullDimAt P t =
      TauCeti.topologicalKrullDimAt (f.fiber (f (q t))) (f.asFiber (q t)) := by
  have hz : (pullback.fst f α).base (hpb.isoPullback.hom.base t) = q.base t :=
    congrArg (fun φ : P ⟶ X => φ.base t) hpb.isoPullback_hom_fst
  have h1 : TauCeti.topologicalKrullDimAt P t =
      TauCeti.topologicalKrullDimAt ↥(pullback f α) (hpb.isoPullback.hom t) :=
    TauCeti.topologicalKrullDimAt_of_isHomeomorph (⇑(Scheme.homeoOfIso hpb.isoPullback))
      (Scheme.homeoOfIso hpb.isoPullback).isHomeomorph t
  rw [h1]
  simp only [← dimAt_stacks_eq_tauceti]
  exact HodgeAtoms.Stack.dimAt_pullback_eq_fibre f α (q t) (hpb.isoPullback.hom t) hz

/-- The smooth dimension formula at a point (Stacks Project, Tag 0AFF): for a smooth
morphism of locally Noetherian schemes, the local dimension at a point is the local dimension
at its image plus the local dimension at the induced point of the fibre over the image. -/
private lemma dimAt_smooth_eq_fibre_add {X Y : Scheme.{u}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian Y] (f : X ⟶ Y) [Smooth f] (x : X) :
    TauCeti.topologicalKrullDimAt X x =
      TauCeti.topologicalKrullDimAt Y (f x) +
        TauCeti.topologicalKrullDimAt (f.fiber (f x)) (f.asFiber x) := by
  simp only [← dimAt_stacks_eq_tauceti]
  exact Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_add_topologicalKrullDimAt_fiber_of_smooth f x

/-- Independence of atlas and lift for `dim_x(𝒳)`: the dimension of an algebraic stack over
`S` at a geometric point is unique. -/
@[blueprint "def.stack_layer.users.prestable_curves.smooth_artin_stack_definition.dimension_independence"]
theorem hasDimensionAt_unique {S : Scheme.{u}} [IsLocallyNoetherian S] {𝒳 : StackOver S}
    (h𝒳 : IsAlgebraicStack 𝒳.X)
    {x : GeometricPoint 𝒳.X} {d d' : ℤ}
    (h : HasDimensionAt 𝒳 x d) (h' : HasDimensionAt 𝒳 x d') : d = d' := by
  classical
  rw [hasDimensionAt_def] at h h'
  rcases h with ⟨A, hAU, u, φ, R, ξ, hξ, a, b, ha, hb, hab⟩
  rcases h' with ⟨A', hA'U, u', φ', R', ξ', hξ', a', b', ha', hb', hab'⟩
  obtain ⟨W, p, p', -, hp, hp', pi, q, s, hpb, pi', q', s', hpb', v, v', hqq, hpt, hpt'⟩ :=
    atlas_common_refinement h𝒳 x A A' u φ u' φ' R ξ hξ R' ξ' hξ'
  haveI : Subsingleton (Spec (CommRingCat.of x.K)) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField x.K)
  have hKpt : ∀ z₁ z₂ : Spec (CommRingCat.of x.K), z₁ = z₂ := fun z₁ z₂ =>
    Subsingleton.elim z₁ z₂
  -- The common point `c` of `W`, as `q t = q' t'` for `t = v(closed)`, `t' = v'(closed)`.
  set t : pi.U := v (IsLocalRing.closedPoint x.K) with ht
  set t' : pi'.U := v' (IsLocalRing.closedPoint x.K) with ht'
  set c : W := q t with hc
  have hc' : c = q' t' := hqq
  have hst : s t = IsLocalRing.closedPoint x.K := hKpt _ _
  have hs't' : s' t' = IsLocalRing.closedPoint x.K := hKpt _ _
  have hpc : p c = u (IsLocalRing.closedPoint x.K) := by
    have hw := congrArg (fun φ : pi'.U ⟶ A.U => φ.base t') hpb'.w
    simp only [Scheme.Hom.comp_apply] at hw
    rw [hc', hw, hs't']
  have hp'c : p' c = u' (IsLocalRing.closedPoint x.K) := by
    have hw := congrArg (fun φ : pi.U ⟶ A'.U => φ.base t) hpb.w
    simp only [Scheme.Hom.comp_apply] at hw
    rw [hc, hw, hst]
  have hb_dim : TauCeti.topologicalKrullDimAt pi.U t = ((b : ℕ∞) : WithBot ℕ∞) :=
    spaceDimensionAnyPresentation R.isAlgebraicSpace hb pi t hpt
  have hb'_dim : TauCeti.topologicalKrullDimAt pi'.U t' = ((b' : ℕ∞) : WithBot ℕ∞) :=
    spaceDimensionAnyPresentation R'.isAlgebraicSpace hb' pi' t' hpt'
  haveI : Smooth p := hp
  haveI : Smooth p' := hp'
  haveI : LocallyOfFiniteType (𝒳.atlasStr A) := hAU
  haveI : LocallyOfFiniteType (𝒳.atlasStr A') := hA'U
  haveI : IsLocallyNoetherian A.U := LocallyOfFiniteType.isLocallyNoetherian (𝒳.atlasStr A)
  haveI : IsLocallyNoetherian A'.U := LocallyOfFiniteType.isLocallyNoetherian (𝒳.atlasStr A')
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian p
  have hW1 : TauCeti.topologicalKrullDimAt W c =
      ((a : ℕ∞) : WithBot ℕ∞) + ((b' : ℕ∞) : WithBot ℕ∞) := by
    have h1 := dimAt_smooth_eq_fibre_add p c
    have h2 : TauCeti.topologicalKrullDimAt (p.fiber (p c)) (p.asFiber c) =
        ((b' : ℕ∞) : WithBot ℕ∞) := by
      have h3 := dimAt_isPullback_eq_fibre p u q' s' hpb' t'
      rw [← hc'] at h3
      exact h3.symm.trans hb'_dim
    rw [h1, h2, hpc]
    exact congrArg (fun n : WithBot ℕ∞ => n + ((b' : ℕ∞) : WithBot ℕ∞)) ha
  have hW2 : TauCeti.topologicalKrullDimAt W c =
      ((a' : ℕ∞) : WithBot ℕ∞) + ((b : ℕ∞) : WithBot ℕ∞) := by
    have h1 := dimAt_smooth_eq_fibre_add p' c
    have h2 : TauCeti.topologicalKrullDimAt (p'.fiber (p' c)) (p'.asFiber c) =
        ((b : ℕ∞) : WithBot ℕ∞) := by
      have h3 := dimAt_isPullback_eq_fibre p' u' q s hpb t
      exact h3.symm.trans hb_dim
    rw [h1, h2, hp'c]
    exact congrArg (fun n : WithBot ℕ∞ => n + ((b : ℕ∞) : WithBot ℕ∞)) ha'
  have hsum : ((a + b' : ℕ) : WithBot ℕ∞) = ((a' + b : ℕ) : WithBot ℕ∞) := by
    have hEq := hW1.symm.trans hW2
    simpa [Nat.cast_add] using hEq
  have hnat : a + b' = a' + b := by exact_mod_cast hsum
  omega

end HodgeAtoms.Stack
