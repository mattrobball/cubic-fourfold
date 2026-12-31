module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.bundle_geometry_total_stack_geography
public import Mathlib.CategoryTheory.Sites.CoverLifting
import StacksFrontier.CategoryTheory.Sites.Cocontinuous.PrecoverageCriterion

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

/-- The functor induced by the projection of a total-stack geography is cocontinuous for
the restricted fppf topologies on the big sites: pulling a covering sieve on the base
back along the projection gives a covering sieve on the total stack. -/
@[blueprint "bundle_geometry_projection_isCocontinuous"]
theorem bundleGeometry_projection_isCocontinuous {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E) :
    (map G.proj).IsCocontinuous
      ((Pseudofunctor.CoGrothendieck.forget G.total.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology)
      ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).restrictedTopology Scheme.fppfTopology) := by
  have hXgrp : IsGroupoidValued X.toSchPseudofunctor := fun T => X.isGroupoid T
  have factor_over : ∀ {W Y Z : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
      (a : W ⟶ Z) (g : Y ⟶ Z) (f : W.base ⟶ Y.base),
      f ≫ g.base = a.base → ∃ b : W ⟶ Y, b.base = f ∧ b ≫ g = a := by
    intro W Y Z a g f h
    let := hXgrp W.base
    let k := (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map g.fiber
    let t := (X.toSchPseudofunctor.mapComp g.base.op.toLoc f.op.toLoc).hom.toNatTrans.app Z.fiber
    have e : (X.toSchPseudofunctor.map a.base.op.toLoc).toFunctor.obj Z.fiber =
        (X.toSchPseudofunctor.map (f ≫ g.base).op.toLoc).toFunctor.obj Z.fiber := by rw [h]
    let b : W ⟶ Y := ⟨f, a.fiber ≫ eqToHom e ≫ t ≫ inv k⟩
    refine ⟨b, rfl, ?_⟩
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ h
    dsimp [b, k, t]
    simp
  have pullback_pushforward_X : ∀ {Y Z : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor}
      (a : Y ⟶ Z) (S : Sieve Z),
      (S.pullback a).functorPushforward (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) =
        (S.functorPushforward (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)).pullback a.base := by
    intro Y Z a S
    apply le_antisymm
    · rintro T f ⟨W, b, c, hb, rfl⟩
      refine ⟨W, b ≫ a, c, hb, ?_⟩
      change (c ≫ b.base) ≫ a.base = c ≫ (b.base ≫ a.base)
      exact Category.assoc _ _ _
    · rintro T f ⟨V, g, c, hg, he⟩
      let W : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor :=
        ⟨T, (X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj Y.fiber⟩
      let b : W ⟶ Y := ⟨f, 𝟙 _⟩
      obtain ⟨d, hd, hdg⟩ := factor_over (b ≫ a) g c he.symm
      refine ⟨W, b, 𝟙 T, ?_, by change f = 𝟙 T ≫ f; simp only [Category.id_comp]⟩
      change S (b ≫ a)
      rw [← hdg]
      exact S.downward_closed hg d
  change (map G.proj).IsCocontinuous _
    ((Precoverage.comap (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor)
      Scheme.fppfTopology.toPrecoverage).toGrothendieck)
  refine Stacks.CategoryTheory.Functor.isCocontinuous_toGrothendieck_of_forall_pullback (map G.proj) _ _ ?_
  intro A Y₀ p R hR
  apply Functor.mem_restrictedTopology_of_functorPushforward_mem
  have hQ : ((Sieve.generate R).pullback p).functorPushforward (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) ∈
      Scheme.fppfTopology ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj ((map G.proj).obj A)) := by
    rw [pullback_pushforward_X]
    apply Scheme.fppfTopology.pullback_stable
    have hR' : R.map (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor) ∈
        Scheme.fppfTopology.toPrecoverage ((Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).obj Y₀) :=
      Precoverage.mem_comap_iff.mp hR
    rw [GrothendieckTopology.mem_toPrecoverage_iff] at hR'
    rwa [Sieve.generate_map_eq_functorPushforward] at hR'
  refine Scheme.fppfTopology.superset_covering ?_ hQ
  intro T f hf
  obtain ⟨W, s, c, hs, rfl⟩ := hf
  have hs' : (Sieve.generate R).arrows (s ≫ p) := hs
  let Wc : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor :=
    ⟨T, (X.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj W.fiber⟩
  let clift : Wc ⟶ W := ⟨c, 𝟙 _⟩
  have hs2 : (Sieve.generate R).arrows ((clift ≫ s) ≫ p) := by
    rw [Category.assoc]
    exact (Sieve.generate R).downward_closed hs' clift
  let Af : Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor :=
    ⟨T, (G.total.toSchPseudofunctor.map (c ≫ (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map s).op.toLoc).toFunctor.obj
      A.fiber⟩
  let alift : Af ⟶ A := ⟨c ≫ (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map s, 𝟙 _⟩
  have ha1base : ((map G.proj).map alift).base =
      c ≫ (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map s := rfl
  have ha2base : (clift ≫ s).base = c ≫ (Pseudofunctor.CoGrothendieck.forget X.toSchPseudofunctor).map s := rfl
  obtain ⟨b, -, hb_eq⟩ := factor_over ((map G.proj).map alift) (clift ≫ s) (𝟙 T) (by
    rw [ha1base, ha2base]
    exact Category.id_comp _)
  have hmem1 : (Sieve.generate R).arrows (((map G.proj).map alift) ≫ p) := by
    have heq : ((map G.proj).map alift) ≫ p = b ≫ ((clift ≫ s) ≫ p) := by
      rw [← Category.assoc, hb_eq]
    rw [heq]
    exact (Sieve.generate R).downward_closed hs2 b
  have halift : (((Sieve.generate R).pullback p).functorPullback (map G.proj)) alift :=
    hmem1
  refine ⟨Af, alift, 𝟙 T, halift, ?_⟩
  exact (Category.id_comp _).symm

end HodgeAtoms.Stack
