module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import TauCeti.CategoryTheory.EffectiveEpi.Over

public section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms.Stack

/-- An equivariant morphism of fppf `G`-torsors over the same base is an isomorphism. -/
@[blueprint "HodgeAtoms.Stack.isIso_of_torsor_hom"]
theorem isIso_of_torsor_hom {S0 : Scheme.{u}} {G S E E' : Over S0} [GrpObj G] [ModObj G E]
    [ModObj G E'] (π : E ⟶ S) (π' : E' ⟶ S) [IsFppfGTorsor (G := G) π]
    [IsFppfGTorsor (G := G) π'] (κ : E ⟶ E') (hκ : κ ≫ π' = π)
    (heq : ∀ (T : Over S0) (g : T ⟶ G) (l : T ⟶ E), (g • l) ≫ κ = g • (l ≫ κ)) : IsIso κ := by
  have : Mono κ := by
    refine ⟨fun {T} a b hab => ?_⟩
    have hbase : b ≫ π = a ≫ π := by
      rw [← hκ, ← Category.assoc, ← Category.assoc, hab]
    obtain ⟨g, hg, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) π b a hbase
    change g • b = a at hg
    obtain ⟨g0, -, huni⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) π' (b ≫ κ) (b ≫ κ) rfl
    have h1 : g = g0 := huni g (by
      change g • (b ≫ κ) = b ≫ κ
      rw [← heq, hg, hab])
    have h2 : (1 : T ⟶ G) = g0 := huni 1 (by
      change (1 : T ⟶ G) • (b ≫ κ) = b ≫ κ
      rw [one_smul])
    rw [← hg, h1, ← h2, one_smul]
  let q : pullback π π' ⟶ E' := pullback.snd π π'
  have hq : (PreservesPullback.iso (Over.forget S0) π π').hom ≫ pullback.snd π.left π'.left =
      q.left := PreservesPullback.iso_hom_snd (Over.forget S0) π π'
  have : Flat q.left := by
    rw [← hq]
    have : Flat π.left := IsFppfGTorsor.isFlat (G := G) (π := π)
    infer_instance
  have : Surjective q.left := by
    rw [← hq]
    have : Surjective π.left := IsFppfGTorsor.isSurjective (G := G) (π := π)
    infer_instance
  have : LocallyOfFinitePresentation q.left := by
    rw [← hq]
    have : LocallyOfFinitePresentation π.left :=
      IsFppfGTorsor.locallyOfFinitePresentation (G := G) (π := π)
    infer_instance
  have hbase : (pullback.fst π π' ≫ κ) ≫ π' = q ≫ π' := by
    rw [Category.assoc, hκ, pullback.condition]
  obtain ⟨g, hg, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) π' (pullback.fst π π' ≫ κ) q hbase
  change g • (pullback.fst π π' ≫ κ) = q at hg
  have hh : (g • pullback.fst π π') ≫ κ = q := by rw [heq, hg]
  have compat : ∀ {Z : Over S0} (g₁ g₂ : Z ⟶ pullback π π'), g₁ ≫ q = g₂ ≫ q →
      g₁ ≫ (g • pullback.fst π π') = g₂ ≫ (g • pullback.fst π π') := by
    intro Z g₁ g₂ h
    apply (cancel_mono κ).1
    rw [Category.assoc, Category.assoc, hh, h]
  let s : E' ⟶ E := EffectiveEpi.desc q (g • pullback.fst π π') compat
  have hs : q ≫ s = g • pullback.fst π π' := EffectiveEpi.fac _ _ _
  have hsκ : s ≫ κ = 𝟙 E' := by
    apply (cancel_epi q).1
    rw [← Category.assoc, hs, hh, Category.comp_id]
  refine ⟨s, ?_, hsκ⟩
  apply (cancel_mono κ).1
  rw [Category.assoc, hsκ, Category.comp_id, Category.id_comp]

end HodgeAtoms.Stack
