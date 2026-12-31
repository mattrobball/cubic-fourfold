module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
public import TauCeti.Geometry.Toric.Algebraic.Ray.Primitive
public import Mathlib.LinearAlgebra.Prod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.one_sided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_desingularization.midray_projection
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Linarith

/-!
# Generators of a face carried to a larger cell

A cone `δ` over a cell is carried by extension by zero `j` to a face of a cone `η` over a larger
cell. Its generators over primitive lattice vectors become generators of `η`, up to positive
factors, over the images of the same lattice vectors.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N N₀ E E₀ ι κ : Type*} [AddCommGroup N] [AddCommGroup N₀] [AddCommGroup E] [Module ℝ E]
  [AddCommGroup E₀] [Module ℝ E₀] [Fintype ι] [Fintype κ]

/-- The generators of `δ` are matched with the generators of `η` in the image of `δ`, with the same
primitive lattice vectors. -/
@[blueprint "generator_match_of_face"]
theorem exists_generator_match {i₀ : N₀ →+ E₀} {i : N →+ E} (hi : IsIntegralLattice i)
    {j : E₀ →ₗ[ℝ] E} (hj : Function.Injective j) {J : N₀ →+ N}
    (hJ : ∀ m, TauCeti.IsPrimitive m → TauCeti.IsPrimitive (J m)) (hcomm : ∀ m, i (J m) = j (i₀ m))
    {g₀ : ι → E₀ × ℝ} {n₀ : ι → N₀} {β₀ : ι → ℝ} (hg₀ : LinearIndependent ℝ g₀)
    (hn₀ : ∀ k, TauCeti.IsPrimitive (n₀ k)) (hβ₀ : ∀ k, 0 < β₀ k)
    (hgn₀ : ∀ k, i₀ (n₀ k) = β₀ k • (g₀ k).1)
    {g : κ → E × ℝ} {n : κ → N} {β : κ → ℝ} (hg : LinearIndependent ℝ g)
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1)
    (hface : ((PointedCone.hull ℝ (Set.range g₀)).map (j.prodMap LinearMap.id)).IsFaceOf
      (PointedCone.hull ℝ (Set.range g))) :
    ∃ m : ι → κ, Function.Injective m ∧
      (∀ k, g k ∈ (PointedCone.hull ℝ (Set.range g₀)).map (j.prodMap LinearMap.id) ↔
        ∃ a, m a = k) ∧
      ∀ a, n (m a) = J (n₀ a) := by
  classical
  set δ' := (PointedCone.hull ℝ (Set.range g₀)).map (j.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) with hδ'
  have hjinj : Function.Injective (j.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (hj h1) h2
  let G : ι → E × ℝ := fun k => j.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (g₀ k)
  have hG : LinearIndependent ℝ G := hg₀.map' _ (LinearMap.ker_eq_bot.2 hjinj)
  let S := {k : κ // g k ∈ δ'}
  let gS : S → E × ℝ := fun k => g k.1
  have hgS : LinearIndependent ℝ gS := hg.comp _ Subtype.val_injective
  have hδG : δ' = PointedCone.hull ℝ (Set.range G) := by
    refine le_antisymm (fun y hy => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨x, hx, rfl⟩ := PointedCone.mem_map.1 hy
      obtain ⟨c, -, hc, rfl⟩ := (PointedCone.mem_hull_image_iff_sum (v := g₀) (A := Set.univ)).1
        (by rwa [Set.image_univ])
      simp only [map_sum, map_smul]
      exact Submodule.sum_mem _ fun k _ =>
        PointedCone.smul_mem _ (hc k) (PointedCone.subset_hull ⟨k, rfl⟩)
    · rintro _ ⟨k, rfl⟩
      exact PointedCone.mem_map.2 ⟨g₀ k, PointedCone.subset_hull ⟨k, rfl⟩, rfl⟩
  have hδS : δ' = PointedCone.hull ℝ (Set.range gS) := by
    have h1 : δ' = PointedCone.hull ℝ (g '' {k | g k ∈ δ'}) :=
      PointedCone.Face.eq_hull_image ⟨δ', hface⟩ rfl
    refine h1.trans (congrArg _ ?_)
    exact Set.image_eq_range _ _
  have h1 := exists_smul_of_hull_range_eq hgS hG (hδS.symm.trans hδG)
  choose m γ hγ hm _ using h1
  have hminj : Function.Injective m := by
    intro a b hab
    by_contra hne
    have h2 : γ a • G a = γ b • G b := by rw [← hm a, ← hm b, hab]
    have h3 : G a = ((γ a)⁻¹ * γ b) • G b := by rw [mul_smul, ← h2, inv_smul_smul₀ (hγ a).ne']
    have h4 : (Pi.single a (1 : ℝ) : ι → ℝ) = Pi.single b ((γ a)⁻¹ * γ b) :=
      hG.fintypeLinearCombination_injective (by
        simpa [Fintype.linearCombination_apply, Pi.single_apply, ite_smul] using h3)
    have h5 := congrFun h4 a
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h5
    exact one_ne_zero h5
  refine ⟨fun a => (m a).1, fun a b hab => hminj (Subtype.ext hab), fun k => ⟨fun hk => ?_, ?_⟩,
    fun a => ?_⟩
  · obtain ⟨a, c, hc, ha, -⟩ :=
      exists_smul_of_hull_range_eq hG hgS (hδG.symm.trans hδS) ⟨k, hk⟩
    refine ⟨a, ?_⟩
    by_contra hne
    have h2 : g (m a).1 = (γ a * c) • g k := by
      have h3 : g (m a).1 = γ a • G a := hm a
      rw [h3, ha, smul_smul]
    have h4 : (Pi.single (m a).1 (1 : ℝ) : κ → ℝ) = Pi.single k (γ a * c) :=
      hg.fintypeLinearCombination_injective (by
        simpa [Fintype.linearCombination_apply, Pi.single_apply, ite_smul] using h2)
    have h5 := congrFun h4 (m a).1
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h5
    exact one_ne_zero h5
  · rintro ⟨a, rfl⟩
    exact (m a).2
  · -- the primitive vectors on the same ray are equal
    have h2 : g (m a).1 = γ a • G a := hm a
    have h3 : i (n (m a).1) = (β (m a).1 * γ a * (β₀ a)⁻¹) • i (J (n₀ a)) := by
      rw [hgn, h2, hcomm, hgn₀, map_smul, smul_smul, mul_assoc, mul_assoc,
        inv_mul_cancel₀ (hβ₀ a).ne', mul_one, mul_smul]
      rfl
    have hpos : 0 < β (m a).1 * γ a * (β₀ a)⁻¹ :=
      mul_pos (mul_pos (hβ _) (hγ a)) (inv_pos.2 (hβ₀ a))
    refine eq_of_isPrimitive_of_mem_hull_singleton hi (x := g (m a).1)
      (s := β (m a).1 * (g (m a).1).2)
      (t := (β (m a).1 * γ a * (β₀ a)⁻¹)⁻¹ * (β (m a).1 * (g (m a).1).2)) ?_ ?_ (hn _) (hJ _ (hn₀ a))
    · exact PointedCone.mem_hull_singleton.2 ⟨β (m a).1, (hβ _).le, Prod.ext (hgn _).symm rfl⟩
    · refine PointedCone.mem_hull_singleton.2
        ⟨(β (m a).1 * γ a * (β₀ a)⁻¹)⁻¹ * β (m a).1,
          mul_nonneg (inv_pos.2 hpos).le (hβ _).le, Prod.ext ?_ ?_⟩
      · rw [Prod.smul_fst, mul_smul, ← hgn, h3, inv_smul_smul₀ hpos.ne']
      · rw [Prod.smul_snd, smul_eq_mul, mul_assoc]

end HodgeAtoms
