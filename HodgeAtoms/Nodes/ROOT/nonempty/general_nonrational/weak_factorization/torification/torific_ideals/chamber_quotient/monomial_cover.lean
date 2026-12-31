module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.toric_target_points
public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.monomial_chart

/-!
# A function of pure weight that does not vanish at a point is detected by monomials
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)

/-- The pullback of a function along an invariant morphism has weight zero. -/
theorem isWeightFunction_zero_of_invariant (V Q : Over 𝐒) [actV : ModObj 𝔾 V] (π : V ⟶ Q)
    (hπ : actV.smul ≫ π = snd 𝔾 V ≫ π) (r : Γ(Q.left, ⊤)) :
    IsWeightFunction ℂ V 0 (π.left.appTop r) := by
  rw [isWeightFunction_iff]
  intro C _ _ t v c hc
  have h1 : (t • v) ≫ π = v ≫ π := by
    rw [Hom.smul_def, Category.assoc, hπ, lift_snd_assoc]
  have h2 : (t • v).left.appTop (π.left.appTop r) = v.left.appTop (π.left.appTop r) := by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      ← Scheme.Hom.comp_appTop, ← Over.comp_left, ← Over.comp_left, h1]
  rw [h2, hc, zpow_zero, Units.val_one, one_mul]

/-- Let the affine scheme `V` over `QV`, with an action of `𝔾ₘ` for which the morphism to `QV` is
invariant, be a base change of the spectrum of the algebra of a monoid `S` over that of `S₀`, such
that the monomial of `x` has weight `wt x`. If a function of weight `d` does not vanish at a point,
then some monomial of weight `d` does not vanish there. -/
theorem exists_monomial_of_isWeightFunction {S S₀ : Type} [AddCommMonoid S] [AddCommMonoid S₀]
    (j₀ : S₀ →+ S) (wt : S → ℤ) (V QV : Over 𝐒) [IsAffine V.left] [IsAffine QV.left]
    [LocallyOfFiniteType V.hom] [actV : ModObj 𝔾 V] (π : V ⟶ QV)
    (hπ : actV.smul ≫ π = snd 𝔾 V ≫ π)
    (χ : V.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S)))
    (hχS : χ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ (AddMonoidAlgebra ℂ S))) = V.hom)
    (κ₀ : QV.left ⟶ Spec (CommRingCat.of (AddMonoidAlgebra ℂ S₀)))
    (hsq : IsPullback χ π.left
      (Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom ℂ j₀))) κ₀)
    (hχ : ∀ x, IsWeightFunction ℂ V (wt x) (weightedSpecPullback χ (AddMonoidAlgebra.single x 1)))
    {d : ℤ} {a : Γ(V.left, ⊤)} (ha : IsWeightFunction ℂ V d a) {z : V.left}
    (hz : z ∈ V.left.basicOpen a) :
    ∃ x, wt x = d ∧ z ∈ V.left.basicOpen
      (weightedSpecPullback χ (AddMonoidAlgebra.single x 1)) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨Q, q, hinv, hQ, -, -, hgood⟩ := exists_affineGoodQuotient_of_isAffine ℂ V
  let : Algebra Γ(Q.left, ⊤) Γ(V.left, ⊤) := q.left.appTop.hom.toAlgebra
  obtain ⟨𝒜, _, -, h𝒜⟩ := exists_weight_grading ℂ V Q q hinv hgood fun _ => rfl
  let g : Γ(V.left, ⊤) →+* V.left.presheaf.stalk z := (V.left.presheaf.germ ⊤ z trivial).hom
  have hg : ∀ b, z ∈ V.left.basicOpen b ↔ g b ∉ IsLocalRing.maximalIdeal _ := fun b => by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
    exact Scheme.mem_basicOpen _ b z trivial
  -- the functions whose component of weight `d` vanishes at `z`
  let N : AddSubmonoid Γ(V.left, ⊤) :=
    ((IsLocalRing.maximalIdeal (V.left.presheaf.stalk z)).toAddSubmonoid.comap
      (g.toAddMonoidHom.comp (GradedRing.proj 𝒜 d)))
  have hN : ∀ b, b ∈ N ↔ g (DirectSum.decompose 𝒜 b d) ∈ IsLocalRing.maximalIdeal _ := fun b =>
    Iff.rfl
  have hmul : ∀ c, IsWeightFunction ℂ V 0 c → ∀ b ∈ N, c * b ∈ N := fun c hc b hb => by
    rw [hN, DirectSum.coe_decompose_mul_of_left_mem_zero 𝒜 ((h𝒜 0 c).mpr hc), map_mul]
    exact Ideal.mul_mem_left _ _ ((hN b).mp hb)
  have hmon : ∀ x, weightedSpecPullback χ (AddMonoidAlgebra.single x 1) ∈ N := fun x => by
    have h1 := (h𝒜 _ _).mpr (hχ x)
    rw [hN]
    by_cases hx : wt x = d
    · subst hx
      rw [DirectSum.decompose_of_mem_same 𝒜 h1]
      exact not_not.mp fun h => hcon x rfl ((hg _).mpr h)
    · rw [DirectSum.decompose_of_mem_ne 𝒜 h1 hx, map_zero]
      exact zero_mem _
  have hconst : ∀ r : ℂ, IsWeightFunction ℂ V 0
      (weightedSpecPullback χ (AddMonoidAlgebra.single 0 r)) := fun r => by
    have h1 : weightedSpecPullback χ (AddMonoidAlgebra.single 0 r) =
        π.left.appTop (weightedSpecPullback (R := CommRingCat.of ℂ) QV.hom r) := by
      rw [← weightedSpecPullback_precomp, Over.w, ← hχS, weightedSpecPullback_comp]
      rfl
    rw [h1]
    exact isWeightFunction_zero_of_invariant V QV π hπ _
  have hall : a ∈ N := by
    refine mem_of_isPullback_appTop hsq N (fun y => ?_)
      (fun r b hb => hmul _ (isWeightFunction_zero_of_invariant V QV π hπ r) b hb) a
    obtain ⟨y, rfl⟩ : ∃ y', (Scheme.ΓSpecIso _).inv y' = y :=
      ⟨(Scheme.ΓSpecIso _).hom y, ConcreteCategory.congr_hom (Scheme.ΓSpecIso _).hom_inv_id y⟩
    rw [← weightedSpecPullback_apply]
    change AddMonoidAlgebra ℂ S at y
    induction y using AddMonoidAlgebra.induction_linear with
    | zero =>
      rw [weightedSpecPullback_apply, map_zero, map_zero]
      exact zero_mem _
    | add x y hx hy =>
      rw [weightedSpecPullback_apply] at hx hy ⊢
      rw [map_add, map_add]
      exact add_mem hx hy
    | single x r =>
      have h1 : (AddMonoidAlgebra.single x r : AddMonoidAlgebra ℂ S) =
          AddMonoidAlgebra.single 0 r * AddMonoidAlgebra.single x 1 := by
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      have h2 := hmul _ (hconst r) _ (hmon x)
      rw [← weightedSpecPullback_mul] at h2
      exact h1 ▸ h2
  rw [hN, DirectSum.decompose_of_mem_same 𝒜 ((h𝒜 d a).mpr ha)] at hall
  exact (hg a).mp hz hall

end HodgeAtoms
