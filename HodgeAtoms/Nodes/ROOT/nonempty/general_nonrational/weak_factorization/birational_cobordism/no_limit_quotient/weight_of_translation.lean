module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».gm_weight_function
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import HodgeAtoms.Nodes.«def».gm_weight_function.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.closed_orbit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.weight_grading

/-!
# Weights are detected by one translation

A function on an affine scheme that the translation by a unit of infinite order multiplies by the
power of that unit has the corresponding weight. An invertible function of nonzero weight forces
all orbits to be closed.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

variable (K : Type) [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

/-- Let `𝒜` be a graded algebra over `A₀`, let `s` be a family of elements of `A₀` and let `τ` be
additive with `τ b = s i • b` for `b` of degree `i`. If `τ a = s d • a` and `s i - s d` is a unit
for all `i ≠ d`, then `a` has degree `d`. -/
private theorem mem_of_additive_eigenvector {A₀ A : Type*} [CommRing A₀] [CommRing A]
    [Algebra A₀ A] (𝒜 : ℤ → Submodule A₀ A) [GradedRing 𝒜] (s : ℤ → A₀) (τ : A →+ A)
    (hτ : ∀ i, ∀ b ∈ 𝒜 i, τ b = s i • b) {d : ℤ} (hs : ∀ i, i ≠ d → IsUnit (s i - s d)) {a : A}
    (ha : τ a = s d • a) : a ∈ 𝒜 d := by
  classical
  have h1 : ∑ i ∈ (DirectSum.decompose 𝒜 a).support,
      (s i - s d) • (DirectSum.decompose 𝒜 a i : A) = 0 := by
    have h2 := DirectSum.sum_support_decompose 𝒜 a
    have h3 : τ a = ∑ i ∈ (DirectSum.decompose 𝒜 a).support,
        s i • (DirectSum.decompose 𝒜 a i : A) := by
      conv_lhs => rw [← h2]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => hτ i _ (SetLike.coe_mem _)
    have h4 : s d • a = ∑ i ∈ (DirectSum.decompose 𝒜 a).support,
        s d • (DirectSum.decompose 𝒜 a i : A) := by
      conv_lhs => rw [← h2]
      rw [Finset.smul_sum]
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [← h3, ← h4, ha, sub_self]
  have h5 : ∀ i ∈ (DirectSum.decompose 𝒜 a).support, i ≠ d →
      (DirectSum.decompose 𝒜 a i : A) = 0 := by
    intro i hi hid
    have h6 := congrArg (GradedRing.proj 𝒜 i) h1
    rw [map_sum, map_zero, Finset.sum_eq_single i] at h6
    · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜
        ((𝒜 i).smul_mem _ (SetLike.coe_mem _))] at h6
      exact (hs i hid).smul_eq_zero.mp h6
    · intro j _ hji
      rw [GradedRing.proj_apply]
      exact DirectSum.decompose_of_mem_ne 𝒜 ((𝒜 j).smul_mem _ (SetLike.coe_mem _)) hji
    · intro h
      exact absurd hi h
  rw [← DirectSum.sum_support_decompose 𝒜 a]
  refine Submodule.sum_mem _ fun i hi => ?_
  by_cases hid : i = d
  · rw [← hid]
    exact SetLike.coe_mem _
  · rw [h5 i hi hid]
    exact zero_mem _

/-- Let the multiplicative group act on an affine scheme of finite type and let `t` be its rational
point with coordinate `u`, a unit none of whose nonzero powers is one. A function that the
translation by `t` multiplies by the constant `u ^ d` has weight `d`. -/
theorem isWeightFunction_of_translation (V : Over (Spec (CommRingCat.of K))) [IsAffine V.left]
    [LocallyOfFiniteType V.hom] [ModObj (multiplicativeGroupScheme K).X V]
    (t : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ (multiplicativeGroupScheme K).X) (u : Kˣ)
    (ht : ∀ (C : Type) [CommRing C] [Algebra K C],
      multiplicativeGroupSchemePointsMulEquiv (R := K) (A := C)
        (toUnit (Scheme.asOver (Spec (CommRingCat.of C)) (Spec (CommRingCat.of K))) ≫ t) =
        Units.map (algebraMap K C).toMonoidHom u)
    (hu : Function.Injective fun i : ℤ => u ^ i) {d : ℤ} {a : Γ(V.left, ⊤)}
    (ha : (TauCeti.translation V t).hom.left.appTop a =
      V.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ((u ^ d : Kˣ) : K)) * a) :
    IsWeightFunction K V d a := by
  obtain ⟨Q, q, hinv, hQ, -, -, hgood⟩ := exists_affineGoodQuotient_of_isAffine K V
  let : Algebra Γ(Q.left, ⊤) Γ(V.left, ⊤) := q.left.appTop.hom.toAlgebra
  obtain ⟨𝒜, _, -, h𝒜⟩ := exists_weight_grading K V Q q hinv hgood fun r => rfl
  let c : K →+* Γ(Q.left, ⊤) := Q.hom.appTop.hom.comp (read).hom
  have hc : ∀ (k : K) (b : Γ(V.left, ⊤)), c k • b = V.hom.appTop (read k) * b := by
    intro k b
    have h1 : q.left.appTop (Q.hom.appTop (read k)) = (q.left ≫ Q.hom).appTop (read k) := by
      rw [Scheme.Hom.comp_appTop]
      rfl
    rw [Algebra.smul_def]
    change q.left.appTop (Q.hom.appTop (read k)) * b = _
    rw [h1, Over.w]
  rw [← h𝒜]
  refine mem_of_additive_eigenvector 𝒜 (fun i => c ((u ^ i : Kˣ) : K))
    (TauCeti.translation V t).hom.left.appTop.hom.toAddMonoidHom (fun i b hb => ?_)
    (fun i hi => ?_) ?_
  · rw [hc]
    exact translation_unitPoint_appTop K V t u ht ((h𝒜 i b).mp hb)
  · rw [← map_sub]
    refine (isUnit_iff_ne_zero.mpr ?_).map c
    exact sub_ne_zero.mpr fun h => hi (hu (Units.ext h))
  · rw [hc]
    exact ha

/-- If an affine scheme with an action of the multiplicative group has an invertible function of
nonzero weight, then the orbits of all rational points are closed. -/
theorem isClosed_orbit_of_isUnit (V : Over (Spec (CommRingCat.of K))) [IsAffine V.left]
    [ModObj (multiplicativeGroupScheme K).X V] {d : ℤ} (hd : d ≠ 0) {a : Γ(V.left, ⊤)}
    (ha : IsUnit a) (hw : IsWeightFunction K V d a)
    (q : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ V) :
    IsClosed (Set.range (TauCeti.orbitMap (multiplicativeGroupScheme K).X q).left) := by
  obtain ⟨a, rfl⟩ := ha
  have hnt : Nontrivial Γ((𝟙_ (Over 𝐒)).left, ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have h1 : ∀ b : Γ(V.left, ⊤)ˣ, q.left.appTop (b : Γ(V.left, ⊤)) ≠ 0 := fun b =>
    (b.isUnit.map q.left.appTop.hom).ne_zero
  have h2 := hw.units_inv
  obtain ⟨n, hn | hn⟩ := d.eq_nat_or_neg
  · subst hn
    exact isClosed_orbit_of_weight_pair K V q (m := n) (by lia) hw h2 (h1 _) (h1 _)
  · subst hn
    rw [neg_neg] at h2
    exact isClosed_orbit_of_weight_pair K V q (m := n) (by lia) h2 hw (h1 _) (h1 _)

end HodgeAtoms
