module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Polynomial.Basic
public import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
public import StacksFrontier.AlgebraicGeometry.Constructions.ProjPointOfRingHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.chamber_weights.weight_hom.away_point

import Hironaka.Algebra.SymmetricAlgebra.Away

public section

open AlgebraicGeometry CategoryTheory Polynomial

namespace HodgeAtoms

/-- Let `T : M → N` be a surjection-up-to-span of `A`-modules and `q` a chart point of the
projective bundle of `N` whose ideal is the kernel of the weight homomorphism of `ℓ` along
`ev`. A `k`-valued homomorphism `f` of the symmetric algebra of `M` which restricts to `ev`
on `A` and is a nonzero multiple of `ℓ ∘ T` in degree one gives the point `P(T) q`. -/
theorem point_weightHom_eq_map {A M N k : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [AddCommGroup N] [Module A N] [Field k]
    (T : M →ₗ[A] N) (hT : Submodule.span A (Set.range T) = ⊤) (ev : A →+* k) (ℓ : N → k)
    (c : k) (hc : c ≠ 0) (q : affineProjectiveBundle A N)
    (Ψ : SymmetricAlgebra A N →+* k[X])
    (hΨa : ∀ a, Ψ (algebraMap A (SymmetricAlgebra A N) a) = C (ev a))
    (hΨι : ∀ n, Ψ (SymmetricAlgebra.ι A N n) = C (ℓ n) * X)
    (hq : q.asHomogeneousIdeal.toIdeal = RingHom.ker Ψ)
    (f : SymmetricAlgebra A M →+* k)
    (hfa : ∀ a, f (algebraMap A (SymmetricAlgebra A M) a) = ev a)
    (hfι : ∀ m, f (SymmetricAlgebra.ι A M m) = c * ℓ (T m))
    (v : M) (hv : f (SymmetricAlgebra.ι A M v) = 1)
    (ht : SymmetricAlgebra.ι A M v ∈ _root_.SymmetricAlgebra.grading A M 1)
    (hu : IsUnit (f (SymmetricAlgebra.ι A M v))) :
    Stacks.ProjPoint.point (_root_.SymmetricAlgebra.grading A M) f (SymmetricAlgebra.ι A M v)
        ht Nat.one_pos hu (IsLocalRing.closedPoint k) =
      affineProjectiveBundle.map (RingHom.id A) T hT q := by
  have hℓf : ∀ (a : A) (w : M), f (SymmetricAlgebra.ι A M (a • w)) =
      f (algebraMap A (SymmetricAlgebra A M) a) * f (SymmetricAlgebra.ι A M w) := by
    intro a w
    rw [map_smul, Algebra.smul_def, map_mul]
  let ℓW : M →+ k := AddMonoidHom.mk' (fun w => f (SymmetricAlgebra.ι A M w)) fun x y => by
    rw [map_add, map_add]
  have hℓW : ∀ (a : A) (w : M), ℓW (a • w) =
      (f.comp (algebraMap A (SymmetricAlgebra A M))) a * ℓW w := hℓf
  let gW : M →+ k[X] :=
    (AddMonoidHom.mulRight X).comp ((Polynomial.C : k →+* k[X]).toAddMonoidHom.comp ℓW)
  have hgW : ∀ (a : A) (w : M), gW (a • w) =
      (C.comp (f.comp (algebraMap A (SymmetricAlgebra A M)))) a * gW w :=
    weightMap_semilinear (f.comp (algebraMap A (SymmetricAlgebra A M))) ℓW hℓW
  let Φ : SymmetricAlgebra A M →+* k[X] :=
    SymmetricAlgebra.liftₛₗ (C.comp (f.comp (algebraMap A (SymmetricAlgebra A M)))) gW hgW
  have hΦa : ∀ a, Φ (algebraMap A (SymmetricAlgebra A M) a) =
      C ((f.comp (algebraMap A (SymmetricAlgebra A M))) a) :=
    SymmetricAlgebra.liftₛₗ_algebraMap _ gW hgW
  have hΦι : ∀ w, Φ (SymmetricAlgebra.ι A M w) = C (f (SymmetricAlgebra.ι A M w)) * X := fun w => by
    rw [SymmetricAlgebra.liftₛₗ_ι]
    rfl
  have hpt : (IsLocalRing.closedPoint k : PrimeSpectrum k) = ⊥ := Subsingleton.elim _ _
  rw [hpt]
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.toIdeal_injective
  have hmap : (affineProjectiveBundle.map (RingHom.id A) T hT q).asHomogeneousIdeal.toIdeal =
      Ideal.comap (SymmetricAlgebra.hironakaGradedMap (RingHom.id A) T).toRingHom
        q.asHomogeneousIdeal.toIdeal := by
    exact rfl
  refine (asHomogeneousIdeal_point_eq_ker f v ht hu hv Φ hΦa hΦι).trans ?_
  refine Eq.trans ?_ hmap.symm
  rw [hq, RingHom.comap_ker]
  refine ker_symmetricAlgebra_weight_hom_eq ev (fun m => ℓ (T m)) c hc
    (Ψ.comp (SymmetricAlgebra.hironakaGradedMap (RingHom.id A) T).toRingHom) Φ
    (fun a => ?_) (fun m => ?_) (fun a => ?_) (fun m => ?_)
  · simp [SymmetricAlgebra.gradedMap_algebraMap, hΨa]
  · simp [SymmetricAlgebra.gradedMap_ι, hΨι]
  · rw [hΦa, RingHom.comp_apply, hfa]
  · rw [hΦι]
    exact congrArg (fun y => C y * X) (hfι m)

/-- A chart point of the projective bundle of `N` whose ideal is the kernel of the weight
homomorphism of `ℓ`, for `ℓ` linear along `ev` and taking the value `1`. -/
theorem exists_point_ideal_eq_ker_weight {A N k : Type} [CommRing A] [AddCommGroup N]
    [Module A N] [Field k] (ev : A →+* k) (ℓ : N →+ k)
    (hℓ : ∀ (a : A) (n : N), ℓ (a • n) = ev a * ℓ n) (w : N) (hw : ℓ w = 1)
    (Ψ : SymmetricAlgebra A N →+* k[X])
    (hΨa : ∀ a, Ψ (algebraMap A (SymmetricAlgebra A N) a) = C (ev a))
    (hΨι : ∀ n, Ψ (SymmetricAlgebra.ι A N n) = C (ℓ n) * X) :
    ∃ q : affineProjectiveBundle A N, q.asHomogeneousIdeal.toIdeal = RingHom.ker Ψ := by
  set f : SymmetricAlgebra A N →+* k := SymmetricAlgebra.liftₛₗ ev ℓ hℓ with hf
  have hfa : ∀ a, f (algebraMap A (SymmetricAlgebra A N) a) = ev a := fun a =>
    SymmetricAlgebra.liftₛₗ_algebraMap ev ℓ hℓ a
  have hfι : ∀ n, f (SymmetricAlgebra.ι A N n) = ℓ n := fun n =>
    SymmetricAlgebra.liftₛₗ_ι ev ℓ hℓ n
  have hfw : f (SymmetricAlgebra.ι A N w) = 1 := (hfι w).trans hw
  have hu : IsUnit (f (SymmetricAlgebra.ι A N w)) := by
    rw [hfw]
    exact isUnit_one
  have ht : SymmetricAlgebra.ι A N w ∈ _root_.SymmetricAlgebra.grading A N 1 :=
    SymmetricAlgebra.ι_mem_grading_one w
  exact ⟨Stacks.ProjPoint.point (_root_.SymmetricAlgebra.grading A N) f
      (SymmetricAlgebra.ι A N w) ht Nat.one_pos hu (⊥ : PrimeSpectrum k),
    asHomogeneousIdeal_point_eq_ker f w ht hu hfw Ψ (fun a => by rw [hΨa, hfa])
      (fun n => by rw [hΨι, hfι])⟩

/-- A polynomial family of chart points: a map `F : M → k[X]`, linear along `ev`, with a
vector `w` of value `1`, gives a morphism from the affine line to the chart over the base
point, whose fibre at `t` is `P(T) q` whenever `F` evaluated at `t` is a nonzero multiple of
`ℓ ∘ T` and `q` has the weight ideal of `ℓ`. -/
theorem exists_chart_family {A M k : Type} [CommRing A] [AddCommGroup M] [Module A M] [Field k]
    (ev : A →+* k) (F : M →+ k[X])
    (hF : ∀ (a : A) (m : M), F (a • m) = C (ev a) * F m) (w : M) (hw : F w = 1) :
    ∃ qF : Spec (CommRingCat.of k[X]) ⟶ affineProjectiveBundle A M,
      qF ≫ affineProjectiveBundle.π A M = Spec.map (CommRingCat.ofHom (C.comp ev)) ∧
      ∀ (N : Type) [AddCommGroup N] [Module A N] (T : M →ₗ[A] N)
        (hT : Submodule.span A (Set.range T) = ⊤) (ℓ : N → k) (c : k), c ≠ 0 →
        ∀ t : k, (∀ m, eval t (F m) = c * ℓ (T m)) →
        ∀ (q : affineProjectiveBundle A N) (Ψ : SymmetricAlgebra A N →+* k[X]),
          (∀ a, Ψ (algebraMap A (SymmetricAlgebra A N) a) = C (ev a)) →
          (∀ n, Ψ (SymmetricAlgebra.ι A N n) = C (ℓ n) * X) →
          q.asHomogeneousIdeal.toIdeal = RingHom.ker Ψ →
          (Spec.map (CommRingCat.ofHom (aeval t).toRingHom) ≫ qF) (IsLocalRing.closedPoint k) =
            affineProjectiveBundle.map (RingHom.id A) T hT q := by
  set Φ : SymmetricAlgebra A M →+* k[X] := SymmetricAlgebra.liftₛₗ (C.comp ev) F hF with hΦ
  have hΦa : ∀ a, Φ (algebraMap A (SymmetricAlgebra A M) a) = C (ev a) := fun a =>
    SymmetricAlgebra.liftₛₗ_algebraMap (C.comp ev) F hF a
  have hΦι : ∀ m, Φ (SymmetricAlgebra.ι A M m) = F m := fun m =>
    SymmetricAlgebra.liftₛₗ_ι (C.comp ev) F hF m
  have ht : SymmetricAlgebra.ι A M w ∈ _root_.SymmetricAlgebra.grading A M 1 :=
    SymmetricAlgebra.ι_mem_grading_one w
  have hu : IsUnit (Φ (SymmetricAlgebra.ι A M w)) := by
    rw [hΦι, hw]
    exact isUnit_one
  refine ⟨Stacks.ProjPoint.point (_root_.SymmetricAlgebra.grading A M) Φ
    (SymmetricAlgebra.ι A M w) ht Nat.one_pos hu, ?_, ?_⟩
  · unfold affineProjectiveBundle.π
    rw [← Category.assoc, Stacks.ProjPoint.point_comp_toSpecZero, ← Spec.map_comp]
    refine congrArg (fun g => Spec.map g) (CommRingCat.hom_ext (RingHom.ext fun a => ?_))
    exact hΦa a
  · intro N _ _ T hT ℓ c hc t hFt q Ψ hΨa hΨι hq
    have hfι : ∀ m, ((aeval t).toRingHom.comp Φ) (SymmetricAlgebra.ι A M m) = eval t (F m) := by
      intro m
      rw [RingHom.comp_apply, hΦι]
      exact congrFun (coe_aeval_eq_eval t) (F m)
    rw [Stacks.ProjPoint.SpecMap_comp_point]
    refine point_weightHom_eq_map T hT ev ℓ c hc q Ψ hΨa hΨι hq _ (fun a => ?_)
      (fun m => (hfι m).trans (hFt m)) w (by rw [hfι, hw, eval_one]) ht _
    rw [RingHom.comp_apply, hΦa]
    exact aeval_C t (ev a)

/-- A chart point with the weight ideal of `ℓ` is fixed by `P(T)` when `T` multiplies `ℓ` by a
nonzero scalar. -/
theorem affineProjectiveBundle_map_eq_self_of_weight {A M k : Type} [CommRing A]
    [AddCommGroup M] [Module A M] [Field k] (T : M →ₗ[A] M)
    (hT : Submodule.span A (Set.range T) = ⊤) (ev : A →+* k) (ℓ : M → k) (c : k) (hc : c ≠ 0)
    (hTℓ : ∀ m, ℓ (T m) = c * ℓ m) (q : affineProjectiveBundle A M)
    (Ψ : SymmetricAlgebra A M →+* k[X])
    (hΨa : ∀ a, Ψ (algebraMap A (SymmetricAlgebra A M) a) = C (ev a))
    (hΨι : ∀ m, Ψ (SymmetricAlgebra.ι A M m) = C (ℓ m) * X)
    (hq : q.asHomogeneousIdeal.toIdeal = RingHom.ker Ψ) :
    affineProjectiveBundle.map (RingHom.id A) T hT q = q := by
  apply ProjectiveSpectrum.ext
  apply HomogeneousIdeal.toIdeal_injective
  show Ideal.comap (SymmetricAlgebra.hironakaGradedMap (RingHom.id A) T).toRingHom
    q.asHomogeneousIdeal.toIdeal = q.asHomogeneousIdeal.toIdeal
  rw [hq, RingHom.comap_ker]
  refine ker_symmetricAlgebra_weight_hom_eq ev ℓ c hc Ψ
    (Ψ.comp (SymmetricAlgebra.hironakaGradedMap (RingHom.id A) T).toRingHom) hΨa hΨι
    (fun a => ?_) (fun m => ?_)
  · simp [SymmetricAlgebra.gradedMap_algebraMap, hΨa]
  · simp [SymmetricAlgebra.gradedMap_ι, hΨι, hTℓ]

end HodgeAtoms
