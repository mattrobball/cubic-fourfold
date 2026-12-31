module

meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.LinearAlgebra.ExtendByZero

public section

open TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms

local notation "CP" n => Projectivization ℂ (Fin (n + 1) → ℂ)

/-- The zero locus of the last homogeneous coordinate on `CP (m + 1)` is the range of
the zero-extension embedding `j : CP m → CP (m + 1)`, and `j` induces a homeomorphism
from `CP m` onto that zero locus. -/
@[blueprint "projectiveHyperplane_zeroLocus_homeomorph"]
theorem projectiveHyperplane_zeroLocus_homeomorph (m : ℕ) :
    let f := Function.ExtendByZero.linearMap ℂ ℂ
      (Fin.castSucc : Fin (m + 1) → Fin (m + 2))
    let hf : Function.Injective f := by
      intro v w h
      funext i
      have hi := congrFun h i.castSucc
      change Function.extend Fin.castSucc v 0 i.castSucc =
        Function.extend Fin.castSucc w 0 i.castSucc at hi
      rwa [Function.Injective.extend_apply (Fin.castSucc_injective _),
        Function.Injective.extend_apply (Fin.castSucc_injective _)] at hi
    let j : C(CP m, CP (m + 1)) :=
      ⟨Projectivization.map f hf, (Projectivization.contMDiff_map f hf 0).continuous⟩
    {x : CP (m + 1) | Projectivization.homogeneousSection 1
      (MvPolynomial.X (Fin.last (m + 1))) x = 0} = Set.range j ∧
    ∃ e : (CP m) ≃ₜ ↥{x : CP (m + 1) | Projectivization.homogeneousSection 1
      (MvPolynomial.X (Fin.last (m + 1))) x = 0},
      ∀ x : CP m, (e x : CP (m + 1)) = j x := by
  intro f hf j
  have hf_snoc : ∀ v : Fin (m + 1) → ℂ, f v = Fin.snoc v 0 :=
    fun v => Function.ExtendByZero.linearMap_castSucc_apply ℂ v
  have hj_inj : Function.Injective j := by
    intro a b hab
    apply Projectivization.map_injective f hf
    exact hab
  have hzero_map : ∀ y : CP m, Projectivization.homogeneousSection 1
      (MvPolynomial.X (Fin.last (m + 1))) (j y) = 0 := by
    intro y
    show Projectivization.homogeneousSection 1
      (MvPolynomial.X (Fin.last (m + 1))) (Projectivization.map f hf y) = 0
    rw [← Projectivization.mk_rep y, Projectivization.map_mk]
    refine (Projectivization.homogeneousSection_mk_eq_zero_iff
      (MvPolynomial.isHomogeneous_X ℂ (Fin.last (m + 1))) _ _).mpr ?_
    rw [MvPolynomial.eval_X, hf_snoc]
    simp
  have hZrange : {x : CP (m + 1) | Projectivization.homogeneousSection 1
      (MvPolynomial.X (Fin.last (m + 1))) x = 0} = Set.range j := by
    ext x
    constructor
    · intro hx
      have hrep0 : Projectivization.homogeneousSection 1
          (MvPolynomial.X (Fin.last (m + 1)))
          (Projectivization.mk ℂ x.rep x.rep_ne_zero) = 0 := by
        rw [Projectivization.mk_rep]
        exact hx
      have hlast : x.rep (Fin.last (m + 1)) = 0 := by
        have h := (Projectivization.homogeneousSection_mk_eq_zero_iff
          (MvPolynomial.isHomogeneous_X ℂ (Fin.last (m + 1))) x.rep
          x.rep_ne_zero).mp hrep0
        simpa using h
      let w : Fin (m + 1) → ℂ := fun i => x.rep i.castSucc
      have hw : w ≠ 0 := by
        intro hw0
        apply Projectivization.rep_ne_zero x
        funext i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
        · have hk := congrFun hw0 k
          simpa [w] using hk
        · simpa using hlast
      have hfw : f w = x.rep := by
        funext i
        rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩ | rfl
        · rw [hf_snoc]
          simp [w]
        · rw [hf_snoc]
          simp [hlast]
      refine ⟨Projectivization.mk ℂ w hw, ?_⟩
      show Projectivization.map f hf (Projectivization.mk ℂ w hw) = x
      rw [Projectivization.map_mk, ← Projectivization.mk_rep x]
      refine (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr ⟨1, ?_⟩
      simp [hfw]
    · intro hx
      obtain ⟨y, rfl⟩ := hx
      exact hzero_map y
  have hmem : ∀ y : CP m, j y ∈ {x : CP (m + 1) |
      Projectivization.homogeneousSection 1
        (MvPolynomial.X (Fin.last (m + 1))) x = 0} := fun y => hzero_map y
  have hbij : Function.Bijective
      (fun y : CP m => (⟨j y, hmem y⟩ : ↥{x : CP (m + 1) |
        Projectivization.homogeneousSection 1
          (MvPolynomial.X (Fin.last (m + 1))) x = 0})) := by
    constructor
    · intro a b hab
      apply hj_inj
      exact congrArg Subtype.val hab
    · intro z
      have hzrange : (z : CP (m + 1)) ∈ Set.range j := by
        rw [← hZrange]
        exact z.property
      obtain ⟨y, hy⟩ := hzrange
      exact ⟨y, Subtype.ext hy⟩
  let e0 : (CP m) ≃ ↥{x : CP (m + 1) | Projectivization.homogeneousSection 1
      (MvPolynomial.X (Fin.last (m + 1))) x = 0} :=
    Equiv.ofBijective _ hbij
  have hcont : Continuous e0 := Continuous.subtype_mk j.continuous hmem
  refine ⟨hZrange, hcont.homeoOfEquivCompactToT2, fun x => rfl⟩

end HodgeAtoms
