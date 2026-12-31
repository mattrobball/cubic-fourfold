module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Ideal.Basic

public noncomputable section

namespace HodgeAtoms.Stack

universe u

/-- For a commutative ring `R` and ideals `I`, `J`, the module `K` of the section expansion:
`(Hom(I, R) × Hom(J, R))` modulo the span of the pair of inclusions
`(I.subtype, J.subtype)`. This is transparently the underlying quotient module, so it carries the
quotient module structure. -/
abbrev expansionModule (R : Type u) [CommRing R] (I J : Ideal R) : Type u :=
  ((I →ₗ[R] R) × (J →ₗ[R] R)) ⧸ Submodule.span R {(I.subtype, J.subtype)}

/-- The first canonical map `Hom(I, R) → K`. -/
def expansionModuleE1 (R : Type u) [CommRing R] (I J : Ideal R) :
    (I →ₗ[R] R) →ₗ[R] expansionModule R I J :=
  (Submodule.mkQ (Submodule.span R {(I.subtype, J.subtype)})).comp
    (LinearMap.inl R (I →ₗ[R] R) (J →ₗ[R] R))

/-- The second canonical map `Hom(J, R) → K`. -/
def expansionModuleE2 (R : Type u) [CommRing R] (I J : Ideal R) :
    (J →ₗ[R] R) →ₗ[R] expansionModule R I J :=
  (Submodule.mkQ (Submodule.span R {(I.subtype, J.subtype)})).comp
    (LinearMap.inr R (I →ₗ[R] R) (J →ₗ[R] R))

/-- The two inclusions satisfy `e1(I.subtype) + e2(J.subtype) = 0` in `K`. -/
theorem expansionModule_relation (R : Type u) [CommRing R] (I J : Ideal R) :
    expansionModuleE1 R I J I.subtype + expansionModuleE2 R I J J.subtype = 0 := by
  let p : Submodule R ((I →ₗ[R] R) × (J →ₗ[R] R)) :=
    Submodule.span R {(I.subtype, J.subtype)}
  change Submodule.mkQ p (I.subtype, (0 : J →ₗ[R] R)) +
    Submodule.mkQ p ((0 : I →ₗ[R] R), J.subtype) = 0
  rw [← map_add]
  have hpair : (I.subtype, (0 : J →ₗ[R] R)) + ((0 : I →ₗ[R] R), J.subtype) =
      (I.subtype, J.subtype) := by
    simp
  rw [hpair]
  exact (Submodule.Quotient.mk_eq_zero (p := p)).mpr
    (Submodule.subset_span (Set.mem_singleton _))

/-- The two canonical maps `e1` and `e2` are jointly surjective onto `K`. -/
theorem expansionModule_e1_add_e2_surjective (R : Type u) [CommRing R] (I J : Ideal R)
    (k : expansionModule R I J) :
    ∃ (a : I →ₗ[R] R) (b : J →ₗ[R] R),
      expansionModuleE1 R I J a + expansionModuleE2 R I J b = k := by
  let p : Submodule R ((I →ₗ[R] R) × (J →ₗ[R] R)) :=
    Submodule.span R {(I.subtype, J.subtype)}
  obtain ⟨⟨a, b⟩, rfl⟩ := Submodule.mkQ_surjective p k
  refine ⟨a, b, ?_⟩
  change Submodule.mkQ p (a, (0 : J →ₗ[R] R)) +
    Submodule.mkQ p ((0 : I →ₗ[R] R), b) = Submodule.mkQ p (a, b)
  rw [← map_add]
  congr 1
  apply Prod.ext <;> simp

/-- The universal property of `K`: a pair of linear maps out of `Hom(I, R)` and `Hom(J, R)`
killing `(I.subtype, J.subtype)` factors uniquely through `K`. -/
theorem expansionModule_lift (R : Type u) [CommRing R] (I J : Ideal R)
    {N : Type u} [AddCommGroup N] [Module R N]
    (f : (I →ₗ[R] R) →ₗ[R] N) (g : (J →ₗ[R] R) →ₗ[R] N)
    (hfg : f I.subtype + g J.subtype = 0) :
    ∃! h : expansionModule R I J →ₗ[R] N,
      h.comp (expansionModuleE1 R I J) = f ∧
        h.comp (expansionModuleE2 R I J) = g := by
  let x : (I →ₗ[R] R) × (J →ₗ[R] R) := (I.subtype, J.subtype)
  let F : ((I →ₗ[R] R) × (J →ₗ[R] R)) →ₗ[R] N :=
    f.comp (LinearMap.fst R (I →ₗ[R] R) (J →ₗ[R] R)) +
      g.comp (LinearMap.snd R (I →ₗ[R] R) (J →ₗ[R] R))
  have hFx : F x = 0 := by
    change f I.subtype + g J.subtype = 0
    exact hfg
  let h : expansionModule R I J →ₗ[R] N :=
    Submodule.liftQSpanSingleton x F hFx
  have hh1 : h.comp (expansionModuleE1 R I J) = f := by
    apply LinearMap.ext
    intro a
    change Submodule.liftQSpanSingleton x F hFx
      (Submodule.Quotient.mk (a, (0 : J →ₗ[R] R))) = f a
    rw [Submodule.liftQSpanSingleton_apply]
    change f a + g 0 = f a
    simp
  have hh2 : h.comp (expansionModuleE2 R I J) = g := by
    apply LinearMap.ext
    intro b
    change Submodule.liftQSpanSingleton x F hFx
      (Submodule.Quotient.mk ((0 : I →ₗ[R] R), b)) = g b
    rw [Submodule.liftQSpanSingleton_apply]
    change f 0 + g b = g b
    simp
  refine ⟨h, ⟨hh1, hh2⟩, ?_⟩
  intro h' hh'
  apply LinearMap.ext
  intro k
  obtain ⟨a, b, hk⟩ := expansionModule_e1_add_e2_surjective R I J k
  have h1 : h' (expansionModuleE1 R I J a) = h (expansionModuleE1 R I J a) := by
    rw [← LinearMap.comp_apply, hh'.1, ← LinearMap.comp_apply, hh1]
  have h2 : h' (expansionModuleE2 R I J b) = h (expansionModuleE2 R I J b) := by
    rw [← LinearMap.comp_apply, hh'.2, ← LinearMap.comp_apply, hh2]
  rw [← hk, map_add, map_add, h1, h2]

/-- When `J = ⊤`, `K` is `Hom(I, R)`: the map `e1` is a linear equivalence. -/
noncomputable def expansionModule_top_equiv (R : Type u) [CommRing R] (I : Ideal R) :
    expansionModule R I ⊤ ≃ₗ[R] (I →ₗ[R] R) := by
  let x : (I →ₗ[R] R) × ((⊤ : Ideal R) →ₗ[R] R) := (I.subtype, (⊤ : Ideal R).subtype)
  let oneTop : (⊤ : Ideal R) := ⟨1, by simp⟩
  let evalOne : ((⊤ : Ideal R) →ₗ[R] R) →ₗ[R] R :=
    { toFun := fun b => b oneTop
      map_add' := fun b₁ b₂ => by simp
      map_smul' := fun c b => by simp }
  let mulSub : R →ₗ[R] (I →ₗ[R] R) :=
    { toFun := fun c => c • I.subtype
      map_add' := fun c d => by simp [add_smul]
      map_smul' := fun c d => by simp [smul_smul] }
  let F : ((I →ₗ[R] R) × ((⊤ : Ideal R) →ₗ[R] R)) →ₗ[R] (I →ₗ[R] R) :=
    LinearMap.fst R (I →ₗ[R] R) ((⊤ : Ideal R) →ₗ[R] R) -
      (mulSub.comp evalOne).comp
        (LinearMap.snd R (I →ₗ[R] R) ((⊤ : Ideal R) →ₗ[R] R))
  have hFx : F x = 0 := by
    change I.subtype - ((⊤ : Ideal R).subtype oneTop) • I.subtype = 0
    have hval : (⊤ : Ideal R).subtype oneTop = 1 := rfl
    rw [hval, one_smul, sub_self]
  let h : expansionModule R I ⊤ →ₗ[R] (I →ₗ[R] R) :=
    Submodule.liftQSpanSingleton x F hFx
  let g : (I →ₗ[R] R) →ₗ[R] expansionModule R I ⊤ :=
    expansionModuleE1 R I ⊤
  have hg : h.comp g = LinearMap.id := by
    apply LinearMap.ext
    intro a
    change Submodule.liftQSpanSingleton x F hFx
      (Submodule.Quotient.mk (a, (0 : (⊤ : Ideal R) →ₗ[R] R))) = a
    rw [Submodule.liftQSpanSingleton_apply]
    change a - ((0 : (⊤ : Ideal R) →ₗ[R] R) oneTop) • I.subtype = a
    simp
  have gh : g.comp h = LinearMap.id := by
    apply LinearMap.ext
    intro k
    let p : Submodule R ((I →ₗ[R] R) × ((⊤ : Ideal R) →ₗ[R] R)) :=
      Submodule.span R {(I.subtype, (⊤ : Ideal R).subtype)}
    obtain ⟨⟨a, b⟩, rfl⟩ := Submodule.mkQ_surjective p k
    change expansionModuleE1 R I ⊤
      (Submodule.liftQSpanSingleton x F hFx (Submodule.Quotient.mk (a, b))) =
        Submodule.Quotient.mk (a, b)
    rw [Submodule.liftQSpanSingleton_apply]
    change expansionModuleE1 R I ⊤ (a - (b oneTop) • I.subtype) =
      Submodule.Quotient.mk (a, b)
    have hb : b = (b oneTop) • (⊤ : Ideal R).subtype := by
      apply LinearMap.ext
      intro t
      have ht : t = t.val • oneTop := by
        apply Subtype.ext
        simp [oneTop]
      conv_lhs => rw [ht]
      rw [map_smul]
      simp [smul_eq_mul, mul_comm]
    have hcalc : expansionModuleE1 R I ⊤ (a - (b oneTop) • I.subtype) =
        expansionModuleE1 R I ⊤ a +
          expansionModuleE2 R I ⊤ ((b oneTop) • (⊤ : Ideal R).subtype) := by
      rw [map_sub, map_smul, map_smul]
      have hneg : expansionModuleE1 R I ⊤ I.subtype =
          - expansionModuleE2 R I ⊤ ((⊤ : Ideal R).subtype) :=
        eq_neg_of_add_eq_zero_left (expansionModule_relation R I ⊤)
      rw [hneg, smul_neg, sub_neg_eq_add]
    rw [hcalc, ← hb]
    change Submodule.Quotient.mk (a, (0 : (⊤ : Ideal R) →ₗ[R] R)) +
      Submodule.Quotient.mk ((0 : I →ₗ[R] R), b) = Submodule.Quotient.mk (a, b)
    rw [← Submodule.Quotient.mk_add]
    congr 1
    apply Prod.ext <;> simp
  exact
    { toLinearMap := h
      invFun := expansionModuleE1 R I ⊤
      left_inv := fun x => by
        have hx := congrArg
          (fun φ : expansionModule R I ⊤ →ₗ[R] expansionModule R I ⊤ => φ x) gh
        simpa using hx
      right_inv := fun y => by
        have hy := congrArg
          (fun φ : (I →ₗ[R] R) →ₗ[R] (I →ₗ[R] R) => φ y) hg
        simpa using hy }

end HodgeAtoms.Stack
