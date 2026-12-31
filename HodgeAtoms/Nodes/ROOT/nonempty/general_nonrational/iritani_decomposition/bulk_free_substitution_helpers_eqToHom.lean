module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.AlgCat.Basic
public import Mathlib.Basic.Complex.Basic

public section

namespace HodgeAtoms

/-- Transport of an element across an AlgCat identification `X = AlgCat.of ℂ T` agrees with
any heterogeneously equal concrete element. Proved by substituting the identification. -/
theorem eqToHom_hom_eq_of_heq {X : AlgCat.{0} ℂ} {T : Type} [Ring T] [Algebra ℂ T]
    (h : X = AlgCat.of ℂ T) {x : X} {y : T} (hxy : HEq y x) :
    (CategoryTheory.eqToHom h).hom x = y := by
  subst h
  have hyx : y = x := eq_of_heq hxy
  subst hyx
  rfl

/-- Transport of a function value across an AlgCat identification. -/
theorem eqToHom_hom_fun_apply {X : AlgCat.{0} ℂ} {T : Type} [Ring T] [Algebra ℂ T]
    (h : X = AlgCat.of ℂ T) {α : Type} {g : α → X} {f : α → T} (hfg : HEq f g) (a : α) :
    (CategoryTheory.eqToHom h).hom (g a) = f a := by
  subst h
  have hfg' : f = g := eq_of_heq hfg
  subst hfg'
  rfl

/-- Transport in the other direction across an AlgCat identification. -/
theorem eqToHom_symm_hom_apply_of_heq {X : AlgCat.{0} ℂ} {T : Type} [Ring T]
    [Algebra ℂ T] (h : X = AlgCat.of ℂ T) {x : X} {y : T} (hxy : HEq y x) :
    (CategoryTheory.eqToHom h.symm).hom y = x := by
  subst h
  have hyx : y = x := eq_of_heq hxy
  subst hyx
  rfl

/-- From an AlgCat identification of a completion with `T`, a scalar map `s` heterogeneously
equal to a canonical scalar `s₀`, and generators equal to `s₀` of the Laurent monomials for
`z` and `a`, the transported values recover `s`, `z` and `a`. -/
theorem eqToHom_scalar_generators_z_a {X : AlgCat.{0} ℂ} {T : Type} [Ring T] [Algebra ℂ T]
    {K : Type} (h : X = AlgCat.of ℂ T) (s : K → T) (s0 : K → X) (hscalar : HEq s s0)
    (z a : T) (Gz Ga : X) (hz : HEq z Gz) (ha : HEq a Ga)
    (z0 a0 : K) (hzG : Gz = s0 z0) (haG : Ga = s0 a0) :
    (∀ f : K, s f = (CategoryTheory.eqToHom h).hom (s0 f)) ∧
      s z0 = z ∧ s a0 = a := by
  have hs : ∀ f : K, s f = (CategoryTheory.eqToHom h).hom (s0 f) :=
    fun f => (eqToHom_hom_fun_apply h hscalar f).symm
  refine ⟨hs, ?_, ?_⟩
  · rw [hs, ← hzG, eqToHom_hom_eq_of_heq h hz]
  · rw [hs, ← haG, eqToHom_hom_eq_of_heq h ha]

end HodgeAtoms
