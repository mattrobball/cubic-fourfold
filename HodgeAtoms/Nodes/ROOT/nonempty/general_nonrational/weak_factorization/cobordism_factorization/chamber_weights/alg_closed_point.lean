module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.IsField
public import Mathlib.RingTheory.FiniteType
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Jacobson.Ring

public section

namespace HodgeAtoms

/-- A maximal ideal of a finite type `A`-algebra lying over the kernel of a surjection from
`A` onto an algebraically closed field `k` is the kernel of a `k`-point. -/
theorem exists_ringHom_ker_eq_of_isMaximal {A R k : Type*} [CommRing A] [CommRing R] [Field k]
    [IsAlgClosed k] (g : A →+* R) (hg : g.FiniteType) (ev : A →+* k)
    (hev : Function.Surjective ev) (m : Ideal R) [hm : m.IsMaximal]
    (h : RingHom.ker ev ≤ m.comap g) :
    ∃ ψ : R →+* k, RingHom.ker ψ = m ∧ ∀ a, ψ (g a) = ev a := by
  let _ : Field (R ⧸ m) := Ideal.Quotient.field m
  set p : R →+* R ⧸ m := Ideal.Quotient.mk m with hp
  have hker : RingHom.ker ev ≤ RingHom.ker (p.comp g) := fun a ha => by
    rw [RingHom.mem_ker, RingHom.comp_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h ha)
  set e : k →+* R ⧸ m := RingHom.liftOfSurjective ev hev ⟨p.comp g, hker⟩ with he
  have hecomp : e.comp ev = p.comp g :=
    RingHom.liftOfRightInverse_comp ev _ _ ⟨p.comp g, hker⟩
  have hft : e.FiniteType := by
    refine RingHom.FiniteType.of_comp_finiteType (f := ev) ?_
    rw [hecomp]
    exact RingHom.FiniteType.comp
      (RingHom.FiniteType.of_surjective p Ideal.Quotient.mk_surjective) hg
  let _ : Algebra k (R ⧸ m) := e.toAlgebra
  have : Algebra.FiniteType k (R ⧸ m) := hft
  have : Module.Finite k (R ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (R ⧸ m)
  have hbij : Function.Bijective (algebraMap k (R ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  set i := RingEquiv.ofBijective (algebraMap k (R ⧸ m)) hbij with hi
  refine ⟨i.symm.toRingHom.comp p, ?_, fun a => ?_⟩
  · ext r
    rw [RingHom.mem_ker, RingHom.comp_apply, ← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff i.symm.toRingHom i.symm.injective
  · change i.symm (p (g a)) = ev a
    rw [i.symm_apply_eq]
    exact (RingHom.congr_fun hecomp a).symm

end HodgeAtoms
