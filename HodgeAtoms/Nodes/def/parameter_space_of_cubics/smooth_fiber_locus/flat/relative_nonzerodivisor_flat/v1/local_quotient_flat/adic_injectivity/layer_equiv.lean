module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.local_quotient_flat.adic_injectivity.layer_equiv.flat_subquotient
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.local_quotient_flat.adic_injectivity.layer_equiv.quotient_scalar_descent
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Flat.Basic

/-! # Flat base change of successive maximal-ideal layers

The residue-field module structure is constructed together with the comparison.
Its scalar formula specifies the canonical action on the module quotient.
-/

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Flat base change identifies each positive maximal-ideal layer with the tensor
product over the residue field, with the canonical scalar and pure-tensor formulas. -/
@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.local_quotient_flat.adic_injectivity.layer_equiv"]
theorem exists_flatAdicLayerEquiv
    {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] (φ : A →+* B) :
    let : Algebra A B := φ.toAlgebra
    Module.Flat A B → ∀ (n : ℕ), 1 ≤ n →
      let m := IsLocalRing.maximalIdeal A
      let J := m.map φ
      let V := (m ^ n : Ideal A) ⧸ Submodule.comap (m ^ n).subtype (m ^ (n + 1))
      let : Algebra (A ⧸ m) (B ⧸ J) :=
        Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
      ∃ s : Module (A ⧸ m) V, let := s
        (∀ (r : A) (a : (m ^ n : Ideal A)),
          Ideal.Quotient.mk m r • (Submodule.Quotient.mk a : V) =
            Submodule.Quotient.mk (r • a)) ∧
        ∃ e : (B ⧸ J) ⊗[A ⧸ m] V ≃ₗ[B]
            (J ^ n : Ideal B) ⧸ Submodule.comap (J ^ n).subtype (J ^ (n + 1)),
          ∀ (b : B) (a : (m ^ n : Ideal A)),
            e (Ideal.Quotient.mk J b ⊗ₜ[A ⧸ m] Submodule.Quotient.mk a) =
              Submodule.Quotient.mk
                (⟨b * φ a, (J ^ n).mul_mem_left b (by
                  rw [← Ideal.map_pow]
                  exact Ideal.mem_map_of_mem φ a.property)⟩ : (J ^ n : Ideal B)) := by
  let : Algebra A B := φ.toAlgebra
  dsimp only
  intro hflat n _hn
  let m := IsLocalRing.maximalIdeal A
  let J := m.map φ
  let K := Submodule.comap (m ^ n).subtype (m ^ (n + 1))
  let V := (m ^ n : Ideal A) ⧸ K
  let : Algebra (A ⧸ m) (B ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have hV : Module.IsTorsionBySet A V m := by
    apply (Module.isTorsionBySet_quotient_iff K m).mpr
    intro a r hr
    change r * (a : A) ∈ m ^ (n + 1)
    rw [pow_succ']
    exact Ideal.mul_mem_mul hr a.property
  let s : Module (A ⧸ m) V := hV.module
  refine ⟨s, ?_, ?_⟩
  · intro r a
    rfl
  obtain ⟨d, hd, _⟩ := quotientScalarDescent φ m V
  have hbase := exists_flatIdealSubquotientEquiv φ hflat
    (m ^ n) (m ^ (n + 1)) (Ideal.pow_le_pow_right (Nat.le_succ n))
  have hf' : ∃ f : B ⊗[A] V ≃ₗ[B]
      (J ^ n : Ideal B) ⧸ Submodule.comap (J ^ n).subtype (J ^ (n + 1)),
      ∀ (b : B) (a : (m ^ n : Ideal A)), f (b ⊗ₜ[A] Submodule.Quotient.mk a) =
        Submodule.Quotient.mk
          (⟨b * φ a, (J ^ n).mul_mem_left b (by
            rw [← Ideal.map_pow]
            exact Ideal.mem_map_of_mem φ a.property)⟩ : (J ^ n : Ideal B)) := by
    obtain ⟨f, hf⟩ := hbase
    let IB := (m ^ n).map φ
    let LB := (m ^ (n + 1)).map φ
    let Q := Submodule.comap IB.subtype LB
    let Q' := Submodule.comap (J ^ n).subtype (J ^ (n + 1))
    have hI : IB = J ^ n := Ideal.map_pow φ m n
    have hL : LB = J ^ (n + 1) := Ideal.map_pow φ m (n + 1)
    let eI : IB ≃ₗ[B] (J ^ n : Ideal B) := LinearEquiv.ofEq IB (J ^ n) hI
    have hQ : Q.map eI.toLinearMap = Q' := by
      apply le_antisymm
      · rintro _ ⟨x, hx, rfl⟩
        change (eI x : B) ∈ J ^ (n + 1)
        change (x : B) ∈ LB at hx
        change (x : B) ∈ J ^ (n + 1)
        exact hL ▸ hx
      · intro y hy
        refine ⟨eI.symm y, ?_, eI.apply_symm_apply y⟩
        change (eI.symm y : B) ∈ LB
        change (y : B) ∈ J ^ (n + 1) at hy
        change (y : B) ∈ LB
        exact hL.symm ▸ hy
    let q := Submodule.Quotient.equiv Q Q' eI hQ
    refine ⟨f.trans q, ?_⟩
    intro b a
    change q (f _) = _
    rw [hf]
    rfl
  obtain ⟨f, hf⟩ := hf'
  refine ⟨d.trans f, ?_⟩
  intro b a
  change f (d _) = _
  exact (congrArg f (hd b (Submodule.Quotient.mk a))).trans (hf b a)

end HodgeAtoms
