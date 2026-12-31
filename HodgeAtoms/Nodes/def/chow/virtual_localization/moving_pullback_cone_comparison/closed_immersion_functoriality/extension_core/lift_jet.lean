module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.RingTheory.Etale.LiftSmoothMap

public section
namespace HodgeAtoms.Stack
open scoped TensorProduct

/-- Lift a map on a prescribed infinitesimal neighbourhood into a smooth ambient chart, preserving the entire neighbourhood under an étale change of source. -/
theorem coneSpecialization_liftJet {k R A : Type} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra.Smooth k R]
    (K : Ideal A) (u : R →ₐ[k] (A ⧸ K)) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra A S),
      let f := algebraMap A S
      let J := K.map f
      let q := Ideal.quotientMap J f Ideal.le_comap_map
      Algebra.Etale A S ∧ Function.Bijective q ∧
      ∃ g : R →+* S, g.comp (algebraMap k R) = f.comp (algebraMap k A) ∧
        ∀ (x : R) (a : A), u x = Ideal.Quotient.mk K a → g x - f a ∈ J := by
  let h : A ⊗[k] R →ₐ[A] (A ⧸ K) :=
    Algebra.TensorProduct.lift (Algebra.ofId A _) u (fun _ _ => Commute.all _ _)
  obtain ⟨S, c, a, et, bij, l, eq⟩ := Stacks.exists_etale_lift_of_smooth K h
  let f := algebraMap A S
  let J := K.map f
  let q := Ideal.quotientMap J f Ideal.le_comap_map
  let g := l.toRingHom.comp (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := R)).toRingHom
  refine ⟨S, c, a, et, bij, g, ?_, ?_⟩
  · ext b
    let i : R →ₐ[k] A ⊗[k] R := Algebra.TensorProduct.includeRight
    change l (i (algebraMap k R b)) = f (algebraMap k A b)
    rw [i.commutes, IsScalarTower.algebraMap_apply k A (A ⊗[k] R), l.commutes]
  · intro x b hx
    have e := DFunLike.congr_fun eq (1 ⊗ₜ[k] x)
    change q (h (1 ⊗ₜ[k] x)) = Ideal.Quotient.mk J (g x) at e
    rw [show h (1 ⊗ₜ[k] x) = u x by simp [h], hx] at e
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_sub, ← e]; exact sub_self _)

end HodgeAtoms.Stack
