module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Derivation.ToSquareZero

public section
namespace HodgeAtoms.Stack

/-- A conormal comparison differing from an arbitrary smooth lift by a derivation is realized on the first neighbourhood. The lift carries both the defining ideal and any intermediate ideal to their prescribed extensions. -/
theorem coneSpecialization_adjustJet {k R A σ : Type} [CommRing k] [CommRing R] [CommRing A]
    [Algebra k R] [Algebra k A] [Algebra.Smooth k R]
    (I J : Ideal A) (le : I ≤ J) (U V : Ideal R) (uv : U ≤ V)
    (γ : σ → R) (gen : U = Ideal.span (Set.range γ))
    (a : R →ₐ[k] A ⧸ I) (hv : V.map a.toRingHom = J.map (Ideal.Quotient.mk I))
    (b : σ → A ⧸ I ^ 2) (hb : Ideal.span (Set.range b) = I.map (Ideal.Quotient.mk (I ^ 2))) :
    let p := Ideal.Quotient.factorₐ k (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0))
    (∀ f : R →ₐ[k] A ⧸ I ^ 2, p.comp f = a →
      letI := f.toAlgebra
      ∃ d : Derivation k R I.cotangentIdeal, ∀ i, (d (γ i) : A ⧸ I ^ 2) = b i - f (γ i)) →
    ∃ u : R →ₐ[k] A ⧸ I ^ 2, p.comp u = a ∧ (∀ i, u (γ i) = b i) ∧
      U.map u.toRingHom = I.map (Ideal.Quotient.mk (I ^ 2)) ∧
      V.map u.toRingHom = J.map (Ideal.Quotient.mk (I ^ 2)) := by
  intro p delta
  let q := Ideal.Quotient.mk (I ^ 2)
  have hk : RingHom.ker p.toRingHom = I.cotangentIdeal := by
    ext x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, Ideal.mk_mem_cotangentIdeal]
    exact Ideal.Quotient.eq_zero_iff_mem
  have hm : I.cotangentIdeal = I.map q := by
    exact (Ideal.map_comap_of_surjective q Ideal.Quotient.mk_surjective I.cotangentIdeal).symm.trans
      (congrArg (Ideal.map q) I.comap_cotangentIdeal)
  have hs : Function.Surjective p := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨q x, rfl⟩
  have nil : IsNilpotent (RingHom.ker p.toRingHom) := ⟨2, hk ▸ I.cotangentIdeal_square⟩
  let f := Algebra.FormallySmooth.liftOfSurjective a p hs nil
  have hf : p.comp f = a := AlgHom.ext (fun x =>
    Algebra.FormallySmooth.liftOfSurjective_apply a p hs nil x)
  let := f.toAlgebra
  have : IsScalarTower k R (A ⧸ I ^ 2) := IsScalarTower.of_algebraMap_eq fun x => (f.commutes x).symm
  obtain ⟨d, hd⟩ := delta f hf
  let u := liftOfDerivationToSquareZero I.cotangentIdeal I.cotangentIdeal_square d
  have hu (x : R) : u x = (d x : A ⧸ I ^ 2) + f x := rfl
  have hp : p.comp u = a := by
    ext x
    have hz : p (d x) = 0 := RingHom.mem_ker.mp (hk.symm ▸ (d x).property)
    change p (u x) = a x
    rw [hu, map_add, hz, zero_add]
    exact DFunLike.congr_fun hf x
  have he (i : σ) : u (γ i) = b i := by rw [hu, hd, sub_add_cancel]
  have hi : U.map u.toRingHom = I.map q := by
    rw [gen, Ideal.map_span, ← Set.range_comp, show u.toRingHom ∘ γ = b from funext he]
    exact hb
  refine ⟨u, hp, he, hi, ?_⟩
  have eq : (V.map u.toRingHom).map p.toRingHom = (J.map q).map p.toRingHom := by
    rw [Ideal.map_map, Ideal.map_map, show p.toRingHom.comp u.toRingHom = a.toRingHom from
      congrArg AlgHom.toRingHom hp]
    exact hv
  have h := congrArg (Ideal.comap p.toRingHom) eq
  rw [Ideal.comap_map_of_surjective p.toRingHom hs, Ideal.comap_map_of_surjective p.toRingHom hs] at h
  have ke : Ideal.comap p.toRingHom ⊥ = I.map q := hk.trans hm
  rwa [ke, sup_eq_left.mpr (show I.map q ≤ V.map u.toRingHom from hi ▸ Ideal.map_mono uv),
    sup_eq_left.mpr (Ideal.map_mono le)] at h

end HodgeAtoms.Stack
