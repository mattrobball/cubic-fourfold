module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing

public noncomputable section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- Polynomial algebra presentations are preserved by ring pushout, with the same variables.
Adapted from the local polynomial presentation argument in StacksFrontier's
Cotangent.Triangle.BaseChangeComparison. -/
@[blueprint "HodgeAtoms.Stack.towerPolynomialBaseChange"]
theorem towerPolynomialBaseChange {P Q T R : Type u}
    [CommRing P] [CommRing Q] [CommRing T] [CommRing R] [Algebra T R]
    (g : P →+* Q) (a : P →+* T) (w : Q →+* R)
    (hpo : IsPushout (CommRingCat.ofHom g) (CommRingCat.ofHom a)
      (CommRingCat.ofHom w) (CommRingCat.ofHom (algebraMap T R)))
    {ι : Type u} (e : letI := g.toAlgebra; MvPolynomial ι P ≃ₐ[P] Q) :
    Nonempty (MvPolynomial ι T ≃ₐ[T] R) := by
  let _ : Algebra P Q := g.toAlgebra
  have hcomm : ∀ p : P, w (g p) = algebraMap T R (a p) := fun p =>
    congrArg (fun k : CommRingCat.of P ⟶ CommRingCat.of R => k.hom p) hpo.w
  let ψ : MvPolynomial ι T →ₐ[T] R := MvPolynomial.aeval fun i => w (e (MvPolynomial.X i))
  let l : Q →+* MvPolynomial ι T := (MvPolynomial.map a).comp e.symm.toRingHom
  have hl : ∀ p : P, l (g p) = MvPolynomial.C (a p) := by
    intro p
    change (MvPolynomial.map a) (e.symm (algebraMap P Q p)) = MvPolynomial.C (a p)
    rw [AlgEquiv.commutes]
    exact MvPolynomial.map_C a p
  have hw : CommRingCat.ofHom g ≫ CommRingCat.ofHom l =
      CommRingCat.ofHom a ≫ CommRingCat.ofHom (algebraMap T (MvPolynomial ι T)) :=
    CommRingCat.hom_ext (RingHom.ext hl)
  let φ : R →+* MvPolynomial ι T :=
    (hpo.desc (CommRingCat.ofHom l) (CommRingCat.ofHom (algebraMap T (MvPolynomial ι T))) hw).hom
  have hφw : ∀ x : Q, φ (w x) = l x := fun x =>
    congrArg (fun k : CommRingCat.of Q ⟶ CommRingCat.of (MvPolynomial ι T) => k.hom x)
      (hpo.inl_desc _ _ hw)
  have hφv : ∀ t : T, φ (algebraMap T R t) = algebraMap T (MvPolynomial ι T) t := fun t =>
    congrArg (fun k : CommRingCat.of T ⟶ CommRingCat.of (MvPolynomial ι T) => k.hom t)
      (hpo.inr_desc _ _ hw)
  have hψl : ∀ p : MvPolynomial ι P, ψ ((MvPolynomial.map a) p) = w (e p) := by
    have key := MvPolynomial.ringHom_ext
      (f := (ψ : MvPolynomial ι T →+* R).comp (MvPolynomial.map a))
      (g := w.comp (e : MvPolynomial ι P →+* Q))
      (fun p => by
        change ψ ((MvPolynomial.map a) (MvPolynomial.C p)) = w (e (MvPolynomial.C p))
        rw [MvPolynomial.map_C, MvPolynomial.aeval_C]
        change algebraMap T R (a p) = w (e (algebraMap P (MvPolynomial ι P) p))
        rw [e.commutes p]
        exact (hcomm p).symm)
      (fun i => by
        change ψ ((MvPolynomial.map a) (MvPolynomial.X i)) = w (e (MvPolynomial.X i))
        rw [MvPolynomial.map_X]
        exact MvPolynomial.aeval_X _ i)
    exact fun p => congrArg (fun k : MvPolynomial ι P →+* R => k p) key
  refine ⟨AlgEquiv.ofAlgHom ψ { toRingHom := φ, commutes' := hφv } ?_ ?_⟩
  · refine AlgHom.ext fun x => ?_
    change ψ (φ x) = x
    refine congrArg (fun k : CommRingCat.of R ⟶ CommRingCat.of R => k.hom x)
      (hpo.hom_ext (k := CommRingCat.ofHom ((ψ : MvPolynomial ι T →+* R).comp φ))
        (l := CommRingCat.ofHom (RingHom.id R)) ?_ ?_)
    · refine CommRingCat.hom_ext (RingHom.ext fun y => ?_)
      change ψ (φ (w y)) = w y
      rw [hφw]
      change ψ ((MvPolynomial.map a) (e.symm y)) = w y
      rw [hψl, AlgEquiv.apply_symm_apply]
    · refine CommRingCat.hom_ext (RingHom.ext fun t => ?_)
      change ψ (φ (algebraMap T R t)) = algebraMap T R t
      rw [hφv]
      exact MvPolynomial.aeval_C _ t
  · refine AlgHom.ext fun x => ?_
    change φ (ψ x) = x
    refine congrArg (fun k : MvPolynomial ι T →+* MvPolynomial ι T => k x)
      (MvPolynomial.ringHom_ext (f := φ.comp (ψ : MvPolynomial ι T →+* R))
        (g := RingHom.id _) (fun t => ?_) (fun i => ?_))
    · change φ (ψ (MvPolynomial.C t)) = MvPolynomial.C t
      rw [MvPolynomial.aeval_C]
      exact hφv t
    · change φ (ψ (MvPolynomial.X i)) = MvPolynomial.X i
      rw [MvPolynomial.aeval_X, hφw]
      change (MvPolynomial.map a) (e.symm (e (MvPolynomial.X i))) = MvPolynomial.X i
      rw [AlgEquiv.symm_apply_apply]
      exact MvPolynomial.map_X a i
end HodgeAtoms.Stack
