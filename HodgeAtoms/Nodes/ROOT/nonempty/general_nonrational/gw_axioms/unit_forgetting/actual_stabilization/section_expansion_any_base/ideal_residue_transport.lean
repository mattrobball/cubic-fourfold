module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
import TauCeti.Algebra.Module.Submodule.Map

public section



namespace HodgeAtoms.Stack

universe u

/-- The description of the dual quotient by the residue ring is invariant
under a change of coordinates on the ambient ring. -/
theorem idealResidue_equiv_of_comap {R S : Type u} [CommRing R] [CommRing S]
    (e : R →+* S) {i : S →+* R} [RingHomInvPair e i] [RingHomInvPair i e]
    (I : Ideal S)
    (h : Nonempty (((I.comap e →ₗ[R] R) ⧸ Submodule.span R {(I.comap e).subtype}) ≃ₗ[R]
      R ⧸ I.comap e)) :
    Nonempty (((I →ₗ[S] S) ⧸ Submodule.span S {I.subtype}) ≃ₗ[S] S ⧸ I) := by
  obtain ⟨c⟩ := h
  let t : R ≃ₛₗ[e] S := (RingHomInvPair.toRingEquiv e i).toSemilinearEquiv
  let u (K : Ideal S) : K.comap e ≃ₛₗ[e] K :=
    { toFun := fun x => ⟨e x, x.property⟩
      invFun := fun y => ⟨i y, by
        change e (i y) ∈ K
        rw [RingHomInvPair.comp_apply_eq]
        exact y.property⟩
      left_inv := fun x => Subtype.ext (RingHomInvPair.comp_apply_eq (x := x.val))
      right_inv := fun y => Subtype.ext (RingHomInvPair.comp_apply_eq (x := y.val))
      map_add' := fun x y => Subtype.ext (map_add e x.val y.val)
      map_smul' := fun a x => Subtype.ext (map_mul e a x.val) }
  let d (K : Ideal S) : (K.comap e →ₗ[R] R) ≃ₛₗ[e] (K →ₗ[S] S) :=
    LinearEquiv.arrowCongr (σ₁₂' := e) (σ₂₁' := i) (u K) t
  have hd (K : Ideal S) (f : K.comap e →ₗ[R] R) (x : K.comap e) :
      d K f (u K x) = e (f x) := by
    change t (f ((u K).symm (u K x))) = e (f x)
    rw [LinearEquiv.symm_apply_apply]
    rfl
  have hsub (K : Ideal S) : d K (K.comap e).subtype = K.subtype := by
    apply LinearMap.ext
    intro y
    obtain ⟨x, rfl⟩ := (u K).surjective y
    exact hd K _ x
  have hp : (Submodule.span R {(I.comap e).subtype}).map (d I).toLinearMap =
      Submodule.span S {I.subtype} := by
    rw [Submodule.map_span_singleton]
    exact congrArg (fun z => Submodule.span S {z}) (hsub I)
  have hq : Submodule.map t.toLinearMap (I.comap e) = I := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · intro hy
      obtain ⟨x, rfl⟩ := t.surjective y
      exact ⟨x, hy, rfl⟩
  let a := (Submodule.Quotient.equiv _ _ (d I) hp).symm
  let b := Submodule.Quotient.equiv _ _ t hq
  exact ⟨{
    toEquiv := (a.toEquiv.trans c.toEquiv).trans b.toEquiv
    map_add' := fun x y => by
      change b (c (a (x + y))) = b (c (a x)) + b (c (a y))
      rw [map_add, map_add, map_add]
    map_smul' := fun s x => by
      change b (c (a (s • x))) = s • b (c (a x))
      rw [a.map_smulₛₗ, c.map_smul, b.map_smulₛₗ, RingHomInvPair.comp_apply_eq] }⟩

end HodgeAtoms.Stack
