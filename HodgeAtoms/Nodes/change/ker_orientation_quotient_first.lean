module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.LinearAlgebra.Orientation.Exact.Basic

@[expose] public section

namespace HodgeAtoms

open Module

variable {R A B C : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {f : A →ₗ[R] B} {g : B →ₗ[R] C} {m n : ℕ}

/-- The **quotient-first kernel orientation** of a short exact sequence `0 → A → B → C → 0`:
the orientation of `A` determined by moving the `n` quotient positions of `q` past the
`m` kernel positions and applying the kernel-first `Orientation.kerOfExact`. If `c` is a basis
of `C` with orientation `p`, then a basis `a` of `A` is positive if and only if lifts of `c`
along `g` followed by the images under `f` of `a` form a basis of `B` with orientation `q`. -/
@[blueprint "ker_orientation_quotient_first"]
noncomputable def kerOrientationQuotientFirst
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    [Module.Free R A] [Module.Finite R A] [Module.Free R C] [Module.Finite R C]
    (q : Orientation R B (Fin (n + m))) (p : Orientation R C (Fin n))
    (hm : finrank R A = m) (hn : finrank R C = n) : Orientation R A (Fin m) :=
  Orientation.kerOfExact hf hfg hg
    (Orientation.reindex R B
      (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)) q)
    p hm hn

end HodgeAtoms
