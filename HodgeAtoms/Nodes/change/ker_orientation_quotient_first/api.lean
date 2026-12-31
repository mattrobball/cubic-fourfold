module

public import HodgeAtoms.Nodes.change.ker_orientation_quotient_first
import all HodgeAtoms.Nodes.change.ker_orientation_quotient_first

public section

namespace HodgeAtoms

open Module

variable {R A B C : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {f : A →ₗ[R] B} {g : B →ₗ[R] C} {m n : ℕ}

/-- The quotient-first kernel orientation is the kernel orientation of the block-swapped
ambient orientation. -/
theorem kerOrientationQuotientFirst_eq_kerOfExact
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    [Module.Free R A] [Module.Finite R A] [Module.Free R C] [Module.Finite R C]
    (q : Orientation R B (Fin (n + m))) (p : Orientation R C (Fin n))
    (hm : finrank R A = m) (hn : finrank R C = n) :
    kerOrientationQuotientFirst hf hfg hg q p hm hn =
      Orientation.kerOfExact hf hfg hg
        (Orientation.reindex R B
          (finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)) q)
        p hm hn := by
  rfl

end HodgeAtoms
