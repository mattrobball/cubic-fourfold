module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ker_orientation_quotient_first

public section

namespace HodgeAtoms

open Module

variable {R A B C : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  {f : A →ₗ[R] B} {g : B →ₗ[R] C} {m n : ℕ}

/-- If lifts of the basis `c` followed by the image of the basis `a` form the basis `b`, then the
quotient-first kernel orientation of the orientations of `b` and `c` is that of `a`. -/
@[blueprint "ker_orientation_quotient_first_basis"]
theorem kerOrientationQuotientFirst_basis
    (hf : Function.Injective f) (hfg : Function.Exact f g) (hg : Function.Surjective g)
    [Module.Free R A] [Module.Finite R A] [Module.Free R C] [Module.Finite R C]
    (hm : finrank R A = m) (hn : finrank R C = n)
    (a : Basis (Fin m) R A) (c : Basis (Fin n) R C) (b : Basis (Fin (n + m)) R B)
    (hbc : ∀ j, g (b (Fin.castAdd m j)) = c j) (hba : ∀ i, b (Fin.natAdd n i) = f (a i)) :
    kerOrientationQuotientFirst hf hfg hg b.orientation c.orientation hm hn = a.orientation := by
  let e : Fin (n + m) ≃ Fin (m + n) :=
    finSumFinEquiv.symm.trans ((Equiv.sumComm (Fin n) (Fin m)).trans finSumFinEquiv)
  have he₁ (i : Fin m) : e.symm (Fin.castAdd n i) = Fin.natAdd n i := by
    simp [e]
  have he₂ (j : Fin n) : e.symm (Fin.natAdd m j) = Fin.castAdd m j := by
    simp [e]
  have hbasis := Orientation.ofExact_orientation hf hfg hg a c (b.reindex e)
    (fun i => by rw [Basis.reindex_apply, he₁, hba])
    (fun j => by rw [Basis.reindex_apply, he₂, hbc]) hm hn
  unfold kerOrientationQuotientFirst
  rw [Orientation.kerOfExact_eq_iff, hbasis]
  exact Basis.orientation_reindex b e

end HodgeAtoms
