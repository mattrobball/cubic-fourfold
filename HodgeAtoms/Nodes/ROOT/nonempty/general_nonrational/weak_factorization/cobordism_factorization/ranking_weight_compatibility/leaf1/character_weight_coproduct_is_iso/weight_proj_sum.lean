module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

public section

namespace HodgeAtoms

/-- Every vector of a comodule over the group algebra of the rank-one character lattice is the
finite sum of its weight projections. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf1.character_weight_coproduct_is_iso.weight_proj_sum"]
theorem comodule_eq_sum_weightProj_rankOne {R : Type} [CommRing R]
    (V : Type) [AddCommGroup V] [Module R V]
    [TauCeti.Comodule R (MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ))) V] (v : V) :
    ∃ t : Finset ℤ,
      (∀ b ∉ t, TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1)) V
          (Multiplicative.ofAdd (α := Fin 1 →₀ ℤ) (Finsupp.single (0 : Fin 1) b)) v = 0) ∧
      v = ∑ b ∈ t, TauCeti.Comodule.weightProj R (TauCeti.SplitTorus.characterGroup (Fin 1)) V
          (Multiplicative.ofAdd (α := Fin 1 →₀ ℤ) (Finsupp.single (0 : Fin 1) b)) v := by
  classical
  set f := TauCeti.Comodule.weightDecomposition R (TauCeti.SplitTorus.characterGroup (Fin 1)) V v
    with hf
  let e : Multiplicative (Fin 1 →₀ ℤ) → ℤ := fun g => (Multiplicative.toAdd g) 0
  have he : ∀ g : Multiplicative (Fin 1 →₀ ℤ),
      Multiplicative.ofAdd (α := Fin 1 →₀ ℤ) (Finsupp.single (0 : Fin 1) (e g)) = g := by
    intro g
    apply Multiplicative.toAdd.injective
    refine Finsupp.ext fun i => ?_
    fin_cases i
    simp [e]
  have heinj : Function.Injective e := fun g h hgh => by rw [← he g, ← he h, hgh]
  refine ⟨f.support.image e, ?_, ?_⟩
  · intro b hb
    rw [← TauCeti.Comodule.weightDecomposition_apply, ← hf]
    by_contra hne
    apply hb
    refine Finset.mem_image.mpr ⟨_, Finsupp.mem_support_iff.mpr hne, ?_⟩
    simp [e]
  · rw [Finset.sum_image (fun g _ h _ hgh => heinj hgh)]
    conv_lhs => rw [← TauCeti.Comodule.weightDecomposition_sum (R := R)
      (G := TauCeti.SplitTorus.characterGroup (Fin 1)) (V := V) v]
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [he g, ← TauCeti.Comodule.weightDecomposition_apply]

end HodgeAtoms
