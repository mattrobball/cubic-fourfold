module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.branch_field_points

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- Field points lying on the fibre agree exactly when evaluation agrees
on all tuples of residues indexed by the points of the fibre. -/
theorem regularSpecialization_fibreEvaluation {X : Scheme.{0}} {S : Set X}
    {F : Type} [Field F] (x y : S)
    (u : X.residueField x.val ⟶ CommRingCat.of F)
    (v : X.residueField y.val ⟶ CommRingCat.of F) :
    (∀ a : ∀ i : S, X.residueField i.val, u (a x) = v (a y)) ↔
      Spec.map u ≫ X.fromSpecResidueField x.val =
        Spec.map v ≫ X.fromSpecResidueField y.val := by
  classical
  constructor
  · intro h
    have e : x = y := by
      by_contra hn
      have he := h (Pi.single x 1)
      rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hn), map_one, map_zero] at he
      exact one_ne_zero he
    subst y
    have huv : u = v := by
      ext r
      have he := h (Pi.single x r)
      rw [Pi.single_eq_same] at he
      exact he
    rw [huv]
  · intro h
    have e : (⟨x.val, u⟩ : Σ z : X, X.residueField z ⟶ CommRingCat.of F) = ⟨y.val, v⟩ :=
      (Scheme.SpecToEquivOfField F X).symm.injective h
    have ex : x = y := Subtype.ext (congrArg Sigma.fst e)
    subst y
    have huv : u = v := eq_of_heq (Sigma.mk.inj e).2
    intro a
    rw [huv]

end HodgeAtoms
