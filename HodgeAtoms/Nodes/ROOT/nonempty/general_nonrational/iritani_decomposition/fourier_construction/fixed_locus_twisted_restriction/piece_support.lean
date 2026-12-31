module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chow_point
public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack TauCeti.AlgebraicGeometry
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
open scoped Classical

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero summand of the degree-filtered component partition comes from
a complex point of the matching stack lying in that component. -/
theorem bigJFixed_piece_support {M : Type*} [AddCommMonoid M] {H : Type*}
    {a b : H} {Q : StackOver S} {R : StackInGroupoids.{0}}
    (π : a = b → StackInGroupoids.Hom Q.X R)
    (c : ConnectedComponents (StackPoints R))
    (piece : a = b → M)
    (data : ∀ h, ∃ D : ClosedSubstack Q.X,
      (∀ (U : Scheme.{0}) (x : Q.X.toSchPseudofunctor.obj ⟨op U⟩),
        D.objects.prop ⟨op U⟩ x ↔ ∀ u : U,
          ConnectedComponents.mk (show StackPoints R from
            stackPointsMap (π h) (StackPoints.ofObj x u)) = c) ∧
      IsSeparatedDMFiniteType (D.toStackOver Q) ∧
      ∃ (k : ℤ) (z : rationalChowGroup (D.toStackOver Q).X k)
        (v : rationalChowGroup (D.toStackOver Q).X k →+ M), piece h = v z)
    (hn : (if h : a = b then piece h else 0) ≠ 0) :
    ∃ h : a = b, ∃ x : Q.X.toSchPseudofunctor.obj ⟨op S⟩, Q.str x = 𝟙 S ∧
      ∀ u : S, ConnectedComponents.mk (show StackPoints R from
        stackPointsMap (π h) (StackPoints.ofObj x u)) = c := by
  split at hn
  · rename_i h
    obtain ⟨D, hc, hG, k, z, val, he⟩ := data h
    have hz : z ≠ 0 := fun e => hn (he.trans (by rw [e, map_zero]))
    obtain ⟨v,hv⟩ := bigJFixed_chow_point hG hz
    let j := D.inclusionOver Q
    exact ⟨h, (j.left.app ⟨op S⟩).toFunctor.obj v, (j.str_app S v).trans hv, (hc _ _).mp v.2⟩
  · exact (hn rfl).elim

end HodgeAtoms
