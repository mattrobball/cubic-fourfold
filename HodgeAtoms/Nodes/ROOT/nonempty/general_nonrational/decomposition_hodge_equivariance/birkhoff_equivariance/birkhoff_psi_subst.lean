module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.birkhoff_subst_inv_of_pos

public noncomputable section

namespace HodgeAtoms

open scoped Classical

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Inverse-substitution covariance of the reconstructed matrix of the residue comparison is
inherited from the covariance of the inverse matrix and of the coefficient substitution: this is
the forward (Ψ) half of the reconstructed-matrix covariance, packaged for the degeneration
context. -/
theorem birkhoff_psi_subst
    {ιX ιZ : ℕ → Type} (r : ℕ)
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    {D : Type} [AddCommMonoid D]
    (p : Idx(ιX,ιZ,r) → ZMod 2) (e : D →+ ℝ)
    (f : Idx(ιX,ιZ,r) → 𝒮(p,e,LaurentSeries ℂ))
    (U : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r)) ℂ)
    (Ψ ΨF : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r))
      𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (T Ti : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r))
      𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (gv : Idx(ιX,ιZ,r) → 𝒮(p,e,LaurentSeries ℂ))
    (σ τ : 𝒮(p,e,LaurentSeries ℂ) →+* 𝒮(p,e,LaurentSeries ℂ))
    (hTj : T = U.map (loopConstR p e))
    (hTi' : Ti = (Ring.inverse U).map (loopConstR p e))
    (hσOp : ∀ a, NovikovSuperSubstitution p e gv a (σ a))
    (hτOp : ∀ a, NovikovSuperSubstitution p e f a (τ a))
    (hστ : ∀ a, σ (τ a) = τ (σ a))
    (hvT : ∀ x : ℂ, τ (loopConstS p e x) = loopConstS p e x)
    (hΨFsub : ∀ i j, IsLoopBulkSubstitution p e gv (ΨF i j) ((T * ΨF * Ti) i j))
    (hreverse : ∀ i j, IsLoopBulkSubstitution p e f (ΨF i j) (Ψ i j)) :
    ∀ i j, IsLoopBulkSubstitution p e gv (Ψ i j) ((T * Ψ * Ti) i j) := by
  intro i j
  rw [isLoopBulkSubstitution_iff_loopCoeffHom p e gv σ hσOp (Ψ i j) ((T * Ψ * Ti) i j)]
  intro z
  have hY : ∀ i' j', σ ((ΨF.map (loopCoeffHom p e z)) i' j') =
      (U.map (loopConstS p e) * ΨF.map (loopCoeffHom p e z) *
        (Ring.inverse U).map (loopConstS p e)) i' j' := by
    intro i' j'
    have h1 := (isLoopBulkSubstitution_iff_loopCoeffHom p e gv σ hσOp (ΨF i' j')
        ((T * ΨF * Ti) i' j')).mp (hΨFsub i' j') z
    rw [Matrix.map_apply, h1]
    show loopCoeffHom p e z ((T * ΨF * Ti) i' j') = _
    rw [hTj, hTi']
    have e' := Matrix.map_apply (M := U.map (loopConstR p e) * ΨF *
      (Ring.inverse U).map (loopConstR p e)) (f := loopCoeffHom p e z) (i := i') (j := j')
    rw [← e', loopCoeffHom_map_conj]
  have hτY : ∀ i' j', τ ((ΨF.map (loopCoeffHom p e z)) i' j') =
      (Ψ.map (loopCoeffHom p e z)) i' j' := by
    intro i' j'
    have h1 := (isLoopBulkSubstitution_iff_loopCoeffHom p e f τ hτOp (ΨF i' j')
        (Ψ i' j')).mp (hreverse i' j') z
    rw [Matrix.map_apply (M := ΨF) (f := loopCoeffHom p e z),
      Matrix.map_apply (M := Ψ) (f := loopCoeffHom p e z), h1]
  have hτDz : τ.mapMatrix (U.map (loopConstS p e)) = U.map (loopConstS p e) := by
    funext i' j'
    rw [RingHom.mapMatrix_apply,
      Matrix.map_apply (M := U.map (loopConstS p e)) (f := ⇑τ),
      Matrix.map_apply (M := U) (f := loopConstS p e)]
    exact hvT _
  have hτDiz : τ.mapMatrix ((Ring.inverse U).map (loopConstS p e)) =
      (Ring.inverse U).map (loopConstS p e) := by
    funext i' j'
    rw [RingHom.mapMatrix_apply,
      Matrix.map_apply (M := (Ring.inverse U).map (loopConstS p e)) (f := ⇑τ),
      Matrix.map_apply (M := Ring.inverse U) (f := loopConstS p e)]
    exact hvT _
  have hτY' : τ.mapMatrix (ΨF.map (loopCoeffHom p e z)) = Ψ.map (loopCoeffHom p e z) := by
    funext i' j'
    rw [RingHom.mapMatrix_apply,
      Matrix.map_apply (M := ΨF.map (loopCoeffHom p e z)) (f := ⇑τ)]
    exact hτY i' j'
  have hfinal : (U.map (loopConstS p e) * Ψ.map (loopCoeffHom p e z) *
      (Ring.inverse U).map (loopConstS p e)) =
      τ.mapMatrix (U.map (loopConstS p e) * ΨF.map (loopCoeffHom p e z) *
        (Ring.inverse U).map (loopConstS p e)) := by
    rw [map_mul, map_mul, hτDz, hτY', hτDiz]
  show σ (loopCoeffHom p e z (Ψ i j)) = loopCoeffHom p e z ((T * Ψ * Ti) i j)
  have e'' := Matrix.map_apply (M := Ψ) (f := loopCoeffHom p e z) (i := i) (j := j)
  rw [← e'']
  have hZ : σ ((Ψ.map (loopCoeffHom p e z)) i j) =
      (U.map (loopConstS p e) * Ψ.map (loopCoeffHom p e z) *
        (Ring.inverse U).map (loopConstS p e)) i j := by
    rw [← hτY i j, hστ, hY i j]
    have h3 := congrArg (fun M : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r))
        𝒮(p,e,LaurentSeries ℂ) => M i j) hfinal
    rw [RingHom.mapMatrix_apply,
      Matrix.map_apply (M := U.map (loopConstS p e) * ΨF.map (loopCoeffHom p e z) *
        (Ring.inverse U).map (loopConstS p e)) (f := ⇑τ)] at h3
    exact h3.symm
  have hR : ((T * Ψ * Ti).map (loopCoeffHom p e z)) i j =
      (U.map (loopConstS p e) * Ψ.map (loopCoeffHom p e z) *
        (Ring.inverse U).map (loopConstS p e)) i j := by
    rw [hTj, hTi', loopCoeffHom_map_conj]
  rw [hZ]
  exact hR.symm.trans (Matrix.map_apply (M := T * Ψ * Ti)
    (f := loopCoeffHom p e z) (i := i) (j := j))

end HodgeAtoms
