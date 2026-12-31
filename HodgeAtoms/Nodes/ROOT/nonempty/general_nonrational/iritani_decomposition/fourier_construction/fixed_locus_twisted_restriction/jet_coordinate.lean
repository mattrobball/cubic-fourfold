module

public import TauCeti.RingTheory.Node.Derivation
public import TauCeti.RingTheory.Derivation.TrivSqZeroExt
public import Mathlib.RingTheory.Etale.Basic
import TauCeti.RingTheory.Derivation.FormallyEtale

public section
open TauCeti TauCeti.NodeAlgebra
namespace HodgeAtoms

/-- For two distinct infinitesimal lifts at the same point of an
unramified node chart, agreement in one direction detects a difference
in the other. Only the infinitesimal parts need to be compared. -/
theorem bigJFixed_jet_coordinate {R B K : Type} [CommRing R] [CommRing B] [Field K]
    [Algebra R B] [Algebra B K] [Algebra R K] [IsScalarTower R B K]
    (b : R) [Algebra (NodeAlgebra R b) B] [IsScalarTower R (NodeAlgebra R b) B]
    [Algebra.FormallyUnramified (NodeAlgebra R b) B]
    (p q : B →ₐ[R] TrivSqZeroExt K K)
    (hp : ∀ x, (p x).fst = algebraMap B K x)
    (hq : ∀ x, (q x).fst = algebraMap B K x)
    (ne : p ≠ q) (i j : Fin 2) (ij : i ≠ j)
    (h : (p (algebraMap (NodeAlgebra R b) B (coord b i))).snd =
      (q (algebraMap (NodeAlgebra R b) B (coord b i))).snd) :
    (p (algebraMap (NodeAlgebra R b) B (coord b j))).snd ≠
      (q (algebraMap (NodeAlgebra R b) B (coord b j))).snd := by
  intro hj
  let A := NodeAlgebra R b
  letI : Algebra A K := (algebraMap B K).comp (algebraMap A B) |>.toAlgebra
  haveI : IsScalarTower A B K := .of_algebraMap_eq fun _ => rfl
  let E := derivationToTrivSqZeroExtEquivLift (M := K) R B K
  let u : {ψ : B →ₐ[R] TrivSqZeroExt K K //
      (TrivSqZeroExt.fstHom R K K).comp ψ = IsScalarTower.toAlgHom R B K} :=
    ⟨p,AlgHom.ext hp⟩
  let v : {ψ : B →ₐ[R] TrivSqZeroExt K K //
      (TrivSqZeroExt.fstHom R K K).comp ψ = IsScalarTower.toAlgHom R B K} :=
    ⟨q,AlgHom.ext hq⟩
  apply ne
  suffices eq : E.symm u = E.symm v from congrArg Subtype.val (E.symm.injective eq)
  apply Derivation.eq_of_formallyUnramified (S := A)
  have eq : (E.symm u).compAlgebraMap A = (E.symm v).compAlgebraMap A := by
    apply derivation_ext b
    intro k
    change E.symm u (algebraMap A B (coord b k)) = E.symm v (algebraMap A B (coord b k))
    unfold E
    rw [derivationToTrivSqZeroExtEquivLift_symm_apply,derivationToTrivSqZeroExtEquivLift_symm_apply]
    rcases (show k = i ∨ k = j by omega) with rfl | rfl
    · exact h
    · exact hj
  exact fun x => DFunLike.congr_fun eq x

end HodgeAtoms
