module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pairing_step
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_chow_cap
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.first_chern_chow_operation_iter.api
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct

namespace HodgeAtoms

open Stack

/-- Testing a smooth projective cycle against a power of the Betti first
Chern class is the same as testing the iterated Chow cap. -/
theorem bigJFixed_pairing_power (Z : Over (Spec (.of ℂ)))
    [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
    [hZft : LocallyOfFiniteType Z.hom]
    (d m : ℕ) [SmoothOfRelativeDimension d Z.hom]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (hZ : IsSeparatedDMFiniteType (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))))
    (B : StackFiniteLocallyFreeModule (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X)
    (hB : ∀ (x : (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (B.pullback x).rank t = 1)
    [hL : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale B)]
    (L : InvertibleSheaf Z.left) (e : (B.pullback ⟨Z.left, ⟨⟨𝟙 Z.left⟩⟩⟩).obj ≅ L.obj)
    (x : rationalChowGroup (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))).X (m : ℤ))
    (r k : ℕ) (hk : (m : ℤ) - r = k)
    (w : OrdinaryCohomologyRing (ComplexPoint Z) ℂ) :
    letI : Z.left.Over (Spec (.of ℂ)) := ⟨Z.hom⟩
    letI : LocallyOfFiniteType (Z.left ↘ Spec (.of ℂ)) := hZft
    let cl := fun k : ℕ =>
      (show TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup Z.left (k : ℤ)) →ₗ[ℚ]
          Homology ℚ (TopCat.of (ComplexPoint Z)) (2 * k) from projectiveCycleClass Z (k : ℤ)).comp
        ((exists_addEquiv_chowGroup_schemeStack ℂ Z.left (k : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
    let X := TopCat.of (ComplexPoint Z)
    let c := algebraicLineBundleFirstChernClass Z d L
    let a : OrdinaryCohomologyRing (ComplexPoint Z) ℂ :=
      DirectSum.of (fun j => (X.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type))
        2 (complexIntegralClass X 2 c)
    mixedKroneckerPairing ℂ X (2*m) ((a ^ r * w) (2*m)) (cl m x) =
      mixedKroneckerPairing ℂ X (2*k) (w (2*k)) (cl k (rationalChowReindex hk
        (firstChernChowOperationIter (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom)))
          hZ (stackFiniteLocallyFree_toEtale B) r m x))) := by
  intro cl X c a
  let M := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))
  let N := stackFiniteLocallyFree_toEtale B
  have cancel {a b : ℤ} (h : a = b) (hh : b = a) (u : rationalChowGroup M.X a) :
      rationalChowReindex hh (cast (congrArg (rationalChowGroup M.X) h) u) = u := by
    subst b
    exact rationalChowReindex_rfl u
  induction r generalizing k w with
  | zero =>
    have eq : k = m := by omega
    subst k
    rw [pow_zero, one_mul, firstChernChowOperationIter_zero M hZ N _ hk.symm]
    exact congrArg (mixedKroneckerPairing ℂ X (2*m) (w (2*m)))
      (congrArg (cl m) (cancel hk.symm hk x).symm)
  | succ r ih =>
    have hj : (m : ℤ) - r = ((k+1 : ℕ) : ℤ) := by omega
    let y := rationalChowReindex hj (firstChernChowOperationIter M hZ N r m x)
    rw [pow_succ, mul_assoc, ih (k+1) hj (a * w)]
    refine (bigJFixed_pairing_step X k c (cl (k+1) y) w).trans ?_
    have hstep (j : ℤ) (h : (m : ℤ) - r = j) (h' : (m : ℤ) - ((r+1 : ℕ) : ℤ) = j - 1) :
        rationalChowReindex h' (firstChernChowOperationIter M hZ N (r+1) m x) =
        firstChernChowOperation M hZ N j
          (rationalChowReindex h (firstChernChowOperationIter M hZ N r m x)) := by
      subst j
      rw [rationalChowReindex_rfl, firstChernChowOperationIter_succ M hZ N r _ h'.symm]
      exact cancel h'.symm h' _
    have hcyc := projectiveCycleClass_stack_firstChern Z d k hZ B hB L e y
    have he : cl k (rationalChowReindex hk
        (firstChernChowOperationIter M hZ N (r+1) m x)) = rationalCapTwo X k c (cl (k+1) y) := by
      refine Eq.trans ?_ hcyc
      dsimp only [y]
      rw [← hstep _ hj (by omega)]
      exact congrArg (cl k) (rationalChowReindex_trans
        (show (m : ℤ) - ((r+1 : ℕ) : ℤ) = ((k+1 : ℕ) : ℤ) - 1 by omega)
        (show ((k+1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega)
        (firstChernChowOperationIter M hZ N (r+1) m x)).symm
    exact congrArg (mixedKroneckerPairing ℂ X (2*k) (w (2*k))) he.symm

end HodgeAtoms
