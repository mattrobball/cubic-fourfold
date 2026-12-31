module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.single_scalar.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scheme_chern_pairing
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_generic_point
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.degree.api
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.projective_cycle_class_total.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open scoped TensorProduct Classical

namespace HodgeAtoms
open Stack
local notation "Laur" => LaurentPolynomial ℂ

/-- On a smooth projective scheme, each Chern operation occurring in the Euler
polynomial acts on Laurent moments by multiplication with the Betti Chern class. -/
theorem bigJFixed_scheme_adjoint (F : SmoothProjectiveComplexVariety)
    (V : FiniteLocallyFreeSheaf F.scheme)
    (E : StackFiniteLocallyFreeModule (schemeStack F.scheme))
    (hr : ∀ x t, (E.pullback x).rank t = V.rank (genericPoint F.scheme))
    (e : (E.pullback ⟨F.scheme, ⟨⟨𝟙 F.scheme⟩⟩⟩).obj ≅ V.obj) :
    letI : IsLocallyNoetherian F.over.left := LocallyOfFiniteType.isLocallyNoetherian F.over.hom
    letI : LocallyOfFiniteType (F.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType F.over.hom)
    ∀ (dd i : ℕ) (hi : i ≤ V.rank (genericPoint F.scheme)) (hid : i ≤ dd)
      (bF : rationalChowGroup (schemeStack F.scheme) (dd : ℤ))
      (s : Polynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) (k : ℤ),
      (bigJFixed_componentScalar (TopCat.of (ComplexPoint F.over))
        (DirectSum.of (fun v => Laur ⊗[ℚ] (Homology ℚ (TopCat.of (ComplexPoint F.over)) v : Type))
          (2 * (dd - i)) ((1 : Laur) ⊗ₜ[ℚ] projectiveCycleClass F.over (((dd - i : ℕ)) : ℤ)
            ((LinearMap.lTensor ℚ
                (chowGroupSchemeStackHom ℂ F.over.left (((dd - i : ℕ)) : ℤ)).toIntLinearMap)
              (rationalChowReindex (by omega : (dd : ℤ) - (i : ℤ) = (((dd - i : ℕ)) : ℤ))
                (Classical.choose (equivariantChernOperations_compatible (K := ℂ))
                  ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩
                  (schemeStackOver_dm_ft F.over)
                  E i (dd : ℤ) bF)))))
        s).coeff k =
      (bigJFixed_componentScalar (TopCat.of (ComplexPoint F.over))
        (DirectSum.of (fun v => Laur ⊗[ℚ] (Homology ℚ (TopCat.of (ComplexPoint F.over)) v : Type))
          (2 * dd) ((1 : Laur) ⊗ₜ[ℚ] projectiveCycleClass F.over (dd : ℤ)
            ((LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ F.over.left (dd : ℤ)).toIntLinearMap) bF)))
        (s * Polynomial.C (DirectSum.of (fun nn => ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) nn : Type)) (2 * i)
          ((algebraicBundleSingularChernCharacter F.over (V.rank (genericPoint F.scheme))
            ⟨V, isConstantRank_rank_genericPoint V⟩ ℂ).1 i) :
            OrdinaryCohomologyRing (ComplexPoint F.over) ℂ))).coeff k := by
  let : IsLocallyNoetherian F.over.left := LocallyOfFiniteType.isLocallyNoetherian F.over.hom
  let : LocallyOfFiniteType (F.over.left ↘ Spec (.of ℂ)) := inferInstanceAs (LocallyOfFiniteType F.over.hom)
  intro dd i hi hid bF s k
  let r := V.rank (genericPoint F.scheme)
  let M := TopCat.of (ComplexPoint F.over)
  have hV := (FiniteLocallyFreeSheaf.isConstantRank_iff V r).mp (isConstantRank_rank_genericPoint V)
  have h := bigJFixed_scheme_chern_pairing F V E r hr hV e (s.toLaurent.coeff k)
    i hi dd (schemeStackOver_dm_ft F.over) bF
  have hc (m : ℤ) (d : ℕ) (hm : m = (d : ℤ)) (x : rationalChowGroup (schemeStack F.scheme) m)
      (a : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) :
      totalMixedKroneckerPairing ℂ M a (projectiveCycleClassTotal F.over m
        (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ F.over.left m).toIntLinearMap x)) =
      mixedKroneckerPairing ℂ M (2*d) (a (2*d))
        (projectiveCycleClass F.over (d : ℤ)
          (LinearMap.lTensor ℚ (chowGroupSchemeStackHom ℂ F.over.left (d : ℤ)).toIntLinearMap
            (rationalChowReindex hm x))) := by
    subst m
    erw [(projectiveCycleClassTotal_apply F.over).1 d]
    exact totalMixedKroneckerPairing_lof_snd ℂ M (2*d) _ a
  rw [bigJFixed_single_scalar, bigJFixed_single_scalar, map_mul, Polynomial.toLaurent_C,
    ← LaurentPolynomial.single_eq_C, AddMonoidAlgebra.coeff_mul_single_zero]
  erw [(Classical.choose_spec (equivariantChernOperations_compatible (K := ℂ))).1
      ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩ (schemeStackOver_dm_ft F.over) E i (dd : ℤ) r hr]
  exact (hc ((dd : ℤ) - (i : ℤ)) (dd-i) (by omega)
    (chernOperationsDMStacks ⟨schemeStack F.scheme, schemeStackMap F.structureMap⟩
      (schemeStackOver_dm_ft F.over) E r hr i dd bF) (s.toLaurent.coeff k)).symm.trans
    (h.trans (hc (dd : ℤ) dd rfl bF _))

end HodgeAtoms
