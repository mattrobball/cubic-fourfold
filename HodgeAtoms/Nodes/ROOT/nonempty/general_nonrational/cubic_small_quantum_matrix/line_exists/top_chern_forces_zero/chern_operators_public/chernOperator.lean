module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.top_chern_forces_zero.chern_operators.integral_segre_operators
public import Hironaka.Scheme.ProjectiveBundle.Proper
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.ChernOperators

/-- A fixed-rank finite locally free sheaf is locally trivial with its specified rank. -/
@[blueprint "fixed_rank_locally_free"]
theorem fixed_rank_locally_free {Y : Scheme.{u}} {e : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank Y e) :
    ∀ z : Y, ∃ U : Y.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E.obj.obj ≅
        SheafOfModules.free (ULift.{u} (Fin e))) := by
  intro z
  obtain ⟨U, hzU, σ, hπ, hfin⟩ := E.obj.exists_generatingSections z
  have := hπ
  have := hfin
  have hcard : Nat.card σ.I = e :=
    (E.obj.rank_apply_eq_natCard hzU σ).symm.trans (E.rank_apply z)
  have eqv : σ.I ≃ Fin e := Finite.equivFinOfCardEq hcard
  refine ⟨U, hzU, ⟨?_⟩⟩
  exact (SheafOfModules.freeFunctor.mapIso
      (Equiv.ulift.trans eqv.symm).toIso ≪≫
    (Scheme.Modules.overEquivFunctorObjFreeIso U σ.I).symm ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso (asIso σ.π) ≪≫
    (Scheme.Modules.overFunctorEquiv U).app E.obj.obj).symm

/-- The integral Chern operator `c_i(E) : CH_k(Y) →+ CH_{k - i}(Y)` for a vector bundle `E` of
constant rank `e` on a scheme `Y` locally of finite type over a field `F`, defined recursively from
the Segre operators by `c_0(E) = id` and `c_i(E) = - Σ_{j=1}^i s_j(E) ∘ c_{i-j}(E)` for `i ≥ 1`
when `e ≥ 1`, and `c_0(E) = id`, `c_i(E) = 0` for `i ≥ 1` when `e = 0`. -/
def chernOperator (F : Type u) [Field F] (Y : Scheme.{u}) [IsLocallyNoetherian Y]
    [Y.Over (Spec (.of F))] [LocallyOfFiniteType (Y ↘ Spec (.of F))]
    {e : ℕ} (E : FiniteLocallyFreeSheaf.FixedRank Y e) :
    ∀ (i : ℕ) (k : ℤ), ChowGroup Y k →+ ChowGroup Y (k - i)
  | 0, k =>
      Eq.mp (congrArg (fun t => ChowGroup Y k →+ ChowGroup Y t) (sub_zero k).symm)
        (AddMonoidHom.id _)
  | i + 1, k =>
      if he : 1 ≤ e then
        - ((Finset.Icc 1 (i + 1)).attach.sum fun ⟨j, hj⟩ =>
            have h1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
            have h2 : j ≤ i + 1 := (Finset.mem_Icc.mp hj).2
            have _hlt : i + 1 - j < i + 1 := by omega
            have hdim : (k - ((i + 1 - j : ℕ) : ℤ)) - (j : ℤ) = k - ((i + 1 : ℕ) : ℤ) := by
              omega
            (Eq.mp
                (congrArg (fun t => ChowGroup Y ((k - ((i + 1 - j : ℕ) : ℤ)) - (j : ℤ)) →+
                  ChowGroup Y t) hdim)
                (AddMonoidHom.id _)).comp
              ((HodgeAtoms.Chow.integralSegreOperator F Y E.obj.obj E.obj.property e he
                  (by
                    exact fixed_rank_locally_free E)
                  (k - ((i + 1 - j : ℕ) : ℤ)) (j : ℤ)).comp
                (chernOperator F Y E (i + 1 - j) k)))
      else
        0
termination_by i => i




end HodgeAtoms.ChernOperators
