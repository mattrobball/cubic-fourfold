module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FixedRank
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.ChernOperators

/-- The dual of a finite locally free `𝒪_Y`-module of constant rank `e` is locally free of rank `e`
on an open neighborhood of every point of `Y`. -/
@[blueprint "fixed_rank_dual_locally_free"]
theorem fixed_rank_dual_locally_free {Y : Scheme.{u}} {e : ℕ}
    (E : FiniteLocallyFreeSheaf.FixedRank Y e) :
    ∀ z : Y, ∃ U : Y.Opens, z ∈ U ∧
      Nonempty ((Scheme.Modules.restrictFunctor U.ι).obj E.obj.dual.obj ≅
        SheafOfModules.free (ULift.{u} (Fin e))) := by
  intro z
  obtain ⟨U, hzU, σ, hπ, hfin⟩ := E.obj.dual.exists_generatingSections z
  have := hπ
  have := hfin
  have hcard : Nat.card σ.I = e := by
    have h1 := E.obj.dual.rank_apply_eq_natCard hzU σ
    rw [FiniteLocallyFreeSheaf.rank_dual_apply, FiniteLocallyFreeSheaf.FixedRank.rank_apply] at h1
    exact h1.symm
  have eqv : σ.I ≃ Fin e := Finite.equivFinOfCardEq hcard
  refine ⟨U, hzU, ⟨?_⟩⟩
  exact (SheafOfModules.freeFunctor.mapIso
      (Equiv.ulift.trans eqv.symm).toIso ≪≫
    (Scheme.Modules.overEquivFunctorObjFreeIso U σ.I).symm ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso (asIso σ.π) ≪≫
    (Scheme.Modules.overFunctorEquiv U).app E.obj.dual.obj).symm

end HodgeAtoms.ChernOperators
