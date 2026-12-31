module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Analysis.InnerProductSpace.HodgeStar.Kahler.Basic
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm

@[expose] public section

open TauCeti

namespace HodgeAtoms

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The pointwise **Lefschetz operator** of an almost complex structure `J` on a finite-dimensional
real inner product space: represent `J.kahlerForm` as a real alternating 2-form, take its paired
wedge on the left with the given `F`-valued form using scalar multiplication, and reindex degree
`2 + p` as `p + 2`. -/
@[blueprint "kahler_lefschetz_operator"]
noncomputable def kahlerLefschetzOperator (J : AlmostComplexStructure V) (p : ℕ) :
    (V [⋀^Fin p]→L[ℝ] F) →ₗ[ℝ] (V [⋀^Fin (p + 2)]→L[ℝ] F) :=
  (LinearEquiv.cast (R := ℝ) (M := fun q => V [⋀^Fin q]→L[ℝ] F)
      (Nat.add_comm 2 p)).toLinearMap ∘ₗ
    { toFun := fun α => ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.lsmul ℝ ℝ)
        (ContinuousLinearMap.lsmul ℝ ℝ).continuous₂ (alternatingFormEquiv V 2 J.kahlerForm) α
      map_add' := fun α β => ContinuousAlternatingMap.pairedWedge_add_right _ _ _ _ _
      map_smul' := fun c α => ContinuousAlternatingMap.pairedWedge_smul_right _ _ _ _ _ }

end HodgeAtoms
