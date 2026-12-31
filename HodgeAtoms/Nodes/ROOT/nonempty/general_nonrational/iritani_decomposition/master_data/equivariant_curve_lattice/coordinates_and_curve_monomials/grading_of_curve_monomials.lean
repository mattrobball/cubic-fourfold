module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Determinant.Basic
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.Algebra.Category.Grp.Zero
public import Oka.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

/-- The additive degree map `deg : N₁(X) × ℤ³ →+ ℤ` defined by
`deg (d, k, l, m) = 2 (c₁(T_X) · d) + 4 k + 2 r l + 2 m`. Here `N₁(X)` is the numerical curve
group of a proper scheme `X` over a field `k` that is smooth of relative dimension `dimX`,
`c₁(T_X) · d` is the numerical divisor pairing `degreeOnNumericalQuotient` of the determinant of
the tangent bundle `(Ω¹_{X/k})^\vee` with `d`, and `r : ℤ` is the codimension parameter. Thus the
formal monomial `Q^d x^k y^l S^m` indexed by `(d, (k, l, m))` has degree `deg (d, k, l, m)`, giving
`deg Q^d = 2 (c₁(T_X) · d)`, `deg x = 4`, `deg y = 2 r`, and `deg S = 2`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials"]
noncomputable def gradingOfCurveMonomials
    {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (dimX : ℕ)
    [SmoothOfRelativeDimension dimX (X ↘ Spec (.of k))] (r : ℤ) :
    ((oneCycleGroup X ⧸ (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      (oneCyclePairing (X ↘ Spec (.of k)) A).ker)) × (Fin 3 → ℤ)) →+ ℤ := by
  letI : Smooth (X ↘ Spec (.of k)) :=
    SmoothOfRelativeDimension.smooth dimX (X ↘ Spec (.of k))
  let cotangent :=
    TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.relativeDifferentials k X
  let tangent := TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual cotangent
  have hTangentRank (x : X) : tangent.rank x = dimX := by
    have hCotangentRank :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_relativeDifferentials_apply
        k dimX x
    have hDualRank : cotangent.dual.rank x = cotangent.rank x := by
      obtain ⟨U, hx, σ, hσ, hI⟩ := cotangent.exists_generatingSections x
      let e : SheafOfModules.free (R := X.ringCatSheaf.over U) σ.I ≅
          cotangent.obj.over U := {
        hom := σ.π
        inv := @CategoryTheory.inv _ _ _ _ σ.π hσ
        hom_inv_id := @CategoryTheory.IsIso.hom_inv_id _ _ _ _ σ.π hσ
        inv_hom_id := @CategoryTheory.IsIso.inv_hom_id _ _ _ _ σ.π hσ }
      let _ : MonoidalCategory (SheafOfModules (X.ringCatSheaf.over U)) :=
        TauCeti.SheafOfModules.monoidalCategory (X.sheaf.over U)
      let _ : MonoidalClosed (SheafOfModules (X.ringCatSheaf.over U)) :=
        TauCeti.SheafOfModules.monoidalClosed (X.sheaf.over U)
      let h : cotangent.dual.obj.over U ≅
          SheafOfModules.free (R := X.ringCatSheaf.over U) σ.I :=
        (SheafOfModules.overDualIso X.sheaf U cotangent.obj) ≪≫
          ((CategoryTheory.MonoidalClosed.internalHom).mapIso e.op).app
            (SheafOfModules.unit (X.ringCatSheaf.over U)) ≪≫
          TauCeti.SheafOfModules.dualFreeIso (R := X.sheaf.over U) σ.I
      let τ := SheafOfModules.GeneratingSections.equivOfIso h.symm
        (SheafOfModules.free.generatingSections
          (R := X.ringCatSheaf.over U) σ.I)
      have hτ : IsIso τ.π :=
        SheafOfModules.GeneratingSections.isIso_equivOfIso_π h.symm _
      have hτI : Finite τ.I := by
        rw [SheafOfModules.GeneratingSections.equivOfIso_apply_I,
          SheafOfModules.free.generatingSections_I]
        infer_instance
      rw [cotangent.dual.rank_apply_eq_natCard hx τ,
        cotangent.rank_apply_eq_natCard hx σ,
        SheafOfModules.GeneratingSections.equivOfIso_apply_I,
        SheafOfModules.free.generatingSections_I]
    simpa [cotangent] using Eq.trans hDualRank hCotangentRank
  let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.FixedRank X dimX :=
    ⟨tangent, (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff
      tangent dimX).2 hTangentRank⟩
  let determinant :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.determinant X dimX).obj E
  refine
    { toFun := fun v =>
        2 * degreeOnNumericalQuotient (X ↘ Spec (.of k)) determinant v.1 +
          4 * v.2 0 + 2 * r * v.2 1 + 2 * v.2 2
      map_zero' := by simp
      map_add' := by
        intro a b
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, map_add]
        ring }

/-- The degree of every curve-lattice monomial is even. -/
theorem gradingOfCurveMonomials_even
    {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] (dimX : ℕ)
    [SmoothOfRelativeDimension dimX (X ↘ Spec (.of k))] (r : ℤ)
    (v : (oneCycleGroup X ⧸ (⨅ A : TauCeti.AlgebraicGeometry.InvertibleSheaf X,
      (oneCyclePairing (X ↘ Spec (.of k)) A).ker)) × (Fin 3 → ℤ)) :
    Even (gradingOfCurveMonomials dimX r v) := by
  change Even (2 * _ + 4 * v.2 0 + 2 * r * v.2 1 + 2 * v.2 2)
  apply Even.add (Even.add (Even.add ?_ ?_) ?_) ?_
  · exact even_two_mul _
  · exact ⟨2 * v.2 0, by ring⟩
  · exact ⟨r * v.2 1, by ring⟩
  · exact even_two_mul _

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials
