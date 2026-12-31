module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import Hironaka.Scheme.Smooth.ExceptionalDivisor
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Homological

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.«def».iritani.master_exceptional_proj
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.Int.Range
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.UniqueFactorizationDomain.Nat
public import TauCeti.Algebra.Category.ModuleCat.Algebra
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.GroupTheory.Finiteness
import TauCeti.RingTheory.GradedAlgebra.FiniteType
import TauCeti.Topology.Algebra.ConstMulAction

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology
open AlgebraicTopology.Singular
open scoped BigOperators

namespace HodgeAtoms

/-- The projective bundle formula for the exceptional divisor, in the form used by the blow-up
formula: every class in `H^deg(D; ℚ)` is uniquely `π^*γ + Σ_l p^(l+1) ∪ π^*β_l`, with
`0 ≤ l ≤ r - 2`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis"]
theorem blowup_exceptional_power_basis
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ)) (n r : ℕ)
    [AlgebraicGeometry.IsIntegral X] [ConnectedSpace X] [SmoothOfRelativeDimension n fX]
    [IsProjective fX]
    (I : X.IdealSheafData) [Nonempty I.subscheme] [ConnectedSpace I.subscheme]
    [AlgebraicGeometry.IsIntegral I.subscheme]
    [SmoothOfRelativeDimension (n - r) (I.subschemeι ≫ fX)]
    (hr : 2 ≤ r) (hrn : r ≤ n)
    (hcodim : topologicalKrullDim X = topologicalKrullDim I.subscheme + r)
    (hT2D : T2Space (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    (hSCD : SecondCountableTopology (ComplexPoint
      (Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX))))
    :
    let _hr := hr
    let _hcodim := hcodim
    let YX : Over (Spec (CommRingCat.of ℂ)) := Over.mk fX
    let YZ : Over (Spec (CommRingCat.of ℂ)) := Over.mk (I.subschemeι ≫ fX)
    let YD : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (I.exceptionalDivisor.subschemeι ≫ I.blowUpπ ≫ fX)
    let πOver : YD ⟶ YZ := masterExceptionalProj YX I
    let TZ := TopCat.of (ComplexPoint YZ)
    let TD := TopCat.of (ComplexPoint YD)
    let πTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πOver)
    let E := I.exceptionalDivisor
    let hInv : E.IsInvertible := Scheme.IdealSheafData.blowUp.isInvertible_comap_π I
    let hCart : E.IsEffectiveCartier :=
      (E.isEffectiveCartier_iff).2 (fun x => by
        obtain ⟨U, hxU, g, hg, hspan⟩ := hInv x
        refine ⟨U, hxU, g, ?_, hspan⟩
        rw [isSMulRegular_iff_right_eq_zero_of_smul]
        intro y hy
        exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy))
    let OmD := Scheme.IdealSheafData.IsEffectiveCartier.toInvertibleSheaf hCart
    let OD := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual OmD
    let jSch := I.exceptionalDivisor.subschemeι
    let Om1 := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback jSch).obj OD
    let O1 := TauCeti.AlgebraicGeometry.InvertibleSheaf.dual Om1
    let p : Cohomology ℚ TD 2 :=
      have : SmoothOfRelativeDimension (n - 1) YD.hom :=
        AlgebraicGeometry.smoothOfRelativeDimension_exceptional fX n r I hrn
      have : T2Space (ComplexPoint YD) := hT2D
      have : SecondCountableTopology (ComplexPoint YD) := hSCD
      (integralToRationalCohomology TD 2)
        (algebraicLineBundleFirstChernClass YD (n - 1) O1)
    let pPow : ∀ t : ℕ, Cohomology ℚ TD (2 * (t + 1)) :=
      fun t => Nat.rec
        (motive := fun t => Cohomology ℚ TD (2 * (t + 1)))
        p
        (fun s prev => rationalCohomologyCupOnHC TD (2 * (s + 1)) 2 prev p)
        t
    ∀ deg : ℕ,
        let qterm (l : Fin (r - 1))
            (βs : Π l : Fin (r - 1),
              if _h : 2 * l.val + 2 ≤ deg then
                (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
              else
                PUnit) : Cohomology ℚ TD deg :=
          if h : 2 * l.val + 2 ≤ deg then
            let d := deg - 2 * l.val - 2
            let β : Cohomology ℚ TZ d := Eq.mp (dite_eq_left h) (βs l)
            let βD : Cohomology ℚ TD d := cohomologyMap ℚ d πTop β
            Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
              (by dsimp [d]; omega : 2 * (l.val + 1) + d = deg))
              (rationalCohomologyCupOnHC TD (2 * (l.val + 1)) d (pPow l.val) βD)
          else
            0
        Function.Bijective (fun c : (Cohomology ℚ TZ deg : Type) ×
            (Π l : Fin (r - 1),
              if _h : 2 * l.val + 2 ≤ deg then
                (Cohomology ℚ TZ (deg - 2 * l.val - 2) : Type)
              else
                PUnit) =>
          cohomologyMap ℚ deg πTop c.1 + ∑ l : Fin (r - 1), qterm l c.2) := by
  intro _ _ YX YZ YD πOver TZ TD πTop E hInv hCart OmD OD jSch Om1 O1 p
  obtain ⟨F, m, U, hConnected, hFinite, hDim, hOpen, hCover, hTrivial, hPow⟩ :=
    exceptional_power_basis_hyperplane_comparison fX n r I hr hrn hcodim hT2D hSCD
  exact local_trivialization_power_basis πTop p r hr F m U
    hConnected hFinite hDim hOpen hCover hTrivial hPow

end HodgeAtoms
