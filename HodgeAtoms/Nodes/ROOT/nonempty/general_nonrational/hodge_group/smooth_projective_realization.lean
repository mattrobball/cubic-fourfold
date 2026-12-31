module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_finite_dimensional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.total_betti_coefficient_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.included_piece_bigrading
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.betti_degree_support
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.FieldTheory.IsRealClosed.Real
public import Mathlib.ModelTheory.Basic
public import Mathlib.Topology.Instances.ENat
public import TauCeti.RingTheory.TensorProduct.IsDomain

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct Manifold ContDiff

universe u

namespace HodgeAtoms

open Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

/-- The rational singular cohomology of the analytic complex points of a nonempty smooth proper
projective complex scheme assembles to one finite-dimensional rational Hodge structure whose
`(p, q)` pieces are the preimages under the total Betti coefficient comparison of the componentwise
de Rham `(p, q)` subspaces. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization"]
theorem smoothProjectiveRealization
    (X : Over (Spec ↧ℂ))
    [IsProper X.hom] [IsProjective X.hom] [Smooth X.hom]
    (hX : Nonempty X.left) :
    let H : Type := DirectSum ℕ (fun k : ℕ =>
      (TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj
          (Opposite.op (TopCat.of (ComplexPoint X))))
    letI : FiniteDimensional ℚ H :=
      finiteDimensional_smoothProjectiveTotalRationalBetti X hX
    let HC : ℕ → Type := fun k =>
      (TauCeti.singularCohomologyFunctor
        (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) k).obj
          (Opposite.op (TopCat.of (ComplexPoint X)))
    letI : ∀ k, Module ℚ (HC k) := fun k =>
      Module.compHom (HC k) (algebraMap ℚ ℂ)
    let coeffData :=
      smoothProjectiveTotalBettiCoefficientComparison X
    let β : (ℂ ⊗[ℚ] H) ≃ₗ[ℂ] DirectSum ℕ HC := coeffData.1
    let hpq (p q : ℕ) : Submodule ℂ (HC (p + q)) :=
      ⨅ (Y : Over (Spec ↧ℂ)) (i : Y ⟶ X)
        (_ : IsOpenImmersion i.left) (_ : IsClosedImmersion i.left)
        (hI : AlgebraicGeometry.IsIntegral Y.left) (hS : Smooth Y.hom) (_ : IsProjective Y.hom),
        letI := hI
        letI := hS
        let E := Fin (TopologicalSpace.dim Y.left) → ℂ
        letI : IsManifold 𝓘(ℝ, E) ∞ (ComplexPoint Y) :=
          IsManifold.restrictScalars ℝ
            (inferInstance : IsManifold 𝓘(ℂ, E) ∞ (ComplexPoint Y))
        let T := complexAnalytification.obj Y
        let e := (HomologicalComplex.homologyFunctor _ _ (p + q)).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ T).1.symm
        let piece : Submodule ℂ
            ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (p + q)).obj
              (Opposite.op (TopCat.of (ComplexPoint Y))) : Type) :=
          (HodgeAtoms.deRhamClass (E := E) (ComplexPoint Y)).2 p q
        (piece.map e.hom.hom).comap
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
            (ModuleCat.of ℂ (ULift.{0} ℂ)) (p + q)).map (complexAnalytification.map i).op).hom
    FiniteDimensional ℚ H ∧
      ((∃ N : ℕ, ∀ k : ℕ, N < k → ∀ b :
        (TauCeti.singularCohomologyFunctor
          (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
          (ModuleCat.of ℚ (ULift.{0} ℚ)) k).obj
            (Opposite.op (TopCat.of (ComplexPoint X))), b = 0) ∧
        Function.Bijective β.toLinearMap) ∧
      ∃ D : RationalHodgeStructure H,
        ∀ pq : ℤ × ℤ,
          D.piece pq = Submodule.comap β.toLinearMap
            (if 0 ≤ pq.1 ∧ 0 ≤ pq.2 then
              (hpq (Int.toNat pq.1) (Int.toNat pq.2)).map
                (DirectSum.lof ℂ ℕ HC (Int.toNat pq.1 + Int.toNat pq.2))
            else ⊥) := by
  intro H HC coeffData β hpq
  classical
  let HQ : ℕ → Type := fun n =>
    (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
      (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op (TopCat.of (ComplexPoint X)))
  let : ∀ k, Module ℚ (HC k) := fun k => Module.compHom (HC k) (algebraMap ℚ ℂ)
  let j : ∀ n, HQ n →ₗ[ℚ] HC n := fun n =>
    (@complexCoefficients.{0} (ComplexPoint X) inferInstance n).1.1
  have hfinite : ∀ n : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of (ComplexPoint X))).homology n) :=
    finiteDimensional_singularHomology_smoothProjectiveComplexPoint X
  obtain ⟨N, hN⟩ := smoothProjectiveComplexBettiDegreeSupport X hX
  let Q (p q : ℤ) (n : ℕ) (h : Int.toNat p + Int.toNat q = n) :
      Submodule ℂ (HC n) :=
    ⨅ (Y : Over (Spec (CommRingCat.of ℂ))) (i : Y ⟶ X)
      (_ : IsOpenImmersion i.left) (_ : IsClosedImmersion i.left)
      (hI : AlgebraicGeometry.IsIntegral Y.left) (hS : Smooth Y.hom) (_ : IsProjective Y.hom),
      letI := hI
      letI := hS
      let E := Fin (TopologicalSpace.dim Y.left) → ℂ
      letI : IsManifold 𝓘(ℝ, E) ∞ (ComplexPoint Y) :=
        IsManifold.restrictScalars ℝ
          (inferInstance : IsManifold 𝓘(ℂ, E) ∞ (ComplexPoint Y))
      let T := complexAnalytification.obj Y
      let e := (HomologicalComplex.homologyFunctor _ _ n).mapIso
        (HodgeAtoms.singularCochainULiftIso ℂ T).1.symm
      let piece : Submodule ℂ
          ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n).obj
            (Opposite.op (TopCat.of (ComplexPoint Y))) : Type) :=
        h ▸
          (HodgeAtoms.deRhamClass (E := E) (ComplexPoint Y)).2 (Int.toNat p) (Int.toNat q)
      (piece.map e.hom.hom).comap
        ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
          (ModuleCat.of ℂ (ULift.{0} ℂ)) n).map (complexAnalytification.map i).op).hom
  let c : ∀ n : ℕ, HC n →ₛₗ[starRingEnd ℂ] HC n := fun n =>
    (complexConjugation (ComplexPoint X) hfinite n).1
  have hcfix : ∀ n (b : HQ n), c n (j n b) = j n b := by
    intro n b
    change c n ((@complexCoefficients.{0} (ComplexPoint X) inferInstance n).1.1 b) =
      (@complexCoefficients.{0} (ComplexPoint X) inferInstance n).1.1 b
    have hji := congrArg Prod.fst
      (@complexCoefficients.{0} (ComplexPoint X) inferInstance n).2.1
    rw [hji]
    exact (complexConjugation (ComplexPoint X) hfinite n).2.2.1 b
  have hβ (z : ℂ) (b : H) : β (z ⊗ₜ[ℚ] b) = z • DirectSum.lmap j b := coeffData.2 z b
  let : FiniteDimensional ℚ (DirectSum ℕ HQ) :=
    finiteDimensional_smoothProjectiveTotalRationalBetti X hX
  obtain ⟨D, hD⟩ := includedPieceBigrading (B := HQ) (V := HC) j c hcfix β hβ Q
    (fun n => hodge_decomposition_components X hfinite n)
  refine ⟨finiteDimensional_smoothProjectiveTotalRationalBetti X hX,
    ⟨⟨N, fun k hk b => (hN k hk).elim b 0⟩, β.bijective⟩, ⟨D, ?_⟩⟩
  intro pq
  exact hD pq

end HodgeAtoms

end
