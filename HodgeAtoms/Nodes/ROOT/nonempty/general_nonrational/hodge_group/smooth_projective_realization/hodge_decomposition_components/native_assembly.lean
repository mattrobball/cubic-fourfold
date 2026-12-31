module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components.native_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components.native_internal_ulift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_conjugate
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.complex_conjugation
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.complex_de_rham_comparison
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

/-- The native Hodge pieces transported from the clopen subvarieties form a singular
Hodge decomposition, with conjugation exchanging the two indices. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components.native_assembly"]
theorem hodge_decomposition_components_native
    (X : Over (Spec (CommRingCat.of ℂ))) [Smooth X.hom] [IsProjective X.hom]
    (hfinite : ∀ m : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of (ComplexPoint X))).homology m))
    (n : ℕ) :
    let H := TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n
    let Q (pq : ↥(Finset.antidiagonal n)) :
        Submodule ℂ (H.obj (Opposite.op (complexAnalytification.obj X)) : Type) :=
      ⨅ (Y : Over (Spec (CommRingCat.of ℂ))) (i : Y ⟶ X)
        (_ : IsOpenImmersion i.left) (_ : IsClosedImmersion i.left)
        (hI : AlgebraicGeometry.IsIntegral Y.left) (hS : Smooth Y.hom) (hP : IsProjective Y.hom),
        letI := hI
        letI := hS
        letI := hP
        let E := Fin (TopologicalSpace.dim Y.left) → ℂ
        letI : IsManifold 𝓘(ℝ, E) ∞ (ComplexPoint Y) :=
          IsManifold.restrictScalars ℝ
            (inferInstance : IsManifold 𝓘(ℂ, E) ∞ (ComplexPoint Y))
        let T := complexAnalytification.obj Y
        let e := (HomologicalComplex.homologyFunctor _ _ n).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ T).1.symm
        let I := 𝓘(ℝ, E)
        let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E (ComplexPoint Y)
        let integration := HodgeAtoms.complexDeRhamComparison I (ComplexPoint Y) n
        let piece := (TauCeti.complexDeRhamCohomology.hodgePiece J n pq.val.1 pq.val.2).map integration
        (piece.map e.hom.hom).comap (H.map (complexAnalytification.map i).op).hom
    let c := (HodgeAtoms.complexConjugation (ComplexPoint X) hfinite n).1
    DirectSum.IsInternal Q ∧ ∀ pq : ↥(Finset.antidiagonal n),
      (Q pq).map c =
        Q ⟨(pq.val.2, pq.val.1), Finset.mem_antidiagonal.mpr
          ((Nat.add_comm _ _).trans (Finset.mem_antidiagonal.mp pq.property))⟩ := by
  intro H Q c
  let isHodge (R : ↥(Finset.antidiagonal n) →
      Submodule ℂ (H.obj (Opposite.op (complexAnalytification.obj X)) : Type)) :=
    DirectSum.IsInternal R ∧ ∀ pq : ↥(Finset.antidiagonal n),
      (R pq).map c = R ⟨(pq.val.2, pq.val.1), Finset.mem_antidiagonal.mpr
        ((Nat.add_comm _ _).trans (Finset.mem_antidiagonal.mp pq.property))⟩
  have hpieces := hodge_decomposition_components_native_pieces X n
  change isHodge Q
  refine (congrArg isHodge hpieces).mp ?_
  have h_conj : isHodge _ := ⟨hodge_decomposition_components_native_internal_ulift X hfinite n,
    hodge_decomposition_components_conjugate X hfinite n⟩
  convert h_conj using 1

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
