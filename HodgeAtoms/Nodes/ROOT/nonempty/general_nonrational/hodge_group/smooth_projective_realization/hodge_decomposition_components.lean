module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components.native_components
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components.native_assembly
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.complex_conjugation
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

/-- The Hodge subspaces of the complex points are specified by restriction to the clopen
integral components and the de Rham class map on each component. The exterior derivative is
`TauCeti.complexMextDerivₗ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components"]
theorem hodge_decomposition_components
    (X : Over (Spec (CommRingCat.of ℂ))) [Smooth X.hom] [IsProjective X.hom]
    (hfinite : ∀ m : ℕ, FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{0} ℚ))).obj (TopCat.of (ComplexPoint X))).homology m))
    (n : ℕ) :
    let H := TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n
    let P (pq : ↥(Finset.antidiagonal n)) :
        Submodule ℂ (H.obj (Opposite.op (complexAnalytification.obj X)) : Type) :=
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
          (Finset.mem_antidiagonal.mp pq.property) ▸
            (HodgeAtoms.deRhamClass (E := E) (ComplexPoint Y)).2 pq.val.1 pq.val.2
        (piece.map e.hom.hom).comap (H.map (complexAnalytification.map i).op).hom
    let c := (HodgeAtoms.complexConjugation (ComplexPoint X) hfinite n).1
    DirectSum.IsInternal P ∧ ∀ pq : ↥(Finset.antidiagonal n),
      (P pq).map c =
        P ⟨(pq.val.2, pq.val.1), Finset.mem_antidiagonal.mpr
          ((Nat.add_comm _ _).trans (Finset.mem_antidiagonal.mp pq.property))⟩ := by
  intro H P c
  let isHodge (R : ↥(Finset.antidiagonal n) →
      Submodule ℂ (H.obj (Opposite.op (complexAnalytification.obj X)) : Type)) :=
    DirectSum.IsInternal R ∧ ∀ pq : ↥(Finset.antidiagonal n),
      (R pq).map c = R ⟨(pq.val.2, pq.val.1), Finset.mem_antidiagonal.mpr
        ((Nat.add_comm _ _).trans (Finset.mem_antidiagonal.mp pq.property))⟩
  change isHodge P
  have hpieces := hodge_decomposition_components_native_pieces X n
  have hQ := hodge_decomposition_components_native X hfinite n
  have hPnative : isHodge _ := (congrArg isHodge hpieces).mpr hQ
  convert hPnative using 1
  funext pq
  apply iInf_congr
  intro Y
  apply iInf_congr
  intro i
  apply iInf_congr
  intro ho
  apply iInf_congr
  intro hc
  apply iInf_congr
  intro hi
  apply iInf_congr
  intro hs
  apply iInf_congr
  intro hp
  obtain ⟨⟨p, q⟩, hpq⟩ := pq
  have hdeg : p + q = n := Finset.mem_antidiagonal.mp hpq
  subst n
  rfl

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
