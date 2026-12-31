module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components.native_restriction
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

/-- The singular project and native clopen restriction families agree in every bidegree. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components.native_components"]
theorem hodge_decomposition_components_native_pieces
    (X : Over (Spec (CommRingCat.of ℂ))) (n : ℕ) :
    let H := TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
      (ModuleCat.of ℂ (ULift.{0} ℂ)) n
    let P (pq : ↥(Finset.antidiagonal n)) :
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
        ((Finset.mem_antidiagonal.mp pq.property) ▸
          HodgeAtoms.hodgeComponentULift (E := E) (ComplexPoint Y) pq.val.1 pq.val.2).comap
          (H.map (complexAnalytification.map i).op).hom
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
        let e := (HodgeAtoms.singularCohomologyULiftEquiv ℂ T n).symm
        let I := 𝓘(ℝ, E)
        let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E (ComplexPoint Y)
        let integration := HodgeAtoms.complexDeRhamComparison I (ComplexPoint Y) n
        let piece := (TauCeti.complexDeRhamCohomology.hodgePiece J n pq.val.1 pq.val.2).map integration
        (piece.map e.toLinearMap).comap (H.map (complexAnalytification.map i).op).hom
    P = Q := by
  intro H P Q
  funext pq
  dsimp only [P, Q]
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
  let : AlgebraicGeometry.IsIntegral Y.left := hi
  let : Smooth Y.hom := hs
  let : IsProjective Y.hom := hp
  obtain ⟨⟨p, q⟩, hpq⟩ := pq
  have hdeg : p + q = n := Finset.mem_antidiagonal.mp hpq
  subst n
  apply congrArg (Submodule.comap (H.map (complexAnalytification.map i).op).hom)
  exact hodge_decomposition_component_native_restriction Y (p + q) p q rfl

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
