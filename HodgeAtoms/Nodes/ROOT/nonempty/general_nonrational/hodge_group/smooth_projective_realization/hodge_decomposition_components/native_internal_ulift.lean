module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.lifted_component

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_internal

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

/-- The internal direct sum for the ULift family of componentwise Hodge pieces. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components.native_internal_ulift"]
theorem hodge_decomposition_components_native_internal_ulift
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
    DirectSum.IsInternal P := by
  intro H P
  have h_int := hodge_decomposition_components_internal X hfinite n
  convert h_int using 1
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
  letI : IsOpenImmersion i.left := ho
  letI : IsClosedImmersion i.left := hc
  letI : AlgebraicGeometry.IsIntegral Y.left := hi
  letI : Smooth Y.hom := hs
  letI : IsProjective Y.hom := hp
  let E := Fin (TopologicalSpace.dim Y.left) → ℂ
  letI : IsManifold 𝓘(ℝ, E) ∞ (ComplexPoint Y) :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, E) ∞ (ComplexPoint Y))
  obtain ⟨⟨p, q⟩, hpq⟩ := pq
  have hdeg : p + q = n := Finset.mem_antidiagonal.mp hpq
  subst n
  have hUL (k a b : ℕ) (h : a + b = k) :
      (h ▸ HodgeAtoms.hodgeComponentULift (E := E) (ComplexPoint Y) a b) =
        ((h ▸ (HodgeAtoms.deRhamClass (E := E) (ComplexPoint Y)).2 a b).map
          (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) k).mapIso
            (HodgeAtoms.singularCochainULiftIso ℂ (complexAnalytification.obj Y)).1.symm).hom.hom)) := by
    subst k
    rfl
  exact congrArg (Submodule.comap (H.map (complexAnalytification.map i).op).hom)
    (hUL (p + q) p q rfl)

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
