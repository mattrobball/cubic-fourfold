module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.complex_conjugation
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_internal.hodge_decomposition_components_internal_clopen_native
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition
import TauCeti.Algebra.DirectSum.Internal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_internal.hodge_decomposition_components_internal_pi
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

/-- The internal direct sum part of the componentwise Hodge decomposition on cohomology. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_internal"]
theorem hodge_decomposition_components_internal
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
    DirectSum.IsInternal P := by
  classical
  intro H P c
  obtain ⟨r, Y, i, hI, hS, hP, _, _, _, _, hres, hmetric, hpieces⟩ :=
    hodgeDecompositionComponents_clopen_native X n
  let E (a : Fin r) := Fin (TopologicalSpace.dim (Y a).left) → ℂ
  let (a : Fin r) : AlgebraicGeometry.IsIntegral (Y a).left := hI a
  let (a : Fin r) : Smooth (Y a).hom := hS a
  let (a : Fin r) : IsProjective (Y a).hom := hP a
  let (a : Fin r) : CompactSpace (ComplexPoint (Y a)) :=
    AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := Y a)
  let (a : Fin r) : SecondCountableTopology (ComplexPoint (Y a)) :=
    ChartedSpace.secondCountable_of_sigmaCompact (E a) (ComplexPoint (Y a))
  let (a : Fin r) : IsManifold 𝓘(ℝ, E a) ∞ (ComplexPoint (Y a)) :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, E a) ∞ (ComplexPoint (Y a)))
  let V (a : Fin r) := (H.obj (Opposite.op (complexAnalytification.obj (Y a))) : Type)
  let res : (H.obj (Opposite.op (complexAnalytification.obj X)) : Type) ≃ₗ[ℂ] (∀ a, V a) :=
    LinearEquiv.ofBijective _ hres
  let P₀ (a : Fin r) (pq : ↥(Finset.antidiagonal n)) : Submodule ℂ (V a) :=
    let T := complexAnalytification.obj (Y a)
    let e := (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (HodgeAtoms.singularCochainULiftIso ℂ T).1.symm
    let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (E a) (ComplexPoint (Y a))
    let f := HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E a) (ComplexPoint (Y a)) n
    ((TauCeti.complexDeRhamCohomology.hodgePiece J n pq.val.1 pq.val.2).map f).map e.hom.hom
  have hlocal (a : Fin r) : DirectSum.IsInternal (P₀ a) := by
    let T := complexAnalytification.obj (Y a)
    let e := (HomologicalComplex.homologyFunctor _ _ n).mapIso
      (HodgeAtoms.singularCochainULiftIso ℂ T).1.symm
    obtain ⟨σ, hσ⟩ := hmetric a
    have hg := HodgeAtoms.kahlerCohomologyHodgeDecomposition σ hσ n
    let Q (pq : ↥(Finset.antidiagonal n)) : Submodule ℂ (V a) :=
      ((Finset.mem_antidiagonal.mp pq.property) ▸
        (HodgeAtoms.deRhamClass (E := E a) (ComplexPoint (Y a))).2 pq.val.1 pq.val.2).map
        e.hom.hom
    have hQ : DirectSum.IsInternal Q := hg.map_linearEquiv e.toLinearEquiv
    suffices P₀ a = Q by simpa only [← this] using hQ
    funext pq
    obtain ⟨⟨p, q⟩, hpq⟩ := pq
    have hdeg : p + q = n := Finset.mem_antidiagonal.mp hpq
    subst n
    change ((TauCeti.complexDeRhamCohomology.hodgePiece
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (E a) (ComplexPoint (Y a)))
        (p + q) p q).map
        (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E a) (ComplexPoint (Y a)) (p + q))).map
        e.hom.hom =
      ((HodgeAtoms.deRhamClass (E := E a) (ComplexPoint (Y a))).2 p q).map e.hom.hom
    rw [HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece]
  have hproduct := HodgeAtoms.isInternal_pi_submodule P₀ hlocal
  convert hproduct.map_linearEquiv res.symm using 1
  funext pq
  exact (hpieces pq).trans
    (Submodule.map_equiv_eq_comap_symm res.symm
      (Submodule.pi Set.univ (fun a => P₀ a pq))).symm

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
