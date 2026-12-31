module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import HodgeAtoms.Nodes.def.singular_cohomology_coefficient_change.ulift_comparison

public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_internal.hodge_decomposition_components_internal_clopen_native.component_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_internal.hodge_decomposition_components_internal_clopen_native.component_restriction_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization.hodge_decomposition_components_internal.hodge_decomposition_components_internal_clopen_native.piece_comap_eq
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.complex_points_projective_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_metric.immersion_pullback_kahler_metric
public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization

private theorem component_kahler (Y : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral Y.left]
    [Smooth Y.hom] [IsProjective Y.hom] :
    let E := Fin (TopologicalSpace.dim Y.left) → ℂ
    letI : CompactSpace (ComplexPoint Y) :=
      AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := Y)
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact E (ComplexPoint Y)
    letI : IsManifold 𝓘(ℝ, E) ∞ (ComplexPoint Y) :=
      IsManifold.restrictScalars ℝ (inferInstance : IsManifold 𝓘(ℂ, E) ∞ (ComplexPoint Y))
    ∃ σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) (ComplexPoint Y),
      σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E (ComplexPoint Y)) := by
  intro E
  obtain ⟨n, f, hf, himm, -⟩ := HodgeAtoms.complexPoint_projective_embedding Y
    (TopologicalSpace.dim Y.left)
  exact HodgeAtoms.immersionPullbackKahlerMetric (E := E) (ComplexPoint Y) n f hf himm

private theorem range_eq_connectedComponent {X Y : Over (Spec (CommRingCat.of ℂ))} (i : Y ⟶ X)
    [IsOpenImmersion i.left] [IsClosedImmersion i.left] [AlgebraicGeometry.IsIntegral Y.left] (y : Y.left) :
    Set.range i.left.base = connectedComponent (i.left.base y) := by
  have hopen : IsOpen (Set.range i.left.base) := i.left.isOpenEmbedding.isOpen_range
  have hclosed : IsClosed (Set.range i.left.base) := i.left.isClosedEmbedding.isClosed_range
  have hconn : _root_.IsPreconnected (Set.range i.left.base) :=
    isPreconnected_range i.left.base.hom.continuous
  refine le_antisymm (hconn.subset_connectedComponent ⟨y, rfl⟩) ?_
  exact (IsClopen.connectedComponent_subset ⟨hclosed, hopen⟩ ⟨y, rfl⟩)



/-- The intersection of the clopen restriction preimages is the pullback of the product of
the native Hodge pieces on the connected components, under restriction and integration. -/
@[blueprint "hodge_decomposition_components_internal_clopen_native"]
theorem hodgeDecompositionComponents_clopen_native
    (X : Over (Spec (CommRingCat.of ℂ))) [Smooth X.hom] [IsProjective X.hom]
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
    ∃ (r : ℕ) (Y : Fin r → Over (Spec (CommRingCat.of ℂ))) (i : ∀ a, Y a ⟶ X)
      (hI : ∀ a, AlgebraicGeometry.IsIntegral (Y a).left) (hS : ∀ a, Smooth (Y a).hom)
      (hP : ∀ a, IsProjective (Y a).hom),
      (∀ a, IsOpenImmersion (i a).left ∧ IsClosedImmersion (i a).left) ∧
      (∀ a, ∃ x : X.left, Set.range (i a).left.base = connectedComponent x) ∧
      (∀ x : X.left, ∃ a, Set.range (i a).left.base = connectedComponent x) ∧
      (∀ a b : Fin r, a ≠ b → Set.range (i a).left.base ≠ Set.range (i b).left.base) ∧
      let V (a : Fin r) := (H.obj (Opposite.op (complexAnalytification.obj (Y a))) : Type)
      let res : (H.obj (Opposite.op (complexAnalytification.obj X)) : Type) →ₗ[ℂ] (∀ a, V a) :=
        LinearMap.pi (fun a => (H.map (complexAnalytification.map (i a)).op).hom)
      Function.Bijective res ∧
      let E (a : Fin r) := Fin (TopologicalSpace.dim (Y a).left) → ℂ
      letI (a : Fin r) : AlgebraicGeometry.IsIntegral (Y a).left := hI a
      letI (a : Fin r) : Smooth (Y a).hom := hS a
      letI (a : Fin r) : IsProjective (Y a).hom := hP a
      letI (a : Fin r) : CompactSpace (ComplexPoint (Y a)) :=
        AlgebraicGeometry.IsProjective.complexPoint_compactSpace (X := Y a)
      letI (a : Fin r) : SecondCountableTopology (ComplexPoint (Y a)) :=
        ChartedSpace.secondCountable_of_sigmaCompact (E a) (ComplexPoint (Y a))
      letI (a : Fin r) : IsManifold 𝓘(ℝ, E a) ∞ (ComplexPoint (Y a)) :=
        IsManifold.restrictScalars ℝ
          (inferInstance : IsManifold 𝓘(ℂ, E a) ∞ (ComplexPoint (Y a)))
      (∀ a, ∃ σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E a) (ComplexPoint (Y a)),
        σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (E a)
          (ComplexPoint (Y a)))) ∧
      let P₀ (a : Fin r) (pq : ↥(Finset.antidiagonal n)) : Submodule ℂ (V a) :=
        let T := complexAnalytification.obj (Y a)
        let e := (HomologicalComplex.homologyFunctor _ _ n).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ T).1.symm
        let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (E a) (ComplexPoint (Y a))
        let f := HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E a) (ComplexPoint (Y a)) n
        ((TauCeti.complexDeRhamCohomology.hodgePiece J n pq.val.1 pq.val.2).map f).map e.hom.hom
      ∀ pq : ↥(Finset.antidiagonal n),
        P pq = (Submodule.pi Set.univ (fun a => P₀ a pq)).comap res := by
  classical
  intro H P
  obtain ⟨r, Y, i, hI, hS, hP, hclopen, hcomp, hcover, hdist⟩ := componentData_exists X
  refine ⟨r, Y, i, hI, hS, hP, hclopen, hcomp, hcover, hdist, ?_⟩
  intro V res
  refine ⟨componentRestriction_bijective X n r Y i hclopen hcomp hcover hdist, ?_⟩
  intro E
  have (a : Fin r) : AlgebraicGeometry.IsIntegral (Y a).left := hI a
  have (a : Fin r) : Smooth (Y a).hom := hS a
  have (a : Fin r) : IsProjective (Y a).hom := hP a
  have (a : Fin r) : IsManifold 𝓘(ℝ, E a) ∞ (ComplexPoint (Y a)) :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, E a) ∞ (ComplexPoint (Y a)))
  refine ⟨fun a => component_kahler (Y a), ?_⟩
  intro P₀ pq
  obtain ⟨⟨p, q⟩, hpq⟩ := pq
  have hdeg : p + q = n := Finset.mem_antidiagonal.mp hpq
  subst hdeg
  have hP0 : ∀ a, P₀ a ⟨⟨p, q⟩, hpq⟩ =
      ((HodgeAtoms.deRhamClass (E := E a) (ComplexPoint (Y a))).2 p q).map
        ((HomologicalComplex.homologyFunctor _ _ (p + q)).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ
            (complexAnalytification.obj (Y a))).1.symm).hom.hom := by
    intro a
    change ((TauCeti.complexDeRhamCohomology.hodgePiece
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (E a) (ComplexPoint (Y a)))
        (p + q) p q).map
        (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E a) (ComplexPoint (Y a)) (p + q))).map _ = _
    rw [HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece]
    rfl
  apply le_antisymm
  · intro c hc
    rw [Submodule.mem_comap, Submodule.mem_pi]
    intro a _
    simp only [P, Submodule.mem_iInf] at hc
    have hca := hc (Y a) (i a) (hclopen a).1 (hclopen a).2 (hI a) (hS a) (hP a)
    rw [hP0 a]
    exact hca
  · intro c hc
    simp only [P, Submodule.mem_iInf]
    intro Y' i' ho hcl hI' hS' hP'
    have := ho
    have := hcl
    have := hI'
    obtain ⟨y⟩ : Nonempty Y'.left := inferInstance
    obtain ⟨a, ha⟩ := hcover (i'.left.base y)
    have hr : Set.range i'.left.base = Set.range (i a).left.base := by
      rw [ha]
      exact range_eq_connectedComponent i' y
    have heq := clopenImmersion_pieceComap_eq X (p + q) ⟨⟨p, q⟩, hpq⟩ Y' i' ho hcl hI' hS' hP'
      (Y a) (i a) (hclopen a).1 (hclopen a).2 (hI a) (hS a) (hP a) hr
    have hca := Submodule.mem_pi.1 (Submodule.mem_comap.1 hc) a (Set.mem_univ _)
    rw [hP0 a] at hca
    have hmem : c ∈ (((HodgeAtoms.deRhamClass (E := E a) (ComplexPoint (Y a))).2 p q).map
        ((HomologicalComplex.homologyFunctor _ _ (p + q)).mapIso
          (HodgeAtoms.singularCochainULiftIso ℂ
            (complexAnalytification.obj (Y a))).1.symm).hom.hom).comap
          (H.map (complexAnalytification.map (i a)).op).hom := hca
    exact heq ▸ hmem

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smooth_projective_realization
