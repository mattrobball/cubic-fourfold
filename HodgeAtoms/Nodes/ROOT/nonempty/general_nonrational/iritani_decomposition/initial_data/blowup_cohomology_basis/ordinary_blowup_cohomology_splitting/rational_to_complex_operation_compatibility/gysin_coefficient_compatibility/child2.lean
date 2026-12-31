module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.oriented_real_vector_bundle
public import TauCeti.Geometry.Manifold.SmoothEmbedding.NormalSpace.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Basic
public import TauCeti.Topology.VectorBundle.Thom.Isomorphism
public import TauCeti.AlgebraicTopology.Cohomology.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.Algebra.Homology.Monoidal.Cup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Complex.Basic
import TauCeti.Topology.VectorBundle.Thom.Homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.gysin_coefficient_compatibility.child2.tube_cup_comparison

public section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

/-- For a compact oriented codimension-two smooth embedding, the Thom isomorphism transported
to the ambient pair `(M, M ∖ N)` along a tubular neighborhood and excision is cup product with
the normalized Thom class, and the Gysin map is that Thom isomorphism followed by forgetting
supports.

The map `Φ` is constructed explicitly: it is `TauCeti.thomMap` of the class `u` on the Thom pair
of the normal bundle, restricted to the tubular neighborhood and transported to `(M, M ∖ N)` by
the excision inverse. Normalization: `u` is a `TauCeti.IsThomClass` of the oriented normal bundle
(`normalOrientation`) and is identified by `hτu` with the restriction of the ambient Thom class
`τ` from clause (a) of the provider, which evaluates to `+1` on positive transverse disks; hence
the sign is `+1` for the given orientation, not `-1`.

Cup convention: the displayed product is Tau Ceti's native relative-first cup product
`TopCat.singularRelativeCup` for the subsets `U ∖ N` (degree `2`) and `∅` (degree `n`), pulled
back from `U ∪ ∅` to `U ∖ N`. The Thom map is instead built from the absolute-first cup product
`TopPair.singularCup`; graded commutativity converts one to the other with sign
`(-1)^(n * 2) = +1`, since the Thom degree is even.

Bijectivity premises are the neighborhood clauses of the provider: for the tubular neighborhood
`U = range toFun`, the inclusion pullbacks `ePair` (excision to `(U, U ∖ N)`) and `iC`
(restriction to `N`) are bijective at the needed degrees, and `tubMap` (excision to `(M, M ∖ N)`
along the tubular identification) is bijective in degree `n + 2`, the same excision clause
transported along the homeomorphism `Ut ≃ U`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.gysin_coefficient_compatibility.child2"]
theorem gysin_thom_class_formula
    {E0 V0 H0 K0 N M D : Type u} [NormedAddCommGroup E0] [NormedSpace ℝ E0]
    [FiniteDimensional ℝ E0] [NormedAddCommGroup V0] [NormedSpace ℝ V0]
    [FiniteDimensional ℝ V0] [TopologicalSpace H0] [TopologicalSpace K0]
    {I : ModelWithCorners ℝ E0 H0} {J : ModelWithCorners ℝ V0 K0}
    [TopologicalSpace N] [ChartedSpace H0 N]
    [IsManifold I ((⊤ : ℕ∞) : WithTop ℕ∞) N] [T2Space N] [SecondCountableTopology N]
    [CompactSpace N] [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace K0 M]
    [IsManifold J ((⊤ : ℕ∞) : WithTop ℕ∞) M] [T2Space M] [SecondCountableTopology M]
    [J.Boundaryless] [TopologicalSpace D]
    (emb : TauCeti.SmoothEmbedding I J ((⊤ : ℕ∞) : WithTop ℕ∞) N M)
    (hn : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0)
    (hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) =
      Module.finrank ℝ V0 - Module.finrank ℝ E0)
    (normalOrientation :
      letI : ∀ y : N, FiniteDimensional ℝ (emb.isImmersion.NormalSpace y hn) := fun y => by
        change FiniteDimensional ℝ
          (TangentSpace J (emb y) ⧸ emb.isImmersion.tangentRange y hn)
        infer_instance
      letI : FiberBundle (EuclideanSpace ℝ (Fin 2))
          (fun y : N => emb.isImmersion.NormalSpace y hn) :=
        emb.normalSpaceFiberBundle hn hdim
      letI : VectorBundle ℝ (EuclideanSpace ℝ (Fin 2))
          (fun y : N => emb.isImmersion.NormalSpace y hn) :=
        emb.normalSpaceVectorBundle hn hdim
      HodgeAtoms.OrientedRealVectorBundle N (EuclideanSpace ℝ (Fin 2))
        (fun y : N => emb.isImmersion.NormalSpace y hn) (Fin 2)) :
    letI : FiberBundle (EuclideanSpace ℝ (Fin 2))
        (fun y : N => emb.isImmersion.NormalSpace y hn) :=
      emb.normalSpaceFiberBundle hn hdim
    letI : VectorBundle ℝ (EuclideanSpace ℝ (Fin 2))
        (fun y : N => emb.isImmersion.NormalSpace y hn) :=
      emb.normalSpaceVectorBundle hn hdim
    let E : N → Type u := fun y : N => emb.isImmersion.NormalSpace y hn
    ∀ (hDD : D ≃ₜ N) (K : Type u) [Field K] (n : ℕ)
      (Ut : Set (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) (toFun : Ut → M)
      (hTub : TauCeti.IsTubularNeighborhood (⇑emb) Ut toFun),
      let P : TopPair.{u} := TopPair.ofSubset (X := TopCat.of M) (Set.range ⇑emb)ᶜ
      let Q : TopPair.{u} := TopPair.ofSubset (X := TopCat.of ↥Ut) {v : Ut | v.1.2 ≠ 0}
      let incE : Q ⟶ TauCeti.thomPair.{u} (EuclideanSpace ℝ (Fin 2)) E :=
        TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
          (fun _ hv ↦ TauCeti.mem_zeroSectionCompl.2 hv)
      let tubMap : Q ⟶ P :=
        TopPair.ofSubsetMap (TopCat.ofHom ⟨toFun, hTub.isOpenEmbedding.continuous⟩)
          (fun v hv ⟨x, hx⟩ ↦
            (TauCeti.zeroSectionCompl_eq_compl_range (F := EuclideanSpace ℝ (Fin 2)) (E := E) ▸
              TauCeti.mem_zeroSectionCompl.2 hv)
              ⟨x, congrArg Subtype.val
                (hTub.isOpenEmbedding.injective ((hTub.map_zeroSection x).trans hx))⟩)
      let UM : Set M := Set.range toFun
      let UMpair : TopPair.{u} :=
        TopPair.ofSubset (X := TopCat.of ↥UM) {y : ↥UM | (y : M) ∉ Set.range ⇑emb}
      let ePair : UMpair ⟶ P :=
        TopPair.ofSubsetMap (TopCat.ofHom ⟨Subtype.val, continuous_subtypeVal⟩)
          (fun _ hv ↦ hv)
      let iC : C(N, ↥UM) :=
        ⟨fun y => ⟨emb y, Set.mem_range.2
          ⟨⟨Bundle.zeroSection (EuclideanSpace ℝ (Fin 2)) E y, hTub.zero_mem y⟩,
            hTub.map_zeroSection y⟩⟩,
          emb.isEmbedding.continuous.subtype_mk _⟩
      ∀ [IsEmpty ↥((TopPair.ofSubset (X := TopCat.of ↥UM) (∅ : Set ↥UM)).snd)]
        (τ : ↥(P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) 2))
        (he2 : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) ePair 2).hom)
        (heN : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) ePair (n + 2)).hom)
        (hiN : Function.Bijective (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (TopCat.ofHom iC) n).hom)
        (hexcN : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) tubMap (n + 2)).hom)
        (hresN : Function.Bijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) incE (n + 2)).hom)
        (u : ↥((TauCeti.thomPair.{u} (EuclideanSpace ℝ (Fin 2)) E).singularCohomology
          (ModuleCat.of K K) K (ModuleCat.of K K)
          (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))))
        (hu : TauCeti.IsThomClass (EuclideanSpace ℝ (Fin 2)) E u)
        (hτu : (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) incE
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).hom u =
          (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) tubMap
            (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).hom
            (cast (congrArg
              (fun d : ℕ => ↥(P.singularCohomology (ModuleCat.of K K) K
                (ModuleCat.of K K) d))
              (show Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 from by simp).symm) τ)),
        let Φcand : (TopCat.of N).singularCohomology (ModuleCat.of K K) K
            (ModuleCat.of K K) n →
            P.singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K) (n + 2) :=
          fun w => (LinearEquiv.ofBijective
            (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) tubMap (n + 2)).hom hexcN).symm
            ((TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) incE (n + 2)).hom
              (TauCeti.thomMap (EuclideanSpace ℝ (Fin 2)) E (ModuleCat.of K K)
                (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) n (n + 2) (by simp) u w))
        Function.Bijective Φcand ∧
        (∀ w, Φcand w =
          (LinearEquiv.ofBijective (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) ePair (n + 2)).hom
            heN).symm
            ((TopPair.singularCohomologyMap
              (TopPair.ofSubsetMap (𝟙 (TopCat.of ↥UM))
                (Set.subset_union_left : Set.MapsTo (𝟙 (TopCat.of ↥UM))
                  {y : ↥UM | (y : M) ∉ Set.range ⇑emb}
                  ({y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∪ ∅))) (n + 2)).hom
              (TopCat.singularRelativeCup (C := ModuleCat.{u} K) (X := TopCat.of ↥UM)
                (R := ModuleCat.of K K) (S := ModuleCat.of K K) (T := ModuleCat.of K K)
                (M := ModuleCat.of K K) (N := ModuleCat.of K K) (L := ModuleCat.of K K)
                K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                {y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∅
                (by
                  rw [show ((↑) ⁻¹' {y : ↥UM | (y : M) ∉ Set.range ⇑emb} :
                      Set ↥({y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∪ (∅ : Set ↥UM))) = Set.univ from
                    Set.eq_univ_of_forall fun t => by simpa using t.2]
                  exact isOpen_univ)
                (by rw [Set.preimage_empty]; exact isOpen_empty)
                2 n (n + 2) (Nat.add_comm 2 n)
                ((TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) ePair 2).hom τ)
                ((inv ((TopPair.ofSubset (X := TopCat.of ↥UM) (∅ : Set ↥UM)).singularCohomologyπ
                    (ModuleCat.of K K) K (ModuleCat.of K K) n)).hom
                  ((LinearEquiv.ofBijective
                    (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (TopCat.ofHom iC) n).hom hiN).symm w)))) ∧
        (∀ v : ↥((TopCat.of D).singularCohomology (ModuleCat.of K K) K
            (ModuleCat.of K K) n),
          (P.singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) (n + 2)).hom
              (Φcand ((TopCat.singularCohomologyMap
                (TopCat.ofHom hDD.symm.toContinuousMap) n).hom v)) =
            (P.singularCohomologyπ (ModuleCat.of K K) K (ModuleCat.of K K) (n + 2)).hom
              ((LinearEquiv.ofBijective
                  (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) ePair (n + 2)).hom heN).symm
                ((TopPair.singularCohomologyMap
                  (TopPair.ofSubsetMap (𝟙 (TopCat.of ↥UM))
                    (Set.subset_union_left : Set.MapsTo (𝟙 (TopCat.of ↥UM))
                      {y : ↥UM | (y : M) ∉ Set.range ⇑emb}
                      ({y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∪ ∅))) (n + 2)).hom
                  (TopCat.singularRelativeCup (C := ModuleCat.{u} K) (X := TopCat.of ↥UM)
                    (R := ModuleCat.of K K) (S := ModuleCat.of K K) (T := ModuleCat.of K K)
                    (M := ModuleCat.of K K) (N := ModuleCat.of K K) (L := ModuleCat.of K K)
                    K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
                    {y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∅
                    (by
                      rw [show ((↑) ⁻¹' {y : ↥UM | (y : M) ∉ Set.range ⇑emb} :
                          Set ↥({y : ↥UM | (y : M) ∉ Set.range ⇑emb} ∪ (∅ : Set ↥UM))) =
                        Set.univ from
                        Set.eq_univ_of_forall fun t => by simpa using t.2]
                      exact isOpen_univ)
                    (by rw [Set.preimage_empty]; exact isOpen_empty)
                    2 n (n + 2) (Nat.add_comm 2 n)
                    ((TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) ePair 2).hom τ)
                    ((inv ((TopPair.ofSubset (X := TopCat.of ↥UM) (∅ : Set ↥UM)).singularCohomologyπ
                        (ModuleCat.of K K) K (ModuleCat.of K K) n)).hom
                      ((LinearEquiv.ofBijective
                        (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K) (TopCat.ofHom iC) n).hom hiN).symm
                        ((TopCat.singularCohomologyMap
                          (TopCat.ofHom hDD.symm.toContinuousMap) n).hom v)))))))) := by
  intro E hDD K _ n Ut toFun hTub P Q incE tubMap UM UMpair ePair iC _ τ he2 heN hiN
    hexcN hresN u hu hτu Φcand
  have hmid := gysin_tube_cup_comparison emb hn hdim normalOrientation K n Ut toFun hTub τ heN
    hiN hexcN u hτu
  letI : FiberBundle (EuclideanSpace ℝ (Fin 2)) E := emb.normalSpaceFiberBundle hn hdim
  letI : VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E :=
    emb.normalSpaceVectorBundle hn hdim
  constructor
  · exact (LinearEquiv.ofBijective
      (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        tubMap (n + 2)).hom hexcN).symm.bijective.comp
      (hresN.comp (TauCeti.bijective_thomMap_of_field (ModuleCat.of K K) n (n + 2) (by simp) hu))
  · intro w
    constructor
    · exact hmid w
    · intro v
      exact congrArg _ (hmid _)

end HodgeAtoms
