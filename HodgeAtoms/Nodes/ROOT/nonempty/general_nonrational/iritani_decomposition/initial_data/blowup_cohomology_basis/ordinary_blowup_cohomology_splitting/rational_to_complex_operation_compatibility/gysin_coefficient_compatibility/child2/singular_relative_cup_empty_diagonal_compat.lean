module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.AlexanderWhitney.RelativeCup
public import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Relative
import TauCeti.AlgebraicTopology.Singular.Empty

public section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

/-- Diagonal compatibility for the empty-subset relative cup product: the small-pair chain
map composed with `TopPair.alexanderWhitneyDiagonal` of `(X, U)` is
`TopCat.relativeAlexanderWhitneyDiagonal U ∅` followed by `(𝟙 ⊗ₘ inv π_∅)`. -/
@[blueprint "singular_relative_cup_empty_diagonal_compat"]
theorem singularRelativeCupEmptyDiagonalCompat
    (K : Type u) [CommRing K] (X : TopCat.{u}) (U : Set X)
    [IsEmpty ↥((TopPair.ofSubset (X := X) (∅ : Set X)).snd)]
    [IsIso ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ
      (ModuleCat.of K K))] :
    SSetPair.chainComplexMap
        (TopCat.smallSingularSubcomplexPairToUnion U ∅ ≫
          TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X)
            (show Set.MapsTo (𝟙 X) (U ∪ ∅) U from fun x hx => by simpa using hx)))
        (ModuleCat.of K K) ≫
        (TopPair.ofSubset U).alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv =
      TopCat.relativeAlexanderWhitneyDiagonal U ∅ (λ_ (ModuleCat.of K K)).inv ≫
        ((𝟙 _) ⊗ₘ inv ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ
          (ModuleCat.of K K))) := by
  set Ψ : (X.smallSingularSubcomplex ![U, ∅]).pair ⟶
      TopPair.toSSetPair.obj (TopPair.ofSubset U) :=
    TopCat.smallSingularSubcomplexPairToUnion U ∅ ≫
      TopPair.toSSetPair.map (TopPair.ofSubsetMap (𝟙 X)
        (show Set.MapsTo (𝟙 X) (U ∪ ∅) U from fun x hx => by simpa using hx)) with hΨdef
  apply (CategoryTheory.cancel_epi ((X.smallSingularSubcomplex ![U, ∅]).pair.chainComplexπ
    (ModuleCat.of K K))).mp
  have hπe : (X.smallSingularSubcomplex ![U, ∅]).pair.chainComplexπ (ModuleCat.of K K) ≫
        SSetPair.chainComplexMap Ψ (ModuleCat.of K K) =
      (TopPair.ofSubset U).singularChainComplexπ (ModuleCat.of K K) := by
    have hΨright : Ψ.right = 𝟙 (TopCat.toSSet.obj X) :=
      Eq.trans (congrArg₂ CategoryStruct.comp
          (TopCat.smallSingularSubcomplexPairToUnion_right U ∅)
          ((TopPair.toSSetPair_map_right _).trans
            (congrArg _ (TopPair.ofSubsetMap_fst _ _))))
        ((congrArg (𝟙 (TopCat.toSSet.obj X) ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans
          (Category.id_comp _))
    exact Eq.trans (SSetPair.chainComplexπ_naturality (ModuleCat.of K K) Ψ).symm
      (Eq.trans (congrArg (· ≫ (TopPair.toSSetPair.obj (TopPair.ofSubset U)).chainComplexπ
            (ModuleCat.of K K))
          (congrArg (fun f => SSet.chainComplexMap f (ModuleCat.of K K)) hΨright))
        ((congrArg (· ≫ (TopPair.toSSetPair.obj (TopPair.ofSubset U)).chainComplexπ
            (ModuleCat.of K K))
          (SSet.chainComplexMap_id (TopCat.toSSet.obj X) (ModuleCat.of K K))).trans
          (Category.id_comp _)))
  refine (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) hπe).trans <|
    (TopPair.singularChainComplexπ_alexanderWhitneyDiagonal _ _).trans <|
    (congrArg (_ ≫ ·) ?_).trans <|
    (Category.assoc _ _ _).symm.trans <|
    (congrArg (· ≫ _) (TopCat.chainComplexπ_relativeAlexanderWhitneyDiagonal U ∅ _).symm).trans <|
    Category.assoc _ _ _
  exact (congrArg₂ (fun f g => f ⊗ₘ g)
    (Category.comp_id ((TopPair.ofSubset U).singularChainComplexπ
      (𝟙_ (ModuleCat K)))).symm
    (CategoryTheory.IsIso.hom_inv_id
      ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ
        (ModuleCat.of K K))).symm).trans
    (tensorHom_comp_tensorHom
      ((TopPair.ofSubset U).singularChainComplexπ (𝟙_ (ModuleCat K)))
      ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ (ModuleCat.of K K))
      (𝟙 _) (inv ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ
        (ModuleCat.of K K)))).symm

end HodgeAtoms
