module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«ROOT».nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.gysin_coefficient_compatibility.child2.singular_relative_cup_empty_diagonal_compat
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
public import TauCeti.AlgebraicTopology.Singular.AlexanderWhitney.RelativeCup
import TauCeti.AlgebraicTopology.Singular.Empty

public section

open CategoryTheory MonoidalCategory

universe u

namespace HodgeAtoms

/-- Empty-subset relative cup comparison: pulling the relative cup product for `U` and
`∅` back to the pair `(X, U)` is the cup product along the Alexander–Whitney diagonal
of `(X, U)` of the first class with the absolute image of the second. -/
@[blueprint "singular_relative_cup_empty_to_aw_cup"]
theorem singularRelativeCupEmptyToAwCup
    (K : Type u) [CommRing K] (X : TopCat.{u}) (U : Set X)
    [IsEmpty ↥((TopPair.ofSubset (X := X) (∅ : Set X)).snd)]
    [IsIso ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ
      (ModuleCat.of K K))]
    {p q n : ℕ} (h : p + q = n)
    (hU : IsOpen ((↑) ⁻¹' U : Set ↥(U ∪ ∅)))
    (hV : IsOpen ((↑) ⁻¹' (∅ : Set X) : Set ↥(U ∪ ∅)))
    (α : ↥((TopPair.ofSubset (X := X) U).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) p))
    (β : ↥((TopPair.ofSubset (X := X) (∅ : Set X)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) q)) :
    (TopPair.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        (TopPair.ofSubsetMap (𝟙 X)
          (Set.subset_union_left : Set.MapsTo (𝟙 X) U (U ∪ ∅))) n).hom
        (TopCat.singularRelativeCup (C := ModuleCat.{u} K) (X := X)
          (R := ModuleCat.of K K) (S := ModuleCat.of K K) (T := ModuleCat.of K K)
          (M := ModuleCat.of K K) (N := ModuleCat.of K K) (L := ModuleCat.of K K)
          K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom U ∅ hU hV p q n h α β)
      = TauCeti.ChainComplex.cup K
          ((TopPair.ofSubset (X := X) U).alexanderWhitneyDiagonal
            (λ_ (ModuleCat.of K K)).inv)
          (λ_ (ModuleCat.of K K)).hom p q n h α
          (((TopPair.ofSubset (X := X) (∅ : Set X)).singularCohomologyπ
            (ModuleCat.of K K) K (ModuleCat.of K K) q).hom β) := by
  set ι' : (TopPair.ofSubset (X := X) (U ∪ ∅)) ⟶ (TopPair.ofSubset (X := X) U) :=
    TopPair.ofSubsetMap (𝟙 X)
      (show Set.MapsTo (𝟙 X) (U ∪ ∅) U from fun x hx => by simpa using hx) with hι'def
  set Ψ : (X.smallSingularSubcomplex ![U, ∅]).pair ⟶
      TopPair.toSSetPair.obj (TopPair.ofSubset (X := X) U) :=
    TopCat.smallSingularSubcomplexPairToUnion U ∅ ≫ TopPair.toSSetPair.map ι' with hΨdef
  set AWcup : ↥((TopPair.ofSubset (X := X) U).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) n) :=
    TauCeti.ChainComplex.cup K
      ((TopPair.ofSubset (X := X) U).alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
      (λ_ (ModuleCat.of K K)).hom p q n h α
      (((TopPair.ofSubset (X := X) (∅ : Set X)).singularCohomologyπ
        (ModuleCat.of K K) K (ModuleCat.of K K) q).hom β) with hAWdef
  set RC : ↥((TopPair.ofSubset (X := X) (U ∪ ∅)).singularCohomology
      (ModuleCat.of K K) K (ModuleCat.of K K) n) :=
    TopCat.singularRelativeCup (C := ModuleCat.{u} K) (X := X)
      (R := ModuleCat.of K K) (S := ModuleCat.of K K) (T := ModuleCat.of K K)
      (M := ModuleCat.of K K) (N := ModuleCat.of K K) (L := ModuleCat.of K K)
      K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom U ∅ hU hV p q n h α β
    with hRCdef
  have hdiag : SSetPair.chainComplexMap Ψ (ModuleCat.of K K) ≫
        (TopPair.ofSubset (X := X) U).alexanderWhitneyDiagonal
          (λ_ (ModuleCat.of K K)).inv
      = TopCat.relativeAlexanderWhitneyDiagonal U ∅ (λ_ (ModuleCat.of K K)).inv ≫
        ((𝟙 _) ⊗ₘ CategoryTheory.inv
          ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ
            (ModuleCat.of K K))) :=
    singularRelativeCupEmptyDiagonalCompat K X U
  -- Cup naturality along `Ψ`, via the diagonal compatibility.
  have hπhom : ((TopPair.ofSubset (X := X) (∅ : Set X)).singularCohomologyπ
        (ModuleCat.of K K) K (ModuleCat.of K K) q).hom β
      = (HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).map
          ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ
            (ModuleCat.of K K)).op) q).hom β := rfl
  have hD : (𝟙 _) ≫ TopCat.relativeAlexanderWhitneyDiagonal U ∅
        (λ_ (ModuleCat.of K K)).inv
      = (SSetPair.chainComplexMap Ψ (ModuleCat.of K K) ≫
          (TopPair.ofSubset (X := X) U).alexanderWhitneyDiagonal
            (λ_ (ModuleCat.of K K)).inv)
        ≫ HomologicalComplex.tensorHom (𝟙 _)
          ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ
            (ModuleCat.of K K)) := by
    set Cid : ChainComplex (ModuleCat.{u} K) ℕ :=
      (TopPair.ofSubset (X := X) U).singularChainComplex (𝟙_ (ModuleCat.{u} K)) with hCid
    have htens : HomologicalComplex.tensorHom (𝟙 Cid)
          ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ
            (ModuleCat.of K K))
        = (𝟙 Cid) ⊗ₘ ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ
            (ModuleCat.of K K)) := rfl
    set T1 := (𝟙 Cid) ⊗ₘ CategoryTheory.inv
      ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ (ModuleCat.of K K))
      with hT1
    set T2 := (𝟙 Cid) ⊗ₘ ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ
      (ModuleCat.of K K)) with hT2
    have hdiag' : SSetPair.chainComplexMap Ψ (ModuleCat.of K K) ≫
          (TopPair.ofSubset (X := X) U).alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv
        = TopCat.relativeAlexanderWhitneyDiagonal U ∅ (λ_ (ModuleCat.of K K)).inv ≫ T1 :=
      hdiag
    have htenscomp : T1 ≫ T2 = 𝟙 _ := by
      rw [hT1, hT2, CategoryTheory.MonoidalCategory.tensorHom_comp_tensorHom,
        CategoryTheory.IsIso.inv_hom_id]
      simp
    calc (𝟙 _) ≫ TopCat.relativeAlexanderWhitneyDiagonal U ∅ (λ_ (ModuleCat.of K K)).inv
        = TopCat.relativeAlexanderWhitneyDiagonal U ∅ (λ_ (ModuleCat.of K K)).inv :=
        CategoryTheory.Category.id_comp _
      _ = TopCat.relativeAlexanderWhitneyDiagonal U ∅ (λ_ (ModuleCat.of K K)).inv
          ≫ 𝟙 _ := (CategoryTheory.Category.comp_id _).symm
      _ = TopCat.relativeAlexanderWhitneyDiagonal U ∅ (λ_ (ModuleCat.of K K)).inv
          ≫ (T1 ≫ T2) := by rw [htenscomp]
      _ = (TopCat.relativeAlexanderWhitneyDiagonal U ∅ (λ_ (ModuleCat.of K K)).inv
          ≫ T1) ≫ T2 :=
        (CategoryTheory.Category.assoc _ _ _).symm
      _ = (SSetPair.chainComplexMap Ψ (ModuleCat.of K K) ≫
            (TopPair.ofSubset (X := X) U).alexanderWhitneyDiagonal
              (λ_ (ModuleCat.of K K)).inv)
          ≫ HomologicalComplex.tensorHom (𝟙 Cid)
            ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ
              (ModuleCat.of K K)) := by
          rw [← hdiag', ← htens]
          exact rfl
  have hnat2 : TauCeti.ChainComplex.cup K
        (SSetPair.chainComplexMap Ψ (ModuleCat.of K K) ≫
          (TopPair.ofSubset (X := X) U).alexanderWhitneyDiagonal
            (λ_ (ModuleCat.of K K)).inv)
        (λ_ (ModuleCat.of K K)).hom p q n h α
        (((TopPair.ofSubset (X := X) (∅ : Set X)).singularCohomologyπ
          (ModuleCat.of K K) K (ModuleCat.of K K) q).hom β)
      = TauCeti.ChainComplex.cup K
          (TopCat.relativeAlexanderWhitneyDiagonal U ∅ (λ_ (ModuleCat.of K K)).inv)
          (λ_ (ModuleCat.of K K)).hom p q n h α β := by
    have hnat := TauCeti.ChainComplex.cup_naturality
      (TopCat.relativeAlexanderWhitneyDiagonal U ∅ (λ_ (ModuleCat.of K K)).inv)
      (λ_ (ModuleCat.of K K)).hom
      (SSetPair.chainComplexMap Ψ (ModuleCat.of K K) ≫
        (TopPair.ofSubset (X := X) U).alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
      (𝟙 _) (𝟙 _)
      ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ (ModuleCat.of K K))
      hD p q n h α β
    have hπhom' : (HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).map
            ((TopPair.ofSubset (X := X) (∅ : Set X)).singularChainComplexπ
              (ModuleCat.of K K)).op) q) β
        = ((TopPair.ofSubset (X := X) (∅ : Set X)).singularCohomologyπ
            (ModuleCat.of K K) K (ModuleCat.of K K) q).hom β := hπhom
    simp [← hπhom'] at hnat ⊢
    exact hnat
  have hpre : TauCeti.ChainComplex.cup K
        (SSetPair.chainComplexMap Ψ (ModuleCat.of K K) ≫
          (TopPair.ofSubset (X := X) U).alexanderWhitneyDiagonal
            (λ_ (ModuleCat.of K K)).inv)
        (λ_ (ModuleCat.of K K)).hom p q n h α
        (((TopPair.ofSubset (X := X) (∅ : Set X)).singularCohomologyπ
          (ModuleCat.of K K) K (ModuleCat.of K K) q).hom β)
      = HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).map
            (SSetPair.chainComplexMap Ψ (ModuleCat.of K K)).op) n AWcup := by
    rw [hAWdef]
    exact TauCeti.ChainComplex.cup_precomp
      ((TopPair.ofSubset (X := X) U).alexanderWhitneyDiagonal (λ_ (ModuleCat.of K K)).inv)
      (λ_ (ModuleCat.of K K)).hom
      (SSetPair.chainComplexMap Ψ (ModuleCat.of K K))
      p q n h α
      (((TopPair.ofSubset (X := X) (∅ : Set X)).singularCohomologyπ
        (ModuleCat.of K K) K (ModuleCat.of K K) q).hom β)
  have hcupnat : TauCeti.ChainComplex.cup K
        (TopCat.relativeAlexanderWhitneyDiagonal U ∅ (λ_ (ModuleCat.of K K)).inv)
        (λ_ (ModuleCat.of K K)).hom p q n h α β
      = HomologicalComplex.homologyMap
          ((TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).map
            (SSetPair.chainComplexMap Ψ (ModuleCat.of K K)).op) n AWcup :=
    hnat2.symm.trans hpre
  -- Factor the `Ψ` pullback through the small-to-union map and `ι'`.
  have hΨfact : HomologicalComplex.homologyMap
        ((TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).map
          (SSetPair.chainComplexMap Ψ (ModuleCat.of K K)).op) n AWcup
      = HomologicalComplex.homologyMap
          (SSetPair.cochainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U ∅)) n
          ((TopPair.singularCohomologyMap ι' n).hom AWcup) := by
    have hchain : SSetPair.chainComplexMap Ψ (ModuleCat.of K K)
        = SSetPair.chainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U ∅)
            (ModuleCat.of K K)
          ≫ SSetPair.chainComplexMap (TopPair.toSSetPair.map ι') (ModuleCat.of K K) := by
      rw [hΨdef]
      exact CategoryTheory.Functor.map_comp _ _ _
    have hmorph : ((TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).map
          (SSetPair.chainComplexMap Ψ (ModuleCat.of K K)).op)
        = (((TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).map
            (SSetPair.chainComplexMap (TopPair.toSSetPair.map ι') (ModuleCat.of K K)).op)
          ≫ ((TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).map
            (SSetPair.chainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U ∅)
              (ModuleCat.of K K)).op)) := by
      rw [hchain, CategoryTheory.op_comp, CategoryTheory.Functor.map_comp]
    have happ := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyMap_comp
        ((TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).map
          (SSetPair.chainComplexMap (TopPair.toSSetPair.map ι') (ModuleCat.of K K)).op)
        ((TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).map
          (SSetPair.chainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U ∅)
            (ModuleCat.of K K)).op) n)
      (AWcup : ↥(HomologicalComplex.homology
        ((TauCeti.ChainComplex.linearYonedaFunctor K (ModuleCat.of K K)).obj
          (Opposite.op ((TopPair.ofSubset (X := X) U).singularChainComplex
            (ModuleCat.of K K)))) n))
    rw [hmorph]
    exact happ
  have hsmall : HomologicalComplex.homologyMap
        (SSetPair.cochainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U ∅)) n RC
      = TauCeti.ChainComplex.cup K
          (TopCat.relativeAlexanderWhitneyDiagonal U ∅ (λ_ (ModuleCat.of K K)).inv)
          (λ_ (ModuleCat.of K K)).hom p q n h α β := by
    rw [hRCdef]
    exact TopCat.homologyMap_cochainComplexMap_singularRelativeCup K
      (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom U ∅ hU hV p q n h α β
  have hcombine : HomologicalComplex.homologyMap
        (SSetPair.cochainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U ∅)) n RC
      = HomologicalComplex.homologyMap
          (SSetPair.cochainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U ∅)) n
          ((TopPair.singularCohomologyMap ι' n).hom AWcup) := by
    rw [hsmall, hcupnat, hΨfact]
  haveI : IsIso (HomologicalComplex.homologyMap
      (SSetPair.cochainComplexMap (TopCat.smallSingularSubcomplexPairToUnion U ∅)) n) :=
    TopCat.isIso_homologyMap_cochainComplexMap_smallSingularSubcomplexPairToUnion
      (ModuleCat.of K K) K (ModuleCat.of K K) U ∅ hU hV n
  have hrel : RC = (TopPair.singularCohomologyMap ι' n).hom AWcup :=
    (CategoryTheory.ConcreteCategory.bijective_of_isIso _).injective hcombine
  have hιι' : (TopPair.ofSubsetMap (𝟙 X)
        (Set.subset_union_left : Set.MapsTo (𝟙 X) U (U ∪ ∅))) ≫ ι'
      = 𝟙 (TopPair.ofSubset (X := X) U) := by
    rw [hι'def]
    calc (TopPair.ofSubsetMap (𝟙 X)
          (Set.subset_union_left : Set.MapsTo (𝟙 X) U (U ∪ ∅)))
        ≫ (TopPair.ofSubsetMap (𝟙 X)
          (show Set.MapsTo (𝟙 X) (U ∪ ∅) U from fun x hx => by simpa using hx))
        = TopPair.ofSubsetMap (𝟙 X)
            (show Set.MapsTo (𝟙 X) U U from fun x hx => hx) :=
          TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (by simp)
      _ = 𝟙 (TopPair.ofSubset (X := X) U) := TopPair.ofSubsetMap_id _
  have hfin : (TopPair.singularCohomologyMap (TopPair.ofSubsetMap (𝟙 X)
        (Set.subset_union_left : Set.MapsTo (𝟙 X) U (U ∪ ∅))) n)
        ((TopPair.singularCohomologyMap ι' n) AWcup) = AWcup := by
    rw [← TopPair.singularCohomologyMap_comp_apply, hιι',
      TopPair.singularCohomologyMap_id]
    rfl
  rw [hrel]
  exact hfin

end HodgeAtoms
