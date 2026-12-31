module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.RestrictScalars
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Singular.Coefficients.RestrictScalars
public import SymplecticGeometry.AlgebraicTopology.SimplicialSet.Homology.Relative.RestrictScalars
import SymplecticGeometry.AlgebraicTopology.Singular.RestrictScalars
import SymplecticGeometry.Algebra.Homology.Additive

public section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex Simplicial

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts
attribute [local instance] MonoidalPreadditive.monoidalLinearInt
attribute [local instance high] ModuleCat.instLinear

namespace HodgeAtoms

/-- The relative cochain comparison restricting a rational cochain over `ℚ` to a cochain
over `ℤ` with values in `ℚ`: it precomposes with `SSetPair.restrictScalarsChainMap`. -/
noncomputable def pairRestrictScalarsCochainMap (P : TopPair.{0}) :
    ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).mapHomologicalComplex _).obj
        (P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ))) ⟶
      P.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj (𝟙_ (ModuleCat.{0} ℚ))) where
  f p := ModuleCat.ofHom
    { toFun φ := (SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopPair.toSSetPair.obj P)).f p ≫
          (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map φ
      map_add' φ ψ := by
        ext x
        rfl
      map_smul' r φ := by
        ext x
        rfl }
  comm' i j _ := by
    ext φ
    have key (φ' : (P.singularChainComplex (𝟙_ (ModuleCat.{0} ℚ))).X i ⟶
        𝟙_ (ModuleCat.{0} ℚ)) :
        (P.singularChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).d j i ≫
            (SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
              (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
              (TopPair.toSSetPair.obj P)).f i ≫
          (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map φ' =
        (SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
            (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
            (TopPair.toSSetPair.obj P)).f j ≫
          (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
            (((P.singularChainComplex (𝟙_ (ModuleCat.{0} ℚ))).d j i ≫ φ')) := by
      rw [Functor.map_comp, ← Category.assoc, ← Category.assoc,
        ← HomologicalComplex.Hom.comm, Functor.mapHomologicalComplex_obj_d]
      rfl
    exact key φ

/-- The relative cochain comparison precomposes a cochain with the chain comparison. -/
lemma pairRestrictScalarsCochainMap_f_apply (P : TopPair.{0}) (p : ℕ)
    (φ : (P.singularChainComplex (𝟙_ (ModuleCat.{0} ℚ))).X p ⟶
      𝟙_ (ModuleCat.{0} ℚ)) :
    (pairRestrictScalarsCochainMap P).f p φ =
      (SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopPair.toSSetPair.obj P)).f p ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map φ := by
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- Rational cochains on a space are determined by, and give, their restrictions to integral
chains: the absolute cochain comparison is bijective in each degree, in the form
`φ ↦ restrictChain ≫ F.map φ` with the `SSet` chain comparison. -/
lemma restrictScalarsCochainMap_bijective_apply (X : TopCat.{0}) (p : ℕ) :
    Function.Bijective fun φ : ((TopCat.toSSet.obj X).chainComplex
        (𝟙_ (ModuleCat.{0} ℚ))).X p ⟶ 𝟙_ (ModuleCat.{0} ℚ) ↦
      (SSet.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopCat.toSSet.obj X)).f p ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map φ := by
  have h := TopCat.bijective_restrictScalarsCochainMap_f X (Int.castRingHom ℚ) p
  have hfun : (fun φ : ((TopCat.toSSet.obj X).chainComplex
        (𝟙_ (ModuleCat.{0} ℚ))).X p ⟶ 𝟙_ (ModuleCat.{0} ℚ) ↦
      (SSet.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopCat.toSSet.obj X)).f p ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map φ) =
      ⇑((X.restrictScalarsCochainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))).f p) :=
    funext fun φ =>
      (congrArg (fun F => F.f p ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map φ)
        (TopCat.restrictScalarsChainMap_eq_sSet_restrictScalarsChainMap X
          (Int.castRingHom ℚ)
          (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))).symm).trans
      (TopCat.restrictScalarsCochainMap_f_apply X (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ)) p φ).symm
  rw [hfun]
  exact h

/-- **Rational relative cochains are integral relative cochains with rational values**:
precomposition with the pair chain comparison is bijective in each degree. The proof
reduces to the absolute case on the ambient space and the subspace, through the quotient
map to relative chains. -/
lemma pairRestrictScalarsCochainMap_bijective (P : TopPair.{0}) (p : ℕ) :
    Function.Bijective ((pairRestrictScalarsCochainMap P).f p) := by
  have key : Function.Bijective fun φ : (P.singularChainComplex
        (𝟙_ (ModuleCat.{0} ℚ))).X p ⟶ 𝟙_ (ModuleCat.{0} ℚ) ↦
      (SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopPair.toSSetPair.obj P)).f p ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map φ := by
    constructor
    · intro φ ψ h
      have h2 := congrArg (fun θ =>
        (P.singularChainComplexπ (ModuleCat.of ℤ (ULift.{0} ℤ))).f p ≫ θ) h
      simp only [← Category.assoc] at h2
      rw [SSetPair.chainComplexπ_f_restrictScalarsChainMap_f] at h2
      simp only [Category.assoc, ← Functor.map_comp] at h2
      have hπ := (restrictScalarsCochainMap_bijective_apply P.fst p).1 h2
      exact (cancel_epi ((P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))).f p)).1 hπ
    · intro χ
      obtain ⟨ψX, hψX⟩ := (restrictScalarsCochainMap_bijective_apply P.fst p).2
        ((P.singularChainComplexπ (ModuleCat.of ℤ (ULift.{0} ℤ))).f p ≫ χ)
      have h0 : (SSet.chainComplexMap (TopCat.toSSet.map P.map)
          (𝟙_ (ModuleCat.{0} ℚ))).f p ≫ ψX = 0 := by
        apply (restrictScalarsCochainMap_bijective_apply P.snd p).1 (a₂ := 0)
        show (SSet.restrictScalarsChainMap (Int.castRingHom ℚ)
            (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
            (TopCat.toSSet.obj P.snd)).f p ≫
          (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
            ((SSet.chainComplexMap (TopCat.toSSet.map P.map)
              (𝟙_ (ModuleCat.{0} ℚ))).f p ≫ ψX) =
          (SSet.restrictScalarsChainMap (Int.castRingHom ℚ)
            (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
            (TopCat.toSSet.obj P.snd)).f p ≫
          (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map 0
        rw [Functor.map_comp, Functor.map_zero]
        have hψX' : (SSet.restrictScalarsChainMap (Int.castRingHom ℚ)
              (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
              (TopCat.toSSet.obj P.fst)).f p ≫
            (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map ψX =
          (P.singularChainComplexπ (ModuleCat.of ℤ (ULift.{0} ℤ))).f p ≫ χ := by
          exact hψX
        calc (SSet.restrictScalarsChainMap (Int.castRingHom ℚ)
              (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
              (TopCat.toSSet.obj P.snd)).f p ≫
            ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
              ((SSet.chainComplexMap (TopCat.toSSet.map P.map)
                (𝟙_ (ModuleCat.{0} ℚ))).f p) ≫
              (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map ψX)
            = ((SSet.restrictScalarsChainMap (Int.castRingHom ℚ)
                (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
                (TopCat.toSSet.obj P.snd)).f p ≫
              (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
                ((SSet.chainComplexMap (TopCat.toSSet.map P.map)
                  (𝟙_ (ModuleCat.{0} ℚ))).f p)) ≫
              (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map ψX :=
              (Category.assoc _ _ _).symm
          _ = ((SSet.chainComplexMap (TopCat.toSSet.map P.map)
                (ModuleCat.of ℤ (ULift.{0} ℤ))).f p ≫
              (SSet.restrictScalarsChainMap (Int.castRingHom ℚ)
                (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
                (TopCat.toSSet.obj P.fst)).f p) ≫
              (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map ψX :=
              congrArg (· ≫ _) (SSet.chainComplexMap_f_restrictScalarsChainMap
                (Int.castRingHom ℚ)
                (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
                (TopCat.toSSet.map P.map) p).symm
          _ = (SSet.chainComplexMap (TopCat.toSSet.map P.map)
                (ModuleCat.of ℤ (ULift.{0} ℤ))).f p ≫
              ((SSet.restrictScalarsChainMap (Int.castRingHom ℚ)
                (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
                (TopCat.toSSet.obj P.fst)).f p ≫
                (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map ψX) :=
              Category.assoc _ _ _
          _ = (SSet.chainComplexMap (TopCat.toSSet.map P.map)
                (ModuleCat.of ℤ (ULift.{0} ℤ))).f p ≫
              ((P.singularChainComplexπ (ModuleCat.of ℤ (ULift.{0} ℤ))).f p ≫ χ) :=
              congrArg _ hψX'
          _ = (SSet.restrictScalarsChainMap (Int.castRingHom ℚ)
                (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
                (TopCat.toSSet.obj P.snd)).f p ≫ 0 := by
              have hcond : (SSet.chainComplexMap (TopCat.toSSet.map P.map)
                    (ModuleCat.of ℤ (ULift.{0} ℤ))).f p ≫
                  (P.singularChainComplexπ (ModuleCat.of ℤ (ULift.{0} ℤ))).f p = 0 :=
                SSetPair.chainComplex_condition_f (TopPair.toSSetPair.obj P)
                  (ModuleCat.of ℤ (ULift.{0} ℤ)) p
              exact ((Category.assoc _ _ _).symm.trans
                ((congrArg (· ≫ χ) hcond).trans zero_comp)).trans
                  comp_zero.symm
      obtain ⟨ψr, hψr⟩ : ∃ ψr : (P.singularChainComplex (𝟙_ (ModuleCat.{0} ℚ))).X p ⟶
          𝟙_ (ModuleCat.{0} ℚ),
          (P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))).f p ≫ ψr = ψX := by
        have hcol := (TopPair.toSSetPair.obj P).isColimitCokernelCoforkChainComplexX
          (R := 𝟙_ (ModuleCat.{0} ℚ)) p
        exact ⟨hcol.desc (CokernelCofork.ofπ ψX h0),
          hcol.fac (CokernelCofork.ofπ ψX h0) WalkingParallelPair.one⟩
      have hψr' : ((TopPair.toSSetPair.obj P).chainComplexπ
          (ModuleCat.of ℚ ℚ)).f p ≫ ψr = ψX := hψr
      refine ⟨ψr, ?_⟩
      apply (cancel_epi ((P.singularChainComplexπ
        (ModuleCat.of ℤ (ULift.{0} ℤ))).f p)).1
      rw [← Category.assoc, SSetPair.chainComplexπ_f_restrictScalarsChainMap_f,
        Category.assoc, ← Functor.map_comp, hψr']
      exact hψX
  rw [show ⇑((pairRestrictScalarsCochainMap P).f p) =
      fun φ => (SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopPair.toSSetPair.obj P)).f p ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map φ from
      funext (pairRestrictScalarsCochainMap_f_apply P p)]
  exact key

/-- The relative cochain comparison is an isomorphism of cochain complexes. -/
lemma pairRestrictScalarsCochainMap_isIso (P : TopPair.{0}) :
    IsIso (pairRestrictScalarsCochainMap P) := by
  have h : ∀ p : ℕ, IsIso ((pairRestrictScalarsCochainMap P).f p) :=
    fun p => (ConcreteCategory.isIso_iff_bijective _).2
      (pairRestrictScalarsCochainMap_bijective P p)
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The comparison `F Hᵖ(P; ℚ) ⟶ Hᵖ(P; ULift ℤ, F ℚ)` for a topological pair `P`:
the identification of the restriction of the cohomology with the cohomology of the
restricted complex, followed by the map induced by `pairRestrictScalarsCochainMap`. -/
noncomputable def pairRestrictScalarsCohomologyMap (P : TopPair.{0}) (n : ℕ) :
    (ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
        (P.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) n) ⟶
      P.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
          (𝟙_ (ModuleCat.{0} ℚ))) n :=
  ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).mapHomologicalComplexCompHomologyFunctorIso
      _ n).inv.app _ ≫
    homologyMap (pairRestrictScalarsCochainMap P) n

/-- The relative cohomology comparison along `ULift ℤ → ℚ` is an isomorphism. -/
lemma pairRestrictScalarsCohomologyMap_isIso (P : TopPair.{0}) (n : ℕ) :
    IsIso (pairRestrictScalarsCohomologyMap P n) := by
  haveI := pairRestrictScalarsCochainMap_isIso P
  unfold pairRestrictScalarsCohomologyMap
  exact IsIso.comp_isIso'
    (Iso.isIso_inv
      (((ModuleCat.restrictScalars (Int.castRingHom ℚ)).mapHomologicalComplexCompHomologyFunctorIso
        _ n).app _))
    (homologyMapIso (asIso (pairRestrictScalarsCochainMap P)) n).isIso_hom

/-- The relative cohomology comparison on the class of a cocycle is the class of the
restricted cocycle. -/
lemma pair_map_homologyPi_restrictScalarsCochainMap (P : TopPair.{0}) (p : ℕ) :
    (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
        ((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
          (𝟙_ (ModuleCat.{0} ℚ))).homologyπ p) ≫
      pairRestrictScalarsCohomologyMap P p =
    (((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ))).sc p).mapCyclesIso
        (ModuleCat.restrictScalars (Int.castRingHom ℚ))).inv ≫
      cyclesMap (pairRestrictScalarsCochainMap P) p ≫
        (P.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
            (𝟙_ (ModuleCat.{0} ℚ)))).homologyπ p := by
  rw [pairRestrictScalarsCohomologyMap,
    Functor.map_homologyπ_comp_mapHomologicalComplexCompHomologyFunctorIso_inv_app_assoc,
    homologyπ_naturality]



/-- The cocycle representing the relative comparison of the class of a cocycle is the
restriction of the cochain underlying it. -/
lemma pair_iCycles_cyclesMap_restrictScalarsCochainMap (P : TopPair.{0}) (p : ℕ)
    (φ : (P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
      (𝟙_ (ModuleCat.{0} ℚ))).cycles p) :
    (P.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
          (𝟙_ (ModuleCat.{0} ℚ)))).iCycles p
      (cyclesMap (pairRestrictScalarsCochainMap P) p
        ((((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
            (𝟙_ (ModuleCat.{0} ℚ))).sc p).mapCyclesIso
            (ModuleCat.restrictScalars (Int.castRingHom ℚ))).inv φ)) =
      (SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopPair.toSSetPair.obj P)).f p ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
          ((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
            (𝟙_ (ModuleCat.{0} ℚ))).iCycles p φ) := by
  have h₁ := ConcreteCategory.congr_hom (cyclesMap_i (pairRestrictScalarsCochainMap P) p)
    ((((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ))).sc p).mapCyclesIso
        (ModuleCat.restrictScalars (Int.castRingHom ℚ))).inv φ)
  have h₂ := ConcreteCategory.congr_hom (ShortComplex.mapCyclesIso_inv_comp_iCycles
    ((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
      (𝟙_ (ModuleCat.{0} ℚ))).sc p)
    (ModuleCat.restrictScalars (Int.castRingHom ℚ))) φ
  exact ((ConcreteCategory.comp_apply _ _ _).symm.trans
    (h₁.trans (ConcreteCategory.comp_apply _ _ _))).trans
      ((congrArg _ ((ConcreteCategory.comp_apply _ _ _).symm.trans h₂)).trans
        (pairRestrictScalarsCochainMap_f_apply P p _))

/-- **Cap products of chains on a pair under a change of coefficient ring**: capping the
chain comparison of a relative chain with a relative cochain over `ℚ` is the chain
comparison of the cap product, over `ℤ` with values in `ℚ`, of the chain with the
restricted cochain. -/
lemma pair_restrictScalarsChainMap_f_comp_map_capChain (P : TopPair.{0}) (p q n : ℕ)
    (h : p + q = n)
    (ψ : (P.singularChainComplex (𝟙_ (ModuleCat.{0} ℚ))).X p ⟶
      𝟙_ (ModuleCat.{0} ℚ)) :
    (SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopPair.toSSetPair.obj P)).f n ≫
      (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
        (TauCeti.ChainComplex.capChain ℚ
          (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing
            (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) p q n h ψ) =
    TauCeti.ChainComplex.capChain ℤ
        (P.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
        ((TopCat.toSSet.obj P.fst).chainComplexPairing
          (ρ_ ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
            (𝟙_ (ModuleCat.{0} ℚ)))).hom) p q n h
        ((SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
          (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
          (TopPair.toSSetPair.obj P)).f p ≫
          (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map ψ) ≫
      (P.fst.restrictScalarsChainMap (Int.castRingHom ℚ) (𝟙 _)).f q := by
  refine (cancel_epi ((P.singularChainComplexπ
    (ModuleCat.of ℤ (ULift.{0} ℤ))).f n)).1 ?_
  have hπℚ := TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal P ℚ
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q n h ψ
  have hπℤ := TopPair.singularChainComplexπ_capChain_alexanderWhitneyDiagonal P ℤ
    (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
    (ρ_ ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
      (𝟙_ (ModuleCat.{0} ℚ)))).hom p q n h
    ((SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
      (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
      (TopPair.toSSetPair.obj P)).f p ≫
      (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map ψ)
  have hcochain : (P.fst.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))).f p ≫
      (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
        (((P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))).f p ≫ ψ)) =
      (P.singularChainComplexπ (ModuleCat.of ℤ (ULift.{0} ℤ))).f p ≫
        ((SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
          (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
          (TopPair.toSSetPair.obj P)).f p ≫
          (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map ψ) := by
    rw [TopCat.restrictScalarsChainMap_eq_sSet_restrictScalarsChainMap,
      show (P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))).f p =
        ((TopPair.toSSetPair.obj P).chainComplexπ (ModuleCat.of ℚ ℚ)).f p from rfl,
      show (P.singularChainComplexπ (ModuleCat.of ℤ (ULift.{0} ℤ))).f p =
        ((TopPair.toSSetPair.obj P).chainComplexπ
          (ModuleCat.of ℤ (ULift.{0} ℤ))).f p from rfl,
      ← Category.assoc, SSetPair.chainComplexπ_f_restrictScalarsChainMap_f,
      Category.assoc, ← Functor.map_comp]
    exact congrArg (fun θ => (SSet.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopPair.toSSetPair.obj P).right).f p ≫
      (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map (θ ≫ ψ)) rfl
  rw [← Category.assoc, SSetPair.chainComplexπ_f_restrictScalarsChainMap_f,
    Category.assoc, ← Functor.map_comp,
    show ((TopPair.toSSetPair.obj P).chainComplexπ (ModuleCat.of ℚ ℚ)).f n =
      (P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))).f n from rfl, hπℚ]
  exact Eq.trans
    (Eq.trans
      (congrArg (· ≫ (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
        (TauCeti.ChainComplex.capChain ℚ
          (TopPair.fst.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
          ((TopCat.toSSet.obj TopPair.fst).chainComplexPairing
            (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) p q n h
          ((P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))).f p ≫ ψ)))
        (congrArg (fun F => F.f n)
          (TopCat.restrictScalarsChainMap_eq_sSet_restrictScalarsChainMap P.fst
            (Int.castRingHom ℚ)
            (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))).symm))
      ((P.fst).restrictScalarsChainMap_f_comp_map_capChain (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ)) p q n h
        (((P.singularChainComplexπ (𝟙_ (ModuleCat.{0} ℚ))).f p ≫ ψ))))
    (Eq.trans
      (congrArg (fun x => TauCeti.ChainComplex.capChain ℤ
          (TopPair.fst.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
          ((TopCat.toSSet.obj TopPair.fst).chainComplexPairing
            (ρ_ ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
              (𝟙_ (ModuleCat.{0} ℚ)))).hom) p q n h x ≫
        (P.fst.restrictScalarsChainMap (Int.castRingHom ℚ) (𝟙 _)).f q) hcochain)
      ((congrArg (· ≫ (P.fst.restrictScalarsChainMap (Int.castRingHom ℚ) (𝟙 _)).f q)
        hπℤ).symm.trans (Category.assoc _ _ _)))

/-- The chain-level compatibility on relative cycles: capping the comparison of a relative
cycle with a relative cocycle over `ℚ` is the comparison of the cap product with the
restricted cocycle. -/
lemma pair_cyclesMap_restrictScalarsChainMap_comp_map_capCycles (P : TopPair.{0})
    (p q n : ℕ) (h : p + q = n)
    (φ : (P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
      (𝟙_ (ModuleCat.{0} ℚ))).cycles p)
    (w : (P.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
      ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
        (𝟙_ (ModuleCat.{0} ℚ)))).cycles p)
    (hw : (P.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
          (𝟙_ (ModuleCat.{0} ℚ)))).iCycles p w =
      (SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopPair.toSSetPair.obj P)).f p ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
          ((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
            (𝟙_ (ModuleCat.{0} ℚ))).iCycles p φ)) :
    cyclesMap (SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopPair.toSSetPair.obj P)) n ≫
      (((P.singularChainComplex (𝟙_ (ModuleCat.{0} ℚ))).sc n).mapCyclesIso
          (ModuleCat.restrictScalars (Int.castRingHom ℚ))).hom ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
          (TauCeti.ChainComplex.capCycles ℚ
            (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing
              (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) p q n h φ) =
    TauCeti.ChainComplex.capCycles ℤ
        (P.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
        ((TopCat.toSSet.obj P.fst).chainComplexPairing
          (ρ_ ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
            (𝟙_ (ModuleCat.{0} ℚ)))).hom) p q n h w ≫
      cyclesMap (P.fst.restrictScalarsChainMap (Int.castRingHom ℚ) (𝟙 _)) q ≫
        ((((TopCat.toSSet.obj P.fst).chainComplex
          (𝟙_ (ModuleCat.{0} ℚ))).sc q).mapCyclesIso
            (ModuleCat.restrictScalars (Int.castRingHom ℚ))).hom := by
  refine (cancel_mono ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
    (((TopCat.toSSet.obj P.fst).chainComplex (𝟙_ (ModuleCat.{0} ℚ))).iCycles q))).1 ?_
  trans ((P.singularChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles n ≫
      TauCeti.ChainComplex.capChain ℤ
        (P.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
        ((TopCat.toSSet.obj TopPair.fst).chainComplexPairing
          (ρ_ ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
            (𝟙_ (ModuleCat.{0} ℚ)))).hom) p q n h
        ((P.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
          ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
            (𝟙_ (ModuleCat.{0} ℚ)))).iCycles p w) ≫
      (P.fst.restrictScalarsChainMap (Int.castRingHom ℚ) (𝟙 _)).f q)
  · simp only [Category.assoc]
    rw [← Functor.map_comp, TauCeti.ChainComplex.capCycles_i, Functor.map_comp]
    exact Eq.trans
      (HomologicalComplex.cyclesMap_comp_mapCyclesIso_hom_comp_map_iCycles_assoc
        (ModuleCat.restrictScalars (Int.castRingHom ℚ))
        (SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
          (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
          (TopPair.toSSetPair.obj P)) n _)
      (Eq.trans
        (congrArg ((P.singularChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles n ≫ ·)
          (pair_restrictScalarsChainMap_f_comp_map_capChain P p q n h
            ((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
              (𝟙_ (ModuleCat.{0} ℚ))).iCycles p φ)))
        (congrArg (fun x => (P.singularChainComplex (ModuleCat.of ℤ (ULift.{0} ℤ))).iCycles n ≫
          TauCeti.ChainComplex.capChain ℤ
            (P.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
            ((TopCat.toSSet.obj TopPair.fst).chainComplexPairing
              (ρ_ ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
                (𝟙_ (ModuleCat.{0} ℚ)))).hom) p q n h x ≫
          (P.fst.restrictScalarsChainMap (Int.castRingHom ℚ) (𝟙 _)).f q) hw.symm))
  · simp only [Category.assoc, CategoryTheory.Functor.mapCyclesIso_hom_comp_map_iCycles,
      HomologicalComplex.cyclesMap_i, TauCeti.ChainComplex.capCycles_i_assoc]

/-- **The relative cap product under a change of coefficient ring**: capping the comparison
of a relative homology class in homology with `ℚ` coefficients with a class over `ℚ` is
the comparison of the cap product of the integral class with the restricted class, over
`ℤ` with values in `ℚ`. -/
lemma pair_singularCap_restrictScalars (P : TopPair.{0}) (p q n : ℕ) (h : p + q = n)
    (β : P.singularCohomology (𝟙_ (ModuleCat.{0} ℚ)) ℚ (𝟙_ (ModuleCat.{0} ℚ)) p) :
    SSetPair.intCastHomologyMap ℚ (TopPair.toSSetPair.obj P) n ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
          (P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
            (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q n h β) =
      P.singularCap ℤ (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
          (ρ_ ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
            (𝟙_ (ModuleCat.{0} ℚ)))).hom p q n h
          (pairRestrictScalarsCohomologyMap P p β) ≫
        (P.fst.restrictScalarsHomologyMap (Int.castRingHom ℚ) (𝟙 _) q) := by
  obtain ⟨φ, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p β
  set w := cyclesMap (pairRestrictScalarsCochainMap P) p
    ((((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
      (𝟙_ (ModuleCat.{0} ℚ))).sc p).mapCyclesIso
        (ModuleCat.restrictScalars (Int.castRingHom ℚ))).inv φ) with hw_def
  have hT : pairRestrictScalarsCohomologyMap P p
      ((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
        (𝟙_ (ModuleCat.{0} ℚ))).homologyπ p φ) =
      (P.singularCochainComplex (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
          (𝟙_ (ModuleCat.{0} ℚ)))).homologyπ p w :=
    ConcreteCategory.congr_hom (pair_map_homologyPi_restrictScalarsCochainMap P p) φ
  rw [hT]
  refine (cancel_epi (((TopPair.toSSetPair.obj P).chainComplex
    (ModuleCat.of ℤ (ULift.{0} ℤ))).homologyπ n)).1 ?_
  have hk := TopPair.singularCap_homologyπ P ℚ
    (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q n h φ
  have hk' : ((TopPair.toSSetPair.obj P).chainComplex (ModuleCat.of ℚ ℚ)).homologyπ n ≫
      (P.singularCap ℚ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom p q n h)
        (((P.singularCochainComplex (𝟙_ (ModuleCat.{0} ℚ)) ℚ
          (𝟙_ (ModuleCat.{0} ℚ))).homologyπ p) φ) =
      TauCeti.ChainComplex.capCycles ℚ
        (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
        ((TopCat.toSSet.obj TopPair.fst).chainComplexPairing
          (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) p q n h φ ≫
        ((TopCat.toSSet.obj TopPair.fst).chainComplex
          (ModuleCat.of ℚ ℚ)).homologyπ q := hk
  have hR := TopPair.singularCap_homologyπ P ℤ
    (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv
    (ρ_ ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
      (𝟙_ (ModuleCat.{0} ℚ)))).hom p q n h w
  have hkey := pair_cyclesMap_restrictScalarsChainMap_comp_map_capCycles P p q n h φ w
    (pair_iCycles_cyclesMap_restrictScalarsCochainMap P p φ)
  have hkey' : cyclesMap (SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopPair.toSSetPair.obj P)) n ≫
      ((((TopPair.toSSetPair.obj P).chainComplex (ModuleCat.of ℚ ℚ)).sc n).mapCyclesIso
          (ModuleCat.restrictScalars (Int.castRingHom ℚ))).hom ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
          (TauCeti.ChainComplex.capCycles ℚ
            (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing
              (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) p q n h φ) =
      TauCeti.ChainComplex.capCycles ℤ
          (P.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing
            (ρ_ ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
              (𝟙_ (ModuleCat.{0} ℚ)))).hom) p q n h w ≫
        cyclesMap (P.fst.restrictScalarsChainMap (Int.castRingHom ℚ) (𝟙 _)) q ≫
          ((((TopCat.toSSet.obj P.fst).chainComplex
            (𝟙_ (ModuleCat.{0} ℚ))).sc q).mapCyclesIso
              (ModuleCat.restrictScalars (Int.castRingHom ℚ))).hom := hkey
  rw [SSetPair.homologyπ_intCastHomologyMap_assoc]
  have hchainEq : SSetPair.intCastChainMap ℚ (TopPair.toSSetPair.obj P) =
      SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopPair.toSSetPair.obj P) := by
    ext n : 1
    refine (cancel_epi (((TopPair.toSSetPair.obj P).chainComplexπ
      (ModuleCat.of ℤ (ULift.{0} ℤ))).f n)).1 ?_
    refine SSet.chainComplex_hom_ext fun σ => ?_
    rw [SSetPair.chainComplexπ_f_intCastChainMap_f,
      SSetPair.chainComplexπ_f_restrictScalarsChainMap_f,
      ← Category.assoc, ← Category.assoc,
      SSet.ιChainComplex_intCastChainMap_f,
      SSet.ιChainComplex_restrictScalarsChainMap_f]
    exact congrArg (fun g => (g ≫ (ModuleCat.restrictScalars (algebraMap ℤ ℚ)).map
        ((TopCat.toSSet.obj P.fst).ιChainComplex σ)) ≫
      (ModuleCat.restrictScalars (algebraMap ℤ ℚ)).map
        (((TopPair.toSSetPair.obj P).chainComplexπ (ModuleCat.of ℚ ℚ)).f n))
      (rfl : ModuleCat.uliftUnitToRestrictScalars (algebraMap ℤ ℚ) = ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
  have hkey'' : cyclesMap (SSetPair.restrictScalarsChainMap (Int.castRingHom ℚ)
        (ModuleCat.uliftUnitToRestrictScalars (Int.castRingHom ℚ))
        (TopPair.toSSetPair.obj P)) n ≫
      ((((TopPair.toSSetPair.obj P).chainComplex (ModuleCat.of ℚ ℚ)).sc n).mapCyclesIso
          (ModuleCat.restrictScalars (Int.castRingHom ℚ))).hom ≫
        (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map
          (TauCeti.ChainComplex.capCycles ℚ
            (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv)
            ((TopCat.toSSet.obj P.fst).chainComplexPairing
              (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom) p q n h φ) =
      TauCeti.ChainComplex.capCycles ℤ
          (P.alexanderWhitneyDiagonal (ρ_ (ModuleCat.of ℤ (ULift.{0} ℤ))).inv)
          ((TopCat.toSSet.obj P.fst).chainComplexPairing
            (ρ_ ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).obj
              (𝟙_ (ModuleCat.{0} ℚ)))).hom) p q n h w ≫
        cyclesMap (P.fst.restrictScalarsChainMap (Int.castRingHom ℚ) (𝟙 _)) q ≫
          ((((TopCat.toSSet.obj P.fst).chainComplex
            (𝟙_ (ModuleCat.{0} ℚ))).sc q).mapCyclesIso
              (ModuleCat.restrictScalars (Int.castRingHom ℚ))).hom := by
    rw [unitors_equal] at hkey'
    exact hkey'
  rw [hchainEq]
  simp only [algebraMap_int_eq]
  exact (congrArg (_ ≫ _ ≫ ·) (((ModuleCat.restrictScalars (Int.castRingHom ℚ)).map_comp _ _).symm.trans <|
      (congrArg (ModuleCat.restrictScalars (Int.castRingHom ℚ)).map hk').trans
        ((ModuleCat.restrictScalars (Int.castRingHom ℚ)).map_comp _ _))).trans <|
    ((reassoc_of% hkey'') _).trans <|
    (congrArg (_ ≫ ·)
      ((P.fst).homologyπ_restrictScalarsHomologyMap (Int.castRingHom ℚ) (𝟙 _) q).symm).trans <|
    (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ _) hR.symm).trans <|
      Category.assoc _ _ _

end HodgeAtoms
