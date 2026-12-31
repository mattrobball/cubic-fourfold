module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Duality.Manifold
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Extension
public import TauCeti.Topology.Category.TopCat.Opens

public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace Topology

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- A compactly supported cohomology class on an open subset `U` of a compact Hausdorff space
`M`, extended by zero to `M`, restricts to zero on every open subset of `M` disjoint from a
compact support of the class. -/
theorem compactSupportExtend_restrict_eq_zero
    (R N : ModuleCat.{0} ℤ)
    {U M : TopCat.{0}} [T2Space M] [CompactSpace M]
    {j : U ⟶ M} (hj : IsOpenEmbedding j)
    (K : Compacts U) {p : ℕ}
    (α : (TopPair.ofSubset ((K : Set U)ᶜ)).singularCohomology R ℤ N p)
    (V : Opens M)
    (hV : Disjoint (V : Set M) (K.map j j.hom.continuous : Set M)) :
    TopCat.singularCohomologyMap (Opens.inclusion' V) p
      ((TopCat.compactSupportCohomologyIsoOfCompactSpace (R := R) (k := ℤ) (M := N)
        (X := M) p).hom
        (TopCat.compactSupportCohomologyExtend (R := R) (k := ℤ) (M := N) hj p
          (TopCat.compactSupportCohomologyι (R := R) (k := ℤ) (M := N) p K α))) = 0 := by
  let K' : Compacts M := K.map j j.hom.continuous
  let P : TopPair.{0} := TopPair.ofSubset ((K' : Set M)ᶜ)
  let Ptop : TopPair.{0} := TopPair.ofSubset (((⊤ : Compacts M) : Set M)ᶜ)
  let β : P.singularCohomology R ℤ N p :=
    (TopCat.singularCohomologyComplCompactsMapIso (R := R) (k := ℤ) (M := N) hj K p).inv α
  let y : M.compactSupportCohomology R ℤ N p :=
    TopCat.compactSupportCohomologyExtend (R := R) (k := ℤ) (M := N) hj p
      (TopCat.compactSupportCohomologyι (R := R) (k := ℤ) (M := N) p K α)
  let ξ : M.singularCohomology R ℤ N p :=
    (TopCat.compactSupportCohomologyIsoOfCompactSpace (R := R) (k := ℤ) (M := N)
      (X := M) p).hom y
  change TopCat.singularCohomologyMap (Opens.inclusion' V) p ξ = 0
  have hy : y = TopCat.compactSupportCohomologyι (R := R) (k := ℤ) (M := N) p K' β := by
    have h := ConcreteCategory.congr_hom
      (TopCat.compactSupportCohomologyι_comp_extend (R := R) (k := ℤ) (M := N) hj p K) α
    simpa only [y, β, K', ModuleCat.hom_comp, LinearMap.comp_apply] using h
  have hKle : K' ≤ (⊤ : Compacts M) := le_top
  let ftop : Ptop ⟶ P :=
    TopPair.ofSubsetMap (𝟙 M) (TopCat.mapsTo_id_compl_compacts hKle)
  have hιK' : TopCat.compactSupportCohomologyι (R := R) (k := ℤ) (M := N) p K' =
      TopPair.singularCohomologyMap (R := R) (k := ℤ) (M := N) ftop p ≫
        TopCat.compactSupportCohomologyι (R := R) (k := ℤ) (M := N) p ⊤ :=
    (TopCat.singularCohomologyMap_comp_compactSupportCohomologyι (R := R) (k := ℤ)
      (M := N) p hKle).symm
  have hξ : ξ = P.singularCohomologyπ R ℤ N p β := by
    have h1 : y = TopCat.compactSupportCohomologyι (R := R) (k := ℤ) (M := N) p ⊤
        (TopPair.singularCohomologyMap (R := R) (k := ℤ) (M := N) ftop p β) := by
      rw [hy, hιK']
      simp [ModuleCat.hom_comp]
    have h2 := ConcreteCategory.congr_hom
      (TopCat.compactSupportCohomologyι_compactSupportCohomologyIsoOfCompactSpace_hom
        (R := R) (k := ℤ) (M := N) (X := M) p)
      (TopPair.singularCohomologyMap (R := R) (k := ℤ) (M := N) ftop p β)
    have h3 := TopPair.singularCohomologyπ_naturality (P := Ptop) (P' := P) (R := R)
      (k := ℤ) (M := N) ftop p
    have hstep1 : ξ = (TopCat.compactSupportCohomologyIsoOfCompactSpace (R := R) (k := ℤ)
        (M := N) (X := M) p).hom
        (TopCat.compactSupportCohomologyι (R := R) (k := ℤ) (M := N) p ⊤
          (TopPair.singularCohomologyMap (R := R) (k := ℤ) (M := N) ftop p β)) := by
      dsimp only [ξ]
      rw [h1]
    have hstep2 : (TopCat.compactSupportCohomologyIsoOfCompactSpace (R := R) (k := ℤ)
        (M := N) (X := M) p).hom
        (TopCat.compactSupportCohomologyι (R := R) (k := ℤ) (M := N) p ⊤
          (TopPair.singularCohomologyMap (R := R) (k := ℤ) (M := N) ftop p β)) =
        Ptop.singularCohomologyπ R ℤ N p
          (TopPair.singularCohomologyMap (R := R) (k := ℤ) (M := N) ftop p β) := by
      dsimp only [Ptop]
      exact h2
    have hstep3 : Ptop.singularCohomologyπ R ℤ N p
        (TopPair.singularCohomologyMap (R := R) (k := ℤ) (M := N) ftop p β) =
        P.singularCohomologyπ R ℤ N p β := by
      have h := ConcreteCategory.congr_hom
        (TopPair.singularCohomologyMap_ofSubsetMap_id_comp_singularCohomologyπ
          (R := R) (k := ℤ) (M := N)
          (S := ((K' : Set M)ᶜ)) (S' := (((⊤ : Compacts M) : Set M)ᶜ))
          (TopCat.mapsTo_id_compl_compacts hKle) p) β
      exact h
    exact hstep1.trans (hstep2.trans hstep3)
  have hker : TopCat.singularCohomologyMap P.map p ξ = 0 := by
    have h := ConcreteCategory.congr_hom
      (P.singularCohomologyπ_comp_singularCohomologyMap R ℤ N p) β
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply] at h
    rw [hξ]
    exact h
  let φ : (Opens.toTopCat M).obj V ⟶ P.snd :=
    TopCat.ofHom
      { toFun := fun x => ⟨x.1, fun hx => Set.disjoint_left.mp hV x.2 hx⟩
        continuous_toFun := Continuous.subtype_mk continuous_subtypeVal _ }
  have hφ : φ ≫ P.map = Opens.inclusion' V := by
    apply TopCat.ext
    intro x
    rfl
  rw [← hφ]
  have hcomp := TopCat.singularCohomologyMap_comp (R := R) (k := ℤ) (M := N) φ P.map p
  have happ : (ConcreteCategory.hom (TopCat.singularCohomologyMap (R := R) (k := ℤ) (M := N)
        (φ ≫ P.map) p)) ξ =
      (ConcreteCategory.hom (TopCat.singularCohomologyMap (R := R) (k := ℤ) (M := N) φ p))
        ((ConcreteCategory.hom (TopCat.singularCohomologyMap (R := R) (k := ℤ) (M := N)
          P.map p)) ξ) := by
    exact ConcreteCategory.congr_hom hcomp ξ
  exact happ.trans (by rw [hker, map_zero])

end HodgeAtoms

