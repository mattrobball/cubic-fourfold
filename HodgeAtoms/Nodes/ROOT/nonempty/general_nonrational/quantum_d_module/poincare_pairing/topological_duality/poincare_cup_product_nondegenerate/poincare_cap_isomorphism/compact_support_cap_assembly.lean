module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.CompactSupport.Basic
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup

/-!
# The compact-support cap map of an oriented manifold

Let `M` be a Hausdorff space charted on `ℝⁿ` with a Tau Ceti homological orientation `o`
(`TauCeti.HomologicalOrientation`), and `L` an abelian group of coefficients. For each compact
`A ⊆ M` the fundamental class along `A`, `μ_A = o.fundamentalClassOn ∈ Hₙ(M, M ∖ A; ℤ)`
(Hatcher Lemma 3.27), restricts to `μ_B` for compact `B ⊆ A`, and the relative cap product is
natural (`TopPair.singularCap_naturality`). Hence capping with `μ_A` on `Hᵖ(M, M ∖ A; L)`
descends to a unique map `D : Hᵖ_c(M; L) ⟶ H_q(M; L)` (`p + q = n`) out of Tau Ceti's singular
cohomology with compact supports `TopCat.compactSupportCohomology` (Hatcher, Section 3.3, the
duality map of Theorem 3.35). Upstream Tau Ceti packages this map as
`TauCeti.HomologicalOrientation.dualityMap` (PR #33763).

Conventions: everything lives in `ModuleCat ℤ`. Chains carry the coefficients `I = ULift ℤ`
of Tau Ceti's local orientations, cochains take values in `L`, and the cap product uses
`u = TauCeti.integralCoeffComul : I ⟶ I ⊗ I`, `t ↦ t (1 ⊗ 1)` and the action `L ⊗ I ⟶ L`, `l ⊗ t ↦ t • l`, both built from the
unitors and `ULift.moduleEquiv`.
-/

public section

open CategoryTheory MonoidalCategory TopologicalSpace

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

/-- For an `n`-manifold `M` (Hausdorff, charted on `ℝⁿ`) with homological orientation `o`, an
abelian group `L` and `p + q = n`, there is a unique map `D : Hᵖ_c(M; L) ⟶ H_q(M; L)` from
singular cohomology with compact supports whose composite with
`Hᵖ(M, M ∖ A; L) ⟶ Hᵖ_c(M; L)` is `α ↦ α ⌢ μ_A` for every compact `A`, where `μ_A` is the
fundamental class of `o` along `A`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.poincare_cap_isomorphism.compact_support_cap_assembly"]
theorem existsUnique_compactSupportCap (n : ℕ)
    (M : Type) [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin n → ℝ) M]
    (o : TauCeti.HomologicalOrientation M (Fin n → ℝ) n) (L : ModuleCat.{0} ℤ)
    (p q : ℕ) (h : p + q = n) :
    let X := TopCat.of M
    let I := ModuleCat.of ℤ (ULift.{0} ℤ)
    let e : I ≅ 𝟙_ (ModuleCat.{0} ℤ) := (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
    let u : I ⟶ I ⊗ I := TauCeti.integralCoeffComul
    let act : L ⊗ I ⟶ L := (L ◁ e.hom) ≫ (ρ_ L).hom
    have hn : Module.finrank ℝ (Fin n → ℝ) = n := Module.finrank_fin_fun ℝ
    ∃! D : X.compactSupportCohomology I ℤ L p ⟶
        ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj X,
      ∀ (A : Compacts X) (α : (TopPair.ofSubset (A : Set X)ᶜ).singularCohomology I ℤ L p),
        D (TopCat.compactSupportCohomologyι p A α) =
          (TopPair.ofSubset (A : Set X)ᶜ).singularCap ℤ u act p q n h α
            (o.fundamentalClassOn hn A.isCompact) := by
  intro X I e u act hn
  let μ : ∀ A : Compacts X, (TauCeti.localHomology I (A : Set M) n : ModuleCat.{0} ℤ) :=
    fun A ↦ o.fundamentalClassOn hn A.isCompact
  let cap : ∀ A : Compacts X, (TopPair.ofSubset (A : Set X)ᶜ).singularCohomology I ℤ L p ⟶
      ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj X :=
    fun A ↦
      let Hq := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj L).obj X
      let ev : ((TopPair.ofSubset (A : Set X)ᶜ).singularHomology I n ⟶ Hq) →+ Hq :=
        { toFun := fun f ↦ f (μ A)
          map_zero' := by simp
          map_add' := fun f g ↦ by simp }
      let g := ev.comp
        ((TopPair.ofSubset (A : Set X)ᶜ).singularCap ℤ u act p q n h).toAddMonoidHom
      ModuleCat.ofHom
        { toFun := g
          map_add' := g.map_add
          map_smul' := fun r α ↦ by
            have hg := map_zsmul g r α
            rw [← Int.cast_smul_eq_zsmul ℤ, ← Int.cast_smul_eq_zsmul ℤ, Int.cast_id] at hg
            exact hg }
  have hcompat : ∀ (A B : Compacts X) (hAB : A ≤ B),
      TopPair.singularCohomologyMap
          (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hAB)) p ≫ cap B =
        cap A := by
    intro A B hAB
    ext α
    have hres : TopPair.singularHomologyMap
        (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hAB)) I n (μ B) = μ A := by
      have e' : TopPair.singularHomologyMap
          (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hAB)) I n =
          TauCeti.localHomologyRestriction I (show (A : Set M) ⊆ B from hAB) n :=
        (TauCeti.localHomologyRestriction_def I _ n).symm
      rw [e']
      exact o.localHomologyRestriction_fundamentalClassOn_of_subset hn B.isCompact
        A.isCompact _
    have hnat := congrArg (fun f ↦ f (μ B)) (TopPair.singularCap_naturality
      (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hAB)) ℤ u act p q n h α)
    simp only [ConcreteCategory.comp_apply, hres] at hnat
    have hfst : TopPair.Hom.fst
        (TopPair.ofSubsetMap (𝟙 X) (TopCat.mapsTo_id_compl_compacts hAB)) = 𝟙 X :=
      TopPair.ofSubsetMap_fst _ _
    rw [hfst] at hnat
    erw [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply] at hnat
    change (cap B) _ = (cap A) α
    exact hnat
  refine ⟨TopCat.compactSupportCohomologyDesc cap hcompat, fun A α ↦ ?_, fun D hD ↦ ?_⟩
  · rw [← ConcreteCategory.comp_apply, TopCat.compactSupportCohomologyι_desc cap hcompat A]
    rfl
  · refine TopCat.compactSupportCohomology_hom_ext fun A ↦ ?_
    ext α
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hD A α,
      ← ConcreteCategory.comp_apply, TopCat.compactSupportCohomologyι_desc cap hcompat A]
    rfl

end HodgeAtoms
