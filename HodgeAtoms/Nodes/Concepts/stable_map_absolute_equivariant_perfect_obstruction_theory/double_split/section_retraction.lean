module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.doubling.DoubleCechRetracts
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.ringed_retraction
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.retracts.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.abstract_double
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.reindex_cells
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double_split.pasted_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.ringedEtaCompat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_eta_point_compat

/-! # The doubled retraction on differentials pulled back along a section -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open SimplicialSpaceEtaleSite

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- Let `q : E ⟶ Y` have a section `σ`, let `δ` be a common section of the doubled projections of
`Y`, and let `ν` be a map from `E` to its double whose first half is the identity and whose second
half is `q` followed by `σ`, compatible with `δ`. Then the pullback along `σ` of the relative
differentials of `q` has a retraction for the doubled diagram. -/
theorem doubleCechRetracts_section_differentials {Y E : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (q : E ⟶ Y) (σ : Y ⟶ E) (δ : Y ⟶ semiSimplexDoubleFunctor.op ⋙ Y)
    (ν : E ⟶ semiSimplexDoubleFunctor.op ⋙ E)
    (hp : δ ≫ semiSimplexDoubleMap₁ Y = 𝟙 Y) (hq : δ ≫ semiSimplexDoubleMap₂ Y = 𝟙 Y)
    (hσ : σ ≫ q = 𝟙 Y) (hν₁ : ν ≫ semiSimplexDoubleMap₁ E = 𝟙 E)
    (hν₂ : ν ≫ semiSimplexDoubleMap₂ E = q ≫ σ)
    (hσν : σ ≫ ν = δ ≫ Functor.whiskerLeft semiSimplexDoubleFunctor.op σ)
    (hνq : ν ≫ Functor.whiskerLeft semiSimplexDoubleFunctor.op q = q ≫ δ) :
    DoubleCechRetracts Y δ hp hq ((modulePullback (SimplicialSpaceEtaleSite.structureSheaf E)
      (SimplicialSpaceEtaleSite.structureSheaf Y) (Ringed σ)).obj
        (sheafDifferentialPair (Ringed q).structureMap).1) := by
  have w₁ : semiSimplexDoubleMap₁ Y ≫ σ =
      Functor.whiskerLeft semiSimplexDoubleFunctor.op σ ≫ semiSimplexDoubleMap₁ E := by
    ext n : 2
    simp only [NatTrans.comp_app, semiSimplexDoubleMap₁_app, Functor.whiskerLeft_app]
    exact σ.naturality _
  have w₂ : semiSimplexDoubleMap₂ Y ≫ σ =
      Functor.whiskerLeft semiSimplexDoubleFunctor.op σ ≫ semiSimplexDoubleMap₂ E := by
    ext n : 2
    simp only [NatTrans.comp_app, semiSimplexDoubleMap₂_app, Functor.whiskerLeft_app]
    exact σ.naturality _
  refine doubleCechRetracts_of_baseChange _ fun e₁ he₁ e₂ he₂ i j hiv hjv hi hj => ?_
  obtain ⟨cσ, hcσ⟩ := reindexRinged_square semiSimplexDoubleFunctor σ
  obtain ⟨gσ, hgσ⟩ := ringedToposMorphism_square_iso
    (Functor.whiskerLeft semiSimplexDoubleFunctor.op σ) δ ν σ hσν.symm
  obtain ⟨cq, -⟩ := reindexRinged_square semiSimplexDoubleFunctor q
  obtain ⟨gq, -⟩ := ringedToposMorphism_square_iso
    (Functor.whiskerLeft semiSimplexDoubleFunctor.op q) ν δ q hνq
  obtain ⟨e, he⟩ := exists_pasted_ringedIso cσ gσ
  obtain ⟨e₀, -⟩ := exists_pasted_ringedIso cq gq
  obtain ⟨cE, εE, hcE, hεE⟩ := exists_ringed_retraction_canonical (semiSimplexDoubleMap₁ E) ν hν₁
  obtain ⟨cs, s, hcs, hs⟩ := exists_ringed_retraction_canonical q σ hσ
  obtain ⟨f, hf⟩ := ringedToposMorphism_square_iso (semiSimplexDoubleMap₂ E) ν σ q hν₂
  have hgσ' := isBaseChangeSquare_of_beta
    (Functor.whiskerLeft semiSimplexDoubleFunctor.op σ) δ ν σ hσν.symm gσ hgσ
  have hf' := isBaseChangeSquare_of_beta (semiSimplexDoubleMap₂ E) ν σ q hν₂ f hf
  have hεE' := isBaseChangeRetraction_of_beta _ _ εE cE hcE hεE
  have hs' := isBaseChangeRetraction_of_beta _ _ s cs hcs hs
  refine exists_section_differential_retraction e₀ e s
    (εE.toGeometricIso.alpha.inv ≫ Functor.whiskerRight
      (reindexEtaNatTrans semiSimplexDoubleFunctor E semiSimplexDoubleTheta₁
        (semiSimplexDoubleMap₁ E) (semiSimplexDoubleMap₁_app E)) (Ringed ν).geometric.L)
    (reindexSectionEta semiSimplexDoubleFunctor E semiSimplexDoubleTheta₁
      (semiSimplexDoubleMap₁ E) (semiSimplexDoubleMap₁_app E) ν εE)
    (f.toGeometricIso.alpha.inv ≫ Functor.whiskerRight
      (reindexEtaNatTrans semiSimplexDoubleFunctor E semiSimplexDoubleTheta₂
        (semiSimplexDoubleMap₂ E) (semiSimplexDoubleMap₂_app E)) (Ringed ν).geometric.L)
    (ringedEtaCompat_comp _ _ (ringedEtaCompat_iso_inv f)
      (ringedEtaCompat_whiskerRight _ _ (Ringed ν) _
        (reindexEtaNatTrans_ringCompat semiSimplexDoubleFunctor E semiSimplexDoubleTheta₂
          (semiSimplexDoubleMap₂ E) (semiSimplexDoubleMap₂_app E)))) i j hi hj ?_ ?_
  · intro X
    rw [hiv, he X]
    exact reindexSection_cell semiSimplexDoubleFunctor semiSimplexDoubleTheta₁ σ
      (semiSimplexDoubleMap₁ Y) (semiSimplexDoubleMap₁ E) (semiSimplexDoubleMap₁_app Y)
      (semiSimplexDoubleMap₁_app E) w₁ δ ν cσ hcσ gσ hgσ' e₁ he₁ εE hεE' X
  · intro X
    rw [hjv, he X]
    exact reindexIdempotent_cell semiSimplexDoubleFunctor semiSimplexDoubleTheta₂ σ
      (semiSimplexDoubleMap₂ Y) (semiSimplexDoubleMap₂ E) (semiSimplexDoubleMap₂_app Y)
      (semiSimplexDoubleMap₂_app E) w₂ δ ν cσ hcσ gσ hgσ' e₂ he₂ q f hf' s hs' X

end HodgeAtoms.Stack
