module

public import TauCeti.Geometry.Manifold.SmoothSingular.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import TauCeti.Geometry.Manifold.ContMDiff.OnSubset
import SymplecticGeometry.Topology.Category.TopCat.Monoidal
import TauCeti.CategoryTheory.Monoidal.Cartesian.FunctorCategory

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

open scoped Manifold ContDiff

/-- The smooth singular simplicial set of a product of manifolds with corners is the tensor
(cartesian) product of the smooth singular simplicial sets of the factors. The isomorphism is
the one whose first projection is induced by the first projection of manifolds, and similarly
for the second projection. -/
theorem smoothSingularProdIso
    {E H E' H' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    (N : Type) [TopologicalSpace N] [ChartedSpace H' N] :
    ∃ e : (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).toSSet ≅
        (TauCeti.smoothSingularSubcomplex I M).toSSet ⊗
          (TauCeti.smoothSingularSubcomplex J N).toSSet,
      e.hom ≫ CategoryTheory.SemiCartesianMonoidalCategory.fst _ _ ≫
          (TauCeti.smoothSingularSubcomplex I M).ι =
        (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).ι ≫
          TopCat.toSSet.map (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) ∧
      e.hom ≫ CategoryTheory.SemiCartesianMonoidalCategory.snd _ _ ≫
          (TauCeti.smoothSingularSubcomplex J N).ι =
        (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).ι ≫
          TopCat.toSSet.map (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) := by
  -- The ambient isomorphism `Sing(M) ⊗ Sing(N) ≅ Sing(M × N)`, from monoidality of `Sing`.
  let ψiso : (TopCat.toSSet.obj (TopCat.of M) ⊗ TopCat.toSSet.obj (TopCat.of N)) ≅
      TopCat.toSSet.obj (TopCat.of (M × N)) :=
    (CategoryTheory.Functor.Monoidal.μIso TopCat.toSSet (TopCat.of M) (TopCat.of N)) ≪≫
      TopCat.toSSet.mapIso (TopCat.tensorObjIsoProd M N)
  let topFst : TopCat.of (M × N) ⟶ TopCat.of M := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
  let topSnd : TopCat.of (M × N) ⟶ TopCat.of N := TopCat.ofHom ⟨Prod.snd, continuous_snd⟩
  have hfstEq : topFst =
      CategoryTheory.SemiCartesianMonoidalCategory.fst (TopCat.of M) (TopCat.of N) := by
    ext ⟨a, b⟩
    rfl
  have hsndEq : topSnd =
      CategoryTheory.SemiCartesianMonoidalCategory.snd (TopCat.of M) (TopCat.of N) := by
    ext ⟨a, b⟩
    rfl
  have htopFst : (TopCat.tensorObjIsoProd M N).hom ≫ topFst =
      CategoryTheory.SemiCartesianMonoidalCategory.fst (TopCat.of M) (TopCat.of N) := by
    rw [hfstEq, TopCat.tensorObjIsoProd_hom_eq_id]
    exact Category.id_comp _
  have htopSnd : (TopCat.tensorObjIsoProd M N).hom ≫ topSnd =
      CategoryTheory.SemiCartesianMonoidalCategory.snd (TopCat.of M) (TopCat.of N) := by
    rw [hsndEq, TopCat.tensorObjIsoProd_hom_eq_id]
    exact Category.id_comp _
  have hψhomFst : ψiso.hom ≫ TopCat.toSSet.map topFst =
      CategoryTheory.SemiCartesianMonoidalCategory.fst _ _ := by
    show ((CategoryTheory.Functor.Monoidal.μIso TopCat.toSSet (TopCat.of M) (TopCat.of N)) ≪≫
      TopCat.toSSet.mapIso (TopCat.tensorObjIsoProd M N)).hom ≫ _ = _
    simp only [Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Category.assoc,
      ← Functor.map_comp, htopFst]
    exact CategoryTheory.Functor.Monoidal.μ_fst _ _ _
  have hψhomSnd : ψiso.hom ≫ TopCat.toSSet.map topSnd =
      CategoryTheory.SemiCartesianMonoidalCategory.snd _ _ := by
    show ((CategoryTheory.Functor.Monoidal.μIso TopCat.toSSet (TopCat.of M) (TopCat.of N)) ≪≫
      TopCat.toSSet.mapIso (TopCat.tensorObjIsoProd M N)).hom ≫ _ = _
    simp only [Iso.trans_hom, Functor.Monoidal.μIso_hom, Functor.mapIso_hom, Category.assoc,
      ← Functor.map_comp, htopSnd]
    exact CategoryTheory.Functor.Monoidal.μ_snd _ _ _
  have hψinvFst : ψiso.inv ≫ CategoryTheory.SemiCartesianMonoidalCategory.fst _ _ =
      TopCat.toSSet.map topFst := by
    rw [← hψhomFst, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hψinvSnd : ψiso.inv ≫ CategoryTheory.SemiCartesianMonoidalCategory.snd _ _ =
      TopCat.toSSet.map topSnd := by
    rw [← hψhomSnd, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  -- The forward map, built from the two smooth projections of manifolds.
  let fstMap : (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).toSSet ⟶
      (TauCeti.smoothSingularSubcomplex I M).toSSet :=
    TauCeti.smoothSingularSubcomplexMap Prod.fst contMDiff_fst
  let sndMap : (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).toSSet ⟶
      (TauCeti.smoothSingularSubcomplex J N).toSSet :=
    TauCeti.smoothSingularSubcomplexMap Prod.snd contMDiff_snd
  let hom_e : (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).toSSet ⟶
      (TauCeti.smoothSingularSubcomplex I M).toSSet ⊗
        (TauCeti.smoothSingularSubcomplex J N).toSSet :=
    CategoryTheory.CartesianMonoidalCategory.lift fstMap sndMap
  have hom_fst : hom_e ≫ CategoryTheory.SemiCartesianMonoidalCategory.fst _ _ = fstMap :=
    CategoryTheory.CartesianMonoidalCategory.lift_fst _ _
  have hom_snd : hom_e ≫ CategoryTheory.SemiCartesianMonoidalCategory.snd _ _ = sndMap :=
    CategoryTheory.CartesianMonoidalCategory.lift_snd _ _
  have fstMap_ι : fstMap ≫ (TauCeti.smoothSingularSubcomplex I M).ι =
      (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).ι ≫
        TopCat.toSSet.map topFst :=
    TauCeti.smoothSingularSubcomplexMap_ι contMDiff_fst
  have sndMap_ι : sndMap ≫ (TauCeti.smoothSingularSubcomplex J N).ι =
      (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).ι ≫
        TopCat.toSSet.map topSnd :=
    TauCeti.smoothSingularSubcomplexMap_ι contMDiff_snd
  have hom_fst_ι : hom_e ≫ CategoryTheory.SemiCartesianMonoidalCategory.fst _ _ ≫
        (TauCeti.smoothSingularSubcomplex I M).ι =
      (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).ι ≫
        TopCat.toSSet.map topFst := by
    rw [← Category.assoc, hom_fst, fstMap_ι]
  have hom_snd_ι : hom_e ≫ CategoryTheory.SemiCartesianMonoidalCategory.snd _ _ ≫
        (TauCeti.smoothSingularSubcomplex J N).ι =
      (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).ι ≫
        TopCat.toSSet.map topSnd := by
    rw [← Category.assoc, hom_snd, sndMap_ι]
  -- The paired smooth simplex lands in the smooth subcomplex of the product: pointwise via
  -- `TopCat.toSSetObjEquiv`, using `ContMDiffOnSubset.prodMk`.
  have hRange : SSet.Subcomplex.range
        (((TauCeti.smoothSingularSubcomplex I M).prod
          (TauCeti.smoothSingularSubcomplex J N)).ι ≫ ψiso.hom) ≤
      TauCeti.smoothSingularSubcomplex (I.prod J) (M × N) := by
    intro Δ σ hσ
    rw [CategoryTheory.Subfunctor.range_obj] at hσ
    obtain ⟨x, rfl⟩ := hσ
    have hx := x.property
    simp only [SSet.Subcomplex.prod_obj] at hx
    obtain ⟨hx1, hx2⟩ := hx
    show ψiso.hom.app Δ x.val ∈
      (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).obj Δ
    have happ1 : (TopCat.toSSet.map topFst).app Δ (ψiso.hom.app Δ x.val) = x.val.1 := by
      have h : ((ψiso.hom ≫ TopCat.toSSet.map topFst).app Δ) x.val =
          (CategoryTheory.SemiCartesianMonoidalCategory.fst
            (TopCat.toSSet.obj (TopCat.of M)) (TopCat.toSSet.obj (TopCat.of N))).app Δ
            x.val := by
        rw [hψhomFst]
      simpa only [NatTrans.comp_app_apply, CategoryTheory.Functor.Monoidal.fst_app_apply]
        using h
    have happ2 : (TopCat.toSSet.map topSnd).app Δ (ψiso.hom.app Δ x.val) = x.val.2 := by
      have h : ((ψiso.hom ≫ TopCat.toSSet.map topSnd).app Δ) x.val =
          (CategoryTheory.SemiCartesianMonoidalCategory.snd
            (TopCat.toSSet.obj (TopCat.of M)) (TopCat.toSSet.obj (TopCat.of N))).app Δ
            x.val := by
        rw [hψhomSnd]
      simpa only [NatTrans.comp_app_apply, CategoryTheory.Functor.Monoidal.snd_app_apply]
        using h
    have hpoint : ∀ t : Convexity.StdSimplex ℝ (Fin (Δ.unop.len + 1)),
        (TopCat.of (M × N)).toSSetObjEquiv Δ (ψiso.hom.app Δ x.val) t =
          ((TopCat.of M).toSSetObjEquiv Δ x.val.1 t,
            (TopCat.of N).toSSetObjEquiv Δ x.val.2 t) := by
      intro t
      apply Prod.ext
      · have hmap0 := TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app topFst
          (ψiso.hom.app Δ x.val)
        rw [happ1] at hmap0
        have hmap := DFunLike.congr_fun hmap0 t
        simpa [topFst] using hmap.symm
      · have hmap0 := TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app topSnd
          (ψiso.hom.app Δ x.val)
        rw [happ2] at hmap0
        have hmap := DFunLike.congr_fun hmap0 t
        simpa [topSnd] using hmap.symm
    rw [TauCeti.mem_smoothSingularSubcomplex_iff]
    have h1 := (TauCeti.mem_smoothSingularSubcomplex_iff x.val.1).mp hx1
    have h2 := (TauCeti.mem_smoothSingularSubcomplex_iff x.val.2).mp hx2
    have hprod := TauCeti.ContMDiffOnSubset.prodMk h1 h2
    have hfun : (⇑((TopCat.of (M × N)).toSSetObjEquiv Δ (ψiso.hom.app Δ x.val)) ∘
        ⇑(TauCeti.fullSimplexEquivStdSimplex Δ.unop.len)) =
        fun y ↦ ((TopCat.of M).toSSetObjEquiv Δ x.val.1
          (TauCeti.fullSimplexEquivStdSimplex Δ.unop.len y),
          (TopCat.of N).toSSetObjEquiv Δ x.val.2
            (TauCeti.fullSimplexEquivStdSimplex Δ.unop.len y)) :=
      funext fun y ↦ hpoint _
    rw [hfun]
    exact hprod
  let paired : ((TauCeti.smoothSingularSubcomplex I M).prod
      (TauCeti.smoothSingularSubcomplex J N)).toSSet ⟶
      (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).toSSet :=
    SSet.Subcomplex.lift _ hRange
  have paired_ι : paired ≫ (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).ι =
      ((TauCeti.smoothSingularSubcomplex I M).prod
        (TauCeti.smoothSingularSubcomplex J N)).ι ≫ ψiso.hom :=
    SSet.Subcomplex.lift_ι _ _
  let inv_e : (TauCeti.smoothSingularSubcomplex I M).toSSet ⊗
        (TauCeti.smoothSingularSubcomplex J N).toSSet ⟶
      (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).toSSet :=
    (SSet.Subcomplex.prodIso _ _).inv ≫ paired
  have prodIso_inv_ι : (SSet.Subcomplex.prodIso
        (TauCeti.smoothSingularSubcomplex I M)
        (TauCeti.smoothSingularSubcomplex J N)).inv ≫
        ((TauCeti.smoothSingularSubcomplex I M).prod
          (TauCeti.smoothSingularSubcomplex J N)).ι =
      (TauCeti.smoothSingularSubcomplex I M).ι ⊗ₘ
        (TauCeti.smoothSingularSubcomplex J N).ι := by
    simp [SSet.Subcomplex.prodIso]
  have inv_ι : inv_e ≫ (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).ι =
      ((TauCeti.smoothSingularSubcomplex I M).ι ⊗ₘ
        (TauCeti.smoothSingularSubcomplex J N).ι) ≫ ψiso.hom := by
    simp only [inv_e]
    rw [Category.assoc, paired_ι, ← Category.assoc, prodIso_inv_ι]
  -- The two maps are inverse, checked through the projections.
  have stepA : hom_e ≫ ((TauCeti.smoothSingularSubcomplex I M).ι ⊗ₘ
        (TauCeti.smoothSingularSubcomplex J N).ι) =
      (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).ι ≫ ψiso.inv := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CategoryTheory.CartesianMonoidalCategory.tensorHom_fst,
        hom_fst_ι, hψinvFst]
    · simp only [Category.assoc, CategoryTheory.CartesianMonoidalCategory.tensorHom_snd,
        hom_snd_ι, hψinvSnd]
  have stepA' : hom_e ≫ ((TauCeti.smoothSingularSubcomplex I M).ι ⊗ₘ
        (TauCeti.smoothSingularSubcomplex J N).ι) ≫ ψiso.hom =
      (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).ι := by
    rw [← Category.assoc, stepA, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hom_inv : hom_e ≫ inv_e = 𝟙 _ := by
    apply SSet.Subcomplex.hom_ext
    simp only [Category.assoc, Category.id_comp, inv_ι, stepA']
  have inv_fst_ι : inv_e ≫ (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).ι ≫
        TopCat.toSSet.map topFst =
      CategoryTheory.SemiCartesianMonoidalCategory.fst _ _ ≫
        (TauCeti.smoothSingularSubcomplex I M).ι := by
    rw [← Category.assoc, inv_ι, Category.assoc, hψhomFst,
      CategoryTheory.CartesianMonoidalCategory.tensorHom_fst]
  have inv_snd_ι : inv_e ≫ (TauCeti.smoothSingularSubcomplex (I.prod J) (M × N)).ι ≫
        TopCat.toSSet.map topSnd =
      CategoryTheory.SemiCartesianMonoidalCategory.snd _ _ ≫
        (TauCeti.smoothSingularSubcomplex J N).ι := by
    rw [← Category.assoc, inv_ι, Category.assoc, hψhomSnd,
      CategoryTheory.CartesianMonoidalCategory.tensorHom_snd]
  have inv_hom : inv_e ≫ hom_e = 𝟙 _ := by
    apply CategoryTheory.CartesianMonoidalCategory.hom_ext
    · apply (CategoryTheory.cancel_mono
        (TauCeti.smoothSingularSubcomplex I M).ι).mp
      simp only [Category.assoc, Category.id_comp, hom_fst_ι, inv_fst_ι]
    · apply (CategoryTheory.cancel_mono
        (TauCeti.smoothSingularSubcomplex J N).ι).mp
      simp only [Category.assoc, Category.id_comp, hom_snd_ι, inv_snd_ι]
  refine ⟨⟨hom_e, inv_e, hom_inv, inv_hom⟩, ?_, ?_⟩
  · exact hom_fst_ι
  · exact hom_snd_ι

end HodgeAtoms
