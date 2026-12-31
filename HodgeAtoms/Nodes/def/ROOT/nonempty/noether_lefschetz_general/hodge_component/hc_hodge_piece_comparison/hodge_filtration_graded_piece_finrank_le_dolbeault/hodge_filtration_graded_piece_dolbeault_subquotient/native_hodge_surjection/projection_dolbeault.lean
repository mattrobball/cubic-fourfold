module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
public import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Complex
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import TauCeti.Algebra.Homology.Embedding.StupidTrunc
import StacksFrontier.CategoryTheory.Sites.Simplicial.IntegerResolutionPostnikov
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryShiftedHom
import StacksFrontier.Algebra.Homology.Embedding.StupidTrunc
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.hodge_filtration_graded_piece_finrank_le_dolbeault.hodge_filtration_graded_piece_dolbeault_subquotient.native_hodge_surjection.projection_dolbeault.single_dolbeault

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Hypercohomology is exact at the middle of the brutal-truncation sequence
`σ^{≥ m+1} K → K → σ^{≤ m} K`: a class killed by the projection comes from the truncation. -/
private theorem hypercohomology_exact_stupidTrunc
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    (K : CochainComplex (AnalyticAdditiveSheaf X) ℤ) (m n : ℤ) (x : Hypercohomology X K n)
    (hx : hypercohomologyMap X (K.stupidTruncShortComplex m).g n x = 0) :
    ∃ y, hypercohomologyMap X (K.stupidTruncShortComplex m).f n y = x := by
  let : HasDerivedCategory (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _
  let S := K.stupidTruncShortComplex m
  let σS := fun i => K.stupidTruncShortComplexSplitting m i
  have hδ := Stacks.StacksDraft.BrutalPostnikov.distinguished_mapTriangle_degreewiseSplit S σS
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.triangleOfDegreewiseSplit S σS)
  have hm1 : T.mor₁ = DerivedCategory.Q.map S.f := rfl
  have hm2 : T.mor₂ = DerivedCategory.Q.map S.g := rfl
  let E : ∀ {L : CochainComplex (AnalyticAdditiveSheaf X) ℤ},
      Hypercohomology X L n ≃
        ShiftedHom (DerivedCategory.Q.obj (constantIntegerSheafComplexInt X))
          (DerivedCategory.Q.obj L) n :=
    fun {_L} => Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X)
      DerivedCategory.Q
  have hmap : ∀ {L M : CochainComplex (AnalyticAdditiveSheaf X) ℤ} (f : L ⟶ M)
      (z : Hypercohomology X L n),
      E (hypercohomologyMap X f n z) = E z ≫ (DerivedCategory.Q.map f)⟦n⟧' := by
    intro L M f z
    show E (z.comp (Localization.SmallShiftedHom.mk₀ (analyticQuasiIsomorphisms X) 0 rfl f)
      (zero_add n)) = _
    rw [Localization.SmallShiftedHom.equiv_comp, Localization.SmallShiftedHom.equiv_mk₀,
      ShiftedHom.comp_mk₀]
  have hx2 : E x ≫ T.mor₂⟦n⟧' = 0 := by
    rw [hm2, ← hmap S.g x, hx]
    exact hypercohomologyEquiv_zero X _ _
  obtain ⟨y', hy'⟩ := Stacks.CategoryTheory.Pretriangulated.Triangle.shiftedHom_exact₂ T hδ (E x) hx2
  refine ⟨E.symm y', E.injective ?_⟩
  rw [hmap S.f (E.symm y'), Equiv.apply_symm_apply, ← hm1]
  exact hy'

/-- Mathlib's inclusion of a brutal truncation is HodgeConjecture's inclusion. -/
private theorem ιStupidTrunc_eq_stupidTruncInclusion
    {C : Type*} [Category C] [Limits.HasZeroMorphisms C] [Limits.HasZeroObject C]
    {I J : Type*} {c : ComplexShape I} {c' : ComplexShape J}
    (K : HomologicalComplex C c') (e : c.Embedding c') [e.IsTruncGE] :
    K.ιStupidTrunc e = K.stupidTruncInclusion e := by
  ext j
  by_cases hj : ∃ i, e.f i = j
  · obtain ⟨i, hi⟩ := hj
    rw [HomologicalComplex.stupidTruncInclusion_f K e hi, Stacks.HomologicalComplex.ιStupidTrunc_f_eq K e hi]
  · exact (K.isZero_stupidTrunc_X e j (by simpa using hj)).eq_of_src _ _

/-- A map of complexes that is an isomorphism induces an injective map on hypercohomology. -/
private theorem hypercohomologyMap_injective_of_isIso
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    {K L : CochainComplex (AnalyticAdditiveSheaf X) ℤ} (f : K ⟶ L) [IsIso f] (n : ℤ) :
    Function.Injective (hypercohomologyMap X f n) := by
  intro y z h
  let : HasDerivedCategory (AnalyticAdditiveSheaf X) := HasDerivedCategory.standard _
  have hid : ∀ w : Hypercohomology X K n, hypercohomologyMap X (𝟙 K) n w = w := by
    intro w
    let E : Hypercohomology X K n ≃
        ShiftedHom (DerivedCategory.Q.obj (constantIntegerSheafComplexInt X))
          (DerivedCategory.Q.obj K) n :=
      Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X) DerivedCategory.Q
    apply E.injective
    simp [E, hypercohomologyMap]
  have h' := congrArg (hypercohomologyMap X (inv f) n) h
  rw [← hypercohomologyMap_comp_apply, ← hypercohomologyMap_comp_apply, IsIso.hom_inv_id,
    hid, hid] at h'
  exact h'

section

variable (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom]
  (a : ℕ)

/-- The term in degree `a` of `σ^{≤ a} F^a Ω^•` is the sheaf of holomorphic `a`-forms. -/
private noncomputable def gradedTopXIso :
    ((hodgeFilteredDeRhamComplex X (a : ℤ)).stupidTrunc
      (ComplexShape.embeddingUpIntLE (a : ℤ))).X (a : ℤ) ≅
      (holomorphicDeRhamComplexInt X).X (a : ℤ) :=
  ((hodgeFilteredDeRhamComplex X (a : ℤ)).stupidTruncXIso
      (ComplexShape.embeddingUpIntLE (a : ℤ)) (i := 0) (by
        simp [ComplexShape.embeddingUpIntLE_f])) ≪≫
    ((holomorphicDeRhamComplexInt X).stupidTruncXIso
      (ComplexShape.embeddingUpIntGE (a : ℤ)) (i := 0) (by
        simp [ComplexShape.embeddingUpIntGE_f]))

private theorem isZero_gradedTop_X_of_lt {i : ℤ} (hi : i < (a : ℤ)) :
    Limits.IsZero (((hodgeFilteredDeRhamComplex X (a : ℤ)).stupidTrunc
      (ComplexShape.embeddingUpIntLE (a : ℤ))).X i) :=
  (hodgeFilteredDeRhamComplex X (a : ℤ)).isZero_stupidTrunc_X_of_isZero _
    ((holomorphicDeRhamComplexInt X).isZero_stupidTrunc_embeddingUpIntGE_X (a : ℤ) hi)

/-- The projection of `σ^{≤ a} F^a Ω^•` onto `Ω^a` placed in degree `a`. -/
private noncomputable def gradedTopToSingle :
    (hodgeFilteredDeRhamComplex X (a : ℤ)).stupidTrunc (ComplexShape.embeddingUpIntLE (a : ℤ)) ⟶
      (HomologicalComplex.single (AnalyticAdditiveSheaf X) (ComplexShape.up ℤ) (a : ℤ)).obj
        ((holomorphicDeRhamComplexInt X).X (a : ℤ)) :=
  HomologicalComplex.mkHomToSingle (gradedTopXIso X a).hom (fun i hi =>
    (isZero_gradedTop_X_of_lt X a (by simp at hi; omega)).eq_of_src _ _)

private instance isIso_gradedTopToSingle : IsIso (gradedTopToSingle X a) := by
  have hcomp : ∀ j, IsIso ((gradedTopToSingle X a).f j) := by
    intro j
    by_cases hj : j = (a : ℤ)
    · subst hj
      rw [gradedTopToSingle, HomologicalComplex.mkHomToSingle_f]
      infer_instance
    · apply Limits.IsZero.isIso
      · rcases lt_or_gt_of_ne hj with h | h
        · exact isZero_gradedTop_X_of_lt X a h
        · exact (hodgeFilteredDeRhamComplex X (a : ℤ)).isZero_stupidTrunc_embeddingUpIntLE_X
            (a : ℤ) h
      · exact HomologicalComplex.isZero_single_obj_X _ _ _ _ hj
  exact HomologicalComplex.Hom.isIso_of_components _

/-- The projection onto `Ω^a[-a]` commutes with multiplication by a complex number. -/
private theorem gradedTopToSingle_scalar (c : ℂ) :
    HomologicalComplex.stupidTruncMap (hodgeFilteredDeRhamComplexScalar X (a : ℤ) c)
        (ComplexShape.embeddingUpIntLE (a : ℤ)) ≫ gradedTopToSingle X a =
      gradedTopToSingle X a ≫
        (HomologicalComplex.single (AnalyticAdditiveSheaf X) (ComplexShape.up ℤ) (a : ℤ)).map
          ((scalarHolomorphicDeRhamComplexInt X c).f (a : ℤ)) := by
  apply HomologicalComplex.to_single_hom_ext
  have h1 := HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom
    (hodgeFilteredDeRhamComplexScalar X (a : ℤ) c) (ComplexShape.embeddingUpIntLE (a : ℤ))
    (i := 0) (i' := (a : ℤ)) (by simp [ComplexShape.embeddingUpIntLE_f])
  have h2 := HomologicalComplex.stupidTruncMap_stupidTruncXIso_hom
    (scalarHolomorphicDeRhamComplexInt X c) (ComplexShape.embeddingUpIntGE (a : ℤ))
    (i := 0) (i' := (a : ℤ)) (by simp [ComplexShape.embeddingUpIntGE_f])
  have htm : (HomologicalComplex.stupidTruncMap (hodgeFilteredDeRhamComplexScalar X (a : ℤ) c)
        (ComplexShape.embeddingUpIntLE (a : ℤ))).f (a : ℤ) ≫ (gradedTopXIso X a).hom =
      (gradedTopXIso X a).hom ≫ (scalarHolomorphicDeRhamComplexInt X c).f (a : ℤ) := by
    exact (Category.assoc _ _ _).symm.trans ((eq_whisker h1 _).trans
      ((Category.assoc _ _ _).trans (whisker_eq _ h2)))
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, gradedTopToSingle,
    HomologicalComplex.mkHomToSingle_f, HomologicalComplex.single_map_f_self,
    reassoc_of% htm]
  simp

end

/-- The projection `F^a Ω^• → Ω^a[-a]` followed by Dolbeault's theorem gives an additive map
from `ℍ^n(X(ℂ); F^a Ω^•)` to `H^{a,b}(X(ℂ))`, `n = a + b`, compatible with complex scalars, whose
kernel maps into `F^{a+1} H_dR^n(X)` under the inclusion into de Rham hypercohomology. -/
@[blueprint "hodge_filtration_graded_piece_projection_dolbeault"]
theorem filteredDeRham_projection_dolbeault
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (d : ℕ) [SmoothOfRelativeDimension d X.hom] (a b : ℕ) (n : ℤ) (hn : n = a + b) :
    ∃ Ψ : FilteredDeRhamHypercohomology X (a : ℤ) n →+
        TauCeti.dolbeaultCohomology (Fin d → ℂ) (ComplexPoint X) ℂ a b,
      (∀ (c : ℂ) (x : FilteredDeRhamHypercohomology X (a : ℤ) n),
        Ψ (hypercohomologyMap X (hodgeFilteredDeRhamComplexScalar X (a : ℤ) c) n x) =
          c • Ψ x) ∧
      ∀ x : FilteredDeRhamHypercohomology X (a : ℤ) n, Ψ x = 0 →
        filteredToDeRhamCohomology X (a : ℤ) n x ∈
          hodgeFiltrationComplexSubmodule X ((a : ℤ) + 1) n := by
  obtain ⟨e, he⟩ := singleHolomorphicForms_hypercohomology_dolbeault X d a b n hn
  let K := hodgeFilteredDeRhamComplex X (a : ℤ)
  let S := K.stupidTruncShortComplex (a : ℤ)
  let ρ := gradedTopToSingle X a
  refine ⟨e.toAddMonoidHom.comp ((hypercohomologyMap X ρ n).comp (hypercohomologyMap X S.g n)),
    ?_, ?_⟩
  · intro c x
    have hg : hodgeFilteredDeRhamComplexScalar X (a : ℤ) c ≫ S.g =
        S.g ≫ HomologicalComplex.stupidTruncMap (hodgeFilteredDeRhamComplexScalar X (a : ℤ) c)
          (ComplexShape.embeddingUpIntLE (a : ℤ)) :=
      (HomologicalComplex.πStupidTrunc_naturality _ _).symm
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
    rw [← hypercohomologyMap_comp_apply X (hodgeFilteredDeRhamComplexScalar X (a : ℤ) c) S.g, hg,
      hypercohomologyMap_comp_apply, ← hypercohomologyMap_comp_apply X _ ρ,
      gradedTopToSingle_scalar, hypercohomologyMap_comp_apply, he]
  · intro x hx
    simp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hx
    have h1 : hypercohomologyMap X ρ n (hypercohomologyMap X S.g n x) = 0 :=
      e.injective (by rw [hx, map_zero])
    have h2 : hypercohomologyMap X S.g n x = 0 :=
      hypercohomologyMap_injective_of_isIso X ρ n (by rw [h1, map_zero])
    obtain ⟨y, rfl⟩ := hypercohomology_exact_stupidTrunc X K (a : ℤ) n x h2
    let τ : S.X₁ ⟶ hodgeFilteredDeRhamComplex X ((a : ℤ) + 1) :=
      HomologicalComplex.stupidTruncMap (hodgeFilteredDeRhamInclusion X (a : ℤ))
        (ComplexShape.embeddingUpIntGE ((a : ℤ) + 1))
    have hsq : S.f ≫ hodgeFilteredDeRhamInclusion X (a : ℤ) =
        τ ≫ hodgeFilteredDeRhamInclusion X ((a : ℤ) + 1) := by
      show K.ιStupidTrunc (ComplexShape.embeddingUpIntGE ((a : ℤ) + 1)) ≫ _ = _ ≫
        (holomorphicDeRhamComplexInt X).stupidTruncInclusion
          (ComplexShape.embeddingUpIntGE ((a : ℤ) + 1))
      rw [ιStupidTrunc_eq_stupidTruncInclusion,
        HomologicalComplex.stupidTruncMap_comp_stupidTruncInclusion]
    refine ⟨hypercohomologyMap X τ n y, ?_⟩
    show hypercohomologyMap X (hodgeFilteredDeRhamInclusion X ((a : ℤ) + 1)) n
        (hypercohomologyMap X τ n y) =
      hypercohomologyMap X (hodgeFilteredDeRhamInclusion X (a : ℤ)) n
        (hypercohomologyMap X S.f n y)
    rw [← hypercohomologyMap_comp_apply X τ, ← hypercohomologyMap_comp_apply X S.f, hsq]

end HodgeAtoms
