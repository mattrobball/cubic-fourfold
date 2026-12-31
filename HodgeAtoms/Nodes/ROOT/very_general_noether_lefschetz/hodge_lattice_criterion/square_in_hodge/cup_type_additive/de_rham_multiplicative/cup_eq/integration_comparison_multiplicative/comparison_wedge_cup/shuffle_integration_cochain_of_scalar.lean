module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.SimplicialSet.Shuffle
public import TauCeti.Algebra.Homology.Monoidal.Tensor.Cochain
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import TauCeti.Geometry.Manifold.SmoothSingular.Chains
public import TauCeti.Geometry.Manifold.SmoothSingular.Integral
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_tensor_cochain_of_simplex_pairs
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.shuffle_chain_sum
import HodgeAtoms.Nodes.ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.integration_comparison_multiplicative.comparison_wedge_cup.integral_exterior_product_path_eq_zero

public section

open CategoryTheory MonoidalCategory

open scoped Manifold ContDiff Simplicial

namespace HodgeAtoms

/-- Step 2 of assessment #242: assuming the matching-degree scalar identity for the
exterior product form on every pair of smooth simplices and every family of product
simplices over the shuffle paths, precomposition with the shuffle map sends the
transported integration cochain of `om` to the tensor cochain of the two integration
cochains. This is the `hz` equation of `cup_eq_diagonal_of_shuffle` with the input
cochains and the transported cochain written directly. -/
@[blueprint "HodgeAtoms.shuffle_integration_cochain_of_scalar"]
theorem shuffle_integration_cochain_of_scalar
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    (M : Type) [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    (k l : ℕ)
    (phi : TauCeti.complexClosedForms I M k)
    (psi : TauCeti.complexClosedForms I M l)
    (om : TauCeti.complexClosedForms (I.prod I) (M × M) (k + l))
    (homw : (om : TauCeti.SmoothForm (I.prod I) (M × M) ℂ (k + l)) =
      TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
        (TauCeti.SmoothForm.mpullback Prod.fst contMDiff_fst
          (phi : TauCeti.SmoothForm I M ℂ k))
        (TauCeti.SmoothForm.mpullback Prod.snd contMDiff_snd
          (psi : TauCeti.SmoothForm I M ℂ l)))
    (e : (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet ≅
        (TauCeti.smoothSingularSubcomplex I M).toSSet ⊗
          (TauCeti.smoothSingularSubcomplex I M).toSSet)
    (he_fst : e.hom ≫ CategoryTheory.SemiCartesianMonoidalCategory.fst _ _ ≫
        (TauCeti.smoothSingularSubcomplex I M).ι =
      (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).ι ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩))
    (he_snd : e.hom ≫ CategoryTheory.SemiCartesianMonoidalCategory.snd _ _ ≫
        (TauCeti.smoothSingularSubcomplex I M).ι =
      (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).ι ≫
        TopCat.toSSet.map (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩))
    (hscalar : let : Fintype {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
          ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _;
      ∀ (x : TauCeti.SmoothSimplex I M k) (y : TauCeti.SmoothSimplex I M l)
        (σ : {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
            ∀ i, (y.1 i).val + (y.2 i).val = i.val} →
          TauCeti.SmoothSimplex (I.prod I) (M × M) (k + l)),
        (∀ (r : {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
              ∀ i, (y.1 i).val + (y.2 i).val = i.val})
            (z : TauCeti.fullSimplex (k + l)),
          (x.extension (TauCeti.simplexMapAmbient r.val.1 z),
            y.extension (TauCeti.simplexMapAmbient r.val.2 z)) =
            (σ r).toContinuousMap z) →
        (∑ r : {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
              ∀ i, (y.1 i).val + (y.2 i).val = i.val},
            (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) + l * (l + 1) / 2) : ℂ) *
              (σ r).integral om.val.val)) =
          x.integral phi.val.val * y.integral psi.val.val) :
    (SSet.shuffle (TauCeti.smoothSingularSubcomplex I M).toSSet
        (TauCeti.smoothSingularSubcomplex I M).toSSet
        (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ)).f (k + l) ≫
      (SSet.chainComplexMap e.inv ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
        ((SSet.chainComplexFunctor (ModuleCat ℂ)).map
          (λ_ (ModuleCat.of ℂ ℂ)).hom).app
          (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet).f (k + l) ≫
        TauCeti.integrationCochain (R := ℂ) om.val.val =
      TauCeti.ChainComplex.tensorCochain (λ_ (ModuleCat.of ℂ ℂ)).hom
        (TauCeti.integrationCochain (R := ℂ) phi.val.val)
        (TauCeti.integrationCochain (R := ℂ) psi.val.val) (k + l) := by
  have hσpath : ∀ {i j : ℕ} (x : TauCeti.SmoothSimplex I M i)
      (y : TauCeti.SmoothSimplex I M j)
      (r : {y : ((Δ[i] : SSet.{0}) ⊗ Δ[j]) _⦋k + l⦌ //
          ∀ t, (y.1 t).val + (y.2 t).val = t.val})
      (z : TauCeti.fullSimplex (k + l)),
      (x.extension (TauCeti.simplexMapAmbient r.val.1 z),
        y.extension (TauCeti.simplexMapAmbient r.val.2 z)) =
        TauCeti.SmoothSimplex.toContinuousMap
          (e.inv.app _ ((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y).app _
            r.val)) z := by
    have hfst_pt : ∀ (s : TauCeti.SmoothSimplex (I.prod I) (M × M) (k + l))
        (z : TauCeti.fullSimplex (k + l)),
        (s.toContinuousMap z).1 =
          TauCeti.SmoothSimplex.toContinuousMap ((e.hom.app _ s).1) z := by
      intro s z
      have happ : ((e.hom.app _ s).1).val =
          (TopCat.toSSet.map (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)).app _ s.val := by
        exact congrArg (fun f => f.app _ s) he_fst
      have hmap := TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app
        (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩) s.val
      rw [← happ] at hmap
      have hpt := DFunLike.congr_fun hmap
        (TauCeti.fullSimplexEquivStdSimplex (k + l) z)
      rw [TauCeti.SmoothSimplex.toContinuousMap_apply,
        TauCeti.SmoothSimplex.toContinuousMap_apply]
      simpa using hpt.symm
    have hsnd_pt : ∀ (s : TauCeti.SmoothSimplex (I.prod I) (M × M) (k + l))
        (z : TauCeti.fullSimplex (k + l)),
        (s.toContinuousMap z).2 =
          TauCeti.SmoothSimplex.toContinuousMap ((e.hom.app _ s).2) z := by
      intro s z
      have happ : ((e.hom.app _ s).2).val =
          (TopCat.toSSet.map (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩)).app _ s.val := by
        exact congrArg (fun f => f.app _ s) he_snd
      have hmap := TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app
        (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) s.val
      rw [← happ] at hmap
      have hpt := DFunLike.congr_fun hmap
        (TauCeti.fullSimplexEquivStdSimplex (k + l) z)
      rw [TauCeti.SmoothSimplex.toContinuousMap_apply,
        TauCeti.SmoothSimplex.toContinuousMap_apply]
      simpa using hpt.symm
    have hmap_pt : ∀ {i : ℕ} (x : TauCeti.SmoothSimplex I M i)
        (α : (Δ[i] : SSet.{0}) _⦋k + l⦌) (z : TauCeti.fullSimplex (k + l)),
        TauCeti.SmoothSimplex.toContinuousMap ((SSet.yonedaEquiv.symm x).app _ α) z =
          x.toContinuousMap ⟨TauCeti.simplexMapAmbient α z,
            TauCeti.mapsTo_simplexMapAmbient α z.property⟩ := by
      intro i x α z
      have hfun : ⇑(SimplexCategory.Hom.toOrderHom (SSet.stdSimplex.objEquiv α)) = ⇑α :=
        funext fun t => SSet.stdSimplex.objEquiv_toOrderHom_apply α t
      have h := TauCeti.SmoothSimplex.toContinuousMap_map_apply x
        (SSet.stdSimplex.objEquiv α) z
      rw [hfun] at h
      rw [SSet.yonedaEquiv_symm_app]
      exact h
    intro i j x y r z
    have hB : e.hom.app _
        (e.inv.app _ ((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y).app _
          r.val)) =
        ((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y).app _ r.val) := by
      simp
    have hC1 : (((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y).app _
        r.val).1) = (SSet.yonedaEquiv.symm x).app _ r.val.1 :=
      congrArg Prod.fst (SSet.tensorHom_app_apply _ _ r.val)
    have hC2 : (((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y).app _
        r.val).2) = (SSet.yonedaEquiv.symm y).app _ r.val.2 :=
      congrArg Prod.snd (SSet.tensorHom_app_apply _ _ r.val)
    apply Prod.ext
    · calc x.extension (TauCeti.simplexMapAmbient r.val.1 z)
          = x.toContinuousMap ⟨TauCeti.simplexMapAmbient r.val.1 z,
              TauCeti.mapsTo_simplexMapAmbient r.val.1 z.property⟩ :=
            TauCeti.SmoothSimplex.extension_coe x
              ⟨TauCeti.simplexMapAmbient r.val.1 z,
                TauCeti.mapsTo_simplexMapAmbient r.val.1 z.property⟩
        _ = TauCeti.SmoothSimplex.toContinuousMap
              ((SSet.yonedaEquiv.symm x).app _ r.val.1) z :=
            (hmap_pt x r.val.1 z).symm
        _ = TauCeti.SmoothSimplex.toContinuousMap
              ((e.hom.app _ (e.inv.app _
                ((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y).app _
                  r.val))).1) z := by rw [hB, hC1]
        _ = (TauCeti.SmoothSimplex.toContinuousMap
              (e.inv.app _ ((SSet.yonedaEquiv.symm x ⊗ₘ
                SSet.yonedaEquiv.symm y).app _ r.val)) z).1 :=
            (hfst_pt _ z).symm
    · calc y.extension (TauCeti.simplexMapAmbient r.val.2 z)
          = y.toContinuousMap ⟨TauCeti.simplexMapAmbient r.val.2 z,
              TauCeti.mapsTo_simplexMapAmbient r.val.2 z.property⟩ :=
            TauCeti.SmoothSimplex.extension_coe y
              ⟨TauCeti.simplexMapAmbient r.val.2 z,
                TauCeti.mapsTo_simplexMapAmbient r.val.2 z.property⟩
        _ = TauCeti.SmoothSimplex.toContinuousMap
              ((SSet.yonedaEquiv.symm y).app _ r.val.2) z :=
            (hmap_pt y r.val.2 z).symm
        _ = TauCeti.SmoothSimplex.toContinuousMap
              ((e.hom.app _ (e.inv.app _
                ((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y).app _
                  r.val))).2) z := by rw [hB, hC2]
        _ = (TauCeti.SmoothSimplex.toContinuousMap
              (e.inv.app _ ((SSet.yonedaEquiv.symm x ⊗ₘ
                SSet.yonedaEquiv.symm y).app _ r.val)) z).2 :=
            (hsnd_pt _ z).symm
  have hterm : ∀ {i j : ℕ} (x : TauCeti.SmoothSimplex I M i)
      (y : TauCeti.SmoothSimplex I M j)
      (r : {y : ((Δ[i] : SSet.{0}) ⊗ Δ[j]) _⦋k + l⦌ //
          ∀ t, (y.1 t).val + (y.2 t).val = t.val}) (a b : ℂ),
      ((((Δ[i] : SSet.{0}) ⊗ Δ[j]).ιChainComplex
          (R := (ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) r.val) ≫
        (SSet.chainComplexMap (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).f (k + l) ≫
        (SSet.chainComplexMap e.inv ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
          ((SSet.chainComplexFunctor (ModuleCat ℂ)).map
            (λ_ (ModuleCat.of ℂ ℂ)).hom).app
            (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet).f (k + l) ≫
          TauCeti.integrationCochain (R := ℂ) om.val.val).hom (a ⊗ₜ[ℂ] b) =
        (a * b) • TauCeti.SmoothSimplex.integral
          (e.inv.app _ ((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y).app _
            r.val)) om.val.val := by
    intro i j x y r a b
    have hT : ((((Δ[i] : SSet.{0}) ⊗ Δ[j]).ιChainComplex
          (R := (ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) r.val) ≫
        (SSet.chainComplexMap (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)
          ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).f (k + l) ≫
        (SSet.chainComplexMap e.inv ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
          ((SSet.chainComplexFunctor (ModuleCat ℂ)).map
            (λ_ (ModuleCat.of ℂ ℂ)).hom).app
            (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet).f (k + l) ≫
          TauCeti.integrationCochain (R := ℂ) om.val.val) =
        (λ_ (ModuleCat.of ℂ ℂ)).hom ≫
          ((TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet.ιChainComplex
            (R := ModuleCat.of ℂ ℂ)
            (e.inv.app _ ((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y).app _
              r.val))) ≫
          TauCeti.integrationCochain (R := ℂ) om.val.val := by
      simp only [HomologicalComplex.comp_f, Category.assoc, SSet.ι_chainComplexMap_f_assoc,
        SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc]
    have hμ : (λ_ (ModuleCat.of ℂ ℂ)).hom.hom (a ⊗ₜ[ℂ] b) = a * b := by
      have h := ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := ModuleCat.of ℂ ℂ) a b
      simpa [smul_eq_mul] using h
    rw [hT]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, hμ]
    exact TauCeti.integrationCochain_ιChainComplex _ _ _
  have h1 : ∀ (x : (TauCeti.smoothSingularSubcomplex I M).toSSet _⦋k⦌)
      (y : (TauCeti.smoothSingularSubcomplex I M).toSSet _⦋l⦌),
      SSet.shuffleChain ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) k l (k + l) rfl ≫
          (SSet.chainComplexMap (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)
            ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).f (k + l) ≫
          (SSet.chainComplexMap e.inv ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            ((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              (λ_ (ModuleCat.of ℂ ℂ)).hom).app
              (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet).f (k + l) ≫
            TauCeti.integrationCochain (R := ℂ) om.val.val =
        (((TauCeti.smoothSingularSubcomplex I M).toSSet.ιChainComplex x ≫
            TauCeti.integrationCochain (R := ℂ) phi.val.val) ⊗ₘ
          ((TauCeti.smoothSingularSubcomplex I M).toSSet.ιChainComplex y ≫
            TauCeti.integrationCochain (R := ℂ) psi.val.val)) ≫
          (λ_ (ModuleCat.of ℂ ℂ)).hom := by
    intro x y
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    let : Fintype {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
        ∀ i, (y.1 i).val + (y.2 i).val = i.val} := Fintype.ofFinite _
    have hscalar' := hscalar x y
      (fun r => e.inv.app _ ((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y).app _
        r.val)) (fun r z => hσpath x y r z)
    dsimp only at hscalar'
    have hR : ((((TauCeti.smoothSingularSubcomplex I M).toSSet.ιChainComplex x ≫
            TauCeti.integrationCochain (R := ℂ) phi.val.val) ⊗ₘ
          ((TauCeti.smoothSingularSubcomplex I M).toSSet.ιChainComplex y ≫
            TauCeti.integrationCochain (R := ℂ) psi.val.val)) ≫
          (λ_ (ModuleCat.of ℂ ℂ)).hom).hom (a ⊗ₜ[ℂ] b) =
        (a * b) * (TauCeti.SmoothSimplex.integral x phi.val.val *
          TauCeti.SmoothSimplex.integral y psi.val.val) := by
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_tensorHom]
      rw [TensorProduct.map_tmul]
      have hμ' : ∀ p q : ℂ, (λ_ (ModuleCat.of ℂ ℂ)).hom.hom (p ⊗ₜ[ℂ] q) = p * q := by
        intro p q
        have h := ModuleCat.MonoidalCategory.leftUnitor_hom_apply (M := ModuleCat.of ℂ ℂ) p q
        simpa [smul_eq_mul] using h
      rw [hμ']
      simp only [LinearMap.comp_apply]
      rw [TauCeti.integrationCochain_ιChainComplex,
        TauCeti.integrationCochain_ιChainComplex]
      simp only [smul_eq_mul]
      ring
    have hL : (SSet.shuffleChain ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) k l (k + l) rfl ≫
          (SSet.chainComplexMap (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)
            ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).f (k + l) ≫
          (SSet.chainComplexMap e.inv ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            ((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              (λ_ (ModuleCat.of ℂ ℂ)).hom).app
              (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet).f (k + l) ≫
            TauCeti.integrationCochain (R := ℂ) om.val.val).hom (a ⊗ₜ[ℂ] b) =
        (a * b) * (TauCeti.SmoothSimplex.integral x phi.val.val *
          TauCeti.SmoothSimplex.integral y psi.val.val) := by
      calc (SSet.shuffleChain ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) k l (k + l) rfl ≫
              (SSet.chainComplexMap (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)
                ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).f (k + l) ≫
              (SSet.chainComplexMap e.inv ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
                ((SSet.chainComplexFunctor (ModuleCat ℂ)).map
                  (λ_ (ModuleCat.of ℂ ℂ)).hom).app
                  (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet).f (k + l) ≫
                TauCeti.integrationCochain (R := ℂ) om.val.val).hom (a ⊗ₜ[ℂ] b)
          = ∑ r : {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
                ∀ i, (y.1 i).val + (y.2 i).val = i.val},
              (a * b) * (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) +
                l * (l + 1) / 2) : ℂ) *
              TauCeti.SmoothSimplex.integral
                (e.inv.app _ ((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y).app _
                  r.val)) om.val.val) := by
            rw [shuffleChain_eq_signed_sum]
            simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, ModuleCat.hom_sum,
              LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply]
            exact Finset.sum_congr rfl fun r _ => by
              rw [hterm x y r a b]
              simp only [zsmul_eq_mul, smul_eq_mul]
              push_cast
              ring
        _ = (a * b) * ∑ r : {y : ((Δ[k] : SSet.{0}) ⊗ Δ[l]) _⦋k + l⦌ //
                ∀ i, (y.1 i).val + (y.2 i).val = i.val},
              (((-1 : ℤ) ^ ((∑ i, (r.val.2 i).val) +
                l * (l + 1) / 2) : ℂ) *
              TauCeti.SmoothSimplex.integral
                (e.inv.app _ ((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y).app _
                  r.val)) om.val.val) := by
            rw [Finset.mul_sum]
        _ = (a * b) * (TauCeti.SmoothSimplex.integral x phi.val.val *
              TauCeti.SmoothSimplex.integral y psi.val.val) := by
            rw [hscalar']
    rw [hL, hR]
  have h2 : ∀ (i j : ℕ) (h : i + j = k + l)
      (x : (TauCeti.smoothSingularSubcomplex I M).toSSet _⦋i⦌)
      (y : (TauCeti.smoothSingularSubcomplex I M).toSSet _⦋j⦌), i ≠ k →
      SSet.shuffleChain ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) i j (k + l) h ≫
          (SSet.chainComplexMap (SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y)
            ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ))).f (k + l) ≫
          (SSet.chainComplexMap e.inv ((ModuleCat.of ℂ ℂ) ⊗ (ModuleCat.of ℂ ℂ)) ≫
            ((SSet.chainComplexFunctor (ModuleCat ℂ)).map
              (λ_ (ModuleCat.of ℂ ℂ)).hom).app
              (TauCeti.smoothSingularSubcomplex (I.prod I) (M × M)).toSSet).f (k + l) ≫
            TauCeti.integrationCochain (R := ℂ) om.val.val = 0 := by
    intro i j h x y hik
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro a b
    have hzero : ∀ r : {y : ((Δ[i] : SSet.{0}) ⊗ Δ[j]) _⦋k + l⦌ //
          ∀ t, (y.1 t).val + (y.2 t).val = t.val},
        TauCeti.SmoothSimplex.integral
          (e.inv.app _ ((SSet.yonedaEquiv.symm x ⊗ₘ SSet.yonedaEquiv.symm y).app _
            r.val)) om.val.val = 0 :=
      fun r => integral_exteriorProduct_path_eq_zero I M k l i j h hik phi psi om homw x y
        r.val.1 r.val.2 _ (fun z => hσpath x y r z)
    rw [shuffleChain_eq_signed_sum h]
    simp only [Preadditive.sum_comp, Preadditive.zsmul_comp, ModuleCat.hom_sum,
      LinearMap.sum_apply, ModuleCat.hom_zsmul, LinearMap.smul_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro r _
    rw [hterm x y r a b, hzero r]
    simp
  exact shuffle_tensorCochain_of_simplex_pairs _ _ _ _ _ _ _ h1 h2

end HodgeAtoms
