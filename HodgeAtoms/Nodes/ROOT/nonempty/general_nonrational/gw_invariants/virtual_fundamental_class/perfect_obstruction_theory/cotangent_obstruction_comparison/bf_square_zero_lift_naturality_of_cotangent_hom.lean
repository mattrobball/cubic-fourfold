module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleHomRestriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_upper_truncation

public noncomputable section

namespace HodgeAtoms

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1

universe u

set_option hygiene false in
set_option quotPrecheck false in
local notation "Modules" X:max =>
  SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

set_option hygiene false in
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T)

/-- The formal step for the cotangent models: naturality of the comparison `cL` and its compatibility
with the models give the equation for a morphism `f` composed with the models. -/
private theorem model_comparison_formal {V W : Type*} [Category V] [Category W] (P : W ⥤ V)
    {E L K : W} {E' L' K' M : V} (cE : E' ⟶ P.obj E) (f : E ⟶ L) (cL : L' ⟶ P.obj L) (f' : E' ⟶ L')
    (hn : f' ≫ cL = cE ≫ P.map f) (d : L ⟶ K) (e : P.obj K ⟶ K') (d' : L' ⟶ K')
    (hd : cL ≫ P.map d ≫ e = d') (z : K' ⟶ M) :
    cE ≫ P.map (f ≫ d) ≫ e ≫ z = f' ≫ d' ≫ z := by
  rw [← hd, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hn]

set_option backward.isDefEq.respectTransparency false in
/-- Any morphism `φ : E ⟶ A.cotangentObject hX hS` in the derived category of étale modules on a
Deligne–Mumford stack `X` over an algebraic stack `S` (where `p : X ⟶ S` has separated unramified
relative diagonal) satisfies Behrend–Fantechi square-zero lift naturality. -/
@[blueprint "bf_square_zero_lift_naturality_of_cotangent_hom"]
theorem bfSquareZeroLiftNaturality_of_cotangentHom
    {X S : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    [HasDerivedCategory.{u + 1} (Modules X)]
    {E : DerivedCategory (Modules X)} (φ : E ⟶ A.cotangentObject hX hS) :
    bfSquareZeroLiftNaturality hX hS p hp A φ := by
  rw [bfSquareZeroLiftNaturality_def]
  intro T T' U U' _instT _instT' _instU _instU' i j hi hj a b w g h' γ gu hu γu
    Ci Cj Bi Bj Ai Aj _instYi _instYj _instT2 _instU2
  have hDi :=
    dmRelativeSelfProduct_isDeligneMumford
      (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp h').1
      (algebraicSpace_isDeligneMumford
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T'))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p h')
  have hDj :=
    dmRelativeSelfProduct_isDeligneMumford
      (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp hu).1
      (algebraicSpace_isDeligneMumford
        (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U'))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p hu)
  obtain ⟨eK, hmodel, hobsK, hdiffK⟩ := squareZeroBaseChangedNaturality_of_isDeligneMumford
    hX hS hi hj w p hp g h' γ A Ci Cj Bi Bj hDi hDj Ai Aj
  -- `eK` is compatible with the two chosen cotangent models, and the composition comparison of the
  -- pullback functors is natural in `φ`.
  have hC : ((dmDerivedPullbackCompIso g (schemeStackMap a) hX (SchemeDM T)
        (SchemeDM U)).symm.app E).inv ≫
        (Sheaf.ringedToposTotalLeftPullback _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap a) (SchemeDM T) (SchemeDM U))).map
          ((dmStackDerivedPullback g hX (SchemeDM T)).map φ ≫
            (bfSquareZeroCotangentModel hX hS i p hp g h' γ A Ci).choose.hom) ≫
        eK.hom ≫
        (squareZeroBaseChangedCotangent hX.isAlgebraicStack hS j p hp gu hu γu A Cj).2 =
      (dmStackDerivedPullback gu hX (SchemeDM U)).map φ ≫
        (bfSquareZeroCotangentModel hX hS j p hp gu hu γu A Cj).choose.hom ≫
        (squareZeroBaseChangedCotangent hX.isAlgebraicStack hS j p hp gu hu γu A Cj).2 := by
    exact model_comparison_formal
      (dmStackDerivedPullback (schemeStackMap a) (SchemeDM T) (SchemeDM U)) _
      ((dmStackDerivedPullback g hX (SchemeDM T)).map φ) _ _
      ((dmDerivedPullbackCompIso g (schemeStackMap a) hX (SchemeDM T) (SchemeDM U)).hom.naturality φ)
      _ _ _ hmodel _
  refine ⟨?_, ?_⟩
  · -- Obstruction: restrict the pulled-back obstruction, which factors as
    -- the chosen model iso followed by `ωi ≫ si`, and use `hobsK`.
    simp only [bfSquareZeroPulledClasses_def]
    show squareZeroEtaleHomRestriction hi hj w
        ((dmDerivedPullbackCompIso g (schemeStackMap a) hX (SchemeDM T) (SchemeDM U)).symm.app E)
        (-1)
        (((dmStackDerivedPullback g hX (SchemeDM T)).map φ ≫
          (bfSquareZeroCotangentModel hX hS i p hp g h' γ A Ci).choose.hom) ≫
          squareZeroBaseChangedObstruction hX.isAlgebraicStack hS i hi p hp g h' γ A Ci Bi ≫
          ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app
            (cotangentKernelInQuotientRing.{u + 1}
              ((inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
                (SchemeDM T)).structureMap))) =
      ((dmStackDerivedPullback gu hX (SchemeDM U)).map φ ≫
        (bfSquareZeroCotangentModel hX hS j p hp gu hu γu A Cj).choose.hom) ≫
        squareZeroBaseChangedObstruction hX.isAlgebraicStack hS j hj p hp gu hu γu A Cj Bj ≫
        ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app
          (cotangentKernelInQuotientRing.{u + 1}
            ((inducedEtaleRingedToposMorphism (schemeStackMap j) (SchemeDM U')
              (SchemeDM U)).structureMap))
    rw [squareZeroEtaleHomRestriction_eq, CategoryTheory.Functor.map_comp]
    have key : (Sheaf.ringedToposTotalLeftPullback _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap a) (SchemeDM T) (SchemeDM U))).map
          (squareZeroBaseChangedObstruction hX.isAlgebraicStack hS i hi p hp g h' γ A Ci Bi ≫
            ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app
              (cotangentKernelInQuotientRing.{u + 1}
                ((inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
                  (SchemeDM T)).structureMap))) ≫
          ringedToposSinglePullbackComparison
            (inducedEtaleRingedToposMorphism (schemeStackMap a) (SchemeDM T) (SchemeDM U))
            (-1)
            (cotangentKernelInQuotientRing.{u + 1}
              ((inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
                (SchemeDM T)).structureMap)) ≫
          (DerivedCategory.singleFunctor _ (-1)).map
            (squareZeroEtaleCoefficientMap hi hj w) =
        eK.hom ≫
          squareZeroBaseChangedObstruction hX.isAlgebraicStack hS j hj p hp gu hu γu A Cj Bj ≫
          ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app
            (cotangentKernelInQuotientRing.{u + 1}
              ((inducedEtaleRingedToposMorphism (schemeStackMap j) (SchemeDM U')
                (SchemeDM U)).structureMap)) := by
      have h := hobsK
      rw [squareZeroEtaleHomRestriction_eq] at h
      have h2 := congrArg (fun z => eK.hom ≫ z) h
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h2
      simp only [Category.assoc] at h2
      exact h2
    simp only [Category.assoc]
    rw [key]
    obtain ⟨u, hu⟩ : ∃ u, (squareZeroBaseChangedCotangent hX.isAlgebraicStack hS j p hp gu hu γu A Cj).2 ≫ u =
        squareZeroBaseChangedObstruction hX.isAlgebraicStack hS j hj p hp gu hu γu A Cj Bj :=
      ⟨_, rfl⟩
    have hC2 := congrArg (fun z => z ≫ u ≫
      ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app
        (cotangentKernelInQuotientRing.{u + 1}
          ((inducedEtaleRingedToposMorphism (schemeStackMap j) (SchemeDM U')
            (SchemeDM U)).structureMap))) hC
    rw [← hu]
    simp only [Category.assoc] at hC2 ⊢
    exact hC2
  · -- Differences: restrict the pulled-back difference and use `hdiffK`;
    -- the difference at `j` factors through `Kj.2`, where `hC` applies.
    intro x y
    have htop := squareZeroBaseChangedCotangent_top hX.isAlgebraicStack hS j p hp gu hu γu A Cj
    have hKj : (squareZeroBaseChangedCotangent hX.isAlgebraicStack hS j p hp gu hu γu A Cj).1.IsLE 0 :=
      htop.1
    haveI : IsIso ((DerivedCategory.homologyFunctor _ 0).map
        (squareZeroBaseChangedCotangent hX.isAlgebraicStack hS j p hp gu hu γu A Cj).2) :=
      htop.2
    haveI : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
        (ringCatSheaf (structureSheafCommRing
          (ofAlgSpace (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U)).toSchPseudofunctor))) :=
      _instU2
    set Gj := ((dmStackDerivedPullback (squareZeroBaseChangedPoint j p gu hu γu).1
        (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp hu).1 (SchemeDM U)).obj
        (dmEtaleCotangentComplex (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p hu)
          (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp hu).1
          (SchemeDM U'))) with hGjdef
    have hcot : (dmEtaleCotangentComplex (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p hu)
        (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp hu).1
        (SchemeDM U')).IsLE 0 :=
      dmEtaleCotangentComplex_isLE _ _ _
    have hGj : Gj.IsLE 0 := by
      rw [hGjdef]
      let φ := inducedEtaleRingedToposMorphism (squareZeroBaseChangedPoint j p gu hu γu).1
        (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp hu).1 (SchemeDM U)
      let adjg := (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction.{u + 1} _ _ φ).derivedAdj
      apply (DerivedCategory.TStructure.t.isLE_iff_orthogonal 0 1 (by decide) _).2
      intro N f₀ hN
      letI : N.IsGE 1 := hN
      have hGN : ((unboundedTotalDirectImage φ).obj N).IsGE 1 :=
        isGE_unboundedTotalDirectImage_obj φ N 1
      have hzero : (adjg.homEquiv _ N) f₀ = 0 :=
        DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ 0 1 (by decide) hcot hGN
      exact (adjg.homEquiv _ N).injective
        (hzero.trans
          (DerivedCategory.TStructure.t.zero_of_isLE_of_isGE _ 0 1 (by decide) hcot hGN).symm)
    set ww := homologyToSingleAddEquiv
      (squareZeroBaseChangedCotangent hX.isAlgebraicStack hS j p hp gu hu γu A Cj).1 0 hKj
      (cotangentKernelInQuotientRing.{u + 1}
        ((inducedEtaleRingedToposMorphism (schemeStackMap j) (SchemeDM U')
          (SchemeDM U)).structureMap))
      (squareZeroBaseChangedDifference hX.isAlgebraicStack hS j hj p hp gu hu γu hDj Aj Bj A Cj
        (squareZeroLiftClassesPullback w p g h' γ x) (squareZeroLiftClassesPullback w p g h' γ y))
      with hww
    have hfact : (squareZeroBaseChangedCotangent hX.isAlgebraicStack hS j p hp gu hu γu A Cj).2 ≫ (homologyToSingleAddEquiv Gj
      0 hGj (cotangentKernelInQuotientRing.{u + 1}
        ((inducedEtaleRingedToposMorphism (schemeStackMap j) (SchemeDM U')
          (SchemeDM U)).structureMap))).symm
      ((CategoryTheory.inv ((DerivedCategory.homologyFunctor _ 0).map
        (squareZeroBaseChangedCotangent hX.isAlgebraicStack hS j p hp gu hu γu A Cj).2)) ≫ ww) =
        squareZeroBaseChangedDifference hX.isAlgebraicStack hS j hj p hp gu hu γu hDj Aj Bj A Cj
          (squareZeroLiftClassesPullback w p g h' γ x) (squareZeroLiftClassesPullback w p g h' γ y) := by
      apply EquivLike.injective (homologyToSingleAddEquiv
        (squareZeroBaseChangedCotangent hX.isAlgebraicStack hS j p hp gu hu γu A Cj).1 0 hKj
        (cotangentKernelInQuotientRing.{u + 1}
          ((inducedEtaleRingedToposMorphism (schemeStackMap j) (SchemeDM U')
            (SchemeDM U)).structureMap)))
      rw [← hww, homologyToSingleAddEquiv_comp (hK := hGj) (hK' := hKj), AddEquiv.apply_symm_apply]
      simp only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
    simp only [bfSquareZeroPulledClasses_def]
    show squareZeroEtaleHomRestriction hi hj w
        ((dmDerivedPullbackCompIso g (schemeStackMap a) hX (SchemeDM T) (SchemeDM U)).symm.app E)
        0
        (((dmStackDerivedPullback g hX (SchemeDM T)).map φ ≫
          (bfSquareZeroCotangentModel hX hS i p hp g h' γ A Ci).choose.hom) ≫
          squareZeroBaseChangedDifference hX.isAlgebraicStack hS i hi p hp g h' γ hDi Ai Bi A Ci x y) =
      ((dmStackDerivedPullback gu hX (SchemeDM U)).map φ ≫
        (bfSquareZeroCotangentModel hX hS j p hp gu hu γu A Cj).choose.hom) ≫
        squareZeroBaseChangedDifference hX.isAlgebraicStack hS j hj p hp gu hu γu hDj Aj Bj A Cj
          (squareZeroLiftClassesPullback w p g h' γ x) (squareZeroLiftClassesPullback w p g h' γ y)
    rw [squareZeroEtaleHomRestriction_eq, CategoryTheory.Functor.map_comp]
    have key0 : (Sheaf.ringedToposTotalLeftPullback _ _
          (inducedEtaleRingedToposMorphism (schemeStackMap a) (SchemeDM T) (SchemeDM U))).map
          (squareZeroBaseChangedDifference hX.isAlgebraicStack hS i hi p hp g h' γ hDi Ai Bi A Ci x y) ≫
          ringedToposSinglePullbackComparison
            (inducedEtaleRingedToposMorphism (schemeStackMap a) (SchemeDM T) (SchemeDM U))
            0
            (cotangentKernelInQuotientRing.{u + 1}
              ((inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T')
                (SchemeDM T)).structureMap)) ≫
          (DerivedCategory.singleFunctor _ 0).map
            (squareZeroEtaleCoefficientMap hi hj w) =
        eK.hom ≫
          squareZeroBaseChangedDifference hX.isAlgebraicStack hS j hj p hp gu hu γu hDj Aj Bj A Cj
            (squareZeroLiftClassesPullback w p g h' γ x) (squareZeroLiftClassesPullback w p g h' γ y) := by
      have h := hdiffK x y
      rw [squareZeroEtaleHomRestriction_eq] at h
      have h2 := congrArg (fun z => eK.hom ≫ z) h
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at h2
      simp only [Category.assoc] at h2
      exact h2
    simp only [Category.assoc]
    rw [key0, ← hfact]
    have hC2 := congrArg (fun z => z ≫ (homologyToSingleAddEquiv Gj
      0 hGj (cotangentKernelInQuotientRing.{u + 1}
        ((inducedEtaleRingedToposMorphism (schemeStackMap j) (SchemeDM U')
          (SchemeDM U)).structureMap))).symm
      ((CategoryTheory.inv ((DerivedCategory.homologyFunctor _ 0).map
        (squareZeroBaseChangedCotangent hX.isAlgebraicStack hS j p hp gu hu γu A Cj).2)) ≫ ww)) hC
    simp only [Category.assoc] at hC2 ⊢
    exact hC2

end HodgeAtoms
