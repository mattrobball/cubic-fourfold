module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.Hodge.Filtration
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SingularSheafComparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain

import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

namespace HodgeAtoms.TwistInvariance

/-- Changing the coefficients of raw singular cochains respects the constant-sheaf augmentation. -/
@[blueprint "betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.presheaf_coefficient_map"]
theorem exists_rationalToComplexSingularCochainPresheafMap
    (X : Over (Spec (CommRingCat.of ℂ))) :
    let T : TopCat.{0} := TopCat.of (ComplexPoint X)
    let F := (presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat)
      |>.mapHomologicalComplex (ComplexShape.up ℕ)
    ∃ a : singularCochainPresheafComplex ℚ T ⟶ singularCochainPresheafComplex ℂ T,
      (∀ (k : ℕ) (U : (Opens T)ᵒᵖ) (v : OpenCochains ℚ T U k)
        (σ : (TopCat.toSSet.obj ((Opens.toTopCat T).obj U.unop)).obj
          (.op (SimplexCategory.mk k))),
        let S := TopCat.toSSet.obj ((Opens.toTopCat T).obj U.unop)
        let w : OpenCochains ℂ T U k := (a.f k).app U v
        w ((SSet.ιChainComplex (R := ModuleCat.of ℂ ℂ) S σ).hom 1) =
          algebraMap ℚ ℂ (v ((SSet.ιChainComplex (R := ModuleCat.of ℚ ℚ) S σ).hom 1))) ∧
      constantsToSingularCochainComplexInt X ℚ ≫
        HomologicalComplex.extendMap (F.map a) ComplexShape.embeddingUpNat =
      fieldToComplexConstantSheafComplexInt ℚ X ≫ constantsToSingularCochainComplexInt X ℂ := by
  intro T F
  let A := algebraMap ℚ ℂ
  let R := (ModuleCat.restrictScalars.{0} A).mapHomologicalComplex (ComplexShape.up ℕ)
  let V (U : (Opens T)ᵒᵖ) := (Opens.toTopCat T).obj U.unop
  let B (K : Type) [CommRing K] := ModuleCat.of K K
  -- Transport the coefficient map to cochains with unlifted coefficients on each open.
  let c (U : (Opens T)ᵒᵖ) :
      (V U).singularCochainComplex (B ℚ) ℚ (B ℚ) ⟶
        R.obj ((V U).singularCochainComplex (B ℂ) ℂ (B ℂ)) :=
    (singularCochainULiftIso ℚ (V U)).1.inv ≫ (singularCoefficientChange A (V U)).1.1 ≫
      R.map (singularCochainULiftIso ℂ (V U)).1.hom
  let e (K : Type) [CommRing K] (U : (Opens T)ᵒᵖ) (k : ℕ) :
      ((V U).singularCochainComplex (B K) K (B K)).X k ≃+ OpenCochains K T U k :=
    ModuleCat.homAddEquiv
  let a₀ (k : ℕ) (U : (Opens T)ᵒᵖ) :
      (singularCochainPresheaf ℚ T k).obj U ⟶ (singularCochainPresheaf ℂ T k).obj U :=
    AddCommGrpCat.ofHom ((e ℂ U k).toAddMonoidHom.comp
      (((c U).f k).hom.toAddMonoidHom.comp (e ℚ U k).symm.toAddMonoidHom))
  have eval (k : ℕ) (U : (Opens T)ᵒᵖ) (v : OpenCochains ℚ T U k)
      (σ : (TopCat.toSSet.obj (V U)).obj (.op (SimplexCategory.mk k))) :
      let S := TopCat.toSSet.obj (V U)
      let w : OpenCochains ℂ T U k := a₀ k U v
      w ((SSet.ιChainComplex (R := B ℂ) S σ).hom 1) =
        A (v ((SSet.ιChainComplex (R := B ℚ) S σ).hom 1)) := by
    let E := (singularCochainULiftIso ℚ (V U)).1
    let v' := E.inv.f k (ModuleCat.ofHom v)
    have hv : E.hom.f k v' = ModuleCat.ofHom v := by
      have h := congrArg (fun f => f.f k) E.inv_hom_id
      exact ConcreteCategory.congr_hom h ((e ℚ U k).symm v)
    have hq := (singularCochainULiftIso ℚ (V U)).2 k v' σ
    change ((SSet.ιChainComplex (R := B ℚ) (TopCat.toSSet.obj (V U)) σ ≫
      E.hom.f k v').hom 1) = _ at hq
    rw [hv] at hq
    have hc := (singularCoefficientChange A (V U)).2.1 k v' σ
    have hℂ := (singularCochainULiftIso ℂ (V U)).2 k
      ((singularCoefficientChange A (V U)).1.1.f k v') σ
    exact hℂ.trans (hc.trans (congrArg A hq.symm))
  -- The lifted and unlifted pullbacks agree under the comparison on simplex generators.
  let BU (K : Type) [CommRing K] := ModuleCat.of K (ULift.{0} K)
  let E (K : Type) [CommRing K] (Y : TopCat.{0}) := (singularCochainULiftIso K Y).1
  let pullback (K : Type) [CommRing K] (M : ModuleCat.{0} K)
      {Y Z : TopCat.{0}} (g : Y ⟶ Z) :=
    TopCat.singularCochainComplexMap (R := M) (k := K) (M := M) g
  have hom_natural (K : Type) [CommRing K] {Y Z : TopCat.{0}} (g : Y ⟶ Z) :
      pullback K (BU K) g ≫ (E K Y).hom = (E K Z).hom ≫ pullback K (B K) g := by
    apply HomologicalComplex.hom_ext
    intro k
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    let s := TopCat.toSSet.map g
    change ((E K Y).hom.f k).hom ((SSet.chainComplexMap s (BU K)).f k ≫ v) =
      (SSet.chainComplexMap s (B K)).f k ≫ ((E K Z).hom.f k).hom v
    apply SSet.chainComplex_hom_ext
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have hY := (singularCochainULiftIso K Y).2 k
      ((SSet.chainComplexMap s (BU K)).f k ≫ v) σ
    have hZ := (singularCochainULiftIso K Z).2 k v (s.app _ σ)
    erw [SSet.ι_chainComplexMap_f_assoc] at hY ⊢
    exact hY.trans hZ.symm
  have inv_natural (K : Type) [CommRing K] {Y Z : TopCat.{0}} (g : Y ⟶ Z) :
      pullback K (B K) g ≫ (E K Y).inv = (E K Z).inv ≫ pullback K (BU K) g := by
    apply (cancel_mono (E K Y).hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [hom_natural K g, Iso.inv_hom_id_assoc]
  have c_natural {U W : (Opens T)ᵒᵖ} (i : U ⟶ W) :
      let g := (Opens.toTopCat T).map i.unop
      pullback ℚ (B ℚ) g ≫ c W = c U ≫ R.map (pullback ℂ (B ℂ) g) := by
    intro g
    simp only [c, Category.assoc, ← Functor.map_comp]
    change pullback ℚ (B ℚ) g ≫ (E ℚ (V W)).inv ≫
        (singularCoefficientChange A (V W)).1.1 ≫ R.map (E ℂ (V W)).hom =
      (E ℚ (V U)).inv ≫ (singularCoefficientChange A (V U)).1.1 ≫
        R.map ((E ℂ (V U)).hom ≫ pullback ℂ (B ℂ) g)
    rw [← hom_natural ℂ g, Functor.map_comp]
    have h : pullback ℚ (BU ℚ) g ≫ (singularCoefficientChange A (V W)).1.1 =
        (singularCoefficientChange A (V U)).1.1 ≫ R.map (pullback ℂ (BU ℂ) g) :=
      (singularCoefficientChange_naturality A g).1
    rw [← reassoc_of% h, ← reassoc_of% (inv_natural ℚ g)]
  let a : singularCochainPresheafComplex ℚ T ⟶ singularCochainPresheafComplex ℂ T :=
    { f := fun k =>
        { app := a₀ k
          naturality := by
            intro U W i
            apply ConcreteCategory.hom_ext
            intro v
            have h := congrArg (fun f => f.f k) (c_natural i)
            exact congrArg (e ℂ W k)
              (ConcreteCategory.congr_hom h ((e ℚ U k).symm v)) }
      comm' := by
        intro i j hij
        obtain rfl : i + 1 = j := hij
        rw [singularCochainPresheafComplex_d, singularCochainPresheafComplex_d]
        apply NatTrans.ext
        funext U
        apply ConcreteCategory.hom_ext
        intro v
        exact congrArg (e ℂ U (i + 1))
          (ConcreteCategory.congr_hom ((c U).comm i (i + 1)) ((e ℚ U i).symm v)) }
  refine ⟨a, eval, ?_⟩
  -- Check the augmentation in degree zero before applying sheafification.
  let G := presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat
  let coeff := (Functor.const (Opens T)ᵒᵖ).map
    (AddCommGrpCat.ofHom A.toAddMonoidHom)
  have hzero : constantsToSingularCochainZero ℚ T ≫ a.f 0 =
      coeff ≫ constantsToSingularCochainZero ℂ T := by
    apply NatTrans.ext
    funext U
    apply ConcreteCategory.hom_ext
    intro r
    let S := TopCat.toSSet.obj (V U)
    change a₀ 0 U (constantSingularZeroCochain ℚ T U r) =
      constantSingularZeroCochain ℂ T U (A r)
    have hconstant (K : Type) [CommRing K] (s : K)
        (σ : S.obj (.op (SimplexCategory.mk 0))) :
        constantSingularZeroCochain K T U s ((S.ιChainComplex (R := B K) σ).hom 1) = s := by
      have h := congrArg (fun f => f.hom 1)
        (ιChainComplex_comp_simplicialZeroAugmentation K S σ)
      change s * (simplicialZeroAugmentation K S).hom
        ((S.ιChainComplex (R := B K) σ).hom 1) = s
      rw [show (simplicialZeroAugmentation K S).hom
        ((S.ιChainComplex (R := B K) σ).hom 1) = 1 from h, mul_one]
    apply (e ℂ U 0).symm.injective
    apply SSet.chainComplex_hom_ext (X := S) (R := B ℂ)
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact (eval 0 U _ σ).trans
      ((congrArg A (hconstant ℚ r σ)).trans (hconstant ℂ (A r) σ).symm)
  let single := CochainComplex.single₀ (TopCat.Sheaf AddCommGrpCat T)
  have hsheaf :
      constantsToSingularCochainSheafComplex ℚ T ≫ F.map a =
        single.map (fieldToComplexConstantSheaf ℚ X) ≫
          constantsToSingularCochainSheafComplex ℂ T := by
    apply (CochainComplex.fromSingle₀Equiv _ _).injective
    apply Subtype.ext
    simp only [CochainComplex.fromSingle₀Equiv_apply_coe,
      constantsToSingularCochainSheafComplex]
    change G.map (constantsToSingularCochainZero ℚ T) ≫ G.map (a.f 0) =
      G.map coeff ≫ G.map (constantsToSingularCochainZero ℂ T)
    exact (G.map_comp _ _).symm.trans ((congrArg G.map hzero).trans (G.map_comp _ _))
  change HomologicalComplex.extendMap (constantsToSingularCochainSheafComplex ℚ T)
      ComplexShape.embeddingUpNat ≫
      HomologicalComplex.extendMap (F.map a) ComplexShape.embeddingUpNat =
    HomologicalComplex.extendMap (single.map (fieldToComplexConstantSheaf ℚ X))
      ComplexShape.embeddingUpNat ≫
      HomologicalComplex.extendMap (constantsToSingularCochainSheafComplex ℂ T)
        ComplexShape.embeddingUpNat
  let extend := fun f : (single.obj (TopCat.Sheaf.const T (AddCommGrpCat.of ℚ))) ⟶
      singularCochainSheafComplex ℂ T =>
    HomologicalComplex.extendMap f ComplexShape.embeddingUpNat
  exact (HomologicalComplex.extendMap_comp _ _ ComplexShape.embeddingUpNat).symm.trans
    ((congrArg extend hsheaf).trans
      (HomologicalComplex.extendMap_comp _ _ ComplexShape.embeddingUpNat))

end HodgeAtoms.TwistInvariance

end
