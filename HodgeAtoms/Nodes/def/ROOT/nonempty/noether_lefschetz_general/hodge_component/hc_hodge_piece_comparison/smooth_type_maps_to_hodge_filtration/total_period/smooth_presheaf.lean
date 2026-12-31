module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.SmoothSingular.Basic
public import TauCeti.Geometry.Manifold.SmoothSingular.ChainMap
public import TauCeti.Geometry.Manifold.DifferentialForm.Opens
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Sheaf.Cochain
public import HodgeConjecture.Mathlib.AlgebraicTopology.SimplicialSet.ChainComplexSplit
public import HodgeConjecture.Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Topology.Sheaves.Flasque

public section

open CategoryTheory Limits TopologicalSpace
open scoped Manifold ContDiff Simplicial

namespace HodgeAtoms

variable {d : ℕ} {Y : Type} [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y]

/-- Smooth singular chains on an open subset, as a functor on opens. -/
noncomputable abbrev smoothOpenChainComplexFunctor :
    Opens Y ⥤ ChainComplex (ModuleCat.{0} ℂ) ℕ where
  obj U := (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) U : SSet).chainComplex
    (ModuleCat.of ℂ ℂ)
  map {U V} i := SSet.chainComplexMap
    (TauCeti.smoothSingularSubcomplexMap (Opens.inclusion i.le)
      (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) i.le)) (ModuleCat.of ℂ ℂ)
  map_id U := by
    change SSet.chainComplexMap
      (TauCeti.smoothSingularSubcomplexMap id _) (ModuleCat.of ℂ ℂ) = _
    rw [TauCeti.smoothSingularSubcomplexMap_id]
    simp [SSet.chainComplexMap]
  map_comp {U V W} i j := by
    rw [← Functor.map_comp]
    show ((SSet.chainComplexFunctor (ModuleCat ℂ)).obj (ModuleCat.of ℂ ℂ)).map
        (TauCeti.smoothSingularSubcomplexMap (Opens.inclusion (le_trans i.le j.le))
          (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (le_trans i.le j.le))) = _
    have hfun : Opens.inclusion (le_trans i.le j.le) =
        Opens.inclusion j.le ∘ Opens.inclusion i.le := by
      funext x
      exact rfl
    simp only [hfun]
    exact congrArg _ (TauCeti.smoothSingularSubcomplexMap_comp _ _)

/-- Smooth singular chains on an open subset in degree `n`. -/
noncomputable abbrev smoothOpenChains (U : (Opens Y)ᵒᵖ) (n : ℕ) :=
  ((smoothOpenChainComplexFunctor (d := d)).obj U.unop).X n

/-- Smooth singular cochains on an open subset in degree `n`. -/
abbrev smoothOpenCochains (U : (Opens Y)ᵒᵖ) (n : ℕ) :=
  Module.Dual ℂ (smoothOpenChains (d := d) U n)

/-- The presheaf of smooth singular cochains in degree `n`. -/
noncomputable abbrev smoothCochainPresheaf (n : ℕ) :
    TopCat.Presheaf AddCommGrpCat (TopCat.of Y) where
  obj U := AddCommGrpCat.of (smoothOpenCochains (d := d) U n)
  map {U V} i := AddCommGrpCat.ofHom <|
    (((smoothOpenChainComplexFunctor (d := d)).map i.unop).f n).hom.dualMap.toAddMonoidHom
  map_id U := by
    change AddCommGrpCat.ofHom
        (((((smoothOpenChainComplexFunctor (d := d)).map (𝟙 U.unop)).f n).hom.dualMap)
          |>.toAddMonoidHom) = _
    rw [(smoothOpenChainComplexFunctor (d := d)).map_id]
    rfl
  map_comp {U V W} i j := by
    rw [show (i ≫ j).unop = j.unop ≫ i.unop by rfl,
      (smoothOpenChainComplexFunctor (d := d)).map_comp]
    rfl

/-- The smooth singular coboundary on an open subset. -/
noncomputable abbrev smoothCochainCoboundary (n : ℕ) :
    smoothCochainPresheaf (d := d) (Y := Y) n ⟶
      smoothCochainPresheaf (d := d) (Y := Y) (n + 1) where
  app U := AddCommGrpCat.ofHom <|
    ((((smoothOpenChainComplexFunctor (d := d)).obj U.unop).d (n + 1) n).hom.dualMap).toAddMonoidHom
  naturality {U V} i := by
    ext φ c
    change smoothOpenCochains (d := d) U n at φ
    exact congrArg φ (ConcreteCategory.congr_hom
      (((smoothOpenChainComplexFunctor (d := d)).map i.unop).comm (n + 1) n) c).symm

lemma smoothCochainCoboundary_comp (n : ℕ) :
    smoothCochainCoboundary (d := d) (Y := Y) n ≫
      smoothCochainCoboundary (d := d) (Y := Y) (n + 1) = 0 := by
  apply NatTrans.ext
  funext U
  ext φ c
  change smoothOpenCochains (d := d) U n at φ
  let K := (smoothOpenChainComplexFunctor (d := d)).obj U.unop
  have h := K.d_comp_d (n + 2) (n + 1) n
  calc
    _ = φ (ModuleCat.Hom.hom
        (K.d (n + 2) (n + 1) ≫ K.d (n + 1) n) c) := rfl
    _ = φ (ModuleCat.Hom.hom (0 : K.X (n + 2) ⟶ K.X n) c) :=
      congrArg (fun f ↦ φ (ModuleCat.Hom.hom f c)) h
    _ = φ 0 := rfl
    _ = 0 := φ.map_zero

/-- The nonnegative complex of presheaves of smooth singular cochains. Abbreviation so the
differential equation is directly applicable. -/
noncomputable abbrev smoothCochainPresheafComplex :
    CochainComplex (TopCat.Presheaf AddCommGrpCat (TopCat.of Y)) ℕ :=
  CochainComplex.of
    (smoothCochainPresheaf (d := d) (Y := Y))
    (smoothCochainCoboundary (d := d) (Y := Y))
    (smoothCochainCoboundary_comp (d := d) (Y := Y))

@[simp]
lemma smoothCochainPresheafComplex_d (n : ℕ) :
    (smoothCochainPresheafComplex (d := d) (Y := Y)).d n (n + 1) =
      smoothCochainCoboundary (d := d) (Y := Y) n :=
  CochainComplex.of_d _ _ _

@[reassoc (attr := simp)]
lemma ιChainComplex_comp_smoothSimplicialZeroAugmentation (S : SSet)
    (σ : S.obj (.op ⟨0⟩)) :
    S.ιChainComplex σ ≫
      AlgebraicTopology.Singular.simplicialZeroAugmentation ℂ S = 𝟙 _ :=
  AlgebraicTopology.Singular.ιChainComplex_comp_simplicialZeroAugmentation ℂ S σ

lemma smoothSimplicialBoundary_comp_zeroAugmentation (S : SSet) :
    (S.chainComplex (ModuleCat.of ℂ ℂ)).d 1 0 ≫
      AlgebraicTopology.Singular.simplicialZeroAugmentation ℂ S = 0 := by
  apply SSet.chainComplex_hom_ext
  intro σ
  rw [← Category.assoc, SSet.ιChainComplex_d, Preadditive.sum_comp]
  simp

/-- The zero-chain augmentation on an open subset: the simplicial augmentation of the
open's smooth singular subcomplex. -/
noncomputable def smoothOpenZeroAugmentation (U : (Opens Y)ᵒᵖ) :
    smoothOpenChains (d := d) U 0 ⟶ ModuleCat.of ℂ ℂ :=
  AlgebraicTopology.Singular.simplicialZeroAugmentation ℂ
    (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) U.unop : SSet)

/-- The augmentation on an open subset is the simplicial augmentation of its smooth
singular subcomplex. -/
lemma smoothOpenZeroAugmentation_eq (U : (Opens Y)ᵒᵖ) :
    smoothOpenZeroAugmentation (d := d) U =
      AlgebraicTopology.Singular.simplicialZeroAugmentation ℂ
        (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) U.unop : SSet) := by
  rw [smoothOpenZeroAugmentation.eq_def]

/-- Restriction of opens commutes with the smooth zero-chain augmentation. -/
lemma smoothOpenZeroAugmentation_naturality {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V) :
    ((smoothOpenChainComplexFunctor (d := d)).map i.unop).f 0 ≫
      smoothOpenZeroAugmentation (d := d) U = smoothOpenZeroAugmentation (d := d) V :=
  AlgebraicTopology.Singular.simplicialZeroAugmentation_naturality ℂ
    (TauCeti.smoothSingularSubcomplexMap (Opens.inclusion i.unop.le)
      (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) i.unop.le))

lemma smoothOpenZeroAugmentation_comp_subcomplexMap {Y' : Type} [TopologicalSpace Y']
    [ChartedSpace (Fin d → ℂ) Y'] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y']
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y'] {U : Opens Y} {V : Opens Y'} (f : U → V)
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ f) :
    (SSet.chainComplexMap (TauCeti.smoothSingularSubcomplexMap f hf)
      (ModuleCat.of ℂ ℂ)).f 0 ≫ smoothOpenZeroAugmentation (d := d) (Y := Y') (.op V) =
    smoothOpenZeroAugmentation (d := d) (.op U) :=
  AlgebraicTopology.Singular.simplicialZeroAugmentation_naturality ℂ _

lemma smoothBoundary_comp_zeroAugmentation (U : (Opens Y)ᵒᵖ) :
    ((smoothOpenChainComplexFunctor (d := d)).obj U.unop).d 1 0 ≫
      smoothOpenZeroAugmentation (d := d) U = 0 :=
  smoothSimplicialBoundary_comp_zeroAugmentation
    (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) U.unop : SSet)

/-- A scalar as a constant smooth zero-cochain on an open subset. -/
noncomputable def constantSmoothZeroCochain (U : (Opens Y)ᵒᵖ) :
    ℂ →+ smoothOpenCochains (d := d) U 0 where
  toFun r := r • (smoothOpenZeroAugmentation (d := d) U).hom
  map_zero' := LinearMap.ext fun c ↦ by simp
  map_add' r s := LinearMap.ext fun c ↦ by simp [add_smul]

/-- The presheaf augmentation from constant zero-cochains to smooth zero-cochains. -/
noncomputable def constantsToSmoothCochainZero :
    𝓒ᵖ(TopCat.of Y; ℂ) ⟶ smoothCochainPresheaf (d := d) (Y := Y) 0 where
  app U := AddCommGrpCat.ofHom (constantSmoothZeroCochain (d := d) U)
  naturality {U V} i := by
    ext r c
    change ℂ at r
    dsimp [TopCat.Presheaf.const, constantSmoothZeroCochain, smoothCochainPresheaf]
    exact congrArg (r * ·) <| congrArg (fun f ↦ f.hom c) <|
      (smoothOpenZeroAugmentation_naturality (d := d) i).symm

lemma constantSmoothZeroCochain_apply (U : (Opens Y)ᵒᵖ) (r : ℂ) :
    constantSmoothZeroCochain (d := d) U r =
      r • (smoothOpenZeroAugmentation (d := d) U).hom := by
  ext c
  simp [constantSmoothZeroCochain]

lemma constantsToSmoothCochainZero_app_apply (U : (Opens Y)ᵒᵖ) (r : ℂ) :
    (constantsToSmoothCochainZero (d := d) (Y := Y)).app U r =
      constantSmoothZeroCochain (d := d) U r := by
  simp [constantsToSmoothCochainZero]

lemma constantsToSmoothCochainZero_comp_coboundary :
    constantsToSmoothCochainZero (d := d) (Y := Y) ≫
      smoothCochainCoboundary (d := d) (Y := Y) 0 = 0 := by
  apply NatTrans.ext
  funext U
  ext r c
  change ℂ at r
  change r * (smoothOpenZeroAugmentation (d := d) U).hom
      ((((smoothOpenChainComplexFunctor (d := d)).obj U.unop).d 1 0).hom c) = 0
  have hc : (smoothOpenZeroAugmentation (d := d) U).hom
      ((((smoothOpenChainComplexFunctor (d := d)).obj U.unop).d 1 0).hom c) = 0 := by
    calc
      _ = ModuleCat.Hom.hom
          (((smoothOpenChainComplexFunctor (d := d)).obj U.unop).d 1 0 ≫
            smoothOpenZeroAugmentation (d := d) U) c := rfl
      _ = ModuleCat.Hom.hom
          (0 : smoothOpenChains (d := d) U 1 ⟶ ModuleCat.of ℂ ℂ) c :=
        congrArg (fun f ↦ f.hom c) (smoothBoundary_comp_zeroAugmentation (d := d) U)
      _ = 0 := rfl
  rw [hc, mul_zero]

/-- Restriction of continuous singular cochains to smooth singular cochains, degreewise:
the dual of the smooth-subcomplex inclusion on chains. -/
noncomputable def continuousToSmoothCochainPresheafMap (n : ℕ) :
    AlgebraicTopology.Singular.singularCochainPresheaf ℂ (TopCat.of Y) n ⟶
      smoothCochainPresheaf (d := d) (Y := Y) n where
  app U := AddCommGrpCat.ofHom <|
    (((SSet.chainComplexMap
      (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) U.unop).ι
        (ModuleCat.of ℂ ℂ)).f n).hom.dualMap).toAddMonoidHom
  naturality {U V} i := by
    ext φ c
    change AlgebraicTopology.Singular.OpenCochains ℂ (TopCat.of Y) U n at φ
    simp only [AlgebraicTopology.Singular.singularCochainPresheaf,
      AlgebraicTopology.Singular.openSingularChainComplexFunctor, Functor.comp_map,
      AlgebraicTopology.singularChainComplexFunctor, SSet.chainComplexMap,
      NatTrans.comp_app, AddCommGrpCat.comp_apply, LinearMap.dualMap_apply]
    exact congrArg φ (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom
      (TauCeti.chainComplexMap_smoothSingularSubcomplexMap_ι
        (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) i.unop.le) (ModuleCat.of ℂ ℂ)) n) c).symm

/-- Restriction from continuous to smooth singular cochains, as a cochain map: the
degreewise restrictions packaged as a cochain map. -/
noncomputable def continuousToSmoothCochainPresheafComplexMap :
    AlgebraicTopology.Singular.singularCochainPresheafComplex ℂ (TopCat.of Y) ⟶
      smoothCochainPresheafComplex (d := d) (Y := Y) where
  f n := continuousToSmoothCochainPresheafMap (d := d) (Y := Y) n
  comm' i j hij := by
    obtain rfl := hij
    ext U φ c
    change AlgebraicTopology.Singular.OpenCochains ℂ (TopCat.of Y) U i at φ
    simp only [smoothCochainCoboundary, CochainComplex.of_d,
      smoothCochainPresheafComplex_d,
      AlgebraicTopology.Singular.singularCochainPresheafComplex_d,
      NatTrans.comp_app, AddCommGrpCat.comp_apply, LinearMap.dualMap_apply]
    exact congrArg φ (congrArg (fun g => ModuleCat.Hom.hom g c)
      ((SSet.chainComplexMap
        (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) U.unop).ι
          (ModuleCat.of ℂ ℂ)).comm (i + 1) i)).symm

/-- Component formula for the restriction of continuous singular cochains to smooth singular
cochains. -/
theorem continuousToSmoothCochainPresheafMap_app (n : ℕ) (U : (Opens Y)ᵒᵖ)
    (φ : AlgebraicTopology.Singular.OpenCochains ℂ (TopCat.of Y) U n) :
    (continuousToSmoothCochainPresheafMap (d := d) (Y := Y) n).app U φ =
      (((SSet.chainComplexMap
        (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) U.unop).ι
          (ModuleCat.of ℂ ℂ)).f n).hom.dualMap) φ := by
  rw [continuousToSmoothCochainPresheafMap.eq_def]
  rfl

/-- Components of the cochain map restricting continuous singular cochains to smooth singular
cochains. -/
theorem continuousToSmoothCochainPresheafComplexMap_f (n : ℕ) :
    (continuousToSmoothCochainPresheafComplexMap (d := d) (Y := Y)).f n =
      continuousToSmoothCochainPresheafMap (d := d) (Y := Y) n := by
  rw [continuousToSmoothCochainPresheafComplexMap.eq_def]

/-- Smooth singular `n`-simplices in an open subset. -/
abbrev smoothOpenSimplex (U : (Opens Y)ᵒᵖ) (n : ℕ) :=
  ((TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) U.unop : SSet).obj
    (Opposite.op (SimplexCategory.mk n)))

/-- The smooth singular chain consisting of one simplex with coefficient one. -/
noncomputable abbrev smoothSingularChainOfSimplex (U : (Opens Y)ᵒᵖ) (n : ℕ)
    (s : smoothOpenSimplex (d := d) U n) : smoothOpenChains (d := d) U n :=
  (Limits.Sigma.ι (fun _ : smoothOpenSimplex (d := d) U n ↦ ModuleCat.of ℂ ℂ) s).hom 1

/-- Evaluate a smooth singular cochain on every basis simplex. -/
noncomputable abbrev smoothSingularCochainToSimplexFunction (U : (Opens Y)ᵒᵖ) (n : ℕ) :
    smoothOpenCochains (d := d) U n →ₗ[ℂ] (smoothOpenSimplex (d := d) U n → ℂ) where
  toFun φ s := φ (smoothSingularChainOfSimplex (d := d) U n s)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Construct a smooth singular cochain from its values on basis simplices. -/
noncomputable abbrev smoothSingularCochainOfSimplexFunction (U : (Opens Y)ᵒᵖ) (n : ℕ) :
    (smoothOpenSimplex (d := d) U n → ℂ) →ₗ[ℂ] smoothOpenCochains (d := d) U n where
  toFun f :=
    ((Limits.Sigma.desc fun s ↦ ModuleCat.ofHom <|
        (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm (f s)).hom :
      Module.Dual ℂ
        ((Limits.sigmaObj (C := ModuleCat.{0} ℂ)
          fun _ : smoothOpenSimplex (d := d) U n ↦ ModuleCat.of ℂ ℂ) : Type))
  map_add' f g := by
    change (Limits.Sigma.desc fun s : smoothOpenSimplex (d := d) U n ↦ ModuleCat.ofHom <|
        (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm ((f + g) s)).hom =
      ((Limits.Sigma.desc fun s : smoothOpenSimplex (d := d) U n ↦ ModuleCat.ofHom <|
          (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm (f s)) +
        (Limits.Sigma.desc fun s : smoothOpenSimplex (d := d) U n ↦ ModuleCat.ofHom <|
          (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm (g s))).hom
    exact congrArg ModuleCat.Hom.hom <| Limits.Sigma.hom_ext _ _ fun s ↦ by
      rw [Preadditive.comp_add, Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_comp_desc,
        Limits.Sigma.ι_comp_desc]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change r * (f s + g s) = r * f s + r * g s
      exact mul_add r (f s) (g s)
  map_smul' a f := by
    change (Limits.Sigma.desc fun s : smoothOpenSimplex (d := d) U n ↦ ModuleCat.ofHom <|
        (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm ((a • f) s)).hom =
      (a • (Limits.Sigma.desc fun s : smoothOpenSimplex (d := d) U n ↦ ModuleCat.ofHom <|
          (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm (f s))).hom
    exact congrArg ModuleCat.Hom.hom <| Limits.Sigma.hom_ext _ _ fun s ↦ by
      rw [Linear.comp_smul, Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_comp_desc]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro r
      change r * (a * f s) = a * (r * f s)
      ring

@[simp]
lemma smoothSingularCochainToSimplexFunction_ofFunction (U : (Opens Y)ᵒᵖ) (n : ℕ)
    (f : smoothOpenSimplex (d := d) U n → ℂ) :
    smoothSingularCochainToSimplexFunction (d := d) U n
      (smoothSingularCochainOfSimplexFunction (d := d) U n f) = f := by
  ext s
  change (ModuleCat.Hom.hom
    (Limits.Sigma.ι (fun _ : smoothOpenSimplex (d := d) U n ↦ ModuleCat.of ℂ ℂ) s ≫
      Limits.Sigma.desc (fun t : smoothOpenSimplex (d := d) U n ↦ ModuleCat.ofHom <|
        (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm (f t)))) 1 = f s
  rw [Limits.Sigma.ι_comp_desc]
  exact (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).apply_symm_apply (f s)

@[simp]
lemma smoothSingularCochainOfSimplexFunction_toFunction (U : (Opens Y)ᵒᵖ) (n : ℕ)
    (φ : smoothOpenCochains (d := d) U n) :
    smoothSingularCochainOfSimplexFunction (d := d) U n
      (smoothSingularCochainToSimplexFunction (d := d) U n φ) = φ := by
  change Module.Dual ℂ
    ((Limits.sigmaObj (C := ModuleCat.{0} ℂ)
      fun _ : smoothOpenSimplex (d := d) U n ↦ ModuleCat.of ℂ ℂ) : Type) at φ
  change (Limits.Sigma.desc (fun s : smoothOpenSimplex (d := d) U n ↦ ModuleCat.ofHom <|
      (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm
        (φ ((Limits.Sigma.ι
          (fun _ : smoothOpenSimplex (d := d) U n ↦ ModuleCat.of ℂ ℂ) s).hom 1)))).hom = φ
  exact congrArg ModuleCat.Hom.hom <| Limits.Sigma.hom_ext _ _ fun s ↦ by
    rw [Limits.Sigma.ι_comp_desc]
    apply ModuleCat.hom_ext
    change (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).symm
      (φ ((Limits.Sigma.ι
        (fun _ : smoothOpenSimplex (d := d) U n ↦ ModuleCat.of ℂ ℂ) s).hom 1)) =
      (Limits.Sigma.ι
        (fun _ : smoothOpenSimplex (d := d) U n ↦ ModuleCat.of ℂ ℂ) s ≫
          ModuleCat.ofHom φ).hom
    apply (LinearMap.ringLmapEquivSelf ℂ ℂ ℂ).injective
    rw [LinearEquiv.apply_symm_apply]
    rfl

/-- Smooth singular cochains are precisely arbitrary functions on smooth singular simplices. -/
noncomputable def smoothSingularCochainEquivSimplexFunction (U : (Opens Y)ᵒᵖ) (n : ℕ) :
    smoothOpenCochains (d := d) U n ≃ₗ[ℂ] (smoothOpenSimplex (d := d) U n → ℂ) :=
  LinearEquiv.ofLinearMap (smoothSingularCochainToSimplexFunction (d := d) U n)
    (smoothSingularCochainOfSimplexFunction (d := d) U n)
    (by
      ext f s
      exact congrFun (smoothSingularCochainToSimplexFunction_ofFunction (d := d) U n f) s)
    (by
      ext φ c
      exact congrArg (fun f ↦ f c)
        (smoothSingularCochainOfSimplexFunction_toFunction (d := d) U n φ))

@[simp]
lemma smoothSingularCochainEquivSimplexFunction_apply (U : (Opens Y)ᵒᵖ) (n : ℕ)
    (φ : smoothOpenCochains (d := d) U n) (s : smoothOpenSimplex (d := d) U n) :
    smoothSingularCochainEquivSimplexFunction (d := d) U n φ s =
      smoothSingularCochainToSimplexFunction (d := d) U n φ s := by
  simp [smoothSingularCochainEquivSimplexFunction]

/-- An inclusion of open subsets sends a smooth singular simplex to the same simplex in the
larger open subset. -/
noncomputable abbrev smoothOpenSimplexMap {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V) (n : ℕ) :
    smoothOpenSimplex (d := d) V n → smoothOpenSimplex (d := d) U n :=
  (TauCeti.smoothSingularSubcomplexMap (Opens.inclusion i.unop.le)
    (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) i.unop.le)).app
      (Opposite.op (SimplexCategory.mk n))

/-- Basis smooth singular chains are natural under inclusion of open subsets. -/
lemma smoothSingularChainOfSimplex_naturality {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V)
    (n : ℕ) (s : smoothOpenSimplex (d := d) V n) :
    (((smoothOpenChainComplexFunctor (d := d)).map i.unop).f n).hom
        (smoothSingularChainOfSimplex (d := d) V n s) =
      smoothSingularChainOfSimplex (d := d) U n (smoothOpenSimplexMap (d := d) i n s) := by
  have hs := SSet.ι_chainComplexMap_f _ _
    (TauCeti.smoothSingularSubcomplexMap (Opens.inclusion i.unop.le)
      (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) i.unop.le)) (ModuleCat.of ℂ ℂ) s
  exact congrArg (fun g ↦ g.hom 1) hs

/-- Under the function model for smooth cochains, restriction is precomposition with the
inclusion on smooth singular simplices. -/
lemma smoothSingularCochainToSimplexFunction_naturality
    {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V) (n : ℕ)
    (φ : smoothOpenCochains (d := d) U n) :
    smoothSingularCochainToSimplexFunction (d := d) V n
        ((smoothCochainPresheaf (d := d) (Y := Y) n).map i φ) =
      (smoothSingularCochainToSimplexFunction (d := d) U n φ) ∘
        smoothOpenSimplexMap (d := d) i n := by
  ext s
  change φ ((((smoothOpenChainComplexFunctor (d := d)).map i.unop).f n).hom
    (smoothSingularChainOfSimplex (d := d) V n s)) =
    φ (smoothSingularChainOfSimplex (d := d) U n (smoothOpenSimplexMap (d := d) i n s))
  rw [smoothSingularChainOfSimplex_naturality]

/-- Two smooth simplices in open subsets which become equal in a containing open subset have a
common lift to the intersection. -/
lemma exists_smoothOpenSimplex_inf_of_eq {U A B : Opens Y} (i : A ⟶ U) (j : B ⟶ U)
    (n : ℕ) (s : smoothOpenSimplex (d := d) (.op A) n)
    (t : smoothOpenSimplex (d := d) (.op B) n)
    (h : smoothOpenSimplexMap (d := d) i.op n s = smoothOpenSimplexMap (d := d) j.op n t) :
    ∃ r : smoothOpenSimplex (d := d) (.op (A ⊓ B)) n,
      smoothOpenSimplexMap (d := d) (homOfLE inf_le_left).op n r = s ∧
        smoothOpenSimplexMap (d := d) (homOfLE inf_le_right).op n r = t := by
  let m := Opposite.op (SimplexCategory.mk n)
  let fs := (TopCat.of A).toSSetObjEquiv m s.1
  let ft := (TopCat.of B).toSSetObjEquiv m t.1
  have hmap : TauCeti.SmoothSimplex.toContinuousMap
        ((TauCeti.smoothSingularSubcomplexMap (Opens.inclusion i.le)
          (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) i.le)).app
            (Opposite.op (SimplexCategory.mk n)) s) =
      TauCeti.SmoothSimplex.toContinuousMap
        ((TauCeti.smoothSingularSubcomplexMap (Opens.inclusion j.le)
          (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) j.le)).app
            (Opposite.op (SimplexCategory.mk n)) t) :=
    congrArg TauCeti.SmoothSimplex.toContinuousMap h
  rw [TauCeti.SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app,
    TauCeti.SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app] at hmap
  have hst : ∀ z, (fs z).1 = (ft z).1 := fun z ↦ by
    have hz := congrFun (congrArg DFunLike.coe hmap) ((TauCeti.fullSimplexEquivStdSimplex n).symm z)
    simp only [TauCeti.SmoothSimplex.toContinuousMap_apply, ContinuousMap.comp_apply,
      Equiv.apply_symm_apply, Homeomorph.apply_symm_apply] at hz
    exact congrArg Subtype.val hz
  let f : C(Convexity.StdSimplex ℝ (Fin (n + 1)), TopCat.of ↥(A ⊓ B)) :=
    ⟨fun z ↦ ⟨(fs z).1, (fs z).2, by rw [hst z]; exact (ft z).2⟩,
      Continuous.subtype_mk (continuous_subtype_val.comp fs.continuous) _⟩
  let rcont := (TopCat.of ↥(A ⊓ B)).toSSetObjEquiv m |>.symm f
  have hsmooth : TauCeti.ContMDiffOnSubset 𝓘(ℝ, Fin d → ℂ) ∞ (fs ∘ TauCeti.fullSimplexEquivStdSimplex n) :=
    (TauCeti.mem_smoothSingularSubcomplex_iff s.1).mp s.2
  have hmem : rcont ∈ (TauCeti.smoothSingularSubcomplex 𝓘(ℝ, Fin d → ℂ) ↥(A ⊓ B)).obj m := by
    rw [TauCeti.mem_smoothSingularSubcomplex_iff, ← TauCeti.ContMDiffOnSubset.subtypeVal_comp_iff]
    have hval : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (Subtype.val : A → Y) :=
      fun _ => contMDiffAt_subtype_iff.mpr contMDiffAt_id
    convert hval.comp_contMDiffOnSubset hsmooth using 1
    ext x
    rfl
  let r : smoothOpenSimplex (d := d) (.op (A ⊓ B)) n := ⟨rcont, hmem⟩
  have hrcont : (TopCat.of ↥(A ⊓ B)).toSSetObjEquiv m rcont = f :=
    Equiv.apply_symm_apply _ _
  refine ⟨r, ?_, ?_⟩
  · apply Subtype.ext
    apply (TopCat.of A).toSSetObjEquiv m |>.injective
    ext z
    have hmap : TauCeti.SmoothSimplex.toContinuousMap
        ((TauCeti.smoothSingularSubcomplexMap (Opens.inclusion inf_le_left)
          (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) inf_le_left)).app
            (Opposite.op (SimplexCategory.mk n)) r) =
      (ContinuousMap.mk (Opens.inclusion inf_le_left)
        (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) inf_le_left).continuous).comp
          (TauCeti.SmoothSimplex.toContinuousMap r) :=
      TauCeti.SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app _ _
    have hgoal : (TopCat.of A).toSSetObjEquiv m
        (smoothOpenSimplexMap (homOfLE inf_le_left).op n r).val z =
      TauCeti.SmoothSimplex.toContinuousMap
        (smoothOpenSimplexMap (homOfLE inf_le_left).op n r)
          ((TauCeti.fullSimplexEquivStdSimplex n).symm z) := by
      rw [TauCeti.SmoothSimplex.toContinuousMap_apply, Homeomorph.apply_symm_apply]
    rw [hgoal]
    simp only [smoothOpenSimplexMap]
    rw [hmap]
    simp only [ContinuousMap.comp_apply, TauCeti.SmoothSimplex.toContinuousMap_apply,
      Homeomorph.apply_symm_apply]
    rw [hrcont]
    exact rfl
  · apply Subtype.ext
    apply (TopCat.of B).toSSetObjEquiv m |>.injective
    ext z
    have hmap : TauCeti.SmoothSimplex.toContinuousMap
        ((TauCeti.smoothSingularSubcomplexMap (Opens.inclusion inf_le_right)
          (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) inf_le_right)).app
            (Opposite.op (SimplexCategory.mk n)) r) =
      (ContinuousMap.mk (Opens.inclusion inf_le_right)
        (contMDiff_inclusion (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) inf_le_right).continuous).comp
          (TauCeti.SmoothSimplex.toContinuousMap r) :=
      TauCeti.SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app _ _
    have hgoal : (TopCat.of B).toSSetObjEquiv m
        (smoothOpenSimplexMap (homOfLE inf_le_right).op n r).val z =
      TauCeti.SmoothSimplex.toContinuousMap
        (smoothOpenSimplexMap (homOfLE inf_le_right).op n r)
          ((TauCeti.fullSimplexEquivStdSimplex n).symm z) := by
      rw [TauCeti.SmoothSimplex.toContinuousMap_apply, Homeomorph.apply_symm_apply]
    rw [hgoal]
    simp only [smoothOpenSimplexMap]
    rw [hmap]
    simp only [ContinuousMap.comp_apply, TauCeti.SmoothSimplex.toContinuousMap_apply,
      Homeomorph.apply_symm_apply]
    rw [hrcont]
    exact hst z

/-- Compatible smooth cochains on any family of open subsets extend to a cochain on the
containing open set. Compatibility is expressed on basis simplices after mapping them into the
containing open. -/
lemma exists_smoothOpenCochain_of_compatibleOnSimplexBasis
    {U : (Opens Y)ᵒᵖ} {ι : Type*} (V : ι → (Opens Y)ᵒᵖ)
    (e : ∀ i, U ⟶ V i) (n : ℕ) (φ : ∀ i, smoothOpenCochains (d := d) (V i) n)
    (hφ : ∀ (i j) (s : smoothOpenSimplex (d := d) (V i) n)
      (t : smoothOpenSimplex (d := d) (V j) n),
      smoothOpenSimplexMap (d := d) (e i) n s = smoothOpenSimplexMap (d := d) (e j) n t →
        smoothSingularCochainToSimplexFunction (d := d) (V i) n (φ i) s =
          smoothSingularCochainToSimplexFunction (d := d) (V j) n (φ j) t) :
    ∃ ψ : smoothOpenCochains (d := d) U n,
      ∀ i, (smoothCochainPresheaf (d := d) (Y := Y) n).map (e i) ψ = φ i := by
  classical
  let Lift (s : smoothOpenSimplex (d := d) U n) := Σ i, {t : smoothOpenSimplex (d := d) (V i) n //
    smoothOpenSimplexMap (d := d) (e i) n t = s}
  let f : smoothOpenSimplex (d := d) U n → ℂ := fun s ↦
    if hs : Nonempty (Lift s) then
      smoothSingularCochainToSimplexFunction (d := d) (V hs.some.1) n (φ hs.some.1) hs.some.2
    else 0
  refine ⟨smoothSingularCochainOfSimplexFunction (d := d) U n f, fun i ↦ ?_⟩
  apply (smoothSingularCochainEquivSimplexFunction (d := d) (V i) n).injective
  change smoothSingularCochainToSimplexFunction (d := d) (V i) n
      ((smoothCochainPresheaf (d := d) (Y := Y) n).map (e i)
        (smoothSingularCochainOfSimplexFunction (d := d) U n f)) =
    smoothSingularCochainToSimplexFunction (d := d) (V i) n (φ i)
  ext s
  rw [smoothSingularCochainToSimplexFunction_naturality,
    smoothSingularCochainToSimplexFunction_ofFunction]
  change f (smoothOpenSimplexMap (d := d) (e i) n s) = _
  let w : Lift (smoothOpenSimplexMap (d := d) (e i) n s) := ⟨i, s, rfl⟩
  dsimp only [f]
  split
  · next hs =>
      exact hφ hs.some.1 i hs.some.2 s (hs.some.2.property.trans w.2.property.symm)
  · next hs => exact (hs ⟨w⟩).elim

/-- A compatible family of smooth cochains over a covering sieve is the restriction of one
cochain on the covered open set. -/
lemma exists_smoothOpenCochain_of_meq {U : Opens Y}
    (S : (Opens.grothendieckTopology (TopCat.of Y)).Cover U)
    (n : ℕ) (x : Meq (smoothCochainPresheaf (d := d) (Y := Y) n) S) :
    ∃ φ : smoothOpenCochains (d := d) (.op U) n,
      ∀ I : S.Arrow, (smoothCochainPresheaf (d := d) (Y := Y) n).map I.f.op φ = x I := by
  apply exists_smoothOpenCochain_of_compatibleOnSimplexBasis (d := d)
    (fun I : S.Arrow ↦ .op I.Y) (fun I ↦ I.f.op) n (fun I ↦ x I)
  intro I J s t hst
  obtain ⟨r, hrs, hrt⟩ := exists_smoothOpenSimplex_inf_of_eq (d := d) I.f J.f n s t hst
  let rel : S.Relation := GrothendieckTopology.Cover.Relation.mk'
    { Z := I.Y ⊓ J.Y
      g₁ := homOfLE inf_le_left
      g₂ := homOfLE inf_le_right }
  have hrel := congrArg
    (fun ψ ↦ smoothSingularCochainToSimplexFunction (d := d) (.op (I.Y ⊓ J.Y)) n ψ r)
    (x.condition rel)
  have hl := congrFun (smoothSingularCochainToSimplexFunction_naturality (d := d)
    (homOfLE inf_le_left).op n (x I)) r
  have hr := congrFun (smoothSingularCochainToSimplexFunction_naturality (d := d)
    (homOfLE inf_le_right).op n (x J)) r
  calc
    _ = smoothSingularCochainToSimplexFunction (d := d) (.op I.Y) n (x I)
        (smoothOpenSimplexMap (d := d) (homOfLE inf_le_left).op n r) := by rw [hrs]
    _ = smoothSingularCochainToSimplexFunction (d := d) (.op (I.Y ⊓ J.Y)) n
        ((smoothCochainPresheaf (d := d) (Y := Y) n).map (homOfLE inf_le_left).op (x I)) r :=
      hl.symm
    _ = smoothSingularCochainToSimplexFunction (d := d) (.op (I.Y ⊓ J.Y)) n
        ((smoothCochainPresheaf (d := d) (Y := Y) n).map (homOfLE inf_le_right).op (x J)) r :=
      hrel
    _ = smoothSingularCochainToSimplexFunction (d := d) (.op J.Y) n (x J)
        (smoothOpenSimplexMap (d := d) (homOfLE inf_le_right).op n r) := hr
    _ = _ := by rw [hrt]

/-- Every section of the first plus construction of smooth cochains on an open set has a
representative which is a single smooth cochain on that open set. -/
lemma smoothSingularCochain_toPlus_exists_rep (U : Opens Y) (n : ℕ)
    (y : ToType (((Opens.grothendieckTopology (TopCat.of Y)).plusObj
      (smoothCochainPresheaf (d := d) (Y := Y) n)).obj (.op U))) :
    ∃ φ : smoothOpenCochains (d := d) (.op U) n,
      ((Opens.grothendieckTopology (TopCat.of Y)).toPlus
        (smoothCochainPresheaf (d := d) (Y := Y) n)).app (.op U) φ = y := by
  obtain ⟨S, x, hy⟩ := GrothendieckTopology.Plus.exists_rep y
  obtain ⟨φ, hφ⟩ := exists_smoothOpenCochain_of_meq (d := d) S n x
  let φ' : ToType ((smoothCochainPresheaf (d := d) (Y := Y) n).obj (.op U)) := φ
  refine ⟨φ', ?_⟩
  rw [hy]
  calc
    _ = GrothendieckTopology.Plus.mk (Meq.mk S φ') :=
      GrothendieckTopology.Plus.toPlus_mk S φ'
    _ = GrothendieckTopology.Plus.mk x := by
      congr 1
      ext I x0
      show ((smoothCochainPresheaf (d := d) (Y := Y) n).map I.f.op φ) x0 = (x I) x0
      exact congrFun (congrArg DFunLike.coe (hφ I)) x0

/-- Inclusion of open subsets induces a split monomorphism on smooth singular chains in each
degree. -/
lemma smoothOpenChainMap_isSplitMono {U V : Opens Y} (i : U ⟶ V) (n : ℕ) :
    IsSplitMono (((smoothOpenChainComplexFunctor (d := d)).map i).f n) := by
  apply SSet.isSplitMono_chainComplexMap_f
  intro s t h
  apply Subtype.ext
  apply (TopCat.of U).toSSetObjEquiv _ |>.injective
  ext z
  have hinj : Function.Injective (Opens.inclusion i.le) :=
    fun x y hxy ↦ Subtype.ext (congrArg (fun z : V ↦ z.1) hxy)
  have hmap := congrArg TauCeti.SmoothSimplex.toContinuousMap h
  simp only [smoothOpenSimplexMap] at hmap
  rw [TauCeti.SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app,
    TauCeti.SmoothSimplex.toContinuousMap_smoothSingularSubcomplexMap_app] at hmap
  have hz := congrFun (congrArg DFunLike.coe hmap) ((TauCeti.fullSimplexEquivStdSimplex n).symm z)
  simp only [TauCeti.SmoothSimplex.toContinuousMap_apply, ContinuousMap.comp_apply,
    Equiv.apply_symm_apply] at hz
  rw [Homeomorph.apply_symm_apply] at hz
  exact congrArg Subtype.val (hinj hz)

lemma smoothOpenCochainRestriction_surjective
    {U V : (Opens Y)ᵒᵖ} (i : U ⟶ V) (n : ℕ) :
    Function.Surjective ((smoothCochainPresheaf (d := d) (Y := Y) n).map i) := by
  let _ := smoothOpenChainMap_isSplitMono (d := d) i.unop n
  exact LinearMap.dualMap_surjective_of_comp_eq_id
    (congrArg ModuleCat.Hom.hom
      (IsSplitMono.id (((smoothOpenChainComplexFunctor (d := d)).map i.unop).f n)))

/-- The first plus construction of the smooth cochain presheaf is flasque. -/
instance smoothCochainPlus_isFlasque (n : ℕ) :
    TopCat.Presheaf.IsFlasque
      ((Opens.grothendieckTopology (TopCat.of Y)).plusObj
        (smoothCochainPresheaf (d := d) (Y := Y) n)) where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro y
    obtain ⟨φV, hφV⟩ := smoothSingularCochain_toPlus_exists_rep (d := d) V.unop n y
    obtain ⟨φU, hφU⟩ := smoothOpenCochainRestriction_surjective (d := d) i n φV
    refine ⟨((Opens.grothendieckTopology (TopCat.of Y)).toPlus
      (smoothCochainPresheaf (d := d) (Y := Y) n)).app U φU, ?_⟩
    rw [← ConcreteCategory.comp_apply,
      ← ((Opens.grothendieckTopology (TopCat.of Y)).toPlus
        (smoothCochainPresheaf (d := d) (Y := Y) n)).naturality i,
      ConcreteCategory.comp_apply, hφU, hφV]

/-- A smooth cochain maps to zero in the first plus construction exactly when it vanishes
after restriction along every arrow of some covering sieve. -/
lemma smoothSingularCochain_toPlus_eq_zero_iff (V : Opens Y) (n : ℕ)
    (φ : smoothOpenCochains (d := d) (.op V) n) :
    ((Opens.grothendieckTopology (TopCat.of Y)).toPlus
        (smoothCochainPresheaf (d := d) (Y := Y) n)).app (.op V) φ = 0 ↔
      ∃ S : (Opens.grothendieckTopology (TopCat.of Y)).Cover V,
        ∀ I : S.Arrow,
          (smoothCochainPresheaf (d := d) (Y := Y) n).map I.f.op φ = 0 := by
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let P := smoothCochainPresheaf (d := d) (Y := Y) n
  rw [← map_zero (ConcreteCategory.hom ((J.toPlus P).app (.op V)))]
  constructor
  · intro h
    simp only [GrothendieckTopology.Plus.toPlus_eq_mk] at h
    rw [GrothendieckTopology.Plus.eq_mk_iff_exists] at h
    obtain ⟨S, h₁, h₂, hS⟩ := h
    refine ⟨S, fun I ↦ ?_⟩
    have hSI := congrFun (congrArg Subtype.val hS) I
    apply LinearMap.ext
    intro x
    have hx := congrFun (congrArg DFunLike.coe hSI) x
    simp only [Meq.refine, Meq.mk, P, LinearMap.dualMap, Module.Dual.transpose_apply,
      AddCommGrpCat.ofHom_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      Functor.map_comp, GrothendieckTopology.Cover.Arrow.map_f] at hx ⊢
    exact hx
  · rintro ⟨S, hS⟩
    simp only [GrothendieckTopology.Plus.toPlus_eq_mk]
    rw [GrothendieckTopology.Plus.eq_mk_iff_exists]
    refine ⟨S, homOfLE le_top, homOfLE le_top, ?_⟩
    ext I x
    have hx := congrFun (congrArg DFunLike.coe (hS I)) x
    simp only [Meq.refine, Meq.mk, P, LinearMap.dualMap, Module.Dual.transpose_apply,
      AddCommGrpCat.ofHom_apply, LinearMap.comp_apply, LinearMap.zero_apply,
      Functor.map_comp, GrothendieckTopology.Cover.Arrow.map_f] at hx ⊢
    exact hx

end HodgeAtoms
