module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.Coefficients.MapCoefficients
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.projective_complex_fundamental_class
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change
public import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Instances.ENat
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Basic
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.Geometry.Manifold.Projectivization.LineBundle
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.restrict_cohomology
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.restrict_homology
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.zero_locus_dual
import Mathlib.Algebra.Ring.Ext

public section

open AlgebraicTopology CategoryTheory Bundle MonoidalCategory TauCeti

attribute [local instance] MonoidalPreadditive.monoidalLinearInt

namespace HodgeAtoms

local notation "CP" n => Projectivization ℂ (Fin (n + 1) → ℂ)
local notation "R" => ModuleCat.of ℚ ℚ
local notation "Z" => ModuleCat.of ℤ (ULift ℤ)

/-- The singular cap product over `ℤ` does not depend on the choice between the commutative-ring
and plain ring instances on `ℤ`: the pinned-instance cap product of a class equals the plain
cap product. Proved on homology representatives via `singularCap_homologyπ` and the
`capCycles_i` formula. -/
private theorem projectiveHyperplaneRationalEulerCapCapInst (X' : TopCat) (q : ℕ)
    (α : X'.singularCohomology Z ℤ Z 2) :
    (@TopCat.singularCap _ _ _ _ _ _ Z (𝟙_ (ModuleCat.{0} ℤ)) Z Z Z _ X' ℤ
        Int.instCommRing.toRing ModuleCat.instLinear _ (ρ_ Z).inv (ρ_ Z).hom
        2 q (q + 2) (by omega)) α =
      (@TopCat.singularCap _ _ _ _ _ _ Z (𝟙_ (ModuleCat.{0} ℤ)) Z Z Z _ X' ℤ Int.instRing
        Linear.preadditiveIntLinear _ (ρ_ Z).inv (ρ_ Z).hom
        2 q (q + 2) (by omega)) α := by
  let Dp := X'.singularCochainComplex Z ℤ Z
  let Di : HomologicalComplex (ModuleCat.{0} ℤ) (ComplexShape.up ℕ) :=
    @TopCat.singularCochainComplex (ModuleCat.{0} ℤ) _ _ _ Z ℤ Int.instCommRing.toRing
      ModuleCat.instLinear Z X'
  obtain ⟨z, hz⟩ := HomologicalComplex.moduleCat_homologyπ_surjective Dp 2 α
  have hz0 : Dp.d 2 (2 + 1) ((Dp.iCycles 2) z) = 0 :=
    HomologicalComplex.iCycles_d_apply Dp 2 (2 + 1) z
  simp only [Dp, TopCat.singularCochainComplex,
    TauCeti.ChainComplex.linearYonedaObj_d_apply] at hz0
  let Fid : Dp ⟶ Di :=
    { f := fun i => ModuleCat.ofHom (LinearMap.id)
      comm' := by
        intro i j hij
        ext g
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
        simp only [Dp, Di, TopCat.singularCochainComplex,
          TauCeti.ChainComplex.linearYonedaObj_d_apply]
        rfl }
  have hFid : Fid = 𝟙 Dp := by
    apply HomologicalComplex.hom_ext
    intro i
    simp only [Fid, HomologicalComplex.id_f]
    rfl
  let zi : Di.cycles 2 := HomologicalComplex.cyclesMap Fid 2 z
  have hmapFid : HomologicalComplex.homologyMap Fid 2 = 𝟙 (Dp.homology 2) := by
    rw [hFid]
    exact HomologicalComplex.homologyMap_id Dp 2
  have hαi : Di.homologyπ 2 zi = α := by
    have hnat := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality Fid 2) z
    erw [ConcreteCategory.comp_apply] at hnat
    rw [hmapFid, hz] at hnat
    have hid : (ConcreteCategory.hom (𝟙 (Dp.homology 2))) α = α := rfl
    erw [hid] at hnat
    exact hnat.symm
  have hzi : (Di.iCycles 2).hom zi = (Dp.iCycles 2).hom z := by
    have h := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i Fid 2) z
    erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    rw [hFid] at h
    simpa [zi, hFid] using h
  ext y
  obtain ⟨x, hx⟩ := HomologicalComplex.moduleCat_homologyπ_surjective
    ((TopCat.toSSet.obj X').chainComplex Z) (q + 2) y
  have h1 := ConcreteCategory.congr_hom
    (@TopCat.singularCap_homologyπ _ _ _ _ _ _ _ _ _ _ _ _ X' ℤ Int.instCommRing.toRing
      ModuleCat.instLinear _ (ρ_ Z).inv (ρ_ Z).hom 2 q (q + 2) (by omega) zi) x
  have h2 := ConcreteCategory.congr_hom
    (TopCat.singularCap_homologyπ X' ℤ (ρ_ Z).inv (ρ_ Z).hom 2 q (q + 2)
      (by omega) z) x
  erw [ConcreteCategory.comp_apply] at h1 h2
  have hcapCyc : ConcreteCategory.hom
        (@TauCeti.ChainComplex.capCycles _ _ _ _ _ _ _ _ _ _ _ ℤ Int.instCommRing.toRing
          ModuleCat.instLinear _ (X'.alexanderWhitneyDiagonal (ρ_ Z).inv)
          ((TopCat.toSSet.obj X').chainComplexPairing (ρ_ Z).hom)
          2 q (q + 2) (by omega) zi) x =
      ConcreteCategory.hom
        (TauCeti.ChainComplex.capCycles ℤ (X'.alexanderWhitneyDiagonal (ρ_ Z).inv)
          ((TopCat.toSSet.obj X').chainComplexPairing (ρ_ Z).hom)
          2 q (q + 2) (by omega) z) x := by
    apply HomologicalComplex.moduleCat_iCycles_injective
    have h1c := ConcreteCategory.congr_hom
      (@TauCeti.ChainComplex.capCycles_i _ _ _ _ _ _ _ _ _ _ _ ℤ Int.instCommRing.toRing
        ModuleCat.instLinear _ (X'.alexanderWhitneyDiagonal (ρ_ Z).inv)
        ((TopCat.toSSet.obj X').chainComplexPairing (ρ_ Z).hom)
        2 q (q + 2) (by omega) zi) x
    have h2c := ConcreteCategory.congr_hom
      (TauCeti.ChainComplex.capCycles_i (X'.alexanderWhitneyDiagonal (ρ_ Z).inv)
        ((TopCat.toSSet.obj X').chainComplexPairing (ρ_ Z).hom)
        2 q (q + 2) (by omega) z) x
    erw [ConcreteCategory.comp_apply] at h1c h2c
    rw [h1c, h2c]
    congr 1
    simp only [TauCeti.ChainComplex.capChain_apply]
    exact congrArg ConcreteCategory.hom (congrArg (fun w => HomologicalComplex.iCycles
        ((TopCat.toSSet.obj X').chainComplex Z) (q + 2) ≫
      (X'.alexanderWhitneyDiagonal (ρ_ Z).inv).f (q + 2) ≫
      TauCeti.ChainComplex.tensorCochain
        (((TopCat.toSSet.obj X').chainComplexPairing (ρ_ Z).hom).f q) w
        (𝟙 (((TopCat.toSSet.obj X').chainComplex
          (𝟙_ (ModuleCat.{0} ℤ))).X q)) (q + 2)) hzi)
  rw [← hx]
  conv_lhs => rw [← hαi]
  conv_rhs => rw [← hz]
  exact h1.trans ((congrArg (ConcreteCategory.hom
      (HomologicalComplex.homologyπ
        ((TopCat.toSSet.obj X').chainComplex Z) q)) hcapCyc).trans h2.symm)

/-- After changing coefficients to rationals, the Euler cap identity for the standard projective
twist holds on the projectivization model itself. -/
@[blueprint "ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_integral.rational_projectivization_euler_cap"]
theorem projectiveHyperplaneRationalEulerCap (n : ℕ) :
    let V := Projectivization.twistCore (𝕜 := ℂ) (n := n + 1) 1
    letI : ∀ x : CP (n + 1), TopologicalSpace (V.Fiber x) :=
      fun x => VectorBundleCore.topologicalSpaceFiber V x
    letI : ∀ x : CP (n + 1), AddCommGroup (V.Fiber x) :=
      fun x => VectorBundleCore.addCommGroupFiber V x
    letI : ∀ x : CP (n + 1), Module ℂ (V.Fiber x) :=
      fun x => VectorBundleCore.moduleFiber V x
    letI : ∀ x : CP (n + 1), Module ℝ (V.Fiber x) :=
      fun x => Module.compHom (V.Fiber x) (algebraMap ℝ ℂ)
    letI : FiberBundle ℂ V.Fiber := VectorBundleCore.fiberBundle V
    letI : VectorBundle ℂ ℂ V.Fiber := VectorBundleCore.vectorBundle V
    let e := complexEulerClass ℂ V.Fiber (r := 0) (by simp)
    let EU (k : Type) [CommRing k] :=
      (HomologicalComplex.homologyFunctor _ _ 2).mapIso
        (singularCochainULiftIso k (TopCat.of (CP (n + 1)))).1
    let eRat := (EU ℚ).hom
      ((singularCoefficientChange (Int.castRingHom ℚ)
        (TopCat.of (CP (n + 1)))).1.2 2 e)
    let res : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℤ :=
      ModuleCat.restrictScalars.{0} (Int.castRingHom ℚ)
    let coeff : Z ⟶ res.obj R :=
      ModuleCat.ofHom
        ((Int.castRingHom ℚ).toAddMonoidHom.toIntLinearMap.comp
          ULift.moduleEquiv.toLinearMap)
    let fundRat (d : ℕ) :=
      ((Functor.singularHomologyFunctorObjCompIso res R (2 * d)).inv.app
        (TopCat.of (CP d))).hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * d)).map coeff).app
          (TopCat.of (CP d))).hom (projectiveComplexFundamentalClass d))
    let cap := (TopCat.of (CP (n + 1))).singularCap ℚ (λ_ R).inv (λ_ R).hom
      2 (2 * n) (2 * (n + 1)) (by omega)
    let f := Function.ExtendByZero.linearMap ℂ ℂ (Fin.castSucc : Fin (n + 1) → Fin (n + 2))
    let hf : Function.Injective f := by
      intro v w h
      funext i
      have hi := congrFun h i.castSucc
      change Function.extend Fin.castSucc v 0 i.castSucc =
        Function.extend Fin.castSucc w 0 i.castSucc at hi
      rwa [Function.Injective.extend_apply (Fin.castSucc_injective _),
        Function.Injective.extend_apply (Fin.castSucc_injective _)] at hi
    let j : TopCat.of (CP n) ⟶ TopCat.of (CP (n + 1)) :=
      TopCat.ofHom
        ⟨Projectivization.map f hf, (Projectivization.contMDiff_map f hf 0).continuous⟩
    (cap eRat).hom (fundRat (n + 1)) =
      (((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * n)).obj R).map j).hom
        (fundRat n) := by
  intro V e EU eRat res coeff fundRat cap f hf j
  let X := TopCat.of (CP (n + 1))
  let φ := Int.castRingHom ℚ
  have hcoeff : coeff = ModuleCat.uliftUnitToRestrictScalars φ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rw [ModuleCat.uliftUnitToRestrictScalars_apply]
    rfl
  let valMapOf := fun (d : Z ⟶ (ModuleCat.restrictScalars φ).obj (𝟙_ (ModuleCat.{0} ℚ))) =>
    @ChainComplex.linearYonedaObjMap (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ Int.instCommRing.toRing _
      ModuleCat.instLinear ((TopCat.toSSet.obj X).chainComplex Z) Z
      ((ModuleCat.restrictScalars φ).obj (𝟙_ (ModuleCat.{0} ℚ))) d
  let valMap :
      @TopCat.singularCochainComplex (ModuleCat.{0} ℤ) _ _ _ Z ℤ Int.instCommRing.toRing
        ModuleCat.instLinear Z X ⟶
      @TopCat.singularCochainComplex (ModuleCat.{0} ℤ) _ _ _ Z ℤ Int.instCommRing.toRing
        ModuleCat.instLinear
        ((ModuleCat.restrictScalars φ).obj (𝟙_ (ModuleCat.{0} ℚ))) X :=
    @ChainComplex.linearYonedaObjMap (ModuleCat.{0} ℤ) _ ℕ _ _ ℤ Int.instCommRing.toRing _
      ModuleCat.instLinear ((TopCat.toSSet.obj X).chainComplex Z) Z
      ((ModuleCat.restrictScalars φ).obj (𝟙_ (ModuleCat.{0} ℚ))) coeff
  have hvalMapOf : valMapOf coeff =
      valMapOf (ModuleCat.uliftUnitToRestrictScalars φ) := by
    rw [hcoeff]
  have hcoh : X.restrictScalarsCohomologyMap φ coeff 2 eRat =
      HomologicalComplex.homologyMap valMap 2 e := by
    rw [hcoeff, show valMap = valMapOf coeff from rfl, hvalMapOf]
    exact HodgeAtoms.rationalProjectivizationEulerCapRestrictCohomology X φ 2 e
  have hMap : ∀ (T : TopCat) (q : ℕ) {T₀ : ModuleCat.{0} ℤ} (c : T₀ ⟶ res.obj R),
      T.restrictScalarsHomologyMap φ c q =
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) q).map c).app T ≫
          ((res.singularHomologyFunctorObjCompIso R q).inv.app T) := by
    intro T q T₀ c
    exact HodgeAtoms.rationalProjectivizationEulerCapRestrictHomology T φ c q
  have hval0 := @TopCat.singularCap_coefficient_naturality _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ X ℤ Int.instCommRing.toRing ModuleCat.instLinear _ (ρ_ Z).inv (ρ_ Z).inv
    (ρ_ Z).hom (ρ_ ((ModuleCat.restrictScalars φ).obj (𝟙_ (ModuleCat.{0} ℚ)))).hom
    (𝟙 Z) (𝟙 _) (𝟙 Z) coeff coeff (by simp)
    (by simp) 2 (2 * n) (2 * (n + 1)) (by omega) e
  simp at hval0
  have hval : @TopCat.singularCap _ _ _ _ _ _ Z (𝟙_ (ModuleCat.{0} ℤ)) Z _ _ _
      X ℤ Int.instCommRing.toRing ModuleCat.instLinear _ (ρ_ Z).inv
      (ρ_ ((ModuleCat.restrictScalars φ).obj (𝟙_ (ModuleCat.{0} ℚ)))).hom
        2 (2 * n) (2 * (n + 1)) (by omega)
        (HomologicalComplex.homologyMap valMap 2 e) =
      @TopCat.singularCap _ _ _ _ _ _ Z (𝟙_ (ModuleCat.{0} ℤ)) Z Z Z _
        X ℤ Int.instCommRing.toRing ModuleCat.instLinear _
        (ρ_ Z).inv (ρ_ Z).hom 2 (2 * n) (2 * (n + 1)) (by omega) e ≫
        ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n)).map coeff).app X := by
    simpa only [valMap] using! hval0
  have hout :
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n)).map coeff).app X ≫
        X.restrictScalarsHomologyMap φ
          (𝟙 ((ModuleCat.restrictScalars φ).obj (𝟙_ (ModuleCat.{0} ℚ)))) (2 * n) =
        X.restrictScalarsHomologyMap φ coeff (2 * n) := by
    rw [hMap X (2 * n) coeff,
      hMap X (2 * n) (𝟙 ((ModuleCat.restrictScalars φ).obj (𝟙_ (ModuleCat.{0} ℚ))))]
    simp
  have hcap := X.restrictScalarsHomologyMap_comp_map_singularCap φ coeff
    2 (2 * n) (2 * (n + 1)) (by omega) eRat
  rw [hcoh] at hcap
  have hcap3 := hcap.trans (congrArg (· ≫ X.restrictScalarsHomologyMap φ
    (𝟙 ((ModuleCat.restrictScalars φ).obj (𝟙_ (ModuleCat.{0} ℚ)))) (2 * n)) hval)
  have hcap4 := hcap3.trans ((Category.assoc _ _ _).trans
    (congrArg ((@TopCat.singularCap _ _ _ _ _ _ Z (𝟙_ (ModuleCat.{0} ℤ)) Z Z Z _
        X ℤ Int.instCommRing.toRing ModuleCat.instLinear _ (ρ_ Z).inv (ρ_ Z).hom
        2 (2 * n) (2 * (n + 1)) (by omega) e) ≫ ·) hout))
  have hIntCap := projectiveHyperplaneEulerCapFundamentalClass n
  change (X.singularCap ℤ (ρ_ Z).inv (ρ_ Z).hom 2 (2 * n) (2 * (n + 1)) (by omega)
      e).hom (projectiveComplexFundamentalClass (n + 1)) =
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n)).obj Z).map j).hom
      (projectiveComplexFundamentalClass n) at hIntCap
  have hcapInst := projectiveHyperplaneRationalEulerCapCapInst X (2 * n) e
  have hIntCap2 : ConcreteCategory.hom
      (@TopCat.singularCap _ _ _ _ _ _ Z (𝟙_ (ModuleCat.{0} ℤ)) Z Z Z _
        X ℤ Int.instCommRing.toRing ModuleCat.instLinear _
        (ρ_ Z).inv (ρ_ Z).hom 2 (2 * n) (2 * (n + 1)) (by omega) e)
        (projectiveComplexFundamentalClass (n + 1)) =
      ConcreteCategory.hom
        ((((singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * n)).obj Z).map j))
        (projectiveComplexFundamentalClass n) := by
    have h2 := ConcreteCategory.congr_hom hcapInst
      (projectiveComplexFundamentalClass (n + 1))
    exact h2.trans hIntCap
  have hnatural := ConcreteCategory.congr_hom
    (TopCat.restrictScalarsHomologyMap_naturality φ coeff j (2 * n))
    (projectiveComplexFundamentalClass n)
  have hfund : (ConcreteCategory.hom (X.restrictScalarsHomologyMap φ coeff (2 * (n + 1))))
      (projectiveComplexFundamentalClass (n + 1)) = fundRat (n + 1) :=
    ConcreteCategory.congr_hom (hMap X (2 * (n + 1)) coeff) _
  have hfundn : (ConcreteCategory.hom
      ((TopCat.of (CP n)).restrictScalarsHomologyMap φ coeff (2 * n)))
      (projectiveComplexFundamentalClass n) = fundRat n :=
    ConcreteCategory.congr_hom (hMap (TopCat.of (CP n)) (2 * n) coeff) _
  have hpoint := ConcreteCategory.congr_hom hcap4 (projectiveComplexFundamentalClass (n + 1))
  refine (congrArg (ConcreteCategory.hom (cap eRat)) hfund.symm).trans ?_
  refine hpoint.trans ?_
  exact ((congrArg (ConcreteCategory.hom
      (X.restrictScalarsHomologyMap φ coeff (2 * n))) hIntCap2).trans hnatural).trans
    (congrArg (ConcreteCategory.hom
      ((((singularHomologyFunctor (ModuleCat.{0} ℚ) (2 * n)).obj R).map j))) hfundn)

end HodgeAtoms
