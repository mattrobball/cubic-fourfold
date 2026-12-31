module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.AlgebraicTopology.Cohomology.IntegralComparison
public import TauCeti.AlgebraicTopology.Cohomology.IntegralCup
public import TauCeti.AlgebraicTopology.Cohomology.IntegralComparison
public import TauCeti.AlgebraicTopology.Cohomology.Kronecker
public import SymplecticGeometry.AlgebraicTopology.Cohomology.IntegralChains

@[expose] public section

open CategoryTheory AlgebraicTopology.Singular HomologicalComplex MonoidalCategory
open scoped Simplicial

attribute [local instance high] ModuleCat.instLinear

namespace HodgeAtoms

/-- The fixed cochain comparison carries the native K-linear cup product to the integral
cup product. -/
@[blueprint "native_integral_cochain_isomorphism"]
theorem nativeIntegralCochainIsomorphism (K : Type) [Field K] (T : TopCat.{0}) :
    let B := ModuleCat.of ℤ (ULift.{0} ℤ)
    let V := ModuleCat.of ℤ K
    let U := ModuleCat.of K K
    let A := T.singularCochainComplex U K U
    let I := T.singularCochainComplex B ℤ V
    let F := ModuleCat.restrictScalars (algebraMap ℤ K)
    let A' := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj A
    let e := TopCat.singularCochainComplexIntChainsIso K T
    let h (j : ℕ) : F.obj (A.homology j) ≅ I.homology j :=
      ((A.sc j).mapHomologyIso F).symm ≪≫
        (homologyFunctor _ _ j).mapIso e
    let d : ∀ j : ℕ, A.homology j ≃+ I.homology j :=
      fun j => (h j).toLinearEquiv.toAddEquiv
    ∀ (p q n : ℕ) (hpq : p + q = n)
        (α : (TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K
          (ModuleCat.of K K) p).obj (Opposite.op T))
        (β : (TauCeti.singularCohomologyFunctor (ModuleCat.of K K) K
          (ModuleCat.of K K) q).obj (Opposite.op T)),
        d n (T.singularCup K (R := ModuleCat.of K K) (S := ModuleCat.of K K)
            (T := ModuleCat.of K K) (M := ModuleCat.of K K) (N := ModuleCat.of K K)
            (P := ModuleCat.of K K) (MonoidalCategory.leftUnitor _).inv
            (MonoidalCategory.leftUnitor _).hom p q n hpq α β) =
          T.singularCup ℤ (R := B) (S := B) (T := B) (M := V) (N := V) (P := V)
            TauCeti.integralCoeffComul
            (ModuleCat.ofHom (LinearMap.mul' ℤ K)) p q n hpq (d p α) (d q β) := by
  dsimp only
  let B := ModuleCat.of ℤ (ULift.{0} ℤ)
  let V := ModuleCat.of ℤ K
  let U := ModuleCat.of K K
  let A := T.singularCochainComplex U K U
  let I := T.singularCochainComplex B ℤ V
  let F := ModuleCat.restrictScalars (algebraMap ℤ K)
  let A' := (F.mapHomologicalComplex (ComplexShape.up ℕ)).obj A
  let e := TopCat.singularCochainComplexIntChainsIso K T
  let h (j : ℕ) : F.obj (A.homology j) ≅ I.homology j :=
    ((A.sc j).mapHomologyIso F).symm ≪≫
      (homologyFunctor _ _ j).mapIso e
  let d (j : ℕ) : A.homology j ≃+ I.homology j := (h j).toLinearEquiv.toAddEquiv
  let z (j : ℕ) (a : A.cycles j) : I.cycles j :=
    cyclesMap e.hom j (((A.sc j).mapCyclesIso F).inv a)
  have class_image (j : ℕ) (a : A.cycles j) :
      d j (A.homologyπ j a) = I.homologyπ j (z j a) := by
    let S := A.sc j
    have square := congrArg (fun f => (S.mapCyclesIso F).inv ≫ f ≫
      (S.mapHomologyIso F).inv) (ShortComplex.homologyπ_comp_mapHomologyIso_hom S F)
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.inv_hom_id_assoc] at square
    have class_square := ConcreteCategory.congr_hom square a
    have naturality := ConcreteCategory.congr_hom (homologyπ_naturality e.hom j)
      ((S.mapCyclesIso F).inv a)
    change HomologicalComplex.homologyMap e.hom j ((S.mapHomologyIso F).inv (A.homologyπ j a)) = _
    exact (congrArg (HomologicalComplex.homologyMap e.hom j) class_square.symm).trans naturality
  have cochain_image (j : ℕ) (a : A.cycles j) :
      I.iCycles j (z j a) = e.hom.f j (A.iCycles j a) := by
    have naturality := ConcreteCategory.congr_hom (cyclesMap_i e.hom j)
      (((A.sc j).mapCyclesIso F).inv a)
    have inclusion := ConcreteCategory.congr_hom
      (ShortComplex.mapCyclesIso_inv_comp_iCycles (A.sc j) F) a
    exact naturality.trans (congrArg (e.hom.f j) inclusion)
  let X := TopCat.toSSet.obj T
  have eval_image (j : ℕ) (φ : A.X j) (σ : X _⦋j⦌) :
      (e.hom.f j φ).hom ((X.ιChainComplex (R := B) σ).hom ⟨1⟩) =
        φ.hom ((X.ιChainComplex (R := U) σ).hom 1) := by
    simpa using
      T.singularCochainComplexIntChainsIso_hom_f_apply_ιChainComplex K σ φ ⟨1⟩
  intro p q n hpq α β
  let u : U ⟶ U ⊗ U := (MonoidalCategory.leftUnitor U).inv
  let μ : U ⊗ U ⟶ U := (MonoidalCategory.leftUnitor U).hom
  let m := ModuleCat.ofHom (LinearMap.mul' ℤ K)
  change d n (T.singularCup K u μ p q n hpq α β) =
    T.singularCup ℤ TauCeti.integralCoeffComul m p q n hpq (d p α) (d q β)
  obtain ⟨a, rfl⟩ := A.moduleCat_homologyπ_surjective p α
  obtain ⟨b, rfl⟩ := A.moduleCat_homologyπ_surjective q β
  have native_class := T.singularCup_homologyπ K u μ p q n hpq a b
  have integral_class := T.singularCup_homologyπ ℤ TauCeti.integralCoeffComul m
    p q n hpq (z p a) (z q b)
  rw [native_class, class_image, class_image, class_image, integral_class]
  apply congrArg (I.homologyπ n)
  apply I.moduleCat_iCycles_injective n
  have native_cochain := TauCeti.ChainComplex.iCycles_cupCycles
    (T.alexanderWhitneyDiagonal u) μ p q n hpq a b
  have integral_cochain := TauCeti.ChainComplex.iCycles_cupCycles
    (T.alexanderWhitneyDiagonal TauCeti.integralCoeffComul) m p q n hpq (z p a) (z q b)
  rw [cochain_image, native_cochain, integral_cochain, cochain_image, cochain_image]
  apply SSet.chainComplex_hom_ext
  intro σ
  apply (cancel_epi TauCeti.integralCoeffIso.inv).1
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  let φ := A.iCycles p a
  let ψ := A.iCycles q b
  change (e.hom.f n (TauCeti.ChainComplex.cupCochain K
      (T.alexanderWhitneyDiagonal u) μ p q n hpq φ ψ)).hom
        ((X.ιChainComplex (R := B) σ).hom (TauCeti.integralCoeffIso.inv 1)) =
    (TauCeti.ChainComplex.cupCochain ℤ
      (T.alexanderWhitneyDiagonal TauCeti.integralCoeffComul) m p q n hpq
        (e.hom.f p φ) (e.hom.f q ψ)).hom
        ((X.ιChainComplex (R := B) σ).hom (TauCeti.integralCoeffIso.inv 1))
  rw [TauCeti.integralCoeffIso_inv_apply]
  refine (eval_image n (TauCeti.ChainComplex.cupCochain K
    (T.alexanderWhitneyDiagonal u) μ p q n hpq φ ψ) σ).trans ?_
  let front := X.map (SimplexCategory.subinterval 0 p (by omega)).op σ
  let back := X.map (SimplexCategory.subinterval p q (by omega)).op σ
  let nativeCup := TauCeti.ChainComplex.cupCochain K (T.alexanderWhitneyDiagonal u) μ p q n hpq φ ψ
  have native := (TauCeti.cochainValuesEquiv_apply K U X n nativeCup σ).symm.trans
    ((T.cochainValuesEquiv_cupCochain_alexanderWhitneyDiagonal K p q n hpq φ ψ σ).trans
      (congrArg₂ (fun x y : K => x * y)
        (TauCeti.cochainValuesEquiv_apply K U X p φ front)
        (TauCeti.cochainValuesEquiv_apply K U X q ψ back)))
  let f : B ⟶ V := X.ιChainComplex front ≫ e.hom.f p φ
  let g : B ⟶ V := X.ιChainComplex back ≫ e.hom.f q ψ
  let one : B := ⟨1⟩
  have integral := congrArg (fun (c : B ⟶ V) => c.hom one)
    (T.ιChainComplex_cupCochain_alexanderWhitneyDiagonal (k := ℤ) TauCeti.integralCoeffComul m
      p q n hpq (e.hom.f p φ) (e.hom.f q ψ) σ)
  change _ = m.hom ((f ⊗ₘ g).hom (TauCeti.integralCoeffComul.hom one)) at integral
  have comul_one : TauCeti.integralCoeffComul.hom one = TensorProduct.tmul ℤ one one :=
    (TauCeti.integralCoeffComul_apply one).trans
      (one_smul ℤ (TensorProduct.tmul ℤ one one))
  have tensor_value : (f ⊗ₘ g).hom (TensorProduct.tmul ℤ one one) =
      TensorProduct.tmul ℤ (f.hom one) (g.hom one) :=
    ModuleCat.MonoidalCategory.tensorHom_tmul f g one one
  have mul_value : m.hom (TensorProduct.tmul ℤ (f.hom one) (g.hom one)) =
      f.hom one * g.hom one :=
    LinearMap.mul'_apply (R := ℤ)
  rw [comul_one, tensor_value, mul_value] at integral
  have factors := congrArg₂ (fun x y : K => x * y)
    (eval_image p φ front) (eval_image q ψ back)
  exact native.trans (factors.symm.trans integral.symm)

end HodgeAtoms
