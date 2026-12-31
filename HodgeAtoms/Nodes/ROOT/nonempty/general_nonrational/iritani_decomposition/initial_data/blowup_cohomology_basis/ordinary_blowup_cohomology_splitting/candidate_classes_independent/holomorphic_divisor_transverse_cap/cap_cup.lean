module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Cap.Relative
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Relative
import TauCeti.AlgebraicTopology.Cohomology.Cap.Kronecker
import TauCeti.AlgebraicTopology.Cohomology.Cap.Pushforward
import TauCeti.AlgebraicTopology.Cohomology.GradedCommutativity
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives

public section

open AlgebraicTopology CategoryTheory MonoidalCategory

universe w

namespace HodgeAtoms

variable {K : Type w} [CommRing K]

/-- For a relative class `v` of even degree and absolute classes `a` and `b`, the product
`(a ⌣ v) ⌣ b` is `v ⌣ (a ⌣ b)`. -/
private theorem relativeCup_mul_right (P : TopPair.{w}) (I : ModuleCat.{w} K)
    {n r q s q' m : ℕ} (hn : Even n) (h₀ : r + n = s) (h₁ : s + q = m) (h₂ : n + q' = m)
    (h₃ : r + q = q')
    (v : P.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n)
    (a : P.fst.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) r)
    (b : P.fst.singularCohomology (𝟙_ (ModuleCat.{w} K)) K I q) :
    TauCeti.ChainComplex.cup K (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{w} K))).inv)
        (λ_ I).hom s q m h₁
        (P.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ (𝟙_ (ModuleCat.{w} K))).hom
          r n s h₀ a v) b =
      TauCeti.ChainComplex.cup K (P.alexanderWhitneyDiagonal (λ_ (𝟙_ (ModuleCat.{w} K))).inv)
        (λ_ I).hom n q' m h₂ v
        (P.fst.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ I).hom r q q' h₃ a b) := by
  subst h₀ h₃
  have hu : (λ_ (𝟙_ (ModuleCat.{w} K))).inv ≫ (β_ (𝟙_ (ModuleCat.{w} K)) (𝟙_ _)).hom =
      (λ_ (𝟙_ (ModuleCat.{w} K))).inv := by
    rw [braiding_tensorUnit_right, ← unitors_equal, Iso.hom_inv_id, Category.comp_id]
  have hμ := braiding_leftUnitor I
  have hassoc : (λ_ (𝟙_ (ModuleCat.{w} K))).inv ≫ (λ_ (𝟙_ (ModuleCat.{w} K))).inv ▷ 𝟙_ _ ≫
      (α_ (𝟙_ (ModuleCat.{w} K)) (𝟙_ _) (𝟙_ _)).hom =
      (λ_ (𝟙_ (ModuleCat.{w} K))).inv ≫ 𝟙_ (ModuleCat.{w} K) ◁ (λ_ (𝟙_ _)).inv := by
    rw [← leftUnitor_inv_naturality, leftUnitor_tensor_inv]
  have hassocμ : (ρ_ I).hom ▷ 𝟙_ (ModuleCat.{w} K) ≫ (ρ_ I).hom =
      (α_ I (𝟙_ (ModuleCat.{w} K)) (𝟙_ _)).hom ≫ I ◁ (ρ_ (𝟙_ _)).hom ≫ (ρ_ I).hom := by
    simp
  rw [TopPair.singularCup_gradedComm K P hu hμ (by omega) b _,
    TopPair.singularCup_gradedComm K P hu hμ (by omega) _ v,
    ← TopPair.singularCup_assoc K P hassoc hassocμ (add_comm q r) (by omega) rfl (by omega),
    TopCat.singularCup_gradedComm P.fst K (u := (λ_ (𝟙_ (ModuleCat.{w} K))).inv)
      (μ := (λ_ I).hom) hu (by rw [← hμ, SymmetricCategory.symmetry_assoc]) rfl a b,
    map_zsmul, LinearMap.smul_apply, smul_smul, ← pow_add]
  congr 1
  obtain ⟨k, rfl⟩ := hn
  rw [Even.neg_one_pow ⟨q * r + q * k, by ring⟩, Even.neg_one_pow ⟨(r + q) * k, by ring⟩]

/-- **The projection formula for the cap product with a multiple of a relative class of even
degree**: `p₀_*((p₀^*ψ ⌣ v) ⌢ x) = ψ ⌢ p₀_*(v ⌢ x)`. -/
theorem map_singularCap_singularCup (P : TopPair.{w}) {Y : TopCat.{w}} (p₀ : P.fst ⟶ Y)
    {n r q s q' m : ℕ} (hn : Even n) (h₀ : r + n = s) (h₁ : s + q = m) (h₂ : n + q' = m)
    (h₃ : r + q = q')
    (v : P.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) n)
    (ψ : Y.singularCohomology (𝟙_ (ModuleCat.{w} K)) K (𝟙_ (ModuleCat.{w} K)) r)
    (x : (P.singularHomology (𝟙_ (ModuleCat.{w} K)) m : ModuleCat.{w} K)) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) q).obj (𝟙_ _)).map p₀
        (P.singularCap K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ (𝟙_ (ModuleCat.{w} K))).hom
          s q m h₁
          (P.singularCup K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (ρ_ (𝟙_ (ModuleCat.{w} K))).hom
            r n s h₀ (TopCat.singularCohomologyMap p₀ r ψ) v) x) =
      Y.singularCap K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ (𝟙_ (ModuleCat.{w} K))).hom
        r q q' h₃ ψ
        (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) q').obj (𝟙_ _)).map p₀
          (P.singularCap K (λ_ (𝟙_ (ModuleCat.{w} K))).inv (λ_ (𝟙_ (ModuleCat.{w} K))).hom
            n q' m h₂ v x)) := by
  let ι := Injective.ι
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{w} K) q).obj
      (𝟙_ (ModuleCat.{w} K))).obj Y)
  apply (ModuleCat.mono_iff_injective ι).1 inferInstance
  obtain ⟨c, hc⟩ := (Y.singularKronecker_bijective K (R := 𝟙_ (ModuleCat.{w} K)) q).2 ι
  rw [← hc]
  rw [← ConcreteCategory.comp_apply, ← TopCat.singularKronecker_naturality,
    ← ConcreteCategory.comp_apply, TopPair.singularCap_comp_singularKronecker,
    relativeCup_mul_right P _ hn h₀ h₁ h₂ h₃, TopCat.singularCup_naturality]
  symm
  rw [← ConcreteCategory.comp_apply, TopCat.singularCap_comp_singularKronecker,
    ← ConcreteCategory.comp_apply, ← TopCat.singularKronecker_naturality,
    ← ConcreteCategory.comp_apply, TopPair.singularCap_comp_singularKronecker]

end HodgeAtoms
