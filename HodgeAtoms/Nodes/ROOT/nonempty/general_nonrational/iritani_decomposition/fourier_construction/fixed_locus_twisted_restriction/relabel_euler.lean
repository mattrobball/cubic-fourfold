module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.euler_nilpotent
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.pullback_chernClass_isNilpotent
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pair_unit
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane_surj.main
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_action_quotient_projection_public.trivialActionQuotientProjection
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack

universe u
variable {k : Type u} [Field k] {r : ℕ}
set_option quotPrecheck false
local notation "Λ" => Localization (equivariantChowDenominators r)
local notation "Cap" X:max => Module.End Λ (LocalizedEquivariantChow X)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Euler caps with distinct weights are paired when their character scalars
are paired and the underlying ordinary Chern operators are paired. -/
theorem bigJFixed_relabel_factor (X : AffineEquivariantDMStack k r)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) X.stack X.action).X)
    (d : ℕ) (χ χ' : ULift.{u} (Fin r) →₀ ℤ) (A : Subring (Cap X × Cap X))
    (h : ∀ j ≤ d, (localizedEquivariantChernCap X V j, localizedEquivariantChernCap X V j) ∈ A) :
    let w := fun ψ : ULift.{u} (Fin r) →₀ ℤ => algebraMap (EquivariantChowCoefficients.{u} r) Λ
      (equivariantChowCharacterGenerator ψ)
    (algebraMap Λ (Cap X) (w χ), algebraMap Λ (Cap X) (w χ')) ∈ A →
    (localizedEquivariantChowCap X (characterWeightEulerFactor X V d χ),
      localizedEquivariantChowCap X (characterWeightEulerFactor X V d χ')) ∈ A := by
  intro w hw
  have expansion (ψ : ULift.{u} (Fin r) →₀ ℤ) (Z : AffineEquivariantDMStack k r)
      (E : StackFiniteLocallyFreeModule (stackActionQuotient
        (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) Z.stack Z.action).X) :
      localizedEquivariantChowCap Z (characterWeightEulerFactor Z E d ψ) =
        ∑ j ∈ Finset.range (d+1), localizedEquivariantChernCap Z E j *
          (algebraMap Λ (Cap Z) (w ψ)) ^ (d-j) := by
    unfold characterWeightEulerFactor
    rw [localizedEquivariantChowCap_finset_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hc : localizedEquivariantChowCap Z
        (equivariantChowCoefficientMap Z (equivariantChowCharacterGenerator ψ)) =
        algebraMap Λ (Cap Z) (w ψ) :=
      LinearMap.ext fun z => localizedEquivariantChowCap_coefficientMap Z _ z
    rw [localizedEquivariantChowCap_mul, localizedEquivariantChowCap_pow,
      localizedEquivariantChowCap_homogeneousOperation, localizedEquivariantChernCap_eq, hc]
  let f := fun j => (localizedEquivariantChernCap X V j, localizedEquivariantChernCap X V j) *
    (algebraMap Λ (Cap X) (w χ), algebraMap Λ (Cap X) (w χ')) ^ (d-j)
  have hf : ∑ j ∈ Finset.range (d+1), f j ∈ A :=
    A.sum_mem fun j hj => A.mul_mem (h j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
      (A.pow_mem hw _)
  refine Eq.mp (congrArg (fun a => a ∈ A) ?_) hf
  apply Prod.ext
  · rw [Prod.fst_sum, expansion χ X V]
    simp only [f, Prod.fst_mul, Prod.pow_fst]
  · rw [Prod.snd_sum, expansion χ' X V]
    simp only [f, Prod.snd_mul, Prod.pow_snd]

/-- A nilpotent perturbation of two scalar units with equal images has
paired inverses whenever the comparison ring contains compatible scalars. -/
theorem bigJFixed_relabel_unit {D R M : Type*} [CommRing D] [CommRing R] [Ring M] [Algebra D M]
    (c e : D →+* R) (A : Subring (M × M))
    (hs : ∀ p q, c p = e q → (algebraMap D M p, algebraMap D M q) ∈ A)
    {a b : D} (ha : IsUnit a) (hb : IsUnit b) (he : c a = e b)
    {m n : M} (hm : (m,n) ∈ A) (hn : IsNilpotent (m - algebraMap D M a))
    (hn' : IsNilpotent (n - algebraMap D M b)) :
    ∃ (x y : Mˣ), ↑x = m ∧ ↑y = n ∧ (↑x, ↑y) ∈ A ∧ (↑x⁻¹, ↑y⁻¹) ∈ A := by
  let t := ha.unit
  let u := hb.unit
  have heq : c t = e u := he
  have hi : c (↑t⁻¹ : D) = e (↑u⁻¹ : D) := by
    have hmap : Units.map c.toMonoidHom t = Units.map e.toMonoidHom u := Units.ext heq
    exact congrArg (fun v : Rˣ => (↑v⁻¹ : R)) hmap
  let x := Units.map (algebraMap D M).toMonoidHom t
  let y := Units.map (algebraMap D M).toMonoidHom u
  obtain ⟨p,q,hp,hq,hi'⟩ := bigJFixed_pair_unit A x y _ _ (hs _ _ heq)
    (hs _ _ hi) hm hn hn'
    (Algebra.commute_algebraMap_right a _) (Algebra.commute_algebraMap_right b _)
  exact ⟨p,q,hp,hq,by rw [hp,hq]; exact hm,hi'⟩

/-- On an arbitrary equivariant stack with nilpotent positive ordinary caps,
compatible weights give a pair of units preserving the comparison ring. -/
theorem bigJFixed_relabel_nilpotent (X : AffineEquivariantDMStack k r)
    (V : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin r))) X.stack X.action).X)
    (d : ℕ) (χ χ' : ULift.{u} (Fin r) →₀ ℤ) (hχ : χ ≠ 0) (hχ' : χ' ≠ 0)
    (hv : ∀ x, ∀ t : x.base, (V.pullback x).rank t = d)
    (hnil : ∀ j, 1 ≤ j → IsNilpotent (localizedEquivariantChernCap X V j))
    {R : Type*} [CommRing R] (c e : Λ →+* R) :
    let w := fun ψ : ULift.{u} (Fin r) →₀ ℤ => algebraMap (EquivariantChowCoefficients.{u} r) Λ
      (equivariantChowCharacterGenerator ψ)
    c (w χ) = e (w χ') →
    ∀ A : Subring (Cap X × Cap X),
      (∀ p q, c p = e q → (algebraMap Λ (Cap X) p, algebraMap Λ (Cap X) q) ∈ A) →
      (∀ j ≤ d, (localizedEquivariantChernCap X V j, localizedEquivariantChernCap X V j) ∈ A) →
      ∃ (x y : (Cap X)ˣ),
        ↑x = localizedEquivariantChowCap X (characterWeightEulerFactor X V d χ) ∧
        ↑y = localizedEquivariantChowCap X (characterWeightEulerFactor X V d χ') ∧
        (↑x, ↑y) ∈ A ∧ (↑x⁻¹, ↑y⁻¹) ∈ A := by
  intro w he A hs h
  have hm := bigJFixed_relabel_factor X V d χ χ' A h (hs _ _ he)
  have hn := fun ψ => bigJFixed_euler_nilpotent X V d ψ hv hnil
  exact bigJFixed_relabel_unit c e A hs
    ((show IsUnit (w χ) from isUnit_algebraMap_characterGenerator hχ).pow d)
    ((show IsUnit (w χ') from isUnit_algebraMap_characterGenerator hχ').pow d)
    (by rw [map_pow, map_pow, he]) hm (hn χ) (hn χ')

/-- Reparametrizing a moving weight preserves the pair of Euler caps and
their inverses in any subring comparing the two character substitutions. -/
theorem bigJFixed_relabel_euler
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (hF : IsSeparatedDMFiniteType (OnBase F))
    {a : _} (ha : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) a)
    (B : StackFiniteLocallyFreeModule (OnBase F).X)
    (d : ℕ) (χ χ' : ULift.{u} (Fin r) →₀ ℤ) (hχ : χ ≠ 0) (hχ' : χ' ≠ 0)
    (hB : ∀ x, ∀ t : x.base, (B.pullback x).rank t = d)
    {R : Type*} [CommRing R] (c e : Λ →+* R) :
    let X := trivialEquivariantDMStack F hF r
    let V := stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T F a ha).left B
    let w := fun ψ : ULift.{u} (Fin r) →₀ ℤ => algebraMap (EquivariantChowCoefficients.{u} r) Λ
      (equivariantChowCharacterGenerator ψ)
    c (w χ) = e (w χ') →
    ∀ A : Subring (Cap X × Cap X),
      (∀ p q, c p = e q → (algebraMap Λ (Cap X) p, algebraMap Λ (Cap X) q) ∈ A) →
      (∀ j ≤ d, (localizedEquivariantChernCap X V j, localizedEquivariantChernCap X V j) ∈ A) →
      ∃ (x y : (Cap X)ˣ),
        ↑x = localizedEquivariantChowCap X (characterWeightEulerFactor X V d χ) ∧
        ↑y = localizedEquivariantChowCap X (characterWeightEulerFactor X V d χ') ∧
        (↑x, ↑y) ∈ A ∧ (↑x⁻¹, ↑y⁻¹) ∈ A := by
  have hsurj : ∀ (Y : StackOver (Spec (CommRingCat.of k)))
      (hY : IsSeparatedDMFiniteType Y) (n : ℕ), projProductHyperplanePullbackSurj k Y hY n :=
    fun Y hY n => projProductHyperplanePullbackSurj_holds Y hY n
  dsimp only
  exact bigJFixed_relabel_nilpotent (trivialEquivariantDMStack F hF r) _ d χ χ' hχ hχ'
    (stackFiniteLocallyFree_pullback_rank (trivialActionQuotientProjection T F a ha).left B d hB)
    (fun j hj => pullback_chernClass_isNilpotent F hF ha B d hB j hj hsurj) c e

end HodgeAtoms
