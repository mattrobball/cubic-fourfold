module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus
public import Hironaka.Scheme.BlowUp.AffineAlgebra
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.chart_ring
import HodgeAtoms.Nodes.«def».normalized_blow_up.dominant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.projective_realization.blowup_algebra_equiv
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizingComplexRestrictDiagonal
import TauCeti.AlgebraicGeometry.Scheme.Normal

/-!
# Charts of a normalized blow-up on schemes isomorphic to open subschemes

The coordinate ring of the chart of a normalized blow-up, for an affine scheme `V` with an open
immersion onto an affine open of the base and a scheme `V'` with an open immersion onto the locus
where a given function generates the ideal.
-/

public section

open AlgebraicGeometry CategoryTheory

universe u

namespace HodgeAtoms

/-- Transport of an integral homomorphism from an affine blow-up algebra along an isomorphism of
the base rings. -/
private theorem exists_affineBlowUpAlgebra_transport {R R' S : Type u} [CommRing R] [CommRing R']
    [IsDomain R'] [CommRing S] (e₀ : R ≃+* R') {J : Ideal R} {a : R} (ha : a ∈ J) (ha₀ : a ≠ 0)
    (κ : affineBlowUpAlgebra J a →+* S) (hκ : κ.IsIntegral) :
    ∃ κ' : affineBlowUpAlgebra (J.map e₀.toRingHom) (e₀ a) →+* S, κ'.IsIntegral ∧
      ∀ r, κ' (algebraMap _ _ (e₀ r)) = κ (algebraMap _ _ r) := by
  have ha' : e₀ a ∈ J.map e₀.toRingHom := Ideal.mem_map_of_mem e₀.toRingHom ha
  have h0 : e₀ a ≠ 0 := (map_ne_zero_iff e₀ e₀.injective).mpr ha₀
  have hreg : algebraMap R' (affineBlowUpAlgebra (J.map e₀.toRingHom) (e₀ a)) (e₀ a) ∈
      nonZeroDivisors _ := affineBlowUpAlgebra.algebraMap_mem_nonZeroDivisors
  have hinj : Function.Injective
      (algebraMap R' (affineBlowUpAlgebra (J.map e₀.toRingHom) (e₀ a))) := by
    intro x y hxy
    exact IsLocalization.injective (Localization.Away (e₀ a))
      (powers_le_nonZeroDivisors_of_noZeroDivisors h0) (congrArg Subtype.val hxy)
  obtain ⟨e, he⟩ := exists_affineBlowUpAlgebra_ringEquiv
    ((algebraMap R' (affineBlowUpAlgebra (J.map e₀.toRingHom) (e₀ a))).comp e₀.toRingHom)
    (hinj.comp e₀.injective) ha hreg (by
      rw [← Ideal.map_map]
      exact affineBlowUpAlgebra.map_algebraMap_eq_span_singleton ha') (by
      intro x
      obtain ⟨k, y, hy, hxy⟩ := (affineBlowUpAlgebra.mem_iff ha' x.1).1 x.2
      rw [← Ideal.map_pow] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := (Ideal.mem_map_of_equiv e₀ y).mp hy
      refine ⟨k, y₀, hy₀, Subtype.ext ?_⟩
      exact hxy)
  refine ⟨κ.comp e.symm.toRingHom,
    (RingHom.isIntegral_of_surjective _ e.symm.surjective).trans _ _ hκ, fun r => ?_⟩
  exact congrArg κ ((e.symm_apply_eq).mpr (he r).symm)

/-- A dominant morphism from an integral scheme to a reduced one is injective on functions, also
after restriction to a nonempty open. -/
private theorem appLE_injective_of_isDominant {X X' : Scheme.{u}} [IsReduced X] [IsIntegral X']
    (f : X' ⟶ X) [IsDominant f] (U : X.Opens) (O : X'.Opens) [Nonempty O] (h : O ≤ f ⁻¹ᵁ U) :
    Function.Injective (f.appLE U O h) := by
  rw [injective_iff_map_eq_zero]
  intro r hr
  have h1 : f.app U r = 0 := by
    apply map_injective_of_isIntegral X' (homOfLE h)
    rw [map_zero]
    exact hr
  have h2 : f ⁻¹ᵁ X.basicOpen r = ⊥ := by
    rw [f.preimage_basicOpen, h1, Scheme.basicOpen_zero]
  refine (basicOpen_eq_bot_iff r).mp ?_
  by_contra h3
  obtain ⟨x, hx⟩ := Set.ne_empty_iff_nonempty.mp fun h4 =>
    h3 (TopologicalSpace.Opens.ext (h4 : (X.basicOpen r : Set X) = ∅))
  obtain ⟨_, hy, y, rfl⟩ := f.denseRange.inter_open_nonempty _ (X.basicOpen r).isOpen ⟨x, hx⟩
  exact (h2.le (show y ∈ f ⁻¹ᵁ X.basicOpen r from hy) : y ∈ (⊥ : X'.Opens))

/-- Let `f : X' ⟶ X` be the normalized blow-up of an ideal on a normal scheme, `i : V ⟶ X` an open
immersion onto an affine open `U` and `i' : V' ⟶ X'` an open immersion onto the locus where the
function `m` of the ideal generates the pulled back ideal, with an induced morphism `f' : V' ⟶ V`.
Then the functions on `V'` are integral over the affine blow-up algebra of `m` over the functions on
`V`, every function on `V'` becomes the pullback of a function on `V` after multiplication by a
power of `m`, the functions on `V` inject into the functions on `V'`, and the latter are integrally
closed. -/
theorem IsNormalizedBlowUp.exists_chart_ringHom_of_isOpenImmersion {X X' V V' : Scheme.{u}}
    [IsIntegral X] [Stacks.AlgebraicGeometry.IsNormal X] {I : X.IdealSheafData} {f : X' ⟶ X}
    (hf : IsNormalizedBlowUp I f) (U : X.affineOpens) {m : Γ(X, U.1)} (hm : m ∈ I.ideal U)
    (i : V ⟶ X) [IsOpenImmersion i] (hi : i ''ᵁ ⊤ = U.1) (hU : ⊤ ≤ i ⁻¹ᵁ U.1) (i' : V' ⟶ X')
    [IsOpenImmersion i'] (hi' : ((i' ''ᵁ ⊤ : X'.Opens) : Set X') = generatorLocus I f U m)
    [Nonempty V'] (f' : V' ⟶ V) (hf' : f' ≫ i = i' ≫ f) :
    ∃ κ : affineBlowUpAlgebra ((I.ideal U).map (i.appLE U.1 ⊤ hU).hom) (i.appLE U.1 ⊤ hU m) →+*
        Γ(V', ⊤),
      κ.IsIntegral ∧ (∀ a, κ (algebraMap _ _ a) = f'.appTop a) ∧
      (∀ e, ∃ (k : ℕ) (a : Γ(V, ⊤)), f'.appTop (i.appLE U.1 ⊤ hU m) ^ k * e = f'.appTop a) ∧
      f'.appTop (i.appLE U.1 ⊤ hU m) ≠ 0 ∧ Function.Injective f'.appTop ∧
      IsIntegrallyClosed Γ(V', ⊤) := by
  obtain ⟨hint, hnormal, -⟩ := (isNormalizedBlowUp_iff I f).mp hf
  have hdom : IsDominant f := hf.isDominant
  let O : X'.Opens := i' ''ᵁ ⊤
  have hOle : O ≤ f ⁻¹ᵁ U.1 := fun x hx => ((mem_generatorLocus_iff _ _ _ _ _).mp (hi'.le hx)).1
  have hOaff : IsAffineOpen O := by
    obtain ⟨O', hO', h1⟩ := hf.exists_isAffineOpen_generatorLocus U hm
    have h2 : O = O' := TopologicalSpace.Opens.ext (hi'.trans h1.symm)
    exact h2 ▸ hO'
  have hOne : Nonempty O := by
    obtain ⟨v⟩ := ‹Nonempty V'›
    exact ⟨⟨i' v, v, trivial, rfl⟩⟩
  have hO₁ : (⊤ : V'.Opens) ≤ i' ⁻¹ᵁ O := (i'.preimage_image_eq ⊤).ge
  have iso₁ : IsIso (i.appLE U.1 ⊤ hU) :=
    Stacks.AlgebraicGeometry.Scheme.Hom.DiagonalOpen.isIso_appLE_of_image_eq i hi hU
  have iso₂ : IsIso (i'.appLE O ⊤ hO₁) :=
    Stacks.AlgebraicGeometry.Scheme.Hom.DiagonalOpen.isIso_appLE_of_image_eq i' rfl hO₁
  let e₀ : Γ(X, U.1) ≃+* Γ(V, ⊤) := (asIso (i.appLE U.1 ⊤ hU)).commRingCatIsoToRingEquiv
  let e₁ : Γ(X', O) ≃+* Γ(V', ⊤) := (asIso (i'.appLE O ⊤ hO₁)).commRingCatIsoToRingEquiv
  have hcomp : i.appLE U.1 ⊤ hU ≫ f'.appTop = f.appLE U.1 O hOle ≫ i'.appLE O ⊤ hO₁ := by
    have h1 : f'.appTop = f'.appLE ⊤ ⊤ le_top := f'.app_eq_appLE
    refine (congrArg (i.appLE U.1 ⊤ hU ≫ ·) h1).trans ((Scheme.Hom.appLE_comp_appLE ..).trans
      (Eq.trans ?_ (Scheme.Hom.appLE_comp_appLE ..).symm))
    simp only [hf']
  have he : ∀ r, f'.appTop (e₀ r) = e₁ (f.appLE U.1 O hOle r) := fun r =>
    ConcreteCategory.congr_hom hcomp r
  have hm₀ : f.appLE U.1 O hOle m ≠ 0 :=
    hf.appLE_ne_zero U hm hi'.le ⟨_, hOne.some.2⟩ hOle
  have hne : Nonempty V := ⟨f' (Classical.arbitrary V')⟩
  have hintV : IsIntegral V := isIntegral_of_isOpenImmersion i
  obtain ⟨κ, hκ, hκA⟩ := hf.exists_isIntegral_affineBlowUpAlgebra U hm hi' hOle
  obtain ⟨κ', hκ', hκA'⟩ := exists_affineBlowUpAlgebra_transport e₀ hm
    (fun h => hm₀ (by rw [h, map_zero])) (e₁.toRingHom.comp κ)
    (hκ.trans _ _ (RingHom.isIntegral_of_surjective _ e₁.surjective))
  refine ⟨κ', hκ', fun a => ?_, fun e => ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := e₀.surjective a
    exact (hκA' r).trans ((congrArg e₁ (hκA r)).trans (he r).symm)
  · obtain ⟨e', rfl⟩ := e₁.surjective e
    obtain ⟨k, a, ha⟩ := hf.exists_pow_mul_eq_appLE U hm hi' hOle e'
    refine ⟨k, e₀ a, ?_⟩
    have h1 : f'.appTop (i.appLE U.1 ⊤ hU m) = e₁ (f.appLE U.1 O hOle m) := he m
    rw [h1, he, ← ha, map_mul, map_pow]
  · have h1 : f'.appTop (i.appLE U.1 ⊤ hU m) = e₁ (f.appLE U.1 O hOle m) := he m
    rw [h1]
    exact (map_ne_zero_iff e₁ e₁.injective).mpr hm₀
  · intro a b hab
    obtain ⟨r, rfl⟩ := e₀.surjective a
    obtain ⟨s, rfl⟩ := e₀.surjective b
    rw [he, he] at hab
    exact congrArg e₀ (appLE_injective_of_isDominant f U.1 O hOle (e₁.injective hab))
  · have hnorm : TauCeti.AlgebraicGeometry.IsNormalScheme X' :=
      ⟨fun _ => inferInstance, hnormal⟩
    have h1 : IsIntegrallyClosed Γ(X', O) := hnorm.isIntegrallyClosed_of_isAffineOpen hOaff
    exact IsIntegrallyClosed.of_equiv e₁

end HodgeAtoms
