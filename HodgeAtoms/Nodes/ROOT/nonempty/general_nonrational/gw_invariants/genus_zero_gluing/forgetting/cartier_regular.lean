module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection.RestrictedSection
import Mathlib.RingTheory.Polynomial.Ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_eval_cartier

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

/-- The scheme-theoretic intersection of two sections is symmetric, and
represents equality of the sections after arbitrary base change. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_equalizer"]
theorem forgettingCartier_equalizer {S C : Scheme.{u}} {p : C ⟶ S}
    {δ μ : S ⟶ C} [IsClosedImmersion δ] [IsClosedImmersion μ]
    (hδ : δ ≫ p = 𝟙 S) (hμ : μ ≫ p = 𝟙 S) :
    δ.ker.comap μ = μ.ker.comap δ ∧
    ∀ {T : Scheme.{u}} (z : T ⟶ S), δ.ker.comap μ ≤ z.ker ↔ z ≫ δ = z ≫ μ := by
  have eqn {a b : S ⟶ C} [IsClosedImmersion a] (ha : a ≫ p = 𝟙 S)
      (hb : b ≫ p = 𝟙 S) {T : Scheme.{u}} (z : T ⟶ S) :
      a.ker.comap b ≤ z.ker ↔ z ≫ a = z ≫ b := by
    rw [Stacks.Chow.comap_le_ker_iff, Stacks.Chow.ker_le_ker_iff_exists_comp_eq]
    constructor
    · rintro ⟨v,hv⟩
      have h : v = z := by
        simpa only [Category.assoc, ha, hb, Category.comp_id] using congrArg (· ≫ p) hv
      exact h ▸ hv
    · exact fun h => ⟨z,h⟩
  refine ⟨le_antisymm ?_ ?_, fun z => eqn hδ hμ z⟩
  · let I := μ.ker.comap δ
    have h := (eqn hμ hδ I.subschemeι).mp I.ker_subschemeι.symm.le
    exact ((eqn hδ hμ I.subschemeι).mpr h.symm).trans I.ker_subschemeι.le
  · let I := δ.ker.comap μ
    have h := (eqn hδ hμ I.subschemeι).mp I.ker_subschemeι.symm.le
    exact ((eqn hμ hδ I.subschemeι).mpr h.symm).trans I.ker_subschemeι.le

/-- Regularity on the atlas and the equality test after any pullback. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_parameter_regular"]
theorem forgettingCartier_parameter_regular {A : Type u} [CommRing A] (a : A) :
    let σ (x : A) := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x))
    let r := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a
    ((σ a).ker.comap (σ 0)).IsEffectiveCartier →
    Function.Injective (fun y => y * r) ∧
    ∀ {T : Scheme.{u}} (z : T ⟶ Spec (.of A)), z ≫ σ a = z ≫ σ 0 ↔ z.appTop r = 0 := by
  intro σ r hc
  let I := (σ a).ker.comap (σ 0)
  have hI : I = Scheme.IdealSheafData.ofIdealTop (Ideal.span {r}) := by
    dsimp only [I, σ, r]
    rw [Scheme.Hom.ker_Spec_map, Scheme.IdealSheafData.comap_ofIdealTop_map_ΓSpecIso_inv,
      CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, Polynomial.ker_evalRingHom, Ideal.map_span, Set.image_singleton,
      map_sub, Polynomial.coe_evalRingHom, Polynomial.eval_X, Polynomial.eval_C,
      zero_sub, Ideal.span_singleton_neg, Ideal.map_span, Set.image_singleton]
  have he : I.ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {r} := by
    simp [hI, Scheme.IdealSheafData.ofIdealTop_ideal]
  have hr := hc.isSMulRegular_of_ideal_eq_span_singleton he
  refine ⟨fun x y h => hr (by simpa only [smul_eq_mul, mul_comm r] using h), ?_⟩
  let p := Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A)))
  have sec (x : A) : σ x ≫ p = 𝟙 _ := by
    have h : (Polynomial.evalRingHom x).comp (algebraMap A (Polynomial A)) = RingHom.id A :=
      RingHom.ext fun _ => Polynomial.eval_C
    dsimp only [σ,p]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, h, CommRingCat.ofHom_id, Spec.map_id]
  have : IsClosedImmersion (σ a) := (evalSection_cartier a).1
  have : IsClosedImmersion (σ 0) := (evalSection_cartier (0 : A)).1
  intro T z
  rw [← (forgettingCartier_equalizer (sec a) (sec 0)).2 z]
  change I ≤ z.ker ↔ _
  rw [hI, Scheme.IdealSheafData.ofIdealTop_le_ker_iff, Ideal.span_singleton_le_iff_mem]
  rfl
end HodgeAtoms.Stack
