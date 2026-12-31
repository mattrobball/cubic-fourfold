module

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.orbit_overlap
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.tensor_field_weight
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_affine_bundle_equiv

public noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

/-- Field overlap scalars on the nth tensor power are nth powers. -/
theorem stackLineNatPow_field_vector (Q : StackInGroupoids.{0}) (L : StackFiniteLocallyFreeModule Q)
    (hL : ∀ (y : Q.toSchPseudofunctor.CoGrothendieck) (t : y.base), (L.pullback y).rank t = 1)
    (K : Type) [Field K] (x : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩)
    (n : ℕ) :
    let y : Q.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of K), x⟩
    ∀ (v : L.carrier.val.obj (op y)), v ≠ 0 →
      let R := TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Q.toSchPseudofunctor Q.isGroupoid)
      let P := stackLineNatPow L n
      ∃ s : P.carrier.val.obj (op y), s ≠ 0 ∧
        ∀ (F : Type) [Field F] (z : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
          let w : Q.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
          ∀ (f g : w ⟶ y) (t : (R.obj.obj (op w))ˣ),
            L.carrier.val.map g.op v = t.val • L.carrier.val.map f.op v →
            P.carrier.val.map g.op s = (t ^ n).val • P.carrier.val.map f.op s := by
    intro y v hv R
    induction n with
    | zero =>
      rw [stackLineNatPow_zero]
      obtain ⟨e⟩ := stackFiniteLocallyFree_unit_carrierIso Q
      let s := _root_.PresheafOfModules.unitHomEquiv _ e.inv.val
      refine ⟨s.1 (op y), ?_, ?_⟩
      · intro hz
        have he : e.hom.val.app (op y) (s.1 (op y)) = (1 : R.obj.obj (op y)) :=
          congrArg (fun a => a.val.app (op y) (1 : R.obj.obj (op y))) e.inv_hom_id
        rw [hz, map_zero] at he
        let E := specSectionScalar (Q := Q) x
        apply (zero_ne_one : (0 : K) ≠ 1)
        apply E.injective
        rw [map_zero, map_one]
        exact he
      · intro F _ z w f g t _
        rw [pow_zero, Units.val_one, one_smul]
        exact (s.2 g.op).trans (s.2 f.op).symm
    | succ n ih =>
      obtain ⟨a, ha, htrans⟩ := ih
      rw [stackLineNatPow_succ]
      obtain ⟨b, hb, hprod⟩ := stackFiniteLocallyFree_tensor_field_weight Q
        (stackLineNatPow L n) L (stackLineNatPow_rank_one L hL n) hL K x a v ha hv
      refine ⟨b, hb, ?_⟩
      intro F _ z w f g t ht
      rw [pow_succ', Units.val_mul]
      exact hprod F z f g (t ^ n) t (htrans F z f g t ht) ht

/-- A scalar coboundary for the mth power yields an invariant field vector. -/
theorem stackLineNatPow_field_weight (Q : StackInGroupoids.{0}) (L : StackFiniteLocallyFreeModule Q)
    (hL : ∀ (y : Q.toSchPseudofunctor.CoGrothendieck) (t : y.base), (L.pullback y).rank t = 1)
    (K : Type) [Field K] (x : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩)
    (m : ℕ) (b : K) (hb : b ≠ 0) :
    let y : Q.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of K), x⟩
    ∀ (v : L.carrier.val.obj (op y)), v ≠ 0 →
      (∀ (F : Type) [Field F] (z : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
        let w : Q.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
        ∀ f g : w ⟶ y, ∃ l r : K →+* F, ∃ t : Fˣ,
          f.base = Spec.map (CommRingCat.ofHom l) ∧ g.base = Spec.map (CommRingCat.ofHom r) ∧
          L.carrier.val.map g.op v = specSectionScalar (Q := Q) z t.val • L.carrier.val.map f.op v ∧
          l b * t.val ^ m = r b) →
      ∃ (s : (stackLineNatPow L m).carrier.val.obj (op y)), s ≠ 0 ∧
        ∀ (F : Type) [Field F] (z : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
          let w : Q.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
          ∀ f g : w ⟶ y, (stackLineNatPow L m).carrier.val.map f.op s =
            (stackLineNatPow L m).carrier.val.map g.op s := by
  intro y v hv h
  obtain ⟨a, ha, htrans⟩ := stackLineNatPow_field_vector Q L hL K x m v hv
  let P := stackLineNatPow L m
  refine ⟨specSectionScalar (Q := Q) x b⁻¹ • a, ?_, ?_⟩
  · intro hz
    apply inv_ne_zero hb
    apply specSectionScalar_smul_injective P (x := x) a ha
    simpa only [map_zero, zero_smul] using hz
  intro F instF z w f g
  obtain ⟨l,r,t,hf,hg,ht,e⟩ := h F z f g
  let E := specSectionScalar (Q := Q) z
  let u := Units.map E.toMonoidHom t
  have hu := htrans F z f g u ht
  change P.carrier.val.map f.op _ = P.carrier.val.map g.op _
  rw [specSectionScalar_map P f l hf, specSectionScalar_map P g r hg, hu, smul_smul]
  have eq : r b⁻¹ * t.val ^ m = l b⁻¹ := by
    rw [map_inv₀, map_inv₀, ← e, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero m t.ne_zero), mul_one]
  have eu : (u ^ m).val = E (t.val ^ m) := by rw [Units.val_pow_eq_pow_val, map_pow]; rfl
  rw [eu]
  exact congrArg (fun c => c • P.carrier.val.map f.op a) ((congrArg E eq.symm).trans (map_mul E _ _))

end HodgeAtoms.Stack
