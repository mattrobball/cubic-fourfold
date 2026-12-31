module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.CategoryTheory.Localization.SmallShiftedHom
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Regular.Category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.finite_projective_twist_resolution.graded_hilbert_syzygy.koszul.weakly_regular_sequence_bounded_resolution
import StacksFrontier.AlgebraicGeometry.RegularSequence.ExtVanishing
import StacksFrontier.AlgebraicGeometry.RegularSequence.ExtVanishingAffine
import TauCeti.Algebra.Category.ModuleCat.AB
import TauCeti.Algebra.Homology.Ext.Projective.Resolution
import TauCeti.Algebra.Module.Projective.FreeComplement
import TauCeti.CategoryTheory.Abelian.Projective.Dimension
import TauCeti.RingTheory.Regular.RegularSequence

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

universe u

section standardExtHelper

attribute [local instance] HasExt.standard

/-- Low-degree vanishing: `Ext^q(N, E) = 0` for `q < length` when the sequence annihilates `N`
and is weakly regular on `E`. -/
private theorem subsingleton_ext_of_isWeaklyRegular_moduleCat {A : Type u} [CommRing A]
    (N : ModuleCat.{u} A) :
    ∀ (rs : List A) (E : ModuleCat.{u} A),
      (∀ a ∈ rs, ∀ n : N, a • (n : N) = 0) →
        RingTheory.Sequence.IsWeaklyRegular (E : Type u) rs →
          ∀ q, q < rs.length → Subsingleton (Abelian.Ext N E q) := by
  intro rs
  induction rs with
  | nil => intro E _ _ q hq; simp at hq
  | cons a rs ih =>
    intro E hann hreg q hq
    have hreg' := (RingTheory.Sequence.isWeaklyRegular_cons_iff
      (M := (E : Type u)) a rs).1 hreg
    have haN : ∀ n : N, a • (n : N) = 0 := fun n => hann a List.mem_cons_self n
    have hsmulN : (a • 𝟙 N : N ⟶ N) = 0 := by
      ext n; exact haN n
    have hkill : ∀ (p : ℕ) (x : Abelian.Ext N E p),
        x.comp (Abelian.Ext.mk₀ (a • 𝟙 E)) (add_zero p) = 0 := by
      intro p x
      have key : a • x = (Abelian.Ext.mk₀ (a • 𝟙 N)).comp x (zero_add p) := by
        rw [Abelian.Ext.mk₀_smul, Abelian.Ext.smul_comp, Abelian.Ext.mk₀_id_comp]
      have hx : a • x = 0 := by
        rw [key, hsmulN, Abelian.Ext.mk₀_zero, Abelian.Ext.zero_comp]
      simpa [Abelian.Ext.smul_eq_comp_mk₀] using hx
    have hSE : (E.smulShortComplex a).ShortExact := hreg'.1.smulShortComplex_shortExact
    have : Mono (a • 𝟙 E) := by
      simpa [ModuleCat.smulShortComplex_f_eq_smul_id] using hSE.mono_f
    obtain _ | n := q
    · exact Stacks.RegularSequence.subsingleton_ext_zero_of_mono N (a • 𝟙 E) (hkill 0)
    · -- Inductive step via the LES of `0 → E -a→ E → E/aE → 0`
      refine subsingleton_of_forall_eq 0 fun x => ?_
      obtain ⟨x₃, hx₃⟩ :=
        Abelian.Ext.covariant_sequence_exact₁ N hSE x (hkill (n + 1) x) (n₀ := n) rfl
      have hquot : Subsingleton (Abelian.Ext N (E.smulShortComplex a).X₃ n) :=
        ih (E.smulShortComplex a).X₃
          (fun s hs m => hann s (List.mem_cons_of_mem a hs) m)
          hreg'.2 n (by simpa using Nat.succ_lt_succ_iff.mp hq)
      have hx₃0 : x₃ = 0 := Subsingleton.elim _ _
      rw [hx₃0, Abelian.Ext.zero_comp] at hx₃
      exact hx₃.symm

end standardExtHelper

/-- Negative-degree `SmallShiftedHom` between degree-zero modules is a subsingleton. -/
private theorem subsingleton_smallShiftedHom_single_of_neg {A : Type u} [CommRing A]
    (X Y : ModuleCat.{u} A) (k : ℤ) (hk : k < 0) :
    Subsingleton
      (Localization.SmallShiftedHom
        (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
        ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj X)
        ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj Y) k) := by
  let : HasDerivedCategory (ModuleCat.{u} A) := HasDerivedCategory.standard _
  let W := HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)
  let XP := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj X
  let YP := (CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj Y
  have e : Localization.SmallShiftedHom W XP YP k ≃
      ShiftedHom ((DerivedCategory.Q).obj XP) ((DerivedCategory.Q).obj YP) k :=
    Localization.SmallShiftedHom.equiv W DerivedCategory.Q
  refine (Equiv.subsingleton_congr e).mpr ?_
  change Subsingleton
    (ShiftedHom
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj X)
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj Y) k)
  have : (((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj Y)⟦k⟧).IsGE (-k) :=
    DerivedCategory.TStructure.t.isGE_shift
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj Y) 0 k (-k) (by omega)
  exact ⟨fun f g =>
    (DerivedCategory.TStructure.t.zero f 0 (-k) (by omega)).trans
      (DerivedCategory.TStructure.t.zero g 0 (-k) (by omega)).symm⟩

/-- A weakly regular sequence has no Ext outside its length for invertible modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_ext_vanishing"]
theorem weaklyRegularExtVanishing
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f)) :
    ∀ (L : Type u) [AddCommGroup L] [Module A L] [Module.Invertible A L]
      (P : Type u) [AddCommGroup P]
      [Module (A ⧸ Ideal.ofList (List.ofFn f)) P] [Module A P]
      [IsScalarTower A (A ⧸ Ideal.ofList (List.ofFn f)) P]
      [Module.Invertible (A ⧸ Ideal.ofList (List.ofFn f)) P] (r : ℤ),
      r ≠ (c : ℤ) →
        (∀ (_hr : 0 ≤ r)
            (x : Abelian.Ext.{u} (ModuleCat.of A P) (ModuleCat.of A L) r.toNat), x = 0) ∧
        (∀ (_hr : r < 0),
          Subsingleton
            (Localization.SmallShiftedHom
              (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))
              ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A P))
              ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A L))
              r)) := by
  intro L _ _ _ P _ _ _ _ _ r hr
  let I : Ideal A := Ideal.ofList (List.ofFn f)
  have : Module.Projective A L := inferInstance
  have : Module.Flat A L := Module.Flat.of_projective
  have : Module.Projective (A ⧸ I) P := inferInstance
  constructor
  · intro hr0 x
    have hrZ : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    have hneq : r.toNat ≠ c := by
      intro h; exact hr (by rw [← hrZ, h])
    have hann : ∀ a ∈ List.ofFn f, ∀ p : P, a • p = 0 := by
      intro a ha p
      have haI : a ∈ I := by
        rw [show I = Ideal.span (Set.range f) from Ideal.ofList_ofFn f]
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
        exact Ideal.subset_span ⟨i, rfl⟩
      calc
        a • p = (Ideal.Quotient.mk I a) • p := by
          rw [← IsScalarTower.algebraMap_smul (A ⧸ I) a p]; rfl
        _ = (0 : A ⧸ I) • p := by rw [Ideal.Quotient.eq_zero_iff_mem.2 haI]
        _ = 0 := zero_smul _ _
    by_cases hlt : r.toNat < c
    · have hregL : RingTheory.Sequence.IsWeaklyRegular L (List.ofFn f) :=
        Stacks.RegularSequence.isWeaklyRegular_of_flat L hf
      -- Helper is proved under scoped `HasExt.standard`, but elaborates at ambient `Ext.{u}`
      -- (ModuleCat `HasExt.{u}`), matching the locked public statement.
      have hsub :
          Subsingleton
            (Abelian.Ext.{u} (ModuleCat.of A P) (ModuleCat.of A L) r.toNat) :=
        subsingleton_ext_of_isWeaklyRegular_moduleCat (ModuleCat.of A P) (List.ofFn f)
          (ModuleCat.of A L) (fun a ha p => hann a ha p) hregL r.toNat (by simpa using hlt)
      exact Subsingleton.elim x 0
    · -- High degrees: Koszul resolves `A/I` in length `c`, and invertible `P` is a retract
      have hgt : c < r.toNat := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hlt) (Ne.symm hneq)
      obtain ⟨Q, hQ⟩ := weaklyRegularSequenceQuotientHasBoundedProjectiveResolution f hf
      have hpdI : HasProjectiveDimensionLT (ModuleCat.of A (A ⧸ I)) (c + 1) :=
        CategoryTheory.ProjectiveResolution.hasProjectiveDimensionLT Q (c + 1) fun i hi =>
          hQ i (Nat.lt_of_succ_le hi)
      -- Invertible ⇒ finite projective ⇒ retract of a finite free `(A/I)`-module
      have : Module.Finite (A ⧸ I) P := inferInstance
      obtain ⟨n, π, σ, -, -, hπσ⟩ :=
        Module.Finite.exists_comp_eq_id_of_projective (A ⧸ I) P
      -- As `A`-modules, `P` is a retract of `(Fin n → A/I)`
      let F : ModuleCat.{u} A := ModuleCat.of A (Fin n → A ⧸ I)
      have hretract : Retract (ModuleCat.of A P) F :=
        { i := ModuleCat.ofHom (σ.restrictScalars A)
          r := ModuleCat.ofHom (π.restrictScalars A)
          retract := by
            ext p
            exact congrArg (fun g : P →ₗ[A ⧸ I] P => g p) hπσ }
      have hpdF : HasProjectiveDimensionLT F (c + 1) := by
        let Xi : Fin n → ModuleCat.{u} A := fun _ => ModuleCat.of A (A ⧸ I)
        have hpdB : HasProjectiveDimensionLT ((⨁ Xi) : ModuleCat.{u} A) (c + 1) :=
          hasProjectiveDimensionLT_of_isColimit_cofan (biproduct.isColimit Xi) (c + 1)
            fun _ => hpdI
        have := hpdB
        exact hasProjectiveDimensionLT_of_iso (ModuleCat.biproductIsoPi Xi) (c + 1)
      have := hpdF
      have hpd : HasProjectiveDimensionLT (ModuleCat.of A P) (c + 1) :=
        hretract.hasProjectiveDimensionLT (c + 1)
      exact Abelian.Ext.eq_zero_of_hasProjectiveDimensionLT x (c + 1) (by omega)
  · intro hrneg
    exact subsingleton_smallShiftedHom_single_of_neg
      (ModuleCat.of A P) (ModuleCat.of A L) r hrneg

end HodgeAtoms
