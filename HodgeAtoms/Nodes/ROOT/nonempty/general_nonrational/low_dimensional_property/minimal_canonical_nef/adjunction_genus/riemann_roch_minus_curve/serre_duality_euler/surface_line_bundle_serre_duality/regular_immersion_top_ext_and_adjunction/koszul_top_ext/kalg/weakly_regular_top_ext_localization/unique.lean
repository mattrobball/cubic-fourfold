module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Localization
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Regular.Flat
public import Mathlib.RingTheory.Regular.RegularSequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.koszul_top_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.annihilator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_localization.powkill
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_top_ext_torsion
import TauCeti.Algebra.Homology.Ext.Basic
import TauCeti.LinearAlgebra.BilinearMap.Multilinear

public section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- Uniqueness of the localization witness: two Koszul top-Ext families satisfying
`weaklyRegularTopExtLocalizationSpec` for the same weakly regular sequence over a
Noetherian ring are equal. The invertibility of `P` gives a finite cover by
elements `g i` (via `weaklyRegularTopExtLocalizedFamily_coverTrivialization`)
at each of which a power of `g i` kills the difference of the two values (via
`weaklyRegularTopExtLocalizedFamily_powKillsDiff`); the sequence ideal also
kills it (`weaklyRegularTopExtTorsion`), so it is zero by
`weaklyRegularTopExtLocalizedFamily_annihilator`. -/
theorem weaklyRegularTopExtLocalizedFamily_unique
    {A : Type u} [CommRing A] [IsNoetherianRing A] {c : ℕ} (f : Fin c → A)
    (_hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (Fam Gam : KoszulTopExtFamily f)
    (hFam : weaklyRegularTopExtLocalizationSpec f Fam)
    (hGam : weaklyRegularTopExtLocalizationSpec f Gam) :
    Fam = Gam := by
  obtain ⟨φF, pf1, pf2, pf3, pf4⟩ := Fam
  obtain ⟨φG, pg1, pg2, pg3, pg4⟩ := Gam
  have hφ : φF = φG := by
    funext L _ _ _ P _ _ _ _ _
    apply LinearEquiv.ext
    intro x
    by_cases hBtriv : Nontrivial (A ⧸ Ideal.ofList (List.ofFn f))
    swap
    · haveI : Subsingleton (A ⧸ Ideal.ofList (List.ofFn f)) :=
        not_nontrivial_iff_subsingleton.mp hBtriv
      haveI : Subsingleton P := ⟨fun a b => by
        have ha : a = 0 := by
          rw [← one_smul (A ⧸ Ideal.ofList (List.ofFn f)) a,
            Subsingleton.elim (1 : A ⧸ Ideal.ofList (List.ofFn f)) 0]
          exact zero_smul _ a
        have hb : b = 0 := by
          rw [← one_smul (A ⧸ Ideal.ofList (List.ofFn f)) b,
            Subsingleton.elim (1 : A ⧸ Ideal.ofList (List.ofFn f)) 0]
          exact zero_smul _ b
        rw [ha, hb]⟩
      have hzP : Limits.IsZero (ModuleCat.of A P) :=
        ModuleCat.isZero_iff_subsingleton.mpr inferInstance
      haveI := TauCeti.subsingleton_ext_of_isZero_left hzP (ModuleCat.of A L) c
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    · obtain ⟨t, ht⟩ :=
        (Module.Invertible.bijective (R := A ⧸ Ideal.ofList (List.ofFn f)) (M := P)).2 1
      have hex : ∃ (n : ℕ)
          (φs : Fin n → (P →ₗ[A ⧸ Ideal.ofList (List.ofFn f)]
            A ⧸ Ideal.ofList (List.ofFn f))) (ps : Fin n → P),
          (∑ i, φs i ⊗ₜ[A ⧸ Ideal.ofList (List.ofFn f)] ps i) = t := by
        clear ht
        induction t using TensorProduct.induction_on with
        | zero => exact ⟨0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by simp⟩
        | tmul φ₀ p₀ => exact ⟨1, fun _ => φ₀, fun _ => p₀, by simp⟩
        | add t₁ t₂ ih1 ih2 =>
          obtain ⟨n₁, φ₁, p₁, hsum1⟩ := ih1
          obtain ⟨n₂, φ₂, p₂, hsum2⟩ := ih2
          refine ⟨n₁ + n₂, Fin.append φ₁ φ₂, Fin.append p₁ p₂, ?_⟩
          rw [Fin.sum_univ_add]
          simp only [Fin.append_left, Fin.append_right]
          rw [hsum1, hsum2]
      obtain ⟨ι, φs, ps, htι⟩ := hex
      have hsumB : ∑ i, φs i (ps i) = 1 := by
        have h1 : contractLeft (A ⧸ Ideal.ofList (List.ofFn f)) P
            (∑ i, φs i ⊗ₜ[A ⧸ Ideal.ofList (List.ofFn f)] ps i) = 1 := by
          rw [htι]
          exact ht
        simp only [map_sum, contractLeft_apply] at h1
        exact h1
      choose g hg using fun i => Ideal.Quotient.mk_surjective (φs i (ps i))
      have hcover_top : Ideal.span (Set.range g) ⊔ Ideal.ofList (List.ofFn f) = ⊤ :=
        weaklyRegularTopExtLocalizedFamily_coverTrivialization f
          (fun i => φs i (ps i)) hsumB g hg
      set z := φF L P x + (-1 : A) • φG L P x with hzdef
      have hper : ∀ i, ∃ k : ℕ, (g i) ^ k • z = 0 := by
        intro i
        exact weaklyRegularTopExtLocalizedFamily_powKillsDiff f
          ⟨φF, pf1, pf2, pf3, pf4⟩ ⟨φG, pg1, pg2, pg3, pg4⟩ hFam hGam
          L P x (φs i) (ps i) (g i) (hg i)
      have hTors := (weaklyRegularTopExtTorsion f ⟨φF, pf1, pf2, pf3, pf4⟩ L P).2
      have hI : ∀ a ∈ Ideal.ofList (List.ofFn f), a • z = 0 := by
        intro a ha
        exact hTors (x := z) (a := ⟨a, ha⟩)
      -- Run the annihilator argument on `φF.symm z` in Ext, where AddCommGroup is immediate.
      set zExt := (φF L P).symm z with hzExt
      have hperExt : ∀ i, ∃ k : ℕ, (g i) ^ k • zExt = 0 := by
        intro i
        obtain ⟨k, hk⟩ := hper i
        refine ⟨k, ?_⟩
        rw [hzExt, ← map_smul, hk, map_zero]
      have hIExt : ∀ a ∈ Ideal.ofList (List.ofFn f), a • zExt = 0 := by
        intro a ha
        rw [hzExt, ← map_smul, hI a ha, map_zero]
      have hzExt0 : zExt = 0 :=
        weaklyRegularTopExtLocalizedFamily_annihilator zExt
          (Ideal.ofList (List.ofFn f)) g hcover_top hIExt hperExt
      have hz : z = 0 := by
        have hre : z = (φF L P) zExt := by
          rw [hzExt, LinearEquiv.apply_symm_apply]
        rw [hre, hzExt0, map_zero]
      have hneg : (-1 : A) • φG L P x + φG L P x = 0 := by
        calc (-1 : A) • φG L P x + φG L P x
            = (-1 : A) • φG L P x + (1 : A) • φG L P x := by rw [one_smul]
          _ = 0 := by rw [← add_smul, neg_add_cancel, zero_smul]
      have hzz : φF L P x = z + φG L P x := by
        rw [hzdef, add_assoc, hneg, add_zero]
      rw [hz, zero_add] at hzz
      exact hzz
  subst hφ
  rfl

/-- Canonicity of the sealed family: any Koszul top-Ext family satisfying
`weaklyRegularTopExtLocalizationSpec` equals `weaklyRegularTopExtLocalizedFamily`.
This is the API users cite instead of projecting the choice in the sealed
definition; it follows from `weaklyRegularTopExtLocalizedFamily_unique` and
`weaklyRegularTopExtLocalizedFamily_meetsSpec`. -/
theorem weaklyRegularTopExtLocalizedFamily_eq_of_spec
    {A : Type u} [CommRing A] [IsNoetherianRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f))
    (Fam : KoszulTopExtFamily f)
    (hFam : weaklyRegularTopExtLocalizationSpec f Fam) :
    Fam = weaklyRegularTopExtLocalizedFamily f hf :=
  weaklyRegularTopExtLocalizedFamily_unique f hf Fam
    (weaklyRegularTopExtLocalizedFamily f hf) hFam
    (weaklyRegularTopExtLocalizedFamily_meetsSpec f hf)

end HodgeAtoms
