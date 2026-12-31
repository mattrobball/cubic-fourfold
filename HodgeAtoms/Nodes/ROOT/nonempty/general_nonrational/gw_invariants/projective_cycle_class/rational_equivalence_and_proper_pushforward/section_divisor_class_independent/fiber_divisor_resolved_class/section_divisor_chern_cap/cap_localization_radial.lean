module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Singular.Relative
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

public section

open CategoryTheory AlgebraicTopology

namespace HodgeAtoms

/-- Two maps of pairs `(E, E ∖ 0) → (M, M ∖ p)` which are radial rescalings of one map `G` induce
the same map on rational local homology. -/
@[blueprint "HodgeAtoms.capLocalization_radial"]
theorem capLocalization_radial
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : TopCat.{0}} (p : M) (G : E → M)
    (B : Set E) (hB : Convex ℝ B) (hG : ContinuousOn G B) (hzero : ∀ w ∈ B, (G w = p ↔ w = 0))
    (a b : E → ℝ) (ha : Continuous a) (hb : Continuous b) (ha0 : ∀ v, 0 < a v)
    (hb0 : ∀ v, 0 < b v) (haB : ∀ v, a v • v ∈ B) (hbB : ∀ v, b v • v ∈ B)
    (f g : TopCat.of E ⟶ M) (hf : ∀ v : E, f v = G (a v • v)) (hg : ∀ v : E, g v = G (b v • v))
    (hfm : Set.MapsTo f ({0}ᶜ : Set E) ({p}ᶜ : Set M))
    (hgm : Set.MapsTo g ({0}ᶜ : Set E) ({p}ᶜ : Set M)) (n : ℕ) :
    TopPair.singularHomologyMap (TopPair.ofSubsetMap f hfm) (ModuleCat.of ℚ ℚ) n =
      TopPair.singularHomologyMap (TopPair.ofSubsetMap g hgm) (ModuleCat.of ℚ ℚ) n := by
  let c : unitInterval × E → ℝ := fun z => (1 - (z.1 : ℝ)) * a z.2 + (z.1 : ℝ) * b z.2
  have hc : Continuous c := by
    have h1 : Continuous fun z : unitInterval × E => (z.1 : ℝ) :=
      continuous_subtypeVal.comp continuous_fst
    exact ((continuous_const.sub h1).mul (ha.comp continuous_snd)).add
      (h1.mul (hb.comp continuous_snd))
  have hcpos : ∀ z, 0 < c z := by
    intro z
    have h0 := z.1.2.1
    have h1 := z.1.2.2
    rcases h0.eq_or_lt with h | h
    · simp only [c, ← h, sub_zero, one_mul, zero_mul, add_zero]
      exact ha0 _
    · have h2 : 0 < (z.1 : ℝ) * b z.2 := mul_pos h (hb0 _)
      have h3 : 0 ≤ (1 - (z.1 : ℝ)) * a z.2 := mul_nonneg (by linarith) (ha0 _).le
      change 0 < (1 - (z.1 : ℝ)) * a z.2 + (z.1 : ℝ) * b z.2
      linarith
  have hcB : ∀ z, c z • z.2 ∈ B := by
    intro z
    have h := hB (haB z.2) (hbB z.2) (a := 1 - (z.1 : ℝ)) (b := (z.1 : ℝ))
      (by have := z.1.2.2; linarith) z.1.2.1 (by ring)
    simpa only [c, add_smul, mul_smul] using h
  let H : unitInterval × E → M := fun z => G (c z • z.2)
  have hH : Continuous H := hG.comp_continuous (hc.smul continuous_snd) hcB
  have hHm : ∀ z : unitInterval × E, z.2 ≠ 0 → H z ≠ p := by
    intro z hz h
    have h1 := (hzero _ (hcB z)).1 h
    exact hz ((smul_eq_zero.1 h1).resolve_left (hcpos z).ne')
  have h0 : ∀ v, H (0, v) = f v := by
    intro v
    rw [hf]
    change G (((1 - (0 : ℝ)) * a v + (0 : ℝ) * b v) • v) = G (a v • v)
    rw [sub_zero, one_mul, zero_mul, add_zero]
  have h1 : ∀ v, H (1, v) = g v := by
    intro v
    rw [hg]
    change G (((1 - (1 : ℝ)) * a v + (1 : ℝ) * b v) • v) = G (b v • v)
    rw [sub_self, zero_mul, one_mul, zero_add]
  let f' : TopPair.ofSubset (X := TopCat.of E) ({0}ᶜ : Set E) ⟶
      TopPair.ofSubset (X := M) ({p}ᶜ : Set M) :=
    TopPair.ofHom f (TopCat.ofHom ⟨hfm.restrict, f.hom.continuous.restrict hfm⟩) (by ext; rfl)
  let g' : TopPair.ofSubset (X := TopCat.of E) ({0}ᶜ : Set E) ⟶
      TopPair.ofSubset (X := M) ({p}ᶜ : Set M) :=
    TopPair.ofHom g (TopCat.ofHom ⟨hgm.restrict, g.hom.continuous.restrict hgm⟩) (by ext; rfl)
  have ef : TopPair.ofSubsetMap f hfm = f' :=
    TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst f hfm)
  have eg : TopPair.ofSubsetMap g hgm = g' :=
    TopPair.hom_ext_of_fst _ (TopPair.ofSubsetMap_fst g hgm)
  let K : TopPair.Homotopy f' g' :=
    { fst :=
        { toFun := H
          continuous_toFun := hH
          map_zero_left := h0
          map_one_left := h1 }
      snd :=
        { toFun := fun z => ⟨H (z.1, z.2.1), hHm (z.1, z.2.1) z.2.2⟩
          continuous_toFun := by
            refine Continuous.subtype_mk (hH.comp ?_) _
            exact continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)
          map_zero_left := fun x => Subtype.ext (h0 x.1)
          map_one_left := fun x => Subtype.ext (h1 x.1) } }
  rw [ef, eg]
  exact K.congr_singularHomologyMap (ModuleCat.of ℚ ℚ) n

end HodgeAtoms
