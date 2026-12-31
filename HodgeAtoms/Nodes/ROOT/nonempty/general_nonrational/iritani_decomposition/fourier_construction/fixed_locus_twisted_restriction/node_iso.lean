module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_images
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.native_projector
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eigen_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.scalar_separation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.SchemeEtaleZariski
namespace HodgeAtoms.Stack
open MonoidalClosed MonoidalCategory
set_option quotPrecheck false
local notation "wt" => Fin 1 →₀ ℤ
local notation "sc" M:max p:max b:max => Scheme.Modules.globalSectionsSmul M
  ((p).appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ ((b) 0))))

/-- Clear the power-of-two denominator on a module over a complex scheme. -/
theorem bigJFixed_node_eigen (D : SmoothProjectiveComplexVariety) (V : D.scheme.Modules)
    (b : wt) (P L : V ⟶ V)
    (he : (2 ^ (-b 0).toNat : ℕ) • (P ≫ L) = (2 ^ (b 0).toNat : ℕ) • P) :
    P ≫ L = P ≫ sc V D.structureMap b := by
  set n := 2 ^ (-b 0).toNat with hn_def
  set m := 2 ^ (b 0).toNat with hm_def
  have hnm : (n : ℂ) * (2 : ℂ) ^ (b 0) = (m : ℂ) := by
    rw [hn_def, hm_def]
    have e1 : ((2 ^ (-b 0).toNat : ℕ) : ℂ) = (2 : ℂ) ^ ((-b 0).toNat : ℤ) := by
      push_cast
      rw [zpow_natCast]
    have e2 : ((2 ^ (b 0).toNat : ℕ) : ℂ) = (2 : ℂ) ^ ((b 0).toNat : ℤ) := by
      push_cast
      rw [zpow_natCast]
    rw [e1, e2, ← zpow_add₀ (by norm_num : (2 : ℂ) ≠ 0)]
    congr 1
    omega
  have hn0 : (n : ℂ) ≠ 0 := by
    rw [hn_def]
    have e1 : ((2 ^ (-b 0).toNat : ℕ) : ℂ) = (2 : ℂ) ^ ((-b 0).toNat) := by
      push_cast
      ring
    rw [e1]
    exact pow_ne_zero _ (by norm_num)
  have hsmul : ∀ (k : ℕ) (r : Γ(D.scheme, ⊤)),
      k • Scheme.Modules.globalSectionsSmul V r =
        Scheme.Modules.globalSectionsSmul V (k • r) := by
    intro k r
    induction k with
    | zero => simp [Scheme.Modules.globalSectionsSmul_zero]
    | succ k ih => rw [succ_nsmul, succ_nsmul, ih, ← Scheme.Modules.globalSectionsSmul_add]
  have hw : n • (D.structureMap.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ (b 0)))) = m • 1 := by
    have hs1 : D.structureMap.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ (b 0))) =
        D.structureMap.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom ((2 : ℂ) ^ (b 0))) := rfl
    rw [hs1]
    simp only [← map_nsmul]
    simp only [nsmul_eq_mul, hnm, map_natCast, mul_one]
  let r := D.structureMap.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom ((n : ℂ)⁻¹))
  have hc : n • r = 1 := by
    dsimp only [r]
    simp only [← map_nsmul]
    simp only [nsmul_eq_mul, mul_inv_cancel₀ hn0, map_one]
  have hT : n • Scheme.Modules.globalSectionsSmul V r = 𝟙 V := by
    rw [hsmul, hc, Scheme.Modules.globalSectionsSmul_one]
  have hB : n • sc V D.structureMap b = m • 𝟙 V := by
    rw [hsmul, hw, ← hsmul, Scheme.Modules.globalSectionsSmul_one]
  have eq : n • (P ≫ L) = n • (P ≫ sc V D.structureMap b) := by
    rw [he, ← Preadditive.comp_nsmul, hB, Preadditive.comp_nsmul, Category.comp_id]
  have h := congrArg (· ≫ Scheme.Modules.globalSectionsSmul V r) eq
  rw [Preadditive.nsmul_comp, Preadditive.nsmul_comp,
    ← Preadditive.comp_nsmul _ (Scheme.Modules.globalSectionsSmul V r) n,
    ← Preadditive.comp_nsmul _ (Scheme.Modules.globalSectionsSmul V r) n, hT, Category.comp_id, Category.comp_id] at h
  exact h

/-- Transfer the inverse differential and its spectral projectors across a fully faithful
realization on the endomorphisms of the chart module. -/
theorem bigJFixed_node_iso {A B : Type*} [Category* A] [Category* B] [Preadditive A]
    [Preadditive B] (G : A ⥤ B) [G.Additive] {W : A} {U : B}
    (hg : Function.Bijective (G.map : (W ⟶ W) → (G.obj W ⟶ G.obj W)))
    (e : U ≅ G.obj W) (α : U ≅ U) (Φ : W ⟶ W)
    (hΦ : α.inv ≫ e.hom = e.hom ≫ G.map Φ)
    (P : wt → (U ⟶ U)) (Q : wt → (W ⟶ W))
    (hp : ∀ b, P b ≫ e.hom = e.hom ≫ G.map (Q b))
    (he : ∀ b, (2 ^ (-b 0).toNat : ℕ) • (P b ≫ α.hom) = (2 ^ (b 0).toNat : ℕ) • P b) :
    ∃ L : W ⟶ W, Φ ≫ L = 𝟙 W ∧ L ≫ Φ = 𝟙 W ∧
      ∀ b, (2 ^ (-b 0).toNat : ℕ) • (Q b ≫ L) = (2 ^ (b 0).toNat : ℕ) • Q b := by
  obtain ⟨L, hL⟩ := hg.2 (e.inv ≫ α.hom ≫ e.hom)
  have h : α.hom ≫ e.hom = e.hom ≫ G.map L := by rw [hL, Iso.hom_inv_id_assoc]
  refine ⟨L, hg.1 ((cancel_epi e.hom).mp ?_), hg.1 ((cancel_epi e.hom).mp ?_), fun b =>
    hg.1 ((cancel_epi e.hom).mp ?_)⟩
  · rw [G.map_comp, G.map_id, ← Category.assoc, ← hΦ, Category.assoc, ← h,
      Iso.inv_hom_id_assoc, Category.comp_id]
  · rw [G.map_comp, G.map_id, ← Category.assoc, ← h, Category.assoc, ← hΦ,
      Iso.hom_inv_id_assoc, Category.comp_id]
  · rw [G.map_nsmul, G.map_nsmul, G.map_comp, Preadditive.comp_nsmul,
      Preadditive.comp_nsmul, ← Category.assoc, ← hp, Category.assoc, ← h,
      ← Category.assoc, ← Preadditive.nsmul_comp, he, Preadditive.nsmul_comp]
end HodgeAtoms.Stack
