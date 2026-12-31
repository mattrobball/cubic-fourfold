module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection_point_isHomeomorph
import HodgeAtoms.Nodes.«def».iritani.borel_point_cocharacter_generator.point_generator

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

set_option cleanup.letToHave false in
/-- On a point with trivial `ℂˣ`-action, the weight-one equivariant divisor pairing on
`H_2(E_2 ×_T pt; ℤ)` has trivial kernel. -/
@[blueprint "master_borel_point_pairing_kernel"]
theorem masterBorelPointPairingKernel :
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    ∀ (σ : ↑(AlgebraicTopology.Singular.Homology ℤ
        (borelApproximation PUnit.{1} 2) 2))
      (h₁₀ : ∀ (y : PUnit.{1}) (v : ℂ),
        (⟨(1 : ℂˣ) • y, ((1 : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
          Bundle.TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) = ⟨y, v⟩)
      (hₘ₀ : ∀ (s t : ℂˣ) (y : PUnit.{1}) (v : ℂ),
        (⟨(s * t) • y, ((s * t : ℂˣ) : ℂ) • ContinuousLinearMap.id ℂ ℂ v⟩ :
          Bundle.TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)) =
          ⟨s • t • y, (s : ℂ) • ContinuousLinearMap.id ℂ ℂ
            ((t : ℂ) • ContinuousLinearMap.id ℂ ℂ v)⟩)
      (hcont₀ : Continuous (fun q : ℂˣ × Bundle.TotalSpace ℂ (fun _ : PUnit.{1} => ℂ) =>
        (⟨q.1 • q.2.1, (q.1 : ℂ) • ContinuousLinearMap.id ℂ ℂ q.2.2⟩ :
          Bundle.TotalSpace ℂ (fun _ : PUnit.{1} => ℂ)))),
      equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
        (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) h₁₀ hₘ₀ hcont₀ σ = 0 → σ = 0 := by
  intro σ h₁₀ hₘ₀ hcont₀ hpair
  -- Generation of `H_2(E_2 ×_T pt; ℤ)` by a single class, via the projective projection
  -- homeomorphism to `ℂℙ²` and Tau Ceti's homology isomorphism there.
  have hexistsgen : ∃ σgen : ↑(AlgebraicTopology.Singular.Homology ℤ
        (borelApproximation PUnit.{1} 2) 2),
      ∀ σ : ↑(AlgebraicTopology.Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2),
        ∃ k : ℤ, σ = k • σgen := by
    let homeo2 := IsHomeomorph.homeomorph (finiteModelProjectiveProjection PUnit.{1} 2)
      (finiteModelProjectiveProjection_point_isHomeomorph 2)
    have hprojCM : ∀ x : ↥(borelApproximation PUnit.{1} 2),
        finiteModelProjectiveProjection PUnit.{1} 2 x = homeo2 x := fun x => rfl
    let isoTop2 : borelApproximation PUnit.{1} 2 ≅
        TopCat.of (TauCeti.ComplexProjectiveSpace 2) :=
      { hom := TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} 2)
        inv := TopCat.ofHom ⟨homeo2.symm, homeo2.continuous_symm⟩
        hom_inv_id := by
          ext x
          show homeo2.symm (finiteModelProjectiveProjection PUnit.{1} 2 x) = x
          rw [hprojCM]
          exact homeo2.symm_apply_apply x
        inv_hom_id := by
          ext x
          show finiteModelProjectiveProjection PUnit.{1} 2 (homeo2.symm x) = x
          rw [hprojCM]
          exact homeo2.apply_symm_apply x }
    let F1 := ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ ℤ)).mapIso isoTop2
    let F2 : (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 1)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (TauCeti.ComplexProjectiveSpace 2))) ≅
        ModuleCat.of ℤ ℤ :=
      TauCeti.ComplexProjectiveSpace.singularHomologyIso (ModuleCat.of ℤ ℤ) (by norm_num)
    refine ⟨F1.inv.hom (F2.inv.hom (1 : ℤ)), fun σ => ?_⟩
    have e1 : ∀ x : ↑(((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) (2 * 1)).obj
        (ModuleCat.of ℤ ℤ)).obj (TopCat.of (TauCeti.ComplexProjectiveSpace 2))),
        F2.inv.hom (F2.hom.hom x) = x := fun x =>
      CategoryTheory.ConcreteCategory.congr_hom F2.hom_inv_id x
    have e2 : ∀ x : ↑(AlgebraicTopology.Singular.Homology ℤ (borelApproximation PUnit.{1} 2) 2),
        F1.inv.hom (F1.hom.hom x) = x := fun x =>
      CategoryTheory.ConcreteCategory.congr_hom F1.hom_inv_id x
    refine ⟨F2.hom.hom (F1.hom.hom σ), ?_⟩
    calc σ = F1.inv.hom (F1.hom.hom σ) := (e2 σ).symm
      _ = F1.inv.hom (F2.inv.hom (F2.hom.hom (F1.hom.hom σ))) := by rw [e1]
      _ = F1.inv.hom (F2.inv.hom ((F2.hom.hom (F1.hom.hom σ)) • (1 : ℤ))) := by
          simp
      _ = (F2.hom.hom (F1.hom.hom σ)) • (F1.inv.hom (F2.inv.hom (1 : ℤ))) := by
          rw [map_zsmul, map_zsmul]
  obtain ⟨σgen, hgen⟩ := hexistsgen
  have pairingGen_ne : equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
      (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) h₁₀ hₘ₀ hcont₀ σgen ≠ 0 := by
    intro hpair0
    obtain ⟨σ₁, hσ₁⟩ := borelPoint_weightOne_pairing_generator
    obtain ⟨k, rfl⟩ := hgen σ₁
    have h1 := hσ₁ h₁₀ hₘ₀ hcont₀
    rw [map_zsmul, hpair0, smul_zero] at h1
    exact zero_ne_one h1
  obtain ⟨k, rfl⟩ := hgen σ
  rw [map_zsmul] at hpair
  have hk0 : k = 0 ∨ equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
      (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) h₁₀ hₘ₀ hcont₀ σgen = 0 := by
    have h2 : (k : ℂ) * (equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
        (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) h₁₀ hₘ₀ hcont₀ σgen) = 0 := by
      rw [← zsmul_eq_mul]
      exact hpair
    rcases mul_eq_zero.mp h2 with hkc | h0
    · left; exact_mod_cast hkc
    · right; exact h0
  rcases hk0 with hk | h0
  · simp [hk]
  · exact absurd h0 pairingGen_ne

end HodgeAtoms
