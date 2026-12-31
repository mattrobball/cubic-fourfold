module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.RingTheory.MvPolynomial.Finrank

import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

attribute [local instance] MvPolynomial.gradedAlgebra

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
@[blueprint "residueCubicFiberFrame"]
theorem residueCubicFiberFrame
    {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
    (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {K : CommRingCat} (r : Spec K ⟶ Proj 𝒜)
    {f : A} (hf : f ∈ 𝒜 1)
    (hfactor : ∃ bB : Spec K ⟶ (Proj.basicOpen 𝒜 f).toScheme,
      bB ≫ (Proj.basicOpen 𝒜 f).ι = r) :
    let M := (Scheme.Modules.pullback r).obj (Proj.twistingSheaf 𝒜 1)
    let s : (moduleSpecΓFunctor (R := K)).obj M :=
      (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app
        (Proj.twistingSheaf 𝒜 1)).app ⊤)
        (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤ ⟨f, hf⟩)
    letI : Module (↑K) ((moduleSpecΓFunctor (R := K)).obj M) :=
      ((moduleSpecΓFunctor (R := K)).obj M).isModule
    ∀ x : (moduleSpecΓFunctor (R := K)).obj M, ∃ c : ↑K,
      x = (c • s : (moduleSpecΓFunctor (R := K)).obj M) := by
  classical
  intro M s x
  obtain ⟨bB, hbB⟩ := hfactor
  have hφu : (bB ≫ (Proj.basicOpenIsoSpec 𝒜 f hf
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1))).hom)
      ≫ Proj.awayι 𝒜 f hf (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1)) = r := by
    have h1 : (Proj.basicOpenIsoSpec 𝒜 f hf
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1))).hom
        ≫ Proj.awayι 𝒜 f hf (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1))
        = (Proj.basicOpen 𝒜 f).ι := by
      rw [← Proj.basicOpenIsoSpec_inv_ι 𝒜 f hf
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1))]
      simp [Category.assoc]
    rw [Category.assoc, h1]
    exact hbB
  set φ : Spec K ⟶ Spec (CommRingCat.of (HomogeneousLocalization.Away 𝒜 f)) :=
    bB ≫ (Proj.basicOpenIsoSpec 𝒜 f hf
      (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1))).hom with hφ_def
  obtain ⟨⟨⟨ψu, hψu1⟩, hallu⟩, -⟩ :=
    «def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.twist_chart_generator»
      𝒜 hf (le_refl 1) 1
  have hψuiso : IsIso ψu := hallu ψu hψu1
  have hpg :=
    («def.cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_trivialization.pullback_generator»
      φ ((Scheme.Modules.pullback (Proj.awayι 𝒜 f hf
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1)))).obj
        (Proj.twistingSheaf 𝒜 1))).1
      ((((Scheme.Modules.pullbackPushforwardAdjunction (Proj.awayι 𝒜 f hf
        (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1)))).unit.app
        (Proj.twistingSheaf 𝒜 1)).app ⊤)
        (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
          ⟨f ^ 1, by simpa using SetLike.pow_mem_graded 1 hf⟩))
      ⟨ψu, hψu1, hψuiso⟩
  obtain ⟨⟨ψφ, hψφ1⟩, hallφ⟩ := hpg
  have hψφiso : IsIso ψφ := hallφ ψφ hψφ1
  haveI : IsIso ψφ := hψφiso
  have hφu' : φ ≫ (Proj.awayι 𝒜 f hf (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1))) = r := hφu
  have hse : s =
      (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app (Proj.twistingSheaf 𝒜 1)).app ⊤
        (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
          ⟨f ^ 1, by simpa using SetLike.pow_mem_graded 1 hf⟩)) := by
    show (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app (Proj.twistingSheaf 𝒜 1)).app ⊤
        (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤ ⟨f, hf⟩)) =
      (((Scheme.Modules.pullbackPushforwardAdjunction r).unit.app (Proj.twistingSheaf 𝒜 1)).app ⊤
        (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤
          ⟨f ^ 1, by simpa using SetLike.pow_mem_graded 1 hf⟩))
    congr 1
    congr 1
    apply Subtype.ext
    show f = f ^ 1
    rw [pow_one]
  let sf : 𝒜 1 := ⟨f ^ 1, by simpa using SetLike.pow_mem_graded 1 hf⟩
  have h := Scheme.Hom.pullbackSections_comp_of_eq
    (g := Proj.awayι 𝒜 f hf (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1)))
    (M := Proj.twistingSheaf 𝒜 1) (f := φ) (gf := r) (h := hφu')
    (s := AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤ sf)
  simp only [Scheme.Hom.pullbackSections_apply] at h
  let α := ((Scheme.Modules.pullbackComp φ
    (Proj.awayι 𝒜 f hf (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1)))).inv.app
      (Proj.twistingSheaf 𝒜 1)).app ⊤
  let β := ((Scheme.Modules.pullbackCongr hφu').inv.app (Proj.twistingSheaf 𝒜 1)).app ⊤
  have hψφ1' : ψφ.app ⊤ (1 : Γ(Spec K, ⊤)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction φ).unit.app
        ((Scheme.Modules.pullback (Proj.awayι 𝒜 f hf
          (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1)))).obj
          (Proj.twistingSheaf 𝒜 1))).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction
        (Proj.awayι 𝒜 f hf (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1)))).unit.app
        (Proj.twistingSheaf 𝒜 1)).app ⊤
        (AlgebraicGeometry.Proj.toTwistingSheaf 𝒜 (j := 1) rfl ⊤ sf)) := hψφ1
  have hfin : α (β (s : Γ(M, ⊤))) = ψφ.app ⊤ (1 : Γ(Spec K, ⊤)) := by
    erw [hse, h, ← hψφ1']
  let α' := ((Scheme.Modules.pullbackComp φ
    (Proj.awayι 𝒜 f hf (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1)))).hom.app
      (Proj.twistingSheaf 𝒜 1)).app ⊤
  let β' := ((Scheme.Modules.pullbackCongr hφu').hom.app
    (Proj.twistingSheaf 𝒜 1)).app ⊤
  have hαcomp : α ≫ α' = 𝟙 _ := by
    have h := congrArg (fun f => f.app ⊤)
      (Iso.inv_hom_id_app (Scheme.Modules.pullbackComp φ
        (Proj.awayι 𝒜 f hf (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1))))
        (Proj.twistingSheaf 𝒜 1))
    simpa [α, α', Scheme.Modules.Hom.comp_app] using h
  have hαinv : ∀ z, α' (α z) = z := by
    intro z
    simpa using congrArg (fun f => f z) hαcomp
  have hα : Function.Injective α := by
    intro x y hxy
    calc
      x = α' (α x) := (hαinv x).symm
      _ = α' (α y) := congrArg α' hxy
      _ = y := hαinv y
  have hβcomp : β ≫ β' = 𝟙 _ := by
    have h := congrArg (fun f => f.app ⊤)
      (Iso.inv_hom_id_app (Scheme.Modules.pullbackCongr hφu')
        (Proj.twistingSheaf 𝒜 1))
    simpa [β, β', Scheme.Modules.Hom.comp_app] using h
  have hβinv : ∀ z, β' (β z) = z := by
    intro z
    simpa using congrArg (fun f => f z) hβcomp
  have hβ : Function.Injective β := by
    intro x y hxy
    calc
      x = β' (β x) := (hβinv x).symm
      _ = β' (β y) := congrArg β' hxy
      _ = y := hβinv y
  have hψ : Function.Surjective (ψφ.app ⊤) := by
    intro z
    refine ⟨(inv ψφ).app ⊤ z, ?_⟩
    simpa using congrArg (fun f => f.app ⊤ z) (IsIso.inv_hom_id ψφ)
  obtain ⟨t, ht⟩ := hψ (α (β x))
  let c : ↑K := (Scheme.ΓSpecIso K).hom t
  have hc : (Scheme.ΓSpecIso K).inv c = t := by
    dsimp [c]
    simp
  have hunit : (Scheme.ΓSpecIso K).inv c = c • (1 : Γ(Spec K, ⊤)) := by
    have h := congrArg (fun f => f c) (Scheme.ΓSpecIso_inv K)
    simpa [Algebra.smul_def] using h
  have ht1 : t = c • (1 : Γ(Spec K, ⊤)) := hc.symm.trans hunit
  have hF : α (β x) = α (β (c • s)) := by
    calc
      α (β x) = ψφ.app ⊤ t := ht.symm
      _ = ψφ.app ⊤ (c • (1 : Γ(Spec K, ⊤)) ) := by rw [ht1]
      _ = c • ψφ.app ⊤ (1 : Γ(Spec K, ⊤)) := by
        rw [← hunit]
        calc
          ψφ.app ⊤ ((Scheme.ΓSpecIso K).inv c) =
              ψφ.app ⊤ ((Scheme.ΓSpecIso K).inv c • (1 : Γ(Spec K, ⊤))) := by
            congr 1
            simp [Algebra.smul_def]
          _ = (Scheme.ΓSpecIso K).inv c • ψφ.app ⊤ (1 : Γ(Spec K, ⊤)) :=
            Scheme.Modules.Hom.app_smul ψφ ((Scheme.ΓSpecIso K).inv c)
              (1 : Γ(Spec K, ⊤))
          _ = c • ψφ.app ⊤ (1 : Γ(Spec K, ⊤)) := by
            rw [Scheme.ΓSpecIso_inv K]
            exact IsScalarTower.algebraMap_smul (A := Γ(Spec K, ⊤)) c
              (ψφ.app ⊤ (1 : Γ(Spec K, ⊤)))
      _ = c • α (β (s : Γ(M, ⊤))) := by rw [hfin]
      _ = α (β (c • s)) := by
        have hαsmul : c • α (β s) = α (c • β s) := by
          change c • ((moduleSpecΓFunctor (R := K)).map
            ((Scheme.Modules.pullbackComp φ
              (Proj.awayι 𝒜 f hf (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1)))).inv.app
              (Proj.twistingSheaf 𝒜 1))) (β s) = _
          exact ((ConcreteCategory.hom ((moduleSpecΓFunctor (R := K)).map
            ((Scheme.Modules.pullbackComp φ
              (Proj.awayι 𝒜 f hf (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_refl 1)))).inv.app
              (Proj.twistingSheaf 𝒜 1)))).map_smul c (β s)).symm
        have hβsmul : β (c • s) = c • β s := by
          change ((moduleSpecΓFunctor (R := K)).map
            ((Scheme.Modules.pullbackCongr hφu').inv.app (Proj.twistingSheaf 𝒜 1))) (c • s) = _
          exact (ConcreteCategory.hom ((moduleSpecΓFunctor (R := K)).map
            ((Scheme.Modules.pullbackCongr hφu').inv.app (Proj.twistingSheaf 𝒜 1)))).map_smul c s
        calc
          c • α (β s) = α (c • β s) := hαsmul
          _ = α (β (c • s)) := by rw [hβsmul]
  exact ⟨c, (hα.comp hβ) hF⟩

end HodgeAtoms
