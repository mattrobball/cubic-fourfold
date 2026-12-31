module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.RingTheory.MvPolynomial.Homogeneous

import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.RingTheory.MvPolynomial.HomogeneousLocalization
import Mathlib.AlgebraicGeometry.Gluing

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

universe u

/-- Chart equations for a morphism to projective space give the classifying isomorphism:
the pullback of `𝒪(1)` is the line bundle whose sections satisfy those equations, and the
homogeneous coordinates pull back to the given sections. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.basis_embedding.classifying_iso"]
theorem veryAmpleClassifyingIso {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (L : InvertibleSheaf X) (e : ℕ)
    (s : Fin (e + 1) → Γ(L.obj, ⊤))
    (j : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K))
    (hchart : ∀ i : Fin (e + 1),
      ∃ t : SheafOfModules.free
          (R := X.ringCatSheaf.over
            (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)
              (MvPolynomial.X i))) PUnit ≅
          L.obj.over
            (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)
              (MvPolynomial.X i)),
        L.obj.presheaf.map
            (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)
              (MvPolynomial.X i)).leTop.op (s i) =
          Scheme.Modules.trivializationGenerator L.obj t ∧
        ∀ a : Fin (e + 1),
          L.obj.presheaf.map
              (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)
                (MvPolynomial.X i)).leTop.op (s a) =
            j.app (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)
                (MvPolynomial.X i))
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)
                (MvPolynomial.X i)
                (HomogeneousLocalization.Away.mk
                  (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)
                  (MvPolynomial.isHomogeneous_X K i) 1 (MvPolynomial.X a)
                  (by simpa using MvPolynomial.isHomogeneous_X K a))) •
              L.obj.presheaf.map
                (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)
                  (MvPolynomial.X i)).leTop.op (s i)) :
    ∃ α : (Scheme.Modules.pullback j).obj
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1) ≅ L.obj,
      ∀ a : Fin (e + 1), α.hom.app ⊤
        (j.pullbackSectionsLE
          (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1) ⊤ ⊤
          (by simp)
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)
            (n := 1) (j := 1) rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = s a := by
  choose tι htι using hchart
  let D : Fin (e + 1) → (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).Opens := fun k ↦ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (MvPolynomial.X k)
  let U : Fin (e + 1) → X.Opens := fun k ↦ j ⁻¹ᵁ D k
  have hXdeg : ∀ k : Fin (e + 1), (MvPolynomial.X k : MvPolynomial (Fin (e + 1)) K) ∈ (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1 :=
    fun k ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K k)
  have hDcover : ⨆ k, D k = ⊤ :=
    Proj.iSup_basicOpen_eq_top (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (MvPolynomial.X : Fin (e + 1) → MvPolynomial (Fin (e + 1)) K)
      (MvPolynomial.irrelevant_eq_span_X (Fin (e + 1)) K).le
  have hUcover : ⨆ i, U i = ⊤ := by
    show ⨆ i, j ⁻¹ᵁ D i = ⊤
    rw [← Scheme.Hom.preimage_iSup, hDcover, Scheme.Hom.preimage_top]
  have hratio : ∀ (i k : Fin (e + 1)),
      L.obj.presheaf.map (U i).leTop.op (s k) =
        j.app (D i) (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)
          (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i k)) •
          L.obj.presheaf.map (U i).leTop.op (s i) := by
    intro i k
    have e : TauCeti.MvPolynomial.awayXRatio i k =
        HomogeneousLocalization.Away.mk (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (MvPolynomial.isHomogeneous_X K i) 1
          (MvPolynomial.X k) (by simpa using MvPolynomial.isHomogeneous_X K k) :=
      TauCeti.MvPolynomial.awayXRatio_def i k
    rw [e]
    exact (htι i).2 k
  -- On `D i ⊓ D k`, `chartGenerator k = (X k / X i) • chartGenerator i`.
  have hgen_ratio (i k : Fin (e + 1)) {O : (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).Opens}
      (hOi : O ≤ D i) (hOk : O ≤ D k) :
      Proj.twistingSheaf.chartGenerator (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1 (MvPolynomial.X k) (hXdeg k) O hOk =
        (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map (homOfLE hOi).op
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i k)) •
          Proj.twistingSheaf.chartGenerator (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1 (MvPolynomial.X i) (hXdeg i) O hOi := by
    have h1 := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1
      ⟨MvPolynomial.X k, hXdeg k⟩ (hXdeg k)
    rw [← TauCeti.MvPolynomial.awayXRatio_def, TauCeti.MvPolynomial.awayXRatio_self,
      map_one, one_smul] at h1
    have h2 := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1
      ⟨MvPolynomial.X k, hXdeg k⟩ (hXdeg i)
    rw [← TauCeti.MvPolynomial.awayXRatio_def] at h2
    have h1' : (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map (homOfLE hOk).op
        (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) rfl (D k) ⟨MvPolynomial.X k, hXdeg k⟩) =
        Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X k) (hXdeg k) O hOk := by
      rw [h1]
      exact Proj.twistingSheaf.res_chartGenerator 1 (MvPolynomial.X k) (hXdeg k) (D k) le_rfl
        (homOfLE hOk)
    have h2' : (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map (homOfLE hOi).op
        (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) rfl (D i) ⟨MvPolynomial.X k, hXdeg k⟩) =
        (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map (homOfLE hOi).op
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i k)) •
          Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i) (hXdeg i) O hOi := by
      rw [h2, Scheme.Modules.map_smul]
      congr 1
      exact Proj.twistingSheaf.res_chartGenerator 1 (MvPolynomial.X i) (hXdeg i) (D i) le_rfl
        (homOfLE hOi)
    rw [Proj.res_toTwistingSheaf] at h1' h2'
    exact h1'.symm.trans h2'
  -- Local coordinates on `W ⊓ D i` and local glued pieces in `Γ(L.obj, j⁻¹ (W ⊓ D i))`.
  let a : ∀ (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).Opens) (i : Fin (e + 1)),
      Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1, W) → Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K), W ⊓ D i) := fun W i t ↦
    (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X i) (hXdeg i) (W ⊓ D i)
      inf_le_right).symm
      ((Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map (Opens.infLELeft W (D i)).op t)
  have ha_spec (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).Opens) (i : Fin (e + 1))
      (t : Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1, W)) :
      a W i t • Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i) (hXdeg i) (W ⊓ D i)
          inf_le_right =
        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map (Opens.infLELeft W (D i)).op t := by
    rw [← Proj.twistingSheaf.chartSectionsLinearEquiv_apply]
    exact (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X i) (hXdeg i) (W ⊓ D i)
      inf_le_right).apply_symm_apply _
  have ha_overlap (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).Opens) (i k : Fin (e + 1))
      (t : Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1, W)) :
      (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map (Opens.infLELeft (W ⊓ D i) (W ⊓ D k)).op (a W i t) =
        (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map (Opens.infLERight (W ⊓ D i) (W ⊓ D k)).op (a W k t) *
          (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map
            (homOfLE (inf_le_left.trans inf_le_right : (W ⊓ D i) ⊓ (W ⊓ D k) ≤ D i)).op
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (MvPolynomial.X i)
              (TauCeti.MvPolynomial.awayXRatio i k)) := by
    let O := (W ⊓ D i) ⊓ (W ⊓ D k)
    have hOi : O ≤ D i := inf_le_left.trans inf_le_right
    have hOk : O ≤ D k := inf_le_right.trans inf_le_right
    apply (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X i) (hXdeg i) O hOi).injective
    rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
      Proj.twistingSheaf.chartSectionsLinearEquiv_apply, mul_smul, ← hgen_ratio i k hOi hOk]
    have hL := congrArg ((Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map
      (Opens.infLELeft (W ⊓ D i) (W ⊓ D k)).op) (ha_spec W i t)
    have hR := congrArg ((Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map
      (Opens.infLERight (W ⊓ D i) (W ⊓ D k)).op) (ha_spec W k t)
    rw [Scheme.Modules.map_smul, Proj.twistingSheaf.res_chartGenerator] at hL hR
    refine hL.trans (Eq.trans ?_ hR.symm)
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
      ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
    congr 2
  -- Glued local sections on `j⁻¹ (W ⊓ D i)`.
  let loc : ∀ (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).Opens) (i : Fin (e + 1)),
      Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1, W) → Γ(L.obj, j ⁻¹ᵁ (W ⊓ D i)) := fun W i t ↦
    j.app (W ⊓ D i) (a W i t) • L.obj.presheaf.map (j ⁻¹ᵁ (W ⊓ D i)).leTop.op (s i)
  have hhratio_res (i k : Fin (e + 1)) {V : (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).Opens} (hVi : V ≤ D i) :
      j.app V ((Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map (homOfLE hVi).op
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (MvPolynomial.X i)
            (TauCeti.MvPolynomial.awayXRatio i k))) •
        L.obj.presheaf.map (j ⁻¹ᵁ V).leTop.op (s i) =
      L.obj.presheaf.map (j ⁻¹ᵁ V).leTop.op (s k) := by
    have hVU : j ⁻¹ᵁ V ≤ U i := ((Opens.map j.base).map (homOfLE hVi)).le
    have h1 := congrArg (L.obj.presheaf.map (homOfLE hVU).op) (hratio i k)
    rw [Scheme.Modules.map_smul] at h1
    have hres (a : Fin (e + 1)) :
        L.obj.presheaf.map (homOfLE hVU).op (L.obj.presheaf.map (U i).leTop.op (s a)) =
          L.obj.presheaf.map (j ⁻¹ᵁ V).leTop.op (s a) := by
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
      congr 2
    rw [hres i, hres k] at h1
    have hnat : X.presheaf.map (homOfLE hVU).op
          (j.app (D i) (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)
            (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i k))) =
        j.app V ((Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map (homOfLE hVi).op
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)
            (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i k))) := by
      exact (congrArg (fun φ : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K), D i) ⟶ Γ(X, j ⁻¹ᵁ V) ↦
          φ (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (MvPolynomial.X i)
            (TauCeti.MvPolynomial.awayXRatio i k)))
        (j.naturality (homOfLE hVi).op)).symm
    rw [hnat] at h1
    exact h1.symm
  let Lsh : TopCat.Sheaf AddCommGrpCat X := ⟨L.obj.presheaf, L.obj.isSheaf⟩
  have hcover_W (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).Opens) :
      j ⁻¹ᵁ W ≤ ⨆ i : Fin (e + 1), j ⁻¹ᵁ (W ⊓ D i) := by
    rw [← Scheme.Hom.preimage_iSup]
    intro z hz
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hDcover.symm ▸ Opens.mem_top (j.base z))
    exact Opens.mem_iSup.mpr ⟨i, ⟨hz, hi⟩⟩
  have hglue_W (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).Opens) (t : Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1, W)) :
      ∃! u : Γ(L.obj, j ⁻¹ᵁ W), ∀ i : Fin (e + 1),
        L.obj.presheaf.map ((Opens.map j.base).map (Opens.infLELeft W (D i))).op u =
          loc W i t := by
    refine Lsh.existsUnique_gluing' (fun i ↦ j ⁻¹ᵁ (W ⊓ D i)) (j ⁻¹ᵁ W)
      (fun i ↦ (Opens.map j.base).map (Opens.infLELeft W (D i))) (hcover_W W)
      (fun i ↦ loc W i t) fun i k ↦ ?_
    let O := (W ⊓ D i) ⊓ (W ⊓ D k)
    have hOi : O ≤ D i := inf_le_left.trans inf_le_right
    have hL : L.obj.presheaf.map (Opens.infLELeft (j ⁻¹ᵁ (W ⊓ D i)) (j ⁻¹ᵁ (W ⊓ D k))).op
          (loc W i t) =
        j.app O ((Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map (Opens.infLELeft (W ⊓ D i) (W ⊓ D k)).op (a W i t)) •
          L.obj.presheaf.map (j ⁻¹ᵁ O).leTop.op (s i) := by
      dsimp only [loc]
      rw [Scheme.Modules.map_smul]
      congr 1
      · exact (congrArg (fun φ : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K), W ⊓ D i) ⟶ Γ(X, j ⁻¹ᵁ O) ↦ φ (a W i t))
          (j.naturality (Opens.infLELeft (W ⊓ D i) (W ⊓ D k)).op)).symm
      · rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
        congr 2
    have hR : L.obj.presheaf.map (Opens.infLERight (j ⁻¹ᵁ (W ⊓ D i)) (j ⁻¹ᵁ (W ⊓ D k))).op
          (loc W k t) =
        j.app O ((Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map (Opens.infLERight (W ⊓ D i) (W ⊓ D k)).op (a W k t)) •
          L.obj.presheaf.map (j ⁻¹ᵁ O).leTop.op (s k) := by
      dsimp only [loc]
      rw [Scheme.Modules.map_smul]
      congr 1
      · exact (congrArg (fun φ : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K), W ⊓ D k) ⟶ Γ(X, j ⁻¹ᵁ O) ↦ φ (a W k t))
          (j.naturality (Opens.infLERight (W ⊓ D i) (W ⊓ D k)).op)).symm
      · rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
        congr 2
    change L.obj.presheaf.map (Opens.infLELeft (j ⁻¹ᵁ (W ⊓ D i)) (j ⁻¹ᵁ (W ⊓ D k))).op (loc W i t) =
      L.obj.presheaf.map (Opens.infLERight (j ⁻¹ᵁ (W ⊓ D i)) (j ⁻¹ᵁ (W ⊓ D k))).op (loc W k t)
    rw [hL, hR, ha_overlap W i k t, map_mul, mul_smul, hhratio_res i k hOi]
  choose ψ_fun hψ_res hψ_uniq using hglue_W
  have hsection_ext (W : (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).Opens) {u v : Γ(L.obj, j ⁻¹ᵁ W)}
      (h : ∀ i : Fin (e + 1),
        L.obj.presheaf.map ((Opens.map j.base).map (Opens.infLELeft W (D i))).op u =
          L.obj.presheaf.map ((Opens.map j.base).map (Opens.infLELeft W (D i))).op v) :
      u = v := by
    refine Lsh.eq_of_locally_eq' (fun i ↦ j ⁻¹ᵁ (W ⊓ D i)) (j ⁻¹ᵁ W)
      (fun i ↦ (Opens.map j.base).map (Opens.infLELeft W (D i))) (hcover_W W) u v h
  -- Assemble `ψ : O(1) ⟶ g_* L`.
  let ψ : Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1 ⟶ (Scheme.Modules.pushforward j).obj L.obj :=
    { val :=
        { app W := by
            obtain ⟨W⟩ := W
            exact ModuleCat.ofHom
              (X := (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).val.obj (Opposite.op W))
              (Y := ((Scheme.Modules.pushforward j).obj L.obj).val.obj (Opposite.op W))
              { toFun := ψ_fun W
                map_add' t₁ t₂ := by
                  apply hsection_ext W
                  intro i
                  have hadd : L.obj.presheaf.map ((Opens.map j.base).map (Opens.infLELeft W (D i))).op
                      (ψ_fun W t₁ + ψ_fun W t₂) =
                      L.obj.presheaf.map ((Opens.map j.base).map (Opens.infLELeft W (D i))).op
                        (ψ_fun W t₁) +
                      L.obj.presheaf.map ((Opens.map j.base).map (Opens.infLELeft W (D i))).op
                        (ψ_fun W t₂) := map_add _ _ _
                  change L.obj.presheaf.map _ (ψ_fun W (t₁ + t₂)) =
                    L.obj.presheaf.map _ (ψ_fun W t₁ + ψ_fun W t₂)
                  rw [hadd, hψ_res W (t₁ + t₂) i, hψ_res W t₁ i, hψ_res W t₂ i]
                  dsimp only [loc, a]
                  have hres_add : (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map (W.infLELeft (D i)).op
                      (t₁ + t₂) =
                      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map (W.infLELeft (D i)).op t₁ +
                      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map (W.infLELeft (D i)).op t₂ :=
                    map_add _ _ _
                  rw [hres_add, map_add, map_add, add_smul]
                map_smul' r t := by
                  apply hsection_ext W
                  intro i
                  have hsmul : L.obj.presheaf.map
                      ((Opens.map j.base).map (Opens.infLELeft W (D i))).op
                        (j.app W r • ψ_fun W t) =
                      j.app (W ⊓ D i)
                          ((Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map (Opens.infLELeft W (D i)).op r) •
                        L.obj.presheaf.map
                          ((Opens.map j.base).map (Opens.infLELeft W (D i))).op
                          (ψ_fun W t) := by
                    rw [Scheme.Modules.map_smul]
                    congr 1
                    exact (congrArg (fun φ : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K), W) ⟶
                        Γ(X, j ⁻¹ᵁ (W ⊓ D i)) ↦ φ r)
                      (j.naturality (Opens.infLELeft W (D i)).op)).symm
                  change L.obj.presheaf.map _ (ψ_fun W (r • t)) =
                    L.obj.presheaf.map _ (j.app W r • ψ_fun W t)
                  rw [hsmul, hψ_res W (r • t) i, hψ_res W t i]
                  dsimp only [loc, a]
                  have hres_smul : (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map (W.infLELeft (D i)).op
                      (r • t) =
                      (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map (W.infLELeft (D i)).op r •
                        (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map (W.infLELeft (D i)).op t :=
                    Scheme.Modules.map_smul _ _ _ _
                  rw [hres_smul, LinearEquiv.map_smul, smul_eq_mul, map_mul, mul_smul] }
          naturality {W₁ W₂} ι := by
            obtain ⟨W₁⟩ := W₁
            obtain ⟨W₂⟩ := W₂
            obtain ⟨f⟩ := ι
            ext t
            apply hsection_ext W₂
            intro i
            have hnat_a : (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map
                (homOfLE (inf_le_inf_right (D i) f.le : W₂ ⊓ D i ≤ W₁ ⊓ D i)).op
                  (a W₁ i t) =
                a W₂ i ((Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map f.op t) := by
              apply (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X i) (hXdeg i)
                (W₂ ⊓ D i) inf_le_right).injective
              rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
                Proj.twistingSheaf.chartSectionsLinearEquiv_apply, ha_spec]
              have h1 := congrArg ((Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map
                (homOfLE (inf_le_inf_right (D i) f.le)).op) (ha_spec W₁ i t)
              rw [Scheme.Modules.map_smul, Proj.twistingSheaf.res_chartGenerator] at h1
              refine h1.trans ?_
              have hc1 : (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map
                    (homOfLE (inf_le_inf_right (D i) f.le)).op
                    ((Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map (Opens.infLELeft W₁ (D i)).op t) =
                  (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map
                    ((homOfLE (inf_le_inf_right (D i) f.le)) ≫ Opens.infLELeft W₁ (D i)).op t := by
                rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
              have hc2 : (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map (Opens.infLELeft W₂ (D i)).op
                    ((Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map f.op t) =
                  (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map
                    (Opens.infLELeft W₂ (D i) ≫ f).op t := by
                rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
              rw [hc1, hc2]
              congr 2
            change L.obj.presheaf.map _
                (ψ_fun W₂ ((Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map f.op t)) =
              L.obj.presheaf.map _
                (L.obj.presheaf.map ((Opens.map j.base).map f).op (ψ_fun W₁ t))
            rw [hψ_res W₂ _ i]
            have hcomp : L.obj.presheaf.map
                ((Opens.map j.base).map (Opens.infLELeft W₂ (D i))).op
                  (L.obj.presheaf.map ((Opens.map j.base).map f).op (ψ_fun W₁ t)) =
                L.obj.presheaf.map
                  ((Opens.map j.base).map
                    (homOfLE (inf_le_inf_right (D i) f.le :
                      W₂ ⊓ D i ≤ W₁ ⊓ D i))).op
                  (L.obj.presheaf.map ((Opens.map j.base).map (Opens.infLELeft W₁ (D i))).op
                    (ψ_fun W₁ t)) := by
              have hl : L.obj.presheaf.map ((Opens.map j.base).map (Opens.infLELeft W₂ (D i))).op
                    (L.obj.presheaf.map ((Opens.map j.base).map f).op (ψ_fun W₁ t)) =
                  L.obj.presheaf.map
                    ((Opens.map j.base).map (Opens.infLELeft W₂ (D i) ≫ f)).op (ψ_fun W₁ t) := by
                rw [CategoryTheory.Functor.map_comp, op_comp, CategoryTheory.Functor.map_comp,
                  ConcreteCategory.comp_apply]
              have hr : L.obj.presheaf.map
                    ((Opens.map j.base).map (homOfLE (inf_le_inf_right (D i) f.le))).op
                    (L.obj.presheaf.map ((Opens.map j.base).map (Opens.infLELeft W₁ (D i))).op
                      (ψ_fun W₁ t)) =
                  L.obj.presheaf.map
                    ((Opens.map j.base).map
                      (homOfLE (inf_le_inf_right (D i) f.le) ≫ Opens.infLELeft W₁ (D i))).op
                    (ψ_fun W₁ t) := by
                rw [CategoryTheory.Functor.map_comp, op_comp, CategoryTheory.Functor.map_comp,
                  ConcreteCategory.comp_apply]
              rw [hl, hr]
              congr 2
            rw [hcomp, hψ_res W₁ t i]
            dsimp only [loc]
            rw [Scheme.Modules.map_smul, ← hnat_a]
            congr 1
            · exact congrArg (fun φ : Γ(Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K), W₁ ⊓ D i) ⟶
                  Γ(X, j ⁻¹ᵁ (W₂ ⊓ D i)) ↦ φ (a W₁ i t))
                (j.naturality (homOfLE (inf_le_inf_right (D i) f.le)).op)
            · rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
              congr 2 } }
  -- Take its adjunct `φ : j^* O(1) ⟶ L`.
  let φ : (Scheme.Modules.pullback j).obj (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1) ⟶ L.obj :=
    ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm ψ
  have hφ_x (ix : Fin (e + 1)) :
      φ.app ⊤ (j.pullbackSections (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1) ⊤ (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) rfl ⊤ ⟨MvPolynomial.X ix, hXdeg ix⟩)) = s ix := by
    have hadj := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply j φ ⊤ (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) rfl ⊤ ⟨MvPolynomial.X ix, hXdeg ix⟩)
    have hψφ : (Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _ φ = ψ :=
      Equiv.apply_symm_apply _ ψ
    rw [hψφ] at hadj
    change φ.app (j ⁻¹ᵁ ⊤) (j.pullbackSections (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1) ⊤ (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) rfl ⊤ ⟨MvPolynomial.X ix, hXdeg ix⟩)) = s ix
    rw [← hadj]
    change ψ_fun ⊤ (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) rfl ⊤ ⟨MvPolynomial.X ix, hXdeg ix⟩) = s ix
    apply hsection_ext ⊤
    intro i
    rw [hψ_res]
    dsimp only [loc]
    have ha_x : a ⊤ i (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) rfl ⊤ ⟨MvPolynomial.X ix, hXdeg ix⟩) =
        (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map (homOfLE (inf_le_right : ⊤ ⊓ D i ≤ D i)).op
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i ix)) := by
      apply (Proj.twistingSheaf.chartSectionsLinearEquiv 1 (MvPolynomial.X i) (hXdeg i)
        (⊤ ⊓ D i) inf_le_right).injective
      rw [Proj.twistingSheaf.chartSectionsLinearEquiv_apply,
        Proj.twistingSheaf.chartSectionsLinearEquiv_apply, ha_spec]
      have h1 := Proj.twistingSheaf.toTwistingSheaf_eq_smul_chartGenerator (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1
        ⟨MvPolynomial.X ix, hXdeg ix⟩ (hXdeg i)
      rw [← TauCeti.MvPolynomial.awayXRatio_def] at h1
      have h1' : (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1).presheaf.map
          (homOfLE (inf_le_right : ⊤ ⊓ D i ≤ D i)).op
          (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) rfl (D i) ⟨MvPolynomial.X ix, hXdeg ix⟩) =
          (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K)).presheaf.map (homOfLE (inf_le_right : ⊤ ⊓ D i ≤ D i)).op
              (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (MvPolynomial.X i) (TauCeti.MvPolynomial.awayXRatio i ix)) •
            Proj.twistingSheaf.chartGenerator 1 (MvPolynomial.X i) (hXdeg i) (⊤ ⊓ D i) inf_le_right := by
        rw [h1, Scheme.Modules.map_smul]
        congr 1
        exact Proj.twistingSheaf.res_chartGenerator 1 (MvPolynomial.X i) (hXdeg i) (D i) le_rfl
          (homOfLE inf_le_right)
      rw [Proj.res_toTwistingSheaf] at h1'
      exact (Proj.res_toTwistingSheaf rfl _ _).trans h1'
    rw [ha_x, hhratio_res i ix (inf_le_right : ⊤ ⊓ D i ≤ D i)]
    congr 1
  -- Show `φ` is an isomorphism using `isIso_of_forall_exists_bijective_smul`.
  haveI : SheafOfModules.isInvertible (Proj (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K))
      (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1) := by
    have hcoverU : ⨆ i : ULift (Fin (e + 1)),
        Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (MvPolynomial.X i.down) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp (hDcover.symm ▸ Opens.mem_top x)
      exact Opens.mem_iSup.mpr ⟨ULift.up i, hi⟩
    exact Proj.isInvertible_twistingSheaf_of_iSup_eq_top
      (fun i : ULift (Fin (e + 1)) ↦ MvPolynomial.X i.down)
      (fun i ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.isHomogeneous_X K i.down)) hcoverU 1
  haveI : SheafOfModules.isInvertible X
      ((Scheme.Modules.pullback j).obj (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1)) :=
    SheafOfModules.isInvertible_pullback j _
  have hφ_iso : IsIso φ := by
    refine Scheme.Modules.isIso_of_forall_exists_bijective_smul φ fun z ↦ ?_
    obtain ⟨i, hzi⟩ := Opens.mem_iSup.mp (hUcover.symm ▸ Opens.mem_top z)
    refine ⟨U i, hzi,
      ((Scheme.Modules.pullback j).obj (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1)).presheaf.map (U i).leTop.op
        (j.pullbackSections (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1) ⊤ (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) rfl ⊤ ⟨MvPolynomial.X i, hXdeg i⟩)),
      fun W' jj ↦ ?_⟩
    have hnat := φ.mapPresheaf.naturality_apply (U i).leTop.op
      (j.pullbackSections (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1) ⊤ (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) rfl ⊤ ⟨MvPolynomial.X i, hXdeg i⟩))
    have hφU : φ.app (U i)
        (((Scheme.Modules.pullback j).obj (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1)).presheaf.map
          (U i).leTop.op (j.pullbackSections (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1) ⊤ (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) rfl ⊤ ⟨MvPolynomial.X i, hXdeg i⟩))) =
        L.obj.presheaf.map (U i).leTop.op (s i) := by
      simpa only [Scheme.Modules.mapPresheaf_app, Opposite.unop_op, hφ_x i] using hnat
    rw [hφU]
    have hle : U i ≤ L.obj.nonvanishingLocus (s i) := by
      have h1 : L.obj.nonvanishingLocus
          (L.obj.presheaf.map (U i).leTop.op (s i)) = U i := by
        show L.obj.nonvanishingLocus
            (L.obj.presheaf.map
              (j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (MvPolynomial.X i)).leTop.op (s i)) =
          j ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (MvPolynomial.X i)
        rw [(htι i).1, Scheme.Modules.nonvanishingLocus_trivializationGenerator]
      rw [Scheme.Modules.nonvanishingLocus_map] at h1
      exact inf_eq_left.mp h1
    have hbij := (Scheme.Modules.le_nonvanishingLocus_iff (s i) (U i).leTop).mp hle W' jj
    simpa only [op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply] using hbij
  have hLEj : ∀ (h : (⊤ : X.Opens) ≤ j ⁻¹ᵁ ⊤)
      (u : Γ(Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1, ⊤)),
      j.pullbackSectionsLE (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1) ⊤ ⊤ h u =
        j.pullbackSections (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1) ⊤ u := by
    intro h u
    rw [Scheme.Hom.pullbackSectionsLE_apply]
    have e : homOfLE h = 𝟙 (⊤ : X.Opens) := Subsingleton.elim _ _
    rw [e]
    simp
    exact AddMonoidHom.id_apply _ _
  refine ⟨asIso φ, fun a ↦ ?_⟩
  show φ.app ⊤ (j.pullbackSectionsLE (Proj.twistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) 1) ⊤ ⊤ (by simp)
    (Proj.toTwistingSheaf (MvPolynomial.homogeneousSubmodule (Fin (e + 1)) K) (n := 1) (j := 1) rfl ⊤
      ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = s a
  exact (congrArg (fun u ↦ φ.app ⊤ u) (hLEj _ _)).trans (hφ_x a)


end HodgeAtoms
