module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».concept.very_ample_line_bundle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.basis_embedding.classifying_iso
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Functor
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

local notation "Poly(" K "," n ")" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
local notation "PSpace(" K "," n ")" => Proj (Poly(K, n))

/-- Every basis of the full section space of a very ample invertible sheaf gives its complete
linear-series closed immersion, with the degree-one projective coordinates pulling back to that
basis. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.ideal_regularity.basis_embedding"]
theorem veryAmple_basisCompleteLinearSeries
    {K : Type u} [Field K] {X : Scheme.{u}}
    [X.Over (Spec (.of K))] (L : InvertibleSheaf X) (e : ℕ)
    (hRank : Module.finrank K Γ(L.obj, ⊤) = e + 1)
    (hVery : IsVeryAmple K X L)
    (b : Module.Basis (Fin (e + 1)) K Γ(L.obj, ⊤)) :
    ∃ j : X ⟶ PSpace(K, e),
      IsClosedImmersion j ∧
      j ≫ Proj.toSpecZero (Poly(K, e)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (Poly(K, e) 0))) =
          X ↘ Spec (.of K) ∧
      ∃ α : (Scheme.Modules.pullback j).obj (Proj.twistingSheaf (Poly(K, e)) 1) ≅ L.obj,
        ∀ a : Fin (e + 1), α.hom.app ⊤
          (j.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = b a := by
  classical
  obtain ⟨r, s, j0, hj0closed, hj0struct, hchart⟩ := (IsVeryAmple_iff K X L).mp hVery
  have hr : e = r := by
    have h1 : Module.finrank K Γ(L.obj, ⊤) = r + 1 := by
      rw [Module.finrank_eq_card_basis s]
      simp
    omega
  subst hr
  obtain ⟨αs, hαs⟩ := veryAmpleClassifyingIso L e (fun a ↦ s a) j0 hchart
  -- Transition coefficients between the bases `s` and `b` of `Γ(L.obj, ⊤)`.
  set c : Fin (e + 1) → Fin (e + 1) → K := fun a k ↦ s.repr (b a) k with hc
  set d : Fin (e + 1) → Fin (e + 1) → K := fun k j ↦ b.repr (s k) j with hd
  have hcoeff : ∀ a j : Fin (e + 1), ∑ k, c a k * d k j = if a = j then 1 else 0 := by
    intro a j
    have h := Module.Basis.sum_repr_mul_repr' b s (b a) j
    rw [Module.Basis.repr_self, Finsupp.single_apply] at h
    simpa only [hc, hd] using h
  have hcoeff2 : ∀ k a : Fin (e + 1), ∑ j, d k j * c j a = if k = a then 1 else 0 := by
    intro k a
    have h := Module.Basis.sum_repr_mul_repr' s b (s k) a
    rw [Module.Basis.repr_self, Finsupp.single_apply] at h
    simpa only [hc, hd] using h
  let Φ : MvPolynomial (Fin (e + 1)) K →ₐ[K] MvPolynomial (Fin (e + 1)) K :=
    MvPolynomial.aeval (fun a ↦ ∑ k, MvPolynomial.C (c a k) * MvPolynomial.X k)
  let Ψ : MvPolynomial (Fin (e + 1)) K →ₐ[K] MvPolynomial (Fin (e + 1)) K :=
    MvPolynomial.aeval (fun k ↦ ∑ j, MvPolynomial.C (d k j) * MvPolynomial.X j)
  have hΦX : ∀ a : Fin (e + 1), Φ (MvPolynomial.X a) =
      ∑ k, MvPolynomial.C (c a k) * MvPolynomial.X k := fun a ↦ MvPolynomial.aeval_X _ _
  have hΨX : ∀ k : Fin (e + 1), Ψ (MvPolynomial.X k) =
      ∑ j, MvPolynomial.C (d k j) * MvPolynomial.X j := fun k ↦ MvPolynomial.aeval_X _ _
  have hΦC : ∀ r : K, Φ (MvPolynomial.C r) = MvPolynomial.C r := fun r ↦ by
    rw [MvPolynomial.C_eq_algebraMap]; exact Φ.commutes r
  have hΨC : ∀ r : K, Ψ (MvPolynomial.C r) = MvPolynomial.C r := fun r ↦ by
    rw [MvPolynomial.C_eq_algebraMap]; exact Ψ.commutes r
  have hΨΦX : ∀ a : Fin (e + 1), Ψ (Φ (MvPolynomial.X a)) = MvPolynomial.X a := by
    intro a
    have step : ∀ k : Fin (e + 1),
        MvPolynomial.C (c a k) * Ψ (MvPolynomial.X k) =
          ∑ j, MvPolynomial.C (c a k * d k j) * MvPolynomial.X j := by
      intro k
      rw [hΨX k, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, ← MvPolynomial.C_mul]
    rw [hΦX a, map_sum]
    simp_rw [map_mul, hΨC, step]
    rw [Finset.sum_comm]
    have hterm : ∀ j : Fin (e + 1),
        ∑ k, MvPolynomial.C (c a k * d k j) * MvPolynomial.X j =
          if a = j then MvPolynomial.X j else 0 := by
      intro j
      rw [← Finset.sum_mul, ← map_sum, hcoeff a j]
      by_cases h : a = j <;> simp [h]
    rw [Finset.sum_congr rfl (fun j _ ↦ hterm j)]
    simp
  have hΦΨX : ∀ k : Fin (e + 1), Φ (Ψ (MvPolynomial.X k)) = MvPolynomial.X k := by
    intro k
    have step : ∀ j : Fin (e + 1),
        MvPolynomial.C (d k j) * Φ (MvPolynomial.X j) =
          ∑ a, MvPolynomial.C (d k j * c j a) * MvPolynomial.X a := by
      intro j
      rw [hΦX j, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [← mul_assoc, ← MvPolynomial.C_mul]
    rw [hΨX k, map_sum]
    simp_rw [map_mul, hΦC, step]
    rw [Finset.sum_comm]
    have hterm : ∀ a : Fin (e + 1),
        ∑ j, MvPolynomial.C (d k j * c j a) * MvPolynomial.X a =
          if k = a then MvPolynomial.X a else 0 := by
      intro a
      rw [← Finset.sum_mul, ← map_sum, hcoeff2 k a]
      by_cases h : k = a <;> simp [h]
    rw [Finset.sum_congr rfl (fun a _ ↦ hterm a)]
    simp
  have comp_id : ∀ (F G : MvPolynomial (Fin (e + 1)) K →ₐ[K] MvPolynomial (Fin (e + 1)) K),
      (∀ r : K, F (MvPolynomial.C r) = MvPolynomial.C r) →
      (∀ r : K, G (MvPolynomial.C r) = MvPolynomial.C r) →
      (∀ a : Fin (e + 1), G (F (MvPolynomial.X a)) = MvPolynomial.X a) →
      ∀ p : MvPolynomial (Fin (e + 1)) K, G (F p) = p := by
    intro F G hF hG hX p
    induction p using MvPolynomial.induction_on with
    | C r => rw [hF, hG]
    | add p q hp hq => rw [map_add, map_add, hp, hq]
    | mul_X p a hp => rw [map_mul, map_mul, hp, hX a]
  have hΨΦ : ∀ p : MvPolynomial (Fin (e + 1)) K, Ψ (Φ p) = p :=
    comp_id Φ Ψ hΦC hΨC hΨΦX
  have hΦΨ : ∀ p : MvPolynomial (Fin (e + 1)) K, Φ (Ψ p) = p :=
    comp_id Ψ Φ hΨC hΦC hΦΨX
  have hΦhom1 : ∀ i : Fin (e + 1),
      (∑ k, MvPolynomial.C (c i k) * MvPolynomial.X k).IsHomogeneous 1 := by
    intro i
    apply MvPolynomial.IsHomogeneous.sum
    intro k _
    exact (MvPolynomial.isHomogeneous_X K k).C_mul _
  have hΨhom1 : ∀ i : Fin (e + 1),
      (∑ k, MvPolynomial.C (d i k) * MvPolynomial.X k).IsHomogeneous 1 := by
    intro i
    apply MvPolynomial.IsHomogeneous.sum
    intro k _
    exact (MvPolynomial.isHomogeneous_X K k).C_mul _
  let Φg : Poly(K, e) →+*ᵍ Poly(K, e) :=
    { toRingHom := Φ.toRingHom
      map_mem := by
        intro dd x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        have hx1 := hx.aeval (fun a ↦ ∑ k, MvPolynomial.C (c a k) * MvPolynomial.X k) hΦhom1
        simpa using hx1 }
  let Ψg : Poly(K, e) →+*ᵍ Poly(K, e) :=
    { toRingHom := Ψ.toRingHom
      map_mem := by
        intro dd x hx
        rw [MvPolynomial.mem_homogeneousSubmodule] at hx ⊢
        have hx1 := hx.aeval (fun a ↦ ∑ k, MvPolynomial.C (d a k) * MvPolynomial.X k) hΨhom1
        simpa using hx1 }
  have hFG : Function.RightInverse Ψg Φg := fun x ↦ hΦΨ x
  have hGF : Function.LeftInverse Ψg Φg := fun x ↦ hΨΦ x
  have hΦirr : HomogeneousIdeal.irrelevant (Poly(K, e)) ≤
      (HomogeneousIdeal.irrelevant (Poly(K, e))).map Φg :=
    HomogeneousIdeal.irrelevant_le_map_of_surjective Φg hFG.surjective
  let ψ : PSpace(K, e) ⟶ PSpace(K, e) := Proj.map Φg hΦirr
  have hψiso : IsIso ψ := by
    have h := (Proj.mapIso Φg Ψg hFG hGF).isIso_hom
    rwa [Proj.mapIso_hom] at h
  refine ⟨j0 ≫ ψ, ?_, ?_, ?_⟩
  · haveI := hj0closed
    haveI := hψiso
    infer_instance
  · have hR : ∀ r : K, Φg.gradedZeroRingHom (algebraMap K (Poly(K, e) 0) r) =
        algebraMap K (Poly(K, e) 0) r := by
      intro r
      apply Subtype.ext
      simp only [GradedRingHom.gradedZeroRingHom_apply_coe, SetLike.GradeZero.coe_algebraMap,
        MvPolynomial.algebraMap_eq]
      exact hΦC r
    have h1 : ψ ≫ Proj.toSpecCoeff (Poly(K, e)) = Proj.toSpecCoeff (Poly(K, e)) :=
      Proj.map_toSpecCoeff _ Φg hΦirr hR
    rw [Category.assoc, ← Proj.toSpecCoeff_def, h1, Proj.toSpecCoeff_def]
    exact hj0struct
  · have hcover𝒜 : ⨆ i, Proj.basicOpen (Poly(K, e)) (MvPolynomial.X i) = ⊤ :=
      Proj.iSup_basicOpen_eq_top (Poly(K, e))
        (MvPolynomial.X : Fin (e + 1) → MvPolynomial (Fin (e + 1)) K)
        (MvPolynomial.irrelevant_eq_span_X (Fin (e + 1)) K).le
    let ι := Proj.pullbackTwistingSheafIso Φg hΦirr (fun i ↦ MvPolynomial.X i)
      (fun i ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (MvPolynomial.isHomogeneous_X K i)) hcover𝒜 1
    set α : (Scheme.Modules.pullback (j0 ≫ ψ)).obj (Proj.twistingSheaf (Poly(K, e)) 1) ≅
        L.obj :=
      ((Scheme.Modules.pullbackComp j0 ψ).app _).symm ≪≫
        ((Scheme.Modules.pullback j0).mapIso ι) ≪≫ αs with hαdef
    refine ⟨α, fun a ↦ ?_⟩
    have hscalar : ∀ t : K, (j0.appTop).hom
          ((Proj.toSpecCoeff (Poly(K, e))).appTop ((Scheme.ΓSpecIso (.of K)).inv t)) =
        Scheme.Modules.baseRingToGlobalSections K X t := by
      intro t
      have h := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hj0struct)
        ((Scheme.ΓSpecIso (.of K)).inv t)
      simp only [Proj.toSpecCoeff_def, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply,
        Scheme.Modules.baseRingToGlobalSections_apply] at h ⊢
      exact h
    have hαs' : ∀ (h : (⊤ : X.Opens) ≤ j0 ⁻¹ᵁ ⊤) (k : Fin (e + 1)),
        αs.hom.app ⊤ (j0.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ h
          (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
            ⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X K k⟩)) = s k :=
      fun h k ↦ hαs k
    have hLE : ∀ (h : (⊤ : PSpace(K, e).Opens) ≤ ψ ⁻¹ᵁ ⊤) (u : Γ(Proj.twistingSheaf (Poly(K, e)) 1, ⊤)),
        ψ.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ h u =
          ψ.pullbackSections (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ u := by
      intro h u
      rw [Scheme.Hom.pullbackSectionsLE_apply]
      have e : homOfLE h = 𝟙 (⊤ : PSpace(K, e).Opens) := Subsingleton.elim _ _
      rw [e]
      simp
      exact AddMonoidHom.id_apply _ _
    have S4 : ∀ (h : (⊤ : PSpace(K, e).Opens) ≤ ψ ⁻¹ᵁ ⊤)
        (hmem : Φ (MvPolynomial.X a) ∈ Poly(K, e) 1),
        ι.hom.app ⊤ (ψ.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ h
          (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) =
        Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
          ⟨Φ (MvPolynomial.X a), hmem⟩ := by
      intro h hmem
      have hι : ι.hom = Proj.pullbackTwistingSheafMap Φg hΦirr 1 :=
        Proj.pullbackTwistingSheafIso_hom Φg hΦirr _ _ _ _
      rw [hι]
      refine (congrArg ((Proj.pullbackTwistingSheafMap Φg hΦirr 1).app ⊤)
        (hLE h _)).trans ?_
      show (Proj.pullbackTwistingSheafMap Φg hΦirr 1).app
          (Proj.map Φg hΦirr ⁻¹ᵁ ⊤)
          ((Proj.map Φg hΦirr).pullbackSections (Proj.twistingSheaf (Poly(K, e)) 1) ⊤
            (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) = _
      rw [Proj.pullbackTwistingSheafMap_app_pullbackSections]
      exact Proj.comap_toTwistingSheaf Φg hΦirr _ rfl
        ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩
    have S5 : ∀ (hmem : Φ (MvPolynomial.X a) ∈ Poly(K, e) 1),
        Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤ ⟨Φ (MvPolynomial.X a), hmem⟩ =
        ∑ k, ((Proj.toSpecCoeff (Poly(K, e))).appTop
            ((Scheme.ΓSpecIso (.of K)).inv (c a k))) •
          (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
            ⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X K k⟩) := by
      intro hmem
      have hsub : (⟨Φ (MvPolynomial.X a), hmem⟩ : Poly(K, e) 1) =
          ∑ k, (⟨MvPolynomial.C (c a k) * MvPolynomial.X k,
            (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              ((MvPolynomial.isHomogeneous_X K k).C_mul _)⟩ : Poly(K, e) 1) := by
        apply Subtype.ext
        simp [hΦX a]
      rw [hsub, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hterm : (⟨MvPolynomial.C (c a k) * MvPolynomial.X k,
            (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              ((MvPolynomial.isHomogeneous_X K k).C_mul _)⟩ : Poly(K, e) 1) =
          (c a k) • (⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X K k⟩ : Poly(K, e) 1) := by
        apply Subtype.ext
        simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]
      rw [hterm]
      exact (Proj.toSpecCoeff_appTop_smul_toTwistingSheaf (Poly(K, e)) rfl (c a k) _).symm
    have happLE : ∀ (h : (⊤ : X.Opens) ≤ j0 ⁻¹ᵁ ⊤) (r : Γ(PSpace(K, e), ⊤)),
        (j0.appLE ⊤ ⊤ h).hom r = (j0.appTop).hom r := by
      intro h r
      have e : homOfLE h = 𝟙 (⊤ : X.Opens) := Subsingleton.elim _ _
      simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
      erw [e]
      simp [Scheme.Hom.appTop]
      exact RingHom.id_apply _
    have S6 : ∀ (h : (⊤ : X.Opens) ≤ j0 ⁻¹ᵁ ⊤),
        αs.hom.app ⊤ (j0.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ h
          (∑ k, ((Proj.toSpecCoeff (Poly(K, e))).appTop
              ((Scheme.ΓSpecIso (.of K)).inv (c a k))) •
            (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
              ⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X K k⟩))) =
        ∑ k, (Scheme.Modules.baseRingToGlobalSections K X (c a k)) • (s k) := by
      intro h
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_smulₛₗ, happLE h, Scheme.Modules.Hom.app_smul, hαs' h k, hscalar (c a k)]
    have S7 : (∑ k, (Scheme.Modules.baseRingToGlobalSections K X (c a k)) • (s k)) = b a := by
      rw [← s.sum_repr (b a)]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Scheme.Modules.base_smul_globalSections]
    have S2 : ∀ (h : (⊤ : X.Opens) ≤ (j0 ≫ ψ) ⁻¹ᵁ ⊤)
        (u : Γ(Proj.twistingSheaf (Poly(K, e)) 1, ⊤)),
        (((Scheme.Modules.pullbackComp j0 ψ).app
            (Proj.twistingSheaf (Poly(K, e)) 1)).inv).app ⊤
          ((j0 ≫ ψ).pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ h u) =
        j0.pullbackSectionsLE ((Scheme.Modules.pullback ψ).obj
            (Proj.twistingSheaf (Poly(K, e)) 1)) ⊤ ⊤ (by simp)
          (ψ.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ (by simp) u) :=
      fun h u ↦ Scheme.Hom.pullbackSectionsLE_comp ψ
        (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ j0 ⊤ (by simp) (by simp) u
    have step1 : α.hom.app ⊤ ((j0 ≫ ψ).pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1)
          ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)) =
        αs.hom.app ⊤ (j0.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ (by simp)
          (ι.hom.app ⊤ (ψ.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
              ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)))) := by
      simp only [hαdef, Iso.trans_hom, Scheme.Modules.Hom.comp_app, Functor.mapIso_hom,
        Iso.symm_hom, ConcreteCategory.comp_apply]
      exact congrArg (αs.hom.app ⊤)
        ((congrArg (((Scheme.Modules.pullback j0).map ι.hom).app ⊤) (S2 _ _)).trans
          (Scheme.Hom.pullbackSectionsLE_naturality j0 _ ⊤ ⊤ _ ι.hom _))
    calc α.hom.app ⊤ ((j0 ≫ ψ).pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1)
          ⊤ ⊤ (by simp)
          (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
            ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩))
        = αs.hom.app ⊤ (j0.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ (by simp)
            (ι.hom.app ⊤ (ψ.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ (by simp)
              (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
                ⟨MvPolynomial.X a, MvPolynomial.isHomogeneous_X K a⟩)))) := step1
      _ = αs.hom.app ⊤ (j0.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ (by simp)
            (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
              ⟨Φ (MvPolynomial.X a),
                (by rw [hΦX a]
                    exact (MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hΦhom1 a))⟩)) :=
          congrArg (αs.hom.app ⊤)
            (congrArg (fun u ↦ j0.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤
              (by simp) u) (S4 _ _))
      _ = αs.hom.app ⊤ (j0.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤ (by simp)
            (∑ k, ((Proj.toSpecCoeff (Poly(K, e))).appTop
                ((Scheme.ΓSpecIso (.of K)).inv (c a k))) •
              (Proj.toTwistingSheaf (Poly(K, e)) (n := 1) (j := 1) rfl ⊤
                ⟨MvPolynomial.X k, MvPolynomial.isHomogeneous_X K k⟩))) :=
          congrArg (αs.hom.app ⊤)
            (congrArg (fun u ↦ j0.pullbackSectionsLE (Proj.twistingSheaf (Poly(K, e)) 1) ⊤ ⊤
              (by simp) u) (S5 _))
      _ = ∑ k, (Scheme.Modules.baseRingToGlobalSections K X (c a k)) • (s k) := S6 _
      _ = b a := S7

end HodgeAtoms
