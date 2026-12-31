module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_cover
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universal_hypersurface
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal.point_in_chart
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartImmersion
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartEquation
import TauCeti.AlgebraicGeometry.Pullback.SpecMap
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.DescentLocus.Chart
import TauCeti.RingTheory.MvPolynomial.Basic

public section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
open scoped TensorProduct BigOperators
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the universal chart equation along the section at `F`: in
sections on the `i`-chart, `F / X_i^3` and the pulled-back chart equation
generate the same principal ideal (they differ by the unit `F.coeff k`). -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal.pullback_chart_ideal.le_principal.chart_eval"]
theorem cubicFiber_chart_eval
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (b : Spec (CommRingCat.of ℂ) ⟶
      «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : HodgeAtoms.IsCubicFormPoint F hhom b)
    (k : { d : Fin 6 →₀ ℕ // d.degree = 3}) (hk : F.coeff k.1 ≠ 0) (i : Fin 6) :
    let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
    let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
    let P := pullback PV.hom P5.hom
    let g : P5.left ⟶ P :=
      ((⟨b, hb.1⟩ : SplitEpi PV.hom).pullback P5.hom).section_
    let j := universalCubicChartImmersion k i
    letI : IsOpenImmersion j := universalCubicChartImmersion_isOpenImmersion_and_cover.1 k i
    let W : P5.left.affineOpens := ⟨Proj.basicOpen
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i),
      Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X _ _) Nat.one_pos⟩
    let U : P.affineOpens := ⟨j ''ᵁ ⊤,
      (isAffineOpen_top _).image_of_isOpenImmersion j⟩
    let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
    let hx : MvPolynomial.X (R := ℂ) (σ := Fin 6) i ∈ ℬ 1 :=
      MvPolynomial.isHomogeneous_X _ _
    let f := CommRingCat.Hom.hom
      (Proj.basicOpenIsoAway ℬ (MvPolynomial.X i) hx Nat.one_pos).hom
    let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    let Vdual := V →ₗ[ℂ] ℂ
    let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
    letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
    let ιS : Vdual →ₗ[ℂ] SymmetricAlgebra ℂ Vdual := SymmetricAlgebra.ι ℂ Vdual
    let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
      (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
    let A := Away 𝒜 (ιS (dualForm k.1))
    let B := Away ℬ (MvPolynomial.X i)
    letI : Algebra ℂ A :=
      HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
    letI : Algebra ℂ B :=
      HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
    let chartEquation := (CommRingCat.Hom.hom
      (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[ℂ] B))).inv)
        (universalCubicChartEquation k i)
    let sectionEquation := (ConcreteCategory.hom (Scheme.Hom.appIso j ⊤).inv) chartEquation
    ∀ hW : W.1 ≤ g ⁻¹ᵁ U.1,
    Ideal.span {f (Away.mk ℬ hx 3 F hhom)} =
      Ideal.span {(Scheme.Hom.appLE g U W hW).hom sectionEquation} := by
  intro PV P5 P g j instJ W U ℬ instB hx f V Vdual 𝒜 instA ιS
  have hF : F ≠ 0 := by
    rintro rfl
    simp at hk
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let ℬ : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  letI : GradedRing ℬ := MvPolynomial.gradedAlgebra
  let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ) ℬ
  let P := pullback PV.hom P5.hom
  let j := universalCubicChartImmersion k i
  let g : P5.left ⟶ P :=
    ((⟨b, hb.1⟩ : SplitEpi PV.hom).pullback P5.hom).section_
  let W : P5.left.affineOpens := ⟨Proj.basicOpen
    (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i),
    Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X _ _) Nat.one_pos⟩
  letI : IsOpenImmersion j :=
    universalCubicChartImmersion_isOpenImmersion_and_cover.1 k i
  let U : P.affineOpens := ⟨j ''ᵁ ⊤,
    (isAffineOpen_top _).image_of_isOpenImmersion j⟩
  dsimp only
  intro hW
  have hW : W.1 ≤ g ⁻¹ᵁ U.1 := hW
  let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
  let Vdual := V →ₗ[ℂ] ℂ
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
  letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let ιS : Vdual →ₗ[ℂ] SymmetricAlgebra ℂ Vdual := SymmetricAlgebra.ι ℂ Vdual
  let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
    (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
  let A := Away 𝒜 (ιS (dualForm k.1))
  let B := Away ℬ (MvPolynomial.X i)
  letI : Algebra ℂ A :=
    HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
  letI : Algebra ℂ B :=
    HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
  have hxB : MvPolynomial.X (R := ℂ) (σ := Fin 6) i ∈ ℬ 1 :=
    MvPolynomial.isHomogeneous_X ℂ i
  have hmem_k : ιS (dualForm k.1) ∈ 𝒜 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual _
  have hmem_e : ∀ e : {d : Fin 6 →₀ ℕ // d.degree = 3},
      ιS (dualForm e.1) ∈ 𝒜 1 := fun e =>
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual _
  let chartEq : Γ(Spec (CommRingCat.of (A ⊗[ℂ] B)), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[ℂ] B))).inv.hom
      (universalCubicChartEquation k i)
  let sectionEq : Γ(P, U.1) := (j.appIso ⊤).inv chartEq
  let fB : B → Γ(P5.left, W.1) :=
    (Proj.basicOpenIsoAway ℬ (MvPolynomial.X i) hxB Nat.one_pos).hom.hom
  -- Lift `b` to the `k`-chart of the parameter space.
  haveI : IsOpenImmersion
      (Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos) :=
    Proj.instIsOpenImmersionAwayι 𝒜 _ hmem_k Nat.one_pos
  have hrng : Set.range b ⊆ Set.range
      (Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos) := by
    rintro y ⟨z, rfl⟩
    have hz : z = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    rw [hz]
    have hchart : b.base (IsLocalRing.closedPoint ℂ) ∈
        Proj.basicOpen 𝒜 (ιS (dualForm k.1)) :=
      cubicFiber_point_in_chart F hF hhom b hb k hk
    rw [← Proj.opensRange_awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos] at hchart
    exact Scheme.Hom.mem_opensRange.mp hchart
  let t : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of A) :=
    IsOpenImmersion.lift _ b hrng
  have ht : t ≫ Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos = b :=
    IsOpenImmersion.lift_fac _ _ _
  let rCat : CommRingCat.of A ⟶ CommRingCat.of ℂ := Spec.preimage t
  have htmap : Spec.map rCat = t := Spec.map_preimage t
  have hAproj : Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos ≫ PV.hom =
      Spec.algebraMap ℂ A := by
    have h : Spec.algebraMap ℂ A ≫ 𝟙 _ =
        Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos ≫ PV.hom := by
      rw [Category.comp_id]
      exact (TauCeti.SymmetricAlgebra.awayι_projToSpec ℂ Vdual hmem_k Nat.one_pos).symm
    rw [Category.comp_id] at h
    exact h.symm
  have hscalarCat : CommRingCat.ofHom (algebraMap ℂ A) ≫ rCat = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, htmap, Spec.map_id]
    calc t ≫ Spec.algebraMap ℂ A
        = t ≫ (Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos ≫ PV.hom) := by
          rw [hAproj]
      _ = b ≫ PV.hom := by rw [← Category.assoc, ht]
      _ = 𝟙 _ := hb.1
  let r : A →ₐ[ℂ] ℂ :=
    { toRingHom := rCat.hom
      commutes' := fun c => by
        have h := congrArg
          (fun φ : CommRingCat.of ℂ ⟶ CommRingCat.of ℂ => φ.hom c) hscalarCat
        simpa using h }
  have hrval : ∀ e : {d : Fin 6 →₀ ℕ // d.degree = 3},
      r (Away.mk 𝒜 hmem_k 1 (ιS (dualForm e.1)) (hmem_e e)) =
        F.coeff e.1 / F.coeff k.1 := by
    intro e
    set lam := F.coeff e.1 / F.coeff k.1 with hlam
    set num := ιS (dualForm e.1) - lam • ιS (dualForm k.1) with hnumdef
    have hnum : num ∈ 𝒜 1 :=
      sub_mem (hmem_e e) ((𝒜 1).smul_mem lam hmem_k)
    have hmk : Away.mk 𝒜 hmem_k 1 num hnum =
        Away.mk 𝒜 hmem_k 1 (ιS (dualForm e.1)) (hmem_e e) -
          algebraMap ℂ A lam := by
      have hdecomp : (⟨num, hnum⟩ : 𝒜 (1 • 1)) =
          (⟨ιS (dualForm e.1), hmem_e e⟩ : 𝒜 (1 • 1)) -
            lam • (⟨ιS (dualForm k.1), hmem_k⟩ : 𝒜 (1 • 1)) := by
        apply Subtype.ext
        simp [hnumdef]
      calc Away.mk 𝒜 hmem_k 1 num hnum
          = Away.mkLinearMap hmem_k 1
              ⟨num, hnum⟩ :=
            (Away.mkLinearMap_apply
              hmem_k 1 ⟨num, hnum⟩).symm
        _ = Away.mk 𝒜 hmem_k 1 (ιS (dualForm e.1)) (hmem_e e) -
              algebraMap ℂ A lam := by
            rw [hdecomp, map_sub, map_smul]
            simp only [Away.mkLinearMap_apply,
              HomogeneousLocalization.Away.mk_self,
              Algebra.algebraMap_eq_smul_one]
    have hcoeff : ∀ d : Fin 6 →₀ ℕ,
        SymmetricAlgebra.lift
            (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) ⟨F, hhom⟩)
            (ιS (dualForm d)) = F.coeff d := by
      intro d
      dsimp only [ιS, dualForm]
      rw [SymmetricAlgebra.lift_ι_apply, LinearMap.applyₗ_apply_apply]
      exact TauCeti.homogeneousCoeffCLM_apply d ⟨F, hhom⟩
    have heval : SymmetricAlgebra.lift
          (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) ⟨F, hhom⟩) num = 0 := by
      rw [hnumdef, map_sub, map_smul, hcoeff e.1, hcoeff k.1]
      simp only [smul_eq_mul]
      rw [hlam, div_mul_cancel₀ _ hk, sub_self]
    have hprime : num ∈
        (b.base (IsLocalRing.closedPoint ℂ)).asHomogeneousIdeal :=
      (hb.2 1 num hnum).mpr heval
    have hnotmem : b.base (IsLocalRing.closedPoint ℂ) ∉
        Proj.basicOpen 𝒜 num := by
      rw [Proj.mem_basicOpen]
      exact fun h => h hprime
    have hpt : (Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos)
          (t (IsLocalRing.closedPoint ℂ)) =
        b (IsLocalRing.closedPoint ℂ) := by
      have h := congrArg (fun q : Spec (CommRingCat.of ℂ) ⟶ PV.left =>
        q (IsLocalRing.closedPoint ℂ)) ht
      rw [Scheme.Hom.comp_apply] at h
      exact h
    have hnotpre : t.base (IsLocalRing.closedPoint ℂ) ∉
        (Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos) ⁻¹ᵁ
          Proj.basicOpen 𝒜 num := by
      intro hmem
      apply hnotmem
      have hmem' : (Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos)
            (t (IsLocalRing.closedPoint ℂ)) ∈ Proj.basicOpen 𝒜 num := hmem
      rwa [hpt] at hmem'
    have hpre : (Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos) ⁻¹ᵁ
          Proj.basicOpen 𝒜 num =
        PrimeSpectrum.basicOpen (Away.isLocalizationElem hmem_k hnum) :=
      Proj.awayι_preimage_basicOpen 𝒜 hmem_k Nat.one_pos hnum Nat.one_pos
    rw [hpre] at hnotpre
    have hmemA : Away.mk 𝒜 hmem_k 1 num hnum ∈
        (t.base (IsLocalRing.closedPoint ℂ)).asIdeal := by
      rw [PrimeSpectrum.mem_basicOpen] at hnotpre
      simpa only [HomogeneousLocalization.Away.isLocalizationElem, pow_one,
        not_not] using hnotpre
    have hker : (t.base (IsLocalRing.closedPoint ℂ)).asIdeal =
        RingHom.ker r.toRingHom := by
      have hrCatEq : rCat = CommRingCat.ofHom rCat.hom := by
        apply CommRingCat.hom_ext
        simp
      rw [← htmap, hrCatEq]
      exact Stacks.AlgebraicGeometry.DescentLocus.specMap_closedPoint_asIdeal _
    have hr0 : r (Away.mk 𝒜 hmem_k 1 num hnum) = 0 := by
      have hmemker : Away.mk 𝒜 hmem_k 1 num hnum ∈
          RingHom.ker r.toRingHom := hker ▸ hmemA
      exact hmemker
    have hsub : r (Away.mk 𝒜 hmem_k 1 (ιS (dualForm e.1)) (hmem_e e)) -
        lam = 0 := by
      have h0 := hr0
      rw [hmk, map_sub] at h0
      simpa using h0
    exact sub_eq_zero.mp hsub
  let qAlg : A ⊗[ℂ] B →ₐ[ℂ] B :=
    Algebra.TensorProduct.lift ((Algebra.ofId ℂ B).comp r) (AlgHom.id ℂ B)
      (fun x y => Algebra.commutes (r x) y)
  have hSquare : Spec.map (CommRingCat.ofHom qAlg.toRingHom) ≫ j =
      Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos ≫ g := by
    have hA' : Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) ≫
          𝟙 (Spec (CommRingCat.of ℂ)) =
        Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos ≫ PV.hom := by
      rw [Category.comp_id]
      exact (TauCeti.SymmetricAlgebra.awayι_projToSpec ℂ Vdual
        hmem_k Nat.one_pos).symm
    have hB' : Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) ≫
          𝟙 (Spec (CommRingCat.of ℂ)) =
        Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos ≫ P5.hom := by
      rw [Category.comp_id]
      exact (Proj.awayι_toSpecCoeff ℬ hxB Nat.one_pos).symm
    have hj1 : j ≫ pullback.fst PV.hom P5.hom =
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
          Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos :=
      TauCeti.AlgebraicGeometry.tensorProductChart_fst
        (IsPullback.of_hasPullback PV.hom P5.hom) hA' hB'
    have hj2 : j ≫ pullback.snd PV.hom P5.hom =
        Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeRight (R := ℂ) (A := A) (B := B)).toRingHom) ≫
          Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos :=
      TauCeti.AlgebraicGeometry.tensorProductChart_snd
        (IsPullback.of_hasPullback PV.hom P5.hom) hA' hB'
    have hg1 : g ≫ pullback.fst PV.hom P5.hom = P5.hom ≫ b :=
      CategoryTheory.SplitEpi.pullback_section_fst ⟨b, hb.1⟩ P5.hom
    have hg2 : g ≫ pullback.snd PV.hom P5.hom = 𝟙 _ :=
      ((⟨b, hb.1⟩ : SplitEpi PV.hom).pullback P5.hom).id
    have hBproj : Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos ≫ P5.hom =
        Spec.algebraMap ℂ B := by
      rw [Category.comp_id] at hB'
      exact hB'.symm
    have hcomp1 : CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom ≫
          CommRingCat.ofHom qAlg.toRingHom =
        rCat ≫ CommRingCat.ofHom (algebraMap ℂ B) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      simp [Algebra.TensorProduct.includeLeftRingHom_apply]
      change Algebra.TensorProduct.lift ((Algebra.ofId ℂ B).comp r) (AlgHom.id ℂ B)
          _ (a ⊗ₜ[ℂ] (1 : B)) = algebraMap ℂ B (rCat.hom a)
      rw [Algebra.TensorProduct.lift_tmul]
      simp
      rfl
    have hcomp2 : CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := ℂ) (A := A) (B := B)).toRingHom ≫
          CommRingCat.ofHom qAlg.toRingHom =
        𝟙 (CommRingCat.of B) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro b
      simp [Algebra.TensorProduct.includeRight_apply]
      change Algebra.TensorProduct.lift ((Algebra.ofId ℂ B).comp r) (AlgHom.id ℂ B)
          _ ((1 : A) ⊗ₜ[ℂ] b) = b
      rw [Algebra.TensorProduct.lift_tmul]
      simp
    apply pullback.hom_ext
    · calc (Spec.map (CommRingCat.ofHom qAlg.toRingHom) ≫ j) ≫
          pullback.fst PV.hom P5.hom
        = Spec.map (CommRingCat.ofHom qAlg.toRingHom) ≫
            (Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) ≫
              Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos) := by
            rw [Category.assoc, hj1]
        _ = Spec.algebraMap ℂ B ≫
            (t ≫ Proj.awayι 𝒜 (ιS (dualForm k.1)) hmem_k Nat.one_pos) := by
            rw [← Category.assoc, ← Spec.map_comp, hcomp1, Spec.map_comp, htmap]
            simp only [AlgebraicGeometry.Spec.algebraMap, Category.assoc]
        _ = Spec.algebraMap ℂ B ≫ b := by rw [ht]
        _ = (Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos ≫ g) ≫
            pullback.fst PV.hom P5.hom := by
            rw [Category.assoc, hg1, ← Category.assoc, hBproj]
    · calc (Spec.map (CommRingCat.ofHom qAlg.toRingHom) ≫ j) ≫
          pullback.snd PV.hom P5.hom
        = Spec.map (CommRingCat.ofHom qAlg.toRingHom) ≫
            (Spec.map (CommRingCat.ofHom
                (Algebra.TensorProduct.includeRight (R := ℂ) (A := A)
                  (B := B)).toRingHom) ≫
              Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos) := by
            rw [Category.assoc, hj2]
        _ = Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos := by
            rw [← Category.assoc, ← Spec.map_comp, hcomp2]
            simp
        _ = (Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos ≫ g) ≫
            pullback.snd PV.hom P5.hom := by
            rw [Category.assoc, hg2]
            exact (Category.comp_id _).symm
  have hEval1 : (Scheme.Hom.appLE g U.1 W.1 hW).hom sectionEq =
      fB (qAlg (universalCubicChartEquation k i)) := by
    have hleB : (⊤ : (Spec (CommRingCat.of B)).Opens) ≤
        (Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos) ⁻¹ᵁ W.1 :=
      Proj.top_le_awayι_preimage_basicOpen hxB Nat.one_pos
    haveI : IsIso (Proj.awayToSection ℬ (MvPolynomial.X i)) := by
      rw [← Proj.basicOpenIsoAway_hom ℬ (MvPolynomial.X i) hxB Nat.one_pos]
      infer_instance
    haveI : IsIso (Proj.awayToSection ℬ (MvPolynomial.X i) ≫
        (Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos).appLE
          (Proj.basicOpen ℬ (MvPolynomial.X i)) ⊤
          (Proj.top_le_awayι_preimage_basicOpen hxB Nat.one_pos)) := by
      rw [Proj.awayToSection_comp_awayι_appLE hxB Nat.one_pos]
      infer_instance
    haveI : IsIso ((Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos).appLE
        W.1 ⊤ hleB) :=
      CategoryTheory.IsIso.of_isIso_comp_left
        (Proj.awayToSection ℬ (MvPolynomial.X i))
        ((Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos).appLE W.1 ⊤ hleB)
    apply (ConcreteCategory.bijective_of_isIso
      ((Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos).appLE W.1 ⊤ hleB)).1
    have hjapp : (j.appLE U.1 ⊤ (Scheme.Hom.preimage_image_eq j ⊤).ge).hom
        sectionEq = chartEq := by
      have h2 : (j.appIso ⊤).hom sectionEq = chartEq :=
        Iso.inv_hom_id_apply (j.appIso ⊤) chartEq
      have happ := Scheme.Hom.appIso_hom' j ⊤
      change (j.appLE (j ''ᵁ ⊤) ⊤ (Scheme.Hom.preimage_image_eq j ⊤).ge).hom
        sectionEq = chartEq
      rw [← happ]
      exact h2
    have hspecapp : ((Spec.map (CommRingCat.ofHom qAlg.toRingHom)).appLE ⊤ ⊤
          (by simp)).hom chartEq =
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
          (qAlg (universalCubicChartEquation k i)) := by
      have happTop : (Spec.map (CommRingCat.ofHom qAlg.toRingHom)).appLE ⊤ ⊤
            (by simp) =
          (Spec.map (CommRingCat.ofHom qAlg.toRingHom)).appTop := by
        simp [Scheme.Hom.appLE]
      have hnat := Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom qAlg.toRingHom)
      have h := congrArg (fun ψ => ψ.hom (universalCubicChartEquation k i)) hnat
      simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
      rw [happTop]
      exact h.symm
    have hfb : ((Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos).appLE
          W.1 ⊤ hleB).hom (fB (qAlg (universalCubicChartEquation k i))) =
        (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
          (qAlg (universalCubicChartEquation k i)) := by
      have hcomp := Proj.awayToSection_comp_awayι_appLE hxB Nat.one_pos
      have h := congrArg
        (fun ψ => ψ.hom (qAlg (universalCubicChartEquation k i))) hcomp
      exact h
    have e2 : (⊤ : (Spec (CommRingCat.of B)).Opens) ≤
        (Spec.map (CommRingCat.ofHom qAlg.toRingHom) ≫ j) ⁻¹ᵁ U.1 := by
      intro x hx
      change (Spec.map (CommRingCat.ofHom qAlg.toRingHom) ≫ j) x ∈ U.1
      rw [Scheme.Hom.comp_apply]
      exact ⟨Spec.map (CommRingCat.ofHom qAlg.toRingHom) x, Set.mem_univ _, rfl⟩
    calc ((Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos).appLE
          W.1 ⊤ hleB).hom ((Scheme.Hom.appLE g U.1 W.1 hW).hom sectionEq)
        = ((Spec.map (CommRingCat.ofHom qAlg.toRingHom) ≫ j).appLE U.1 ⊤
            e2).hom sectionEq := by
          simp only [hSquare]
          exact congrArg (fun ψ => ψ.hom sectionEq)
            (Scheme.Hom.appLE_comp_appLE
              (Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos) g U.1 W.1 ⊤
              hW hleB)
      _ = ((Spec.map (CommRingCat.ofHom qAlg.toRingHom)).appLE ⊤ ⊤
            (by simp)).hom
            ((j.appLE U.1 ⊤ (Scheme.Hom.preimage_image_eq j ⊤).ge).hom
              sectionEq) :=
          (congrArg (fun ψ => ψ.hom sectionEq)
            (Scheme.Hom.appLE_comp_appLE
              (Spec.map (CommRingCat.ofHom qAlg.toRingHom)) j U.1 ⊤ ⊤
              (Scheme.Hom.preimage_image_eq j ⊤).ge (by simp))).symm
      _ = ((Spec.map (CommRingCat.ofHom qAlg.toRingHom)).appLE ⊤ ⊤
            (by simp)).hom chartEq := by rw [hjapp]
      _ = (Scheme.ΓSpecIso (CommRingCat.of B)).inv.hom
            (qAlg (universalCubicChartEquation k i)) := hspecapp
      _ = ((Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos).appLE
            W.1 ⊤ hleB).hom (fB (qAlg (universalCubicChartEquation k i))) :=
          hfb.symm
  have hEval2 : algebraMap ℂ B (F.coeff k.1) *
        (qAlg (universalCubicChartEquation k i)) =
      Away.mk ℬ hxB 3 F hhom := by
    letI : Fintype {d : Fin 6 →₀ ℕ // d.degree = 3} :=
      (Finsupp.finite_of_degree_eq (σ := Fin 6) 3).fintype
    have huniv : universalCubicChartEquation k i =
        ∑ e : {d : Fin 6 →₀ ℕ // d.degree = 3},
          Away.mk 𝒜 hmem_k 1 (ιS (dualForm e.1)) (hmem_e e) ⊗ₜ[ℂ]
            Away.mk ℬ hxB 3 (MvPolynomial.monomial e.1 (1 : ℂ))
              (MvPolynomial.isHomogeneous_monomial 1 e.2) := rfl
    have hdeg : ∀ d ∈ F.support, d.degree = 3 := by
      intro d hd
      by_contra hne
      have hh := (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom
      exact (MvPolynomial.mem_support_iff.mp hd) (hh.coeff_eq_zero hne)
    have hsumE : (∑ e : {d : Fin 6 →₀ ℕ // d.degree = 3},
          MvPolynomial.monomial e.1 (F.coeff e.1)) = F := by
      have hT : (∑ e : {d : Fin 6 →₀ ℕ // d.degree = 3},
            MvPolynomial.monomial e.1 (F.coeff e.1)) =
          ∑ d ∈ (Finset.univ : Finset {d : Fin 6 →₀ ℕ // d.degree = 3}).image
              Subtype.val,
            MvPolynomial.monomial d (F.coeff d) := by
        rw [Finset.sum_image (fun x _ y _ h => Subtype.ext h)]
      rw [hT]
      refine ((Finset.sum_subset ?_ ?_).symm).trans (MvPolynomial.as_sum F).symm
      · intro d hd
        exact Finset.mem_image.mpr ⟨⟨d, hdeg d hd⟩, Finset.mem_univ _, rfl⟩
      · intro d _ hdnot
        have hc : F.coeff d = 0 := by
          by_contra hc
          exact hdnot (MvPolynomial.mem_support_iff.mpr hc)
        simp [hc]
    have hqeq : qAlg (universalCubicChartEquation k i) =
        ∑ e : {d : Fin 6 →₀ ℕ // d.degree = 3},
          algebraMap ℂ B (F.coeff e.1 / F.coeff k.1) *
            Away.mk ℬ hxB 3 (MvPolynomial.monomial e.1 (1 : ℂ))
              (MvPolynomial.isHomogeneous_monomial 1 e.2) := by
      rw [huniv, map_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [Algebra.TensorProduct.lift_tmul]
      simp [hrval e]
    have hFdecomp : (⟨F, hhom⟩ : ℬ (3 • 1)) =
        ∑ e : {d : Fin 6 →₀ ℕ // d.degree = 3}, (F.coeff e.1) •
          (⟨MvPolynomial.monomial e.1 (1 : ℂ),
            MvPolynomial.isHomogeneous_monomial 1 e.2⟩ : ℬ (3 • 1)) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul,
        MvPolynomial.smul_monomial_one]
      rw [hsumE]
    have hFmk : Away.mk ℬ hxB 3 F hhom =
        ∑ e : {d : Fin 6 →₀ ℕ // d.degree = 3},
          algebraMap ℂ B (F.coeff e.1) *
            Away.mk ℬ hxB 3 (MvPolynomial.monomial e.1 (1 : ℂ))
              (MvPolynomial.isHomogeneous_monomial 1 e.2) := by
      calc Away.mk ℬ hxB 3 F hhom
        = Away.mkLinearMap hxB 3 ⟨F, hhom⟩ :=
          (Away.mkLinearMap_apply
            hxB 3 ⟨F, hhom⟩).symm
        _ = ∑ e : {d : Fin 6 →₀ ℕ // d.degree = 3},
            algebraMap ℂ B (F.coeff e.1) *
              Away.mk ℬ hxB 3 (MvPolynomial.monomial e.1 (1 : ℂ))
                (MvPolynomial.isHomogeneous_monomial 1 e.2) := by
            rw [hFdecomp, map_sum]
            apply Finset.sum_congr rfl
            intro e _
            rw [map_smul,
              Away.mkLinearMap_apply]
            exact Algebra.smul_def (F.coeff e.1)
              (Away.mk ℬ hxB 3 (MvPolynomial.monomial e.1 (1 : ℂ))
                (MvPolynomial.isHomogeneous_monomial 1 e.2))
    calc algebraMap ℂ B (F.coeff k.1) *
          (qAlg (universalCubicChartEquation k i))
      = ∑ e : {d : Fin 6 →₀ ℕ // d.degree = 3},
          algebraMap ℂ B (F.coeff k.1) *
            (algebraMap ℂ B (F.coeff e.1 / F.coeff k.1) *
              Away.mk ℬ hxB 3 (MvPolynomial.monomial e.1 (1 : ℂ))
                (MvPolynomial.isHomogeneous_monomial 1 e.2)) := by
          rw [hqeq, Finset.mul_sum]
      _ = ∑ e : {d : Fin 6 →₀ ℕ // d.degree = 3},
          algebraMap ℂ B (F.coeff e.1) *
            Away.mk ℬ hxB 3 (MvPolynomial.monomial e.1 (1 : ℂ))
              (MvPolynomial.isHomogeneous_monomial 1 e.2) := by
          apply Finset.sum_congr rfl; intro e _
          have hck : F.coeff k.1 * (F.coeff e.1 / F.coeff k.1) =
              F.coeff e.1 := by rw [mul_comm, div_mul_cancel₀ _ hk]
          rw [← mul_assoc, ← map_mul, hck]
      _ = Away.mk ℬ hxB 3 F hhom := hFmk.symm
  have hEval : fB (Away.mk ℬ hxB 3 F hhom) =
      fB (algebraMap ℂ B (F.coeff k.1)) *
        (Scheme.Hom.appLE g U.1 W.1 hW).hom sectionEq := by
    calc fB (Away.mk ℬ hxB 3 F hhom)
      = fB (algebraMap ℂ B (F.coeff k.1) *
          (qAlg (universalCubicChartEquation k i))) := by rw [hEval2]
      _ = fB (algebraMap ℂ B (F.coeff k.1)) *
          fB (qAlg (universalCubicChartEquation k i)) := map_mul _ _ _
      _ = fB (algebraMap ℂ B (F.coeff k.1)) *
          (Scheme.Hom.appLE g U.1 W.1 hW).hom sectionEq := by rw [hEval1]
  have hspan : Ideal.span {fB (Away.mk ℬ hxB 3 F hhom)} =
      Ideal.span {(Scheme.Hom.appLE g U.1 W.1 hW).hom sectionEq} := by
    have hu : IsUnit (fB (algebraMap ℂ B (F.coeff k.1))) :=
      IsUnit.map (Proj.basicOpenIsoAway ℬ (MvPolynomial.X i) hxB Nat.one_pos).hom.hom
        (IsUnit.map (algebraMap ℂ B) (isUnit_iff_ne_zero.mpr hk))
    rw [hEval, Ideal.span_singleton_mul_left_unit hu]
  exact hspan

end
