module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_cover
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universalCubicChartEquation
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal.pullback_chart_ideal.le_principal.chart_eval
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.RingTheory.TensorProduct.IsDomain

public section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
open scoped TensorProduct
attribute [local instance] MvPolynomial.gradedAlgebra

set_option backward.isDefEq.respectTransparency false in
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal.pullback_chart_ideal.le_principal.chart_equation_specialization"]
theorem cubicFiber_chart_equation_specialization
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (b : Spec (CommRingCat.of ℂ) ⟶
      «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : HodgeAtoms.IsCubicFormPoint F hhom b)
    (k : { d : Fin 6 →₀ ℕ // d.degree = 3}) (i : Fin 6) :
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
    Ideal.comap f
      (Ideal.map (CommRingCat.Hom.hom (Scheme.Hom.appLE g U W hW))
        (Ideal.span {sectionEquation})) ≤
      Ideal.span {Away.mk ℬ hx 3 F hhom} := by
  intro PV P5 P g j instJ W U ℬ instB hx f V Vdual 𝒜 instA ιS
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
  have hmemS (ψ : Vdual) : ιS ψ ∈ 𝒜 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ
  let A := Away 𝒜 (ιS (dualForm k.1))
  let B := Away ℬ (MvPolynomial.X i)
  letI : Algebra ℂ A :=
    HomogeneousLocalization.algebra 𝒜 (.powers (ιS (dualForm k.1)))
  letI : Algebra ℂ B :=
    HomogeneousLocalization.algebra ℬ (.powers (MvPolynomial.X i))
  have hxB : MvPolynomial.X (R := ℂ) (σ := Fin 6) i ∈ ℬ 1 :=
    MvPolynomial.isHomogeneous_X ℂ i
  let chartEquation := (CommRingCat.Hom.hom
    (Scheme.ΓSpecIso (CommRingCat.of (A ⊗[ℂ] B))).inv)
      (universalCubicChartEquation k i)
  let sectionEquation := (ConcreteCategory.hom (Scheme.Hom.appIso j ⊤).inv) chartEquation
  let f := CommRingCat.Hom.hom
    (Proj.basicOpenIsoAway ℬ (MvPolynomial.X i) hxB Nat.one_pos).hom
  rcases subsingleton_or_nontrivial B with hB | hB
  · intro x hxmem
    rw [Subsingleton.elim x 0]
    exact Ideal.zero_mem _
  · have hk : F.coeff k.1 ≠ 0 := by
      by_contra hc
      have hc0 : F.coeff k.1 = 0 := hc
      obtain ⟨xB⟩ : Nonempty (PrimeSpectrum B) :=
        PrimeSpectrum.nonempty_iff_nontrivial.mpr hB
      have hxmem : (Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos) xB ∈ W.1 :=
        (Proj.top_le_awayι_preimage_basicOpen hxB Nat.one_pos) (Set.mem_univ xB)
      have hgU : g.base ((Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos) xB) ∈ U.1 :=
        hW hxmem
      have hrange : g.base ((Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos) xB) ∈
          Set.range j := by
        have h := hgU
        rw [show U.1 = j ''ᵁ ⊤ from rfl, j.image_top_eq_opensRange,
          Scheme.Hom.mem_opensRange] at h
        exact h
      dsimp only [j] at hrange
      rw [universalCubicChartImmersion_eq_pullback_map] at hrange
      have hfirst_range : (pullback.fst PV.hom P5.hom).base
            (g.base ((Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos) xB)) ∈
          Set.range (Proj.awayι 𝒜 (ιS (dualForm k.1)) (hmemS _) Nat.one_pos) := by
        obtain ⟨y, hy⟩ := hrange
        refine ⟨pullback.fst (Spec.algebraMap ℂ A) (Spec.algebraMap ℂ B)
          ((pullbackSpecIso ℂ A B).inv y), ?_⟩
        rw [← hy]
        have hmapfst : (pullback.map (Spec.algebraMap ℂ A) (Spec.algebraMap ℂ B) PV.hom P5.hom
              (Proj.awayι 𝒜 (ιS (dualForm k.1)) (hmemS _) Nat.one_pos)
              (Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos) (𝟙 _)
              (by rw [Category.comp_id]
                  exact (TauCeti.SymmetricAlgebra.awayι_projToSpec ℂ Vdual (hmemS _)
                    Nat.one_pos).symm)
              (by rw [Category.comp_id]
                  exact (Proj.awayι_toSpecCoeff ℬ hxB Nat.one_pos).symm)) ≫
            pullback.fst PV.hom P5.hom =
          pullback.fst (Spec.algebraMap ℂ A) (Spec.algebraMap ℂ B) ≫
            Proj.awayι 𝒜 (ιS (dualForm k.1)) (hmemS _) Nat.one_pos :=
        pullback.lift_fst _ _ _
        have hpt := congrArg (fun q : pullback (Spec.algebraMap ℂ A) (Spec.algebraMap ℂ B) ⟶
            PV.left => q.base ((pullbackSpecIso ℂ A B).inv y)) hmapfst
        simp only [Scheme.Hom.comp_base, TopCat.comp_app, Scheme.Hom.comp_apply] at hpt ⊢
        exact hpt.symm
      have hcomp₁ : g ≫ pullback.fst PV.hom P5.hom = P5.hom ≫ b :=
        CategoryTheory.SplitEpi.pullback_section_fst ⟨b, hb.1⟩ P5.hom
      have hclosed : P5.hom.base ((Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos) xB) =
          IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      have hfirst : (pullback.fst PV.hom P5.hom).base
            (g.base ((Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos) xB)) =
          b.base (IsLocalRing.closedPoint ℂ) := by
        have h := congrArg (fun q : P5.left ⟶ PV.left =>
          q.base ((Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos) xB)) hcomp₁
        simpa only [Scheme.Hom.comp_base, TopCat.comp_app, hclosed] using h
      have hbmem : b.base (IsLocalRing.closedPoint ℂ) ∈
          Proj.basicOpen 𝒜 (ιS (dualForm k.1)) := by
        have hmemrange : (pullback.fst PV.hom P5.hom).base
              (g.base ((Proj.awayι ℬ (MvPolynomial.X i) hxB Nat.one_pos) xB)) ∈
            Set.range (Proj.awayι 𝒜 (ιS (dualForm k.1)) (hmemS _) Nat.one_pos) :=
          hfirst_range
        rw [hfirst] at hmemrange
        have hmem2 : b.base (IsLocalRing.closedPoint ℂ) ∈
            (Proj.awayι 𝒜 (ιS (dualForm k.1)) (hmemS _) Nat.one_pos).opensRange :=
          Scheme.Hom.mem_opensRange.mpr hmemrange
        rwa [Proj.opensRange_awayι 𝒜 (ιS (dualForm k.1)) (hmemS _) Nat.one_pos] at hmem2
      rw [Proj.mem_basicOpen] at hbmem
      apply hbmem
      apply (hb.2 1 _ (hmemS _)).mpr
      have hcoeff : F.coeff k.1 =
          SymmetricAlgebra.lift (LinearMap.applyₗ (R := ℂ) (M₂ := ℂ) ⟨F, hhom⟩)
            (ιS (dualForm k.1)) := by
        dsimp [dualForm, ιS]
        rw [SymmetricAlgebra.lift_ι_apply, LinearMap.applyₗ_apply_apply]
        exact (TauCeti.homogeneousCoeffCLM_apply k.1 ⟨F, hhom⟩).symm
      exact hcoeff.symm.trans hc0
    have hspan : Ideal.span {f (Away.mk ℬ hxB 3 F hhom)} =
        Ideal.span {(Scheme.Hom.appLE g U.1 W.1 hW).hom sectionEquation} :=
      cubicFiber_chart_eval F hhom b hb k hk i hW
    have hf : Function.Bijective f :=
      ConcreteCategory.bijective_of_isIso
        (Proj.basicOpenIsoAway ℬ (MvPolynomial.X i) hxB Nat.one_pos).hom
    have hmapspan : Ideal.span {f (Away.mk ℬ hxB 3 F hhom)} =
        (Ideal.span {Away.mk ℬ hxB 3 F hhom}).map f := by
      rw [Ideal.map_span, Set.image_singleton]
    have key : Ideal.comap f
          (Ideal.map (Scheme.Hom.appLE g U.1 W.1 hW).hom (Ideal.span {sectionEquation})) =
        Ideal.span {Away.mk ℬ hxB 3 F hhom} := by
      rw [Ideal.map_span, Set.image_singleton, ← hspan, hmapspan,
        Ideal.comap_map_of_bijective f hf]
    exact key.le

end
