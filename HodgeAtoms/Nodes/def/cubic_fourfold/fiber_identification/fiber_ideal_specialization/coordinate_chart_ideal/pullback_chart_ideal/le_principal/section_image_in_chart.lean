module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal.point_in_chart
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_as_proj_quotient.universal_fiber_is_zero_locus.chart_ideal_eq_zero_scheme.chart_cover
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.RingTheory.TensorProduct.IsDomain

public section

open AlgebraicGeometry CategoryTheory Limits HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "def.cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal.pullback_chart_ideal.le_principal.section_image_in_chart"]
theorem cubicFiber_section_image_in_chart
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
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
    W.1 ≤ g ⁻¹ᵁ U.1 := by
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
  have hxi : MvPolynomial.X (R := ℂ) (σ := Fin 6) i ∈ ℬ 1 :=
    MvPolynomial.isHomogeneous_X _ _
  let V := ↥(MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
  let Vdual := V →ₗ[ℂ] ℂ
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ Vdual
  letI : GradedRing 𝒜 := TauCeti.SymmetricAlgebra.gradedAlgebra ℂ Vdual
  let ιS : Vdual →ₗ[ℂ] SymmetricAlgebra ℂ Vdual := SymmetricAlgebra.ι ℂ Vdual
  let dualForm (d : Fin 6 →₀ ℕ) : Vdual :=
    (TauCeti.homogeneousCoeffCLM (R := ℂ) (σ := Fin 6) 3 d).toLinearMap
  have hmemS (ψ : Vdual) : ιS ψ ∈ 𝒜 1 :=
    TauCeti.SymmetricAlgebra.ι_mem_homogeneousSubmodule ℂ Vdual ψ
  have hW : W.1 ≤ g ⁻¹ᵁ U.1 := by
    intro x hx
    change g.base x ∈ j ''ᵁ ⊤
    rw [j.image_top_eq_opensRange, Scheme.Hom.mem_opensRange]
    have hbchart := cubicFiber_point_in_chart F hF hhom b hb k hk
    let PVh := PV.hom
    let P5h := P5.hom
    let x' : P := g x
    have hcomp₁ : g ≫ pullback.fst PVh P5h = P5h ≫ b := by
      dsimp [g, PVh, P5h]
      simp
    have hcomp₂ : g ≫ pullback.snd PVh P5h = 𝟙 _ := by
      dsimp [g, PVh, P5h]
      simp
    have hclosed : P5h.base x = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
    have hfirst : (pullback.fst PVh P5h).base x' = b.base (IsLocalRing.closedPoint ℂ) := by
      have h := congrArg (fun q : P5.left ⟶ PV.left => q.base x) hcomp₁
      simpa only [Scheme.Hom.comp_base, TopCat.comp_app, hclosed] using h
    have hsecond : (pullback.snd PVh P5h).base x' = x := by
      have h := congrArg (fun q : P5.left ⟶ P5.left => q.base x) hcomp₂
      change (pullback.snd PVh P5h) (g x) = x
      calc
        _ = (𝟙 P5.left) x := by
          simpa only [Scheme.Hom.comp_base, TopCat.comp_app] using h
        _ = x := by simp
    have aux : ∀ {X Y Z : Scheme} (e : X ≅ Y) (m : X ⟶ Z) (w : Z),
        w ∈ Set.range m → w ∈ Set.range (e.inv ≫ m) := by
      rintro _ _ _ e m w ⟨y, rfl⟩
      exact ⟨e.hom y, by rw [← Scheme.Hom.comp_apply, e.hom_inv_id_assoc]⟩
    have aux2 : ∀ {X Y S X' Y' : Scheme} (f : X ⟶ S) (g : Y ⟶ S)
        (f' : X' ⟶ S) (g' : Y' ⟶ S) (i₁ : X ⟶ X') (i₂ : Y ⟶ Y')
        (e₁ : f ≫ 𝟙 S = i₁ ≫ f') (e₂ : g ≫ 𝟙 S = i₂ ≫ g')
        (w : ↥(pullback f' g')),
        pullback.fst f' g' w ∈ Set.range i₁ →
        pullback.snd f' g' w ∈ Set.range i₂ →
        w ∈ Set.range (pullback.map f g f' g' i₁ i₂ (𝟙 S) e₁ e₂) := by
      intro X Y S X' Y' f g f' g' i₁ i₂ e₁ e₂ w h₁ h₂
      rw [Scheme.Pullback.range_map]
      exact ⟨h₁, h₂⟩
    dsimp only [j]
    rw [universalCubicChartImmersion_eq_pullback_map]
    refine aux _ _ _ (aux2 _ _ _ _ _ _ _ _ _ ?_ ?_)
    · letI : IsOpenImmersion (Proj.awayι 𝒜 (ιS (dualForm k.1)) (hmemS _) Nat.one_pos) :=
        Proj.instIsOpenImmersionAwayι 𝒜 (ιS (dualForm k.1)) (hmemS _) Nat.one_pos
      change _ ∈ (Proj.awayι 𝒜 (ιS (dualForm k.1)) (hmemS _) Nat.one_pos).opensRange
      rw [Proj.opensRange_awayι 𝒜 (ιS (dualForm k.1)) (hmemS _) Nat.one_pos, hfirst]
      exact hbchart
    · letI : IsOpenImmersion (Proj.awayι ℬ (MvPolynomial.X i) hxi Nat.one_pos) :=
        Proj.instIsOpenImmersionAwayι ℬ (MvPolynomial.X i) hxi Nat.one_pos
      change _ ∈ (Proj.awayι ℬ (MvPolynomial.X i) hxi Nat.one_pos).opensRange
      rw [Proj.opensRange_awayι ℬ (MvPolynomial.X i) hxi Nat.one_pos, hsecond]
      exact hx
  exact hW

end
