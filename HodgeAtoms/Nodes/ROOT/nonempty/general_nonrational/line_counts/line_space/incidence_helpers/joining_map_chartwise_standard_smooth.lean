module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.joining_line_map
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
import TauCeti.RingTheory.Grassmannian.Chart.Basic
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.Localization.Away.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_proportional
import Mathlib.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_helpers.chart_kernel_graph_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.projective_chart_normalized_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_helpers.joining_map_over_base
import TauCeti.AlgebraicGeometry.Scheme.AffinePoints
import TauCeti.LinearAlgebra.TensorProduct.Basis

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra


private theorem joiningMapChartwise_appLE_transport
    {X Y : Scheme.{0}} {j : X ⟶ Y} {U : Y.Opens} {W : X.Opens}
    (hle : W ≤ j ⁻¹ᵁ U) (hU : IsAffineOpen U) (hW : IsAffineOpen W)
    {B S : Type} [CommRing B] [CommRing S] {αB : B →+* S}
    (hα : RingHom.IsStandardSmoothOfRelativeDimension 2 αB)
    (eU : Spec (CommRingCat.of B) ⟶ Y)
    (eUiso : Spec (CommRingCat.of B) ≅ U.toScheme) (heUfac : eUiso.hom ≫ U.ι = eU)
    (fW : Spec (CommRingCat.of S) ⟶ W.toScheme) [IsIso fW]
    (hfac : fW ≫ W.ι ≫ j = Spec.map (CommRingCat.ofHom αB) ≫ eU) :
    RingHom.IsStandardSmoothOfRelativeDimension 2 (j.appLE U W hle).hom := by
  obtain ⟨θUcat, hθUcat⟩ := Spec.map_surjective (eUiso.hom ≫ hU.isoSpec.hom)
  obtain ⟨θWcat, hθWcat⟩ := Spec.map_surjective (fW ≫ hW.isoSpec.hom)
  have hEU : Spec.map θUcat ≫ hU.fromSpec = eU := by
    rw [hθUcat, Category.assoc, hU.isoSpec_hom_fromSpec, heUfac]
  have hEW : Spec.map θWcat ≫ hW.fromSpec = fW ≫ W.ι := by
    rw [hθWcat, Category.assoc, hW.isoSpec_hom_fromSpec]
  have hcomm : θWcat.hom.comp (j.appLE U W hle).hom = αB.comp θUcat.hom := by
    have hcommS : Spec.map ((j.appLE U W hle) ≫ θWcat) ≫ hU.fromSpec =
        Spec.map (θUcat ≫ CommRingCat.ofHom αB) ≫ hU.fromSpec := by
      rw [Spec.map_comp, Spec.map_comp]
      simp only [Category.assoc]
      rw [IsAffineOpen.SpecMap_appLE_fromSpec j hU hW hle,
        ← Category.assoc (Spec.map θWcat) hW.fromSpec j, hEW, Category.assoc, hfac, hEU]
    have h2s : Spec.map ((j.appLE U W hle) ≫ θWcat) =
        Spec.map (θUcat ≫ CommRingCat.ofHom αB) :=
      (cancel_mono hU.fromSpec).mp hcommS
    have h2 : (j.appLE U W hle) ≫ θWcat = θUcat ≫ CommRingCat.ofHom αB :=
      Spec.map_injective h2s
    have h3 := congrArg CommRingCat.Hom.hom h2
    simpa [CommRingCat.hom_comp] using h3
  have hθUiso : IsIso θUcat := by
    haveI happ1 : IsIso eUiso.hom.appTop :=
      ⟨eUiso.inv.appTop, by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop],
        by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]⟩
    haveI happ2 : IsIso hU.isoSpec.hom.appTop :=
      ⟨hU.isoSpec.inv.appTop,
        by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop],
        by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]⟩
    haveI happ : IsIso (eUiso.hom ≫ hU.isoSpec.hom).appTop := by
      rw [Scheme.Hom.comp_appTop]
      infer_instance
    have h1 : θUcat = (Scheme.ΓSpecIso Γ(Y, U)).inv ≫
        (eUiso.hom ≫ hU.isoSpec.hom).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of B)).hom := by
      have hn := (Scheme.ΓSpecIso_naturality θUcat).symm
      rw [hθUcat] at hn
      calc θUcat = (Scheme.ΓSpecIso Γ(Y, U)).inv ≫
              ((Scheme.ΓSpecIso Γ(Y, U)).hom ≫ θUcat) := by
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = _ := by rw [hn]
    rw [h1]
    infer_instance
  have hθWiso : IsIso θWcat := by
    haveI happ1 : IsIso fW.appTop :=
      ⟨(inv fW).appTop, by rw [← Scheme.Hom.comp_appTop, IsIso.inv_hom_id, Scheme.Hom.id_appTop],
        by rw [← Scheme.Hom.comp_appTop, IsIso.hom_inv_id, Scheme.Hom.id_appTop]⟩
    haveI happ2 : IsIso hW.isoSpec.hom.appTop :=
      ⟨hW.isoSpec.inv.appTop,
        by rw [← Scheme.Hom.comp_appTop, Iso.inv_hom_id, Scheme.Hom.id_appTop],
        by rw [← Scheme.Hom.comp_appTop, Iso.hom_inv_id, Scheme.Hom.id_appTop]⟩
    haveI happ : IsIso (fW ≫ hW.isoSpec.hom).appTop := by
      rw [Scheme.Hom.comp_appTop]
      infer_instance
    have h1 : θWcat = (Scheme.ΓSpecIso Γ(X, W)).inv ≫
        (fW ≫ hW.isoSpec.hom).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom := by
      have hn := (Scheme.ΓSpecIso_naturality θWcat).symm
      rw [hθWcat] at hn
      calc θWcat = (Scheme.ΓSpecIso Γ(X, W)).inv ≫
              ((Scheme.ΓSpecIso Γ(X, W)).hom ≫ θWcat) := by
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = _ := by rw [hn]
    rw [h1]
    infer_instance
  let eUring : Γ(Y, U) ≃+* B := RingEquiv.ofBijective θUcat.hom
    (Function.bijective_iff_has_inverse.mpr
      ⟨(asIso θUcat).inv.hom,
        fun z => by
          have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (asIso θUcat).hom_inv_id) z
          simpa using h,
        fun z => by
          have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (asIso θUcat).inv_hom_id) z
          simpa using h⟩)
  let eWring : Γ(X, W) ≃+* S := RingEquiv.ofBijective θWcat.hom
    (Function.bijective_iff_has_inverse.mpr
      ⟨(asIso θWcat).inv.hom,
        fun z => by
          have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (asIso θWcat).hom_inv_id) z
          simpa using h,
        fun z => by
          have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (asIso θWcat).inv_hom_id) z
          simpa using h⟩)
  have hφr : (j.appLE U W hle).hom =
      (eWring.symm : S →+* Γ(X, W)).comp (αB.comp (eUring : Γ(Y, U) →+* B)) := by
    apply RingHom.ext
    intro z
    have h := DFunLike.congr_fun hcomm z
    simp only [RingHom.comp_apply] at h
    have hz : eWring ((j.appLE U W hle).hom z) = αB (eUring z) := h
    calc (j.appLE U W hle).hom z = eWring.symm (αB (eUring z)) := by
          rw [← hz]
          simp
      _ = ((eWring.symm : S →+* Γ(X, W)).comp (αB.comp (eUring : Γ(Y, U) →+* B))) z := rfl
  rw [hφr]
  have h1 : RingHom.IsStandardSmoothOfRelativeDimension 2
      (αB.comp (eUring : Γ(Y, U) →+* B)) :=
    RingHom.IsStandardSmoothOfRelativeDimension.comp hα
      (RingHom.IsStandardSmoothOfRelativeDimension.equiv eUring)
  exact RingHom.IsStandardSmoothOfRelativeDimension.comp
    (RingHom.IsStandardSmoothOfRelativeDimension.equiv eWring.symm) h1


private theorem joiningMapChartwise_factor
    {V : Type} [AddCommGroup V] [Module ℂ V] {b : Module.Basis (Fin 6) ℂ V}
    {s t other : Fin 6} {e : Fin (Module.finrank ℂ V - 2) → Fin 6}
    {σ : (Fin 2 ⊕ Fin (Module.finrank ℂ V - 2)) ≃ Fin 6}
    (hσ0 : σ (Sum.inl 0) = s) (hσ1 : σ (Sum.inl 1) = other)
    (hσinr : ∀ j, σ (Sum.inr j) = e j) (ht_other : s ≠ t → t = other)
    {Inc : Scheme.{0}}
    {openImm : Inc ⟶ pullback (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))} [IsOpenImmersion openImm] {p₁ p₂ : Inc ⟶ (ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ)))}
    (hp₁def : p₁ = openImm ≫ pullback.fst (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))))
    (hp₂def : p₂ = openImm ≫ pullback.snd (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))))
    {j : Inc ⟶ (Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2))} {U : (Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)).Opens} {W Wstd : Inc.Opens}
    (hWdef : W = Wstd ⊓ j ⁻¹ᵁ U)
    (hWstddef : Wstd = ((p₁ ≫ pullback.snd (terminal.from (Spec (CommRingCat.of ℂ))) (terminal.from (Proj (homogeneousSubmodule (Fin 6) (ULift ℤ))))) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin 6) (ULift ℤ)) (X s)) ⊓
      ((p₂ ≫ pullback.snd (terminal.from (Spec (CommRingCat.of ℂ))) (terminal.from (Proj (homogeneousSubmodule (Fin 6) (ULift ℤ))))) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin 6) (ULift ℤ)) (X t)))
    {B S : Type} [CommRing B] [CommRing S]
    [Algebra ℂ B] [Algebra ℂ S]
    [Algebra (MvPolynomial (Fin 2) B) S] [Algebra B S]
    [IsScalarTower ℂ B S]
    [IsScalarTower B (MvPolynomial (Fin 2) B) S] [IsScalarTower ℂ (MvPolynomial (Fin 2) B) S]
    {Δ : MvPolynomial (Fin 2) B} [IsLocalization (Submonoid.powers Δ) S]
    {b' : Module.Basis (Fin 2 ⊕ Fin (Module.finrank ℂ V - 2)) ℂ V}
    {c : Spec (CommRingCat.of (B)) ⟶ (Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2))}
    [IsOpenImmersion c]
    (hcSpec : c ≫ Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B)))
    (hjb : j ≫ Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2) =
      openImm ≫ pullback.fst (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) ≫ (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))))
    {uS vS : S} (huS : uS = algebraMap (MvPolynomial (Fin 2) (B)) S (X 0)) (hvS : vS = algebraMap (MvPolynomial (Fin 2) (B)) S (X 1))
    {x y : Fin 6 → S}
    (hxspan : Ideal.span (Set.range x) = ⊤) (hyspan : Ideal.span (Set.range y) = ⊤)
    (hxs : x s = 1) (hx_other : x other = uS)
    (hy_s : y s = if s = t then 1 else vS) (hy_other : y other = if s = t then vS else 1)
    (hyt : y t = 1) (hy_other_eq : s = t → y other = vS) (hys_ne : s ≠ t → y s = vS)
    {px py : Spec (CommRingCat.of S) ⟶ (ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ)))}
    (hpxdef : px = projectiveCoordinatePoint (R := ℂ) x hxspan)
    (hpydef : py = projectiveCoordinatePoint (R := ℂ) y hyspan)
    {fS : Spec (CommRingCat.of S) ⟶ W.toScheme}
    (hfSj : fS ≫ W.ι ≫ j = Spec.map (CommRingCat.ofHom (algebraMap (B) S)) ≫ c)
    (hfS1 : fS ≫ W.ι ≫ p₁ = px) (hfS2 : fS ≫ W.ι ≫ p₂ = py)
    {eUiso : Spec (CommRingCat.of (B)) ≅ U.toScheme} (heUfac : eUiso.hom ≫ U.ι = c)
    {ψ : V → Fin (Module.finrank ℂ V - 2) → B}
    (hdeterm : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (α : B →ₐ[ℂ] A)
      (xA yA : Fin 6 → A)
      (hxA : Ideal.span (Set.range xA) = ⊤) (hyA : Ideal.span (Set.range yA) = ⊤)
      (a : Spec (CommRingCat.of A) ⟶ W.toScheme) (u : A),
      a ≫ W.ι ≫ p₁ = projectiveCoordinatePoint (R := ℂ) xA hxA →
      a ≫ W.ι ≫ p₂ = projectiveCoordinatePoint (R := ℂ) yA hyA →
      a ≫ W.ι ≫ j = Spec.map (CommRingCat.ofHom (α : B →+* A)) ≫ c →
      xA s = 1 → xA other = u →
      ∀ j, xA (e j) = -(α (ψ (b s) j) +
        u * α (ψ (b other) j))) (hdetermY : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (α : B →ₐ[ℂ] A)
      (xA yA : Fin 6 → A)
      (hxA : Ideal.span (Set.range xA) = ⊤) (hyA : Ideal.span (Set.range yA) = ⊤)
      (a : Spec (CommRingCat.of A) ⟶ W.toScheme) (v : A),
      a ≫ W.ι ≫ p₁ = projectiveCoordinatePoint (R := ℂ) xA hxA →
      a ≫ W.ι ≫ p₂ = projectiveCoordinatePoint (R := ℂ) yA hyA →
      a ≫ W.ι ≫ j = Spec.map (CommRingCat.ofHom (α : B →+* A)) ≫ c →
      (s = t → yA s = 1 ∧ yA other = v) → (s ≠ t → yA s = v ∧ yA other = 1) →
      ∀ j, yA (e j) = if s = t then
        -(α (ψ (b s) j) +
          v * α (ψ (b other) j))
      else
        -(v * α (ψ (b s) j) +
          α (ψ (b other) j))) (hunit : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (α : B →ₐ[ℂ] A)
      (xA yA : Fin 6 → A)
      (hxA : Ideal.span (Set.range xA) = ⊤) (hyA : Ideal.span (Set.range yA) = ⊤)
      (a : Spec (CommRingCat.of A) ⟶ W.toScheme) (u v : A),
      a ≫ W.ι ≫ p₁ = projectiveCoordinatePoint (R := ℂ) xA hxA →
      a ≫ W.ι ≫ p₂ = projectiveCoordinatePoint (R := ℂ) yA hyA →
      a ≫ W.ι ≫ j = Spec.map (CommRingCat.ofHom (α : B →+* A)) ≫ c →
      xA s = 1 → xA other = u →
      (s = t → yA s = 1 ∧ yA other = v) → (s ≠ t → yA s = v ∧ yA other = 1) →
      IsUnit ((MvPolynomial.eval₂Hom (α : B →+* A) ![u, v]) Δ)) :
    ∀ {A0 : CommRingCat} (a : Spec A0 ⟶ W.toScheme),
      ∃! θ : Spec A0 ⟶ Spec (CommRingCat.of S), θ ≫ fS = a := by
  intro A0 a
  induction a using Scheme.affinePointOver_induction
    (W.ι ≫ openImm ≫ pullback.fst (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) ≫ (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))) with
  | over A a ha =>
    have hp1base : (a ≫ W.ι ≫ p₁) ≫ (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
      simpa [hp₁def, Category.assoc] using ha
    have hp2base : (a ≫ W.ι ≫ p₂) ≫ (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
      have h12 : a ≫ W.ι ≫ openImm ≫
          CategoryTheory.Limits.pullback.fst (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) ≫ (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) =
          a ≫ W.ι ≫ openImm ≫
            CategoryTheory.Limits.pullback.snd (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) ≫ (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) := by
        rw [CategoryTheory.Limits.pullback.condition]
      simpa [hp₂def, Category.assoc] using h12.symm.trans (by simpa [hp₁def, Category.assoc] using ha)
    have hmemW : ∀ pt, (a ≫ W.ι).base pt ∈ W.carrier := fun pt => by
      have h : (a ≫ W.ι).base pt ∈ Set.range W.ι.base := ⟨a.base pt, rfl⟩
      rwa [Scheme.Opens.range_ι] at h
    have hcar : W.carrier = Wstd.carrier ∩ (j ⁻¹ᵁ U).carrier := by
      rw [hWdef]
      rfl
    have hD1 : ((a ≫ W.ι ≫ p₁) ≫ pullback.snd (terminal.from (Spec (CommRingCat.of ℂ))) (terminal.from (Proj (homogeneousSubmodule (Fin 6) (ULift ℤ))))) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin 6) (ULift ℤ)) (X s) = ⊤ := by
      refine eq_top_iff.mpr (fun pt _ => ?_)
      have h1 : pt ∈ ((a ≫ W.ι) ⁻¹ᵁ Wstd).carrier := (hcar ▸ hmemW pt).1
      rw [hWstddef] at h1
      exact h1.1
    have hD2 : ((a ≫ W.ι ≫ p₂) ≫ pullback.snd (terminal.from (Spec (CommRingCat.of ℂ))) (terminal.from (Proj (homogeneousSubmodule (Fin 6) (ULift ℤ))))) ⁻¹ᵁ Proj.basicOpen (homogeneousSubmodule (Fin 6) (ULift ℤ)) (X t) = ⊤ := by
      refine eq_top_iff.mpr (fun pt _ => ?_)
      have h1 : pt ∈ ((a ≫ W.ι) ⁻¹ᵁ Wstd).carrier := (hcar ▸ hmemW pt).1
      rw [hWstddef] at h1
      exact h1.2
    obtain ⟨xA, hx1, ⟨hxAsp, hpxA⟩, hxuniq⟩ :=
      projective_chart_normalized_point (R := ℂ) s (a ≫ W.ι ≫ p₁) hp1base hD1
    obtain ⟨yA, hy1, ⟨hyAsp, hpyA⟩, hyuniq⟩ :=
      projective_chart_normalized_point (R := ℂ) t (a ≫ W.ι ≫ p₂) hp2base hD2
    have hrangeU : Set.range (a ≫ W.ι ≫ j).base ⊆ Set.range U.ι.base := by
      rw [Scheme.Opens.range_ι]
      intro z hz
      rcases hz with ⟨pt, rfl⟩
      exact (hcar ▸ hmemW pt).2
    let aU : Spec (CommRingCat.of A) ⟶ U.toScheme :=
      IsOpenImmersion.lift U.ι (a ≫ W.ι ≫ j) hrangeU
    have haUfac : aU ≫ U.ι = a ≫ W.ι ≫ j := IsOpenImmersion.lift_fac U.ι _ hrangeU
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (aU ≫ eUiso.inv)
    have hchart : a ≫ W.ι ≫ j = Spec.map φ ≫ c := by
      have h1 : Spec.map φ ≫ eUiso.hom = aU := by
        rw [hφ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      calc a ≫ W.ι ≫ j = aU ≫ U.ι := haUfac.symm
        _ = (Spec.map φ ≫ eUiso.hom) ≫ U.ι := by rw [h1]
        _ = Spec.map φ ≫ c := by rw [Category.assoc, heUfac]
    have hoverj : (a ≫ W.ι ≫ j) ≫ Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2) =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
      have h2 : (a ≫ W.ι ≫ j) ≫ Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2) =
          a ≫ (W.ι ≫ openImm ≫
            CategoryTheory.Limits.pullback.fst (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) ≫ (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))) := by
        simp only [Category.assoc]
        rw [hjb]
      rw [h2]
      exact ha
    have hcomm : (CommRingCat.ofHom (algebraMap ℂ B)) ≫ φ =
        CommRingCat.ofHom (algebraMap ℂ A) := by
      apply Spec.map_injective
      calc Spec.map ((CommRingCat.ofHom (algebraMap ℂ B)) ≫ φ)
          = Spec.map φ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) :=
            Spec.map_comp _ _
        _ = Spec.map φ ≫ (c ≫ Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2)) := by
            rw [hcSpec]
        _ = (a ≫ W.ι ≫ j) ≫ Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2) := by
            rw [← Category.assoc, ← hchart]
        _ = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := hoverj
    let α : B →ₐ[ℂ] A := { φ.hom with commutes' := (fun r => by
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hcomm) r
      simpa using h) }
    have hα : a ≫ W.ι ≫ j = Spec.map (CommRingCat.ofHom (α : B →+* A)) ≫ c := by
      rw [show (α : B →+* A) = φ.hom from rfl, CommRingCat.ofHom_hom]
      exact hchart
    set u : A := xA other with hu_def
    set v : A := if s = t then yA other else yA s with hv_def
    have hycase1 : s = t → yA s = 1 ∧ yA other = v := by
      intro hst
      refine ⟨?_, ?_⟩
      · subst hst
        exact hy1
      · rw [hv_def, if_pos hst]
    have hycase2 : s ≠ t → yA s = v ∧ yA other = 1 := by
      intro hst
      refine ⟨?_, ?_⟩
      · rw [hv_def, if_neg hst]
      · rw [← ht_other hst]
        exact hy1
    have hθunit : IsUnit ((MvPolynomial.eval₂Hom (α : B →+* A) ![u, v]) Δ) := by
      refine hunit α xA yA hxAsp hyAsp a u v hpxA hpyA hα hx1 rfl hycase1 hycase2
    let θr : S →+* A := IsLocalization.Away.lift Δ hθunit
    let θAlg : S →ₐ[ℂ] A := { θr with commutes' := (fun r => by
      show (IsLocalization.Away.lift Δ hθunit) (algebraMap ℂ S r) = algebraMap ℂ A r
      simp only [IsScalarTower.algebraMap_eq ℂ (MvPolynomial (Fin 2) (B)) S, RingHom.comp_apply,
        IsLocalization.Away.lift_eq, IsScalarTower.algebraMap_eq ℂ B (MvPolynomial (Fin 2) (B)),
        RingHom.comp_apply]
      show (MvPolynomial.eval₂Hom (α : B →+* A) ![u, v]) (C (algebraMap ℂ B r)) =
        algebraMap ℂ A r
      rw [MvPolynomial.eval₂Hom_C]
      exact α.commutes r) }
    have hθuS : θAlg uS = u := by
      rw [huS]
      show (IsLocalization.Away.lift Δ hθunit) (algebraMap (MvPolynomial (Fin 2) (B)) S (X 0)) = u
      rw [IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero]
    have hθvS : θAlg vS = v := by
      rw [hvS]
      show (IsLocalization.Away.lift Δ hθunit) (algebraMap (MvPolynomial (Fin 2) (B)) S (X 1)) = v
      rw [IsLocalization.Away.lift_eq, MvPolynomial.eval₂Hom_X', Matrix.cons_val_one,
        Matrix.cons_val_zero]
    have hθuS' : θr uS = u := hθuS
    have hθvS' : θr vS = v := hθvS
    have hθB : ∀ b : B, θAlg (algebraMap (B) S b) = α b := by
      intro b
      show (IsLocalization.Away.lift Δ hθunit) (algebraMap (B) S b) = α b
      rw [IsScalarTower.algebraMap_eq B (MvPolynomial (Fin 2) (B)) S]
      simp only [RingHom.comp_apply, IsLocalization.Away.lift_eq]
      show (MvPolynomial.eval₂Hom (α : B →+* A) ![u, v]) (C b) = (α : B →+* A) b
      rw [MvPolynomial.eval₂Hom_C]
    have hθB' : ∀ b : B, θr (algebraMap (B) S b) = α b := hθB
    let θsch : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of S) :=
      Spec.map (CommRingCat.ofHom (θAlg : S →+* A))
    have hxθspan : Ideal.span (Set.range fun i => θAlg (x i)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨s, rfl⟩) (by simp [hxs])
    have hyθspan : Ideal.span (Set.range fun i => θAlg (y i)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨t, rfl⟩) (by simp [hyt])
    have hp1θ : (θsch ≫ fS) ≫ W.ι ≫ p₁ =
        projectiveCoordinatePoint (R := ℂ) (fun i => θAlg (x i)) hxθspan := by
      rw [Category.assoc, hfS1, hpxdef]
      exact projectiveCoordinatePoint_map θAlg x hxspan hxθspan
    have hp2θ : (θsch ≫ fS) ≫ W.ι ≫ p₂ =
        projectiveCoordinatePoint (R := ℂ) (fun i => θAlg (y i)) hyθspan := by
      rw [Category.assoc, hfS2, hpydef]
      exact projectiveCoordinatePoint_map θAlg y hyspan hyθspan
    have hαθ : (θsch ≫ fS) ≫ W.ι ≫ j =
        Spec.map (CommRingCat.ofHom (α : B →+* A)) ≫ c := by
      rw [Category.assoc, hfSj, ← Category.assoc]
      congr 1
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 1
      congr 1
      exact RingHom.ext fun b => hθB b
    have hxθ1 : (fun i => θAlg (x i)) s = 1 := by simp [hxs]
    have hxθu : (fun i => θAlg (x i)) other = u := by simp [hx_other, hθuS]
    have hyθcase1 : s = t →
        (fun i => θAlg (y i)) s = 1 ∧ (fun i => θAlg (y i)) other = v := by
      intro hst
      constructor
      · show θAlg (y s) = 1
        rw [hy_s, if_pos hst]
        simp
      · simp [hy_other, hst, hθvS]
    have hyθcase2 : s ≠ t →
        (fun i => θAlg (y i)) s = v ∧ (fun i => θAlg (y i)) other = 1 := by
      intro hst
      constructor
      · simp [hy_s, hst, hθvS]
      · simp [hy_other, hst]
    have hxθeq : (fun i => θAlg (x i)) = xA := by
      funext i
      obtain ⟨w, hw⟩ := σ.surjective i
      rcases w with l | j
      · fin_cases l
        · have hi : i = s := by
            rw [← hw]
            exact hσ0
          rw [hi]
          simp [hxs, hx1]
        · have hi : i = other := by
            rw [← hw]
            exact hσ1
          rw [hi]
          simp [hx_other, hθuS, hu_def]
      · have hi : i = e j := by
          rw [← hw]
          exact hσinr j
        rw [hi,
          hdeterm α xA yA hxAsp hyAsp a u hpxA hpyA hα hx1 hu_def.symm j,
          hdeterm α (fun i => θAlg (x i)) (fun i => θAlg (y i)) hxθspan hyθspan
            (θsch ≫ fS) u hp1θ hp2θ hαθ hxθ1 hxθu j]
    have hyθeq : (fun i => θAlg (y i)) = yA := by
      funext i
      obtain ⟨w, hw⟩ := σ.surjective i
      rcases w with l | j
      · fin_cases l
        · have hi : i = s := by
            rw [← hw]
            exact hσ0
          rw [hi]
          by_cases hst : s = t
          · show θAlg (y s) = yA s
            rw [hy_s, if_pos hst, map_one, (hycase1 hst).1]
          · show θAlg (y s) = yA s
            rw [hy_s, if_neg hst, hθvS, (hycase2 hst).1]
        · have hi : i = other := by
            rw [← hw]
            exact hσ1
          rw [hi]
          by_cases hst : s = t
          · show θAlg (y other) = yA other
            rw [hy_other, if_pos hst, hθvS, (hycase1 hst).2]
          · show θAlg (y other) = yA other
            rw [hy_other, if_neg hst, map_one, (hycase2 hst).2]
      · have hi : i = e j := by
          rw [← hw]
          exact hσinr j
        rw [hi,
          hdetermY α xA yA hxAsp hyAsp a v hpxA hpyA hα hycase1 hycase2 j,
          hdetermY α (fun i => θAlg (x i)) (fun i => θAlg (y i)) hxθspan hyθspan
            (θsch ≫ fS) v hp1θ hp2θ hαθ hyθcase1 hyθcase2 j]
    have hθeq : θsch ≫ fS = a := by
      apply (cancel_mono W.ι).mp
      apply (cancel_mono openImm).mp
      apply pullback.hom_ext
      · calc (((θsch ≫ fS) ≫ W.ι) ≫ openImm) ≫
              CategoryTheory.Limits.pullback.fst (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
            = (θsch ≫ fS) ≫ W.ι ≫ p₁ := by simp only [hp₁def, Category.assoc]
          _ = projectiveCoordinatePoint (R := ℂ) (fun i => θAlg (x i)) hxθspan := hp1θ
          _ = projectiveCoordinatePoint (R := ℂ) xA hxAsp := by
            congr 1
          _ = a ≫ W.ι ≫ p₁ := hpxA.symm
          _ = ((a ≫ W.ι) ≫ openImm) ≫
              CategoryTheory.Limits.pullback.fst (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) := by
            simp only [hp₁def, Category.assoc]
      · calc (((θsch ≫ fS) ≫ W.ι) ≫ openImm) ≫
              CategoryTheory.Limits.pullback.snd (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ)))
            = (θsch ≫ fS) ≫ W.ι ≫ p₂ := by simp only [hp₂def, Category.assoc]
          _ = projectiveCoordinatePoint (R := ℂ) (fun i => θAlg (y i)) hyθspan := hp2θ
          _ = projectiveCoordinatePoint (R := ℂ) yA hyAsp := by
            congr 1
          _ = a ≫ W.ι ≫ p₂ := hpyA.symm
          _ = ((a ≫ W.ι) ≫ openImm) ≫
              CategoryTheory.Limits.pullback.snd (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) (ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))) := by
            simp only [hp₂def, Category.assoc]
    refine ⟨θsch, hθeq, fun θ' hθ' => ?_⟩
    obtain ⟨φ', hφ'⟩ := Spec.map_surjective θ'
    have hφ'B : ∀ b : B, φ'.hom (algebraMap (B) S b) = α b := by
      have h1 : θ' ≫ Spec.map (CommRingCat.ofHom (algebraMap (B) S)) ≫ c =
          Spec.map (CommRingCat.ofHom (α : B →+* A)) ≫ c := by
        rw [← hα, ← hθ', Category.assoc, hfSj]
      have h2 : Spec.map φ' ≫ Spec.map (CommRingCat.ofHom (algebraMap (B) S)) =
          Spec.map (CommRingCat.ofHom (α : B →+* A)) := by
        apply (cancel_mono c).mp
        rw [Category.assoc, hφ']
        exact h1
      have h3 : (CommRingCat.ofHom (algebraMap (B) S)) ≫ φ' =
          CommRingCat.ofHom (α : B →+* A) := by
        apply Spec.map_injective
        rw [Spec.map_comp]
        exact h2
      intro b
      have h := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h3) b
      simpa using h
    let φAlg' : S →ₐ[ℂ] A := { φ'.hom with commutes' := (fun r => by
      show φ'.hom (algebraMap ℂ S r) = algebraMap ℂ A r
      rw [IsScalarTower.algebraMap_apply ℂ B S, hφ'B,
        show α (algebraMap ℂ B r) = algebraMap ℂ A r from α.commutes r]) }
    have hxφ'span : Ideal.span (Set.range fun i => φAlg' (x i)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨s, rfl⟩) (by simp [hxs])
    have hyφ'span : Ideal.span (Set.range fun i => φAlg' (y i)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨t, rfl⟩) (by simp [hyt])
    have hp1φ : a ≫ W.ι ≫ p₁ =
        projectiveCoordinatePoint (R := ℂ) (fun i => φAlg' (x i)) hxφ'span := by
      rw [← hθ', Category.assoc, hfS1, hpxdef, ← hφ', ← CommRingCat.ofHom_hom φ']
      exact projectiveCoordinatePoint_map φAlg' x hxspan hxφ'span
    have hp2φ : a ≫ W.ι ≫ p₂ =
        projectiveCoordinatePoint (R := ℂ) (fun i => φAlg' (y i)) hyφ'span := by
      rw [← hθ', Category.assoc, hfS2, hpydef, ← hφ', ← CommRingCat.ofHom_hom φ']
      exact projectiveCoordinatePoint_map φAlg' y hyspan hyφ'span
    have hxφeq : (fun i => φAlg' (x i)) = xA :=
      hxuniq (fun i => φAlg' (x i)) hxφ'span (by simp [hxs]) hp1φ
    have hyφeq : (fun i => φAlg' (y i)) = yA :=
      hyuniq (fun i => φAlg' (y i)) hyφ'span (by simp [hyt]) hp2φ
    have hφ'θ : φ'.hom = θr := by
      apply IsLocalization.ringHom_ext (Submonoid.powers Δ)
      apply MvPolynomial.ringHom_ext
      · intro b
        simp only [RingHom.comp_apply, MvPolynomial.algebraMap_eq]
        have e1 : ∀ f : S →+* A, f (algebraMap (MvPolynomial (Fin 2) (B)) S (C b)) = f (algebraMap (B) S b) := by
          intro f
          rw [IsScalarTower.algebraMap_eq B (MvPolynomial (Fin 2) (B)) S]
          exact rfl
        rw [e1 φ'.hom, e1 θr, hφ'B b, hθB' b]
      · intro l
        fin_cases l
        · simp only [RingHom.comp_apply]
          show φ'.hom (algebraMap (MvPolynomial (Fin 2) B) S (X 0)) =
            θr (algebraMap (MvPolynomial (Fin 2) B) S (X 0))
          rw [← huS, hθuS']
          have h2 : φAlg' (x other) = u := (congrFun hxφeq other).trans hu_def.symm
          rw [hx_other] at h2
          exact h2
        · simp only [RingHom.comp_apply]
          show φ'.hom (algebraMap (MvPolynomial (Fin 2) B) S (X 1)) =
            θr (algebraMap (MvPolynomial (Fin 2) B) S (X 1))
          rw [← hvS, hθvS']
          by_cases hst : s = t
          · have h : φAlg' (y other) = yA other := congrFun hyφeq other
            rw [hy_other_eq hst] at h
            rw [← (hycase1 hst).2]
            exact h
          · have h : φAlg' (y s) = yA s := congrFun hyφeq s
            rw [hys_ne hst] at h
            rw [← (hycase2 hst).1]
            exact h
    have hφ'eq : φ' = CommRingCat.ofHom (θAlg : S →+* A) := by
      rw [← CommRingCat.ofHom_hom φ']
      congr 1
    rw [← hφ', hφ'eq]

/-- On one complementary standard affine chart of the Grassmannian (the two pivot coordinates
`i₀, i₁` together with the complementary basis family `q`) together with one standard source
chart of `P⁵ × P⁵` using only the pivot coordinates, the joining-line map is standard smooth
of relative dimension two. -/
@[blueprint "line_space_joining_map_chartwise_standard_smooth"]
theorem line_space_joining_map_chartwise_standard_smooth
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (b : Module.Basis (Fin 6) ℂ V) :
    letI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
    let G := Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := CategoryTheory.Limits.pullback toBaseP5 toBaseP5
    let diag : P5 ⟶ Prod := CategoryTheory.Limits.pullback.diagonal toBaseP5
    let Uopen : Prod.Opens := ⟨(Set.range diag)ᶜ,
      isOpen_compl_iff.mpr diag.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := Uopen.toScheme
    let openImm : Inc ⟶ Prod := Uopen.ι
    ∀ (j : Inc ⟶ G),
      IsJoiningLineMap b (Module.finrank ℂ V - 2) openImm j →
      ∀ (i₀ i₁ : Fin 6), i₀ ≠ i₁ →
      ∀ (e : Fin (Module.finrank ℂ V - 2) → Fin 6),
        Function.Injective e → (∀ k, e k ≠ i₀ ∧ e k ≠ i₁) →
        ∀ (s t : Fin 6), (s = i₀ ∨ s = i₁) → (t = i₀ ∨ t = i₁) →
          let q := fun k => b (e k)
          let c := Module.Grassmannian.chartι (R := ℂ) q
          let U : G.Opens := ⟨Set.range c.base, c.isOpenEmbedding.isOpen_range⟩
          let p₁ : Inc ⟶ P5 := openImm ≫ CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5
          let p₂ : Inc ⟶ P5 := openImm ≫ CategoryTheory.Limits.pullback.snd toBaseP5 toBaseP5
          let 𝒜 := homogeneousSubmodule (Fin 6) (ULift ℤ)
          let sndP : P5 ⟶ Proj 𝒜 :=
            CategoryTheory.Limits.pullback.snd (terminal.from (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
              (terminal.from (Proj 𝒜))
          let Wstd : Inc.Opens :=
            ((p₁ ≫ sndP) ⁻¹ᵁ Proj.basicOpen 𝒜 (X s)) ⊓
              ((p₂ ≫ sndP) ⁻¹ᵁ Proj.basicOpen 𝒜 (X t))
          let W : Inc.Opens := Wstd ⊓ j ⁻¹ᵁ U
          IsAffineOpen U ∧ IsAffineOpen W ∧
            ∃ hle : W ≤ j ⁻¹ᵁ U,
              RingHom.IsStandardSmoothOfRelativeDimension 2 (j.appLE U W hle).hom := by
  intro G P5 toBaseP5 Prod diag Uopen Inc openImm j hj i₀ i₁ hi e hinj havoid s t hs ht
  classical
  extract_lets q c U p₁ p₂ 𝒜 sndP Wstd W
  have hU : IsAffineOpen U := isAffineOpen_opensRange c
  have hle : W ≤ j ⁻¹ᵁ U := inf_le_right
  let other : Fin 6 := if s = i₀ then i₁ else i₀
  have he_ne_s (j : Fin (Module.finrank ℂ V - 2)) : e j ≠ s := by
    rcases hs with hs | hs
    · simpa [hs] using (havoid j).1
    · simpa [hs] using (havoid j).2
  have he_ne_other (j : Fin (Module.finrank ℂ V - 2)) : e j ≠ other := by
    dsimp [other]
    split_ifs with hs0
    · exact (havoid j).2
    · exact (havoid j).1
  have ht_other (hst : s ≠ t) : t = other := by
    dsimp [other]
    split_ifs with hs0
    · rcases ht with h | h
      · exact (hst (hs0.trans h.symm)).elim
      · exact h
    · have hs1 : s = i₁ := by
        rcases hs with h | h
        · exact (hs0 h).elim
        · exact h
      rcases ht with h | h
      · exact h
      · exact (hst (hs1.trans h.symm)).elim
  have hs_ne_other : s ≠ other := by
    dsimp [other]
    split_ifs with hs0
    · rw [hs0]
      exact hi
    · exact hs0
  have hcard : Fintype.card (Fin 2 ⊕ Fin (Module.finrank ℂ V - 2)) =
      Fintype.card (Fin 6) := by
    simp [Fintype.card_sum, Fintype.card_fin, hV]
  let fσ : Fin 2 ⊕ Fin (Module.finrank ℂ V - 2) → Fin 6 :=
    Sum.elim (fun l => if l = 0 then s else other) e
  have hfσinj : Function.Injective fσ := by
    intro a b hab
    rcases a with a | i <;> rcases b with b | j
    · fin_cases a <;> fin_cases b <;>
        simp [fσ, hs_ne_other, Ne.symm hs_ne_other] at hab ⊢
    · exfalso
      fin_cases a <;> simp only [fσ, Sum.elim_inl, Sum.elim_inr] at hab <;>
        first | exact he_ne_s j hab.symm | exact he_ne_other j hab.symm
    · exfalso
      fin_cases b <;> simp only [fσ, Sum.elim_inl, Sum.elim_inr] at hab <;>
        first | exact he_ne_s i hab | exact he_ne_other i hab
    · exact congrArg Sum.inr (hinj hab)
  let σ : (Fin 2 ⊕ Fin (Module.finrank ℂ V - 2)) ≃ Fin 6 :=
    Equiv.ofBijective fσ
      ((Fintype.bijective_iff_injective_and_card fσ).mpr ⟨hfσinj, hcard⟩)
  have hσ0 : σ (Sum.inl 0) = s := by simp [σ, fσ]
  have hσ1 : σ (Sum.inl 1) = other := by simp [σ, fσ]
  have hσinr (j : Fin (Module.finrank ℂ V - 2)) : σ (Sum.inr j) = e j := by
    simp [σ, fσ]
  let b' := b.reindex σ.symm
  have hb'inl0 : b' (Sum.inl 0) = b s := by
    simp [b', Module.Basis.reindex_apply, hσ0]
  have hb'inl1 : b' (Sum.inl 1) = b other := by
    simp [b', Module.Basis.reindex_apply, hσ1]
  have hb'inr (j : Fin (Module.finrank ℂ V - 2)) : b' (Sum.inr j) = b (e j) := by
    simp [b', Module.Basis.reindex_apply, hσinr j]
  have hrepr' : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (w : A ⊗[ℂ] V)
      (v : Fin 2 ⊕ Fin (Module.finrank ℂ V - 2)),
      (b'.baseChange A).repr w v = (b.baseChange A).repr w (σ v) := by
    intro A _ _ w v
    have hbc : b'.baseChange A = (b.baseChange A).reindex σ.symm := by
      dsimp [b']
      exact Module.Basis.baseChange_reindex b σ.symm
    rw [hbc, Module.Basis.repr_reindex_apply]
    simp
  have hq' : (fun j => b' (Sum.inr j)) = q := funext fun j => hb'inr j
  clear_value q
  subst hq'
  have hc' : Module.Grassmannian.chartι ℂ (fun j => b' (Sum.inr j)) = c := rfl
  let B := Module.Grassmannian.ChartAlgebra ℂ (fun j => b' (Sum.inr j))
  letI : CommRing B :=
    Ideal.Quotient.commRing (Module.Grassmannian.chartIdeal ℂ (fun j => b' (Sum.inr j)))
  let poly := MvPolynomial (Fin 2) B
  let Δ : poly := if s = t then X 1 - X 0 else 1 - X 0 * X 1
  let S := Localization.Away Δ
  have hpoly : RingHom.IsStandardSmoothOfRelativeDimension 2 (algebraMap B poly) := by
    rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
    exact Algebra.IsStandardSmoothOfRelativeDimension.mvPolynomial_fin (n := 2)
  have hloc : RingHom.IsStandardSmoothOfRelativeDimension 0 (algebraMap poly S) :=
    RingHom.IsStandardSmoothOfRelativeDimension.algebraMap_isLocalizationAway Δ
  have hmodel : RingHom.IsStandardSmoothOfRelativeDimension 2 (algebraMap B S) := by
    have hcomp := RingHom.IsStandardSmoothOfRelativeDimension.comp hloc hpoly
    rw [IsScalarTower.algebraMap_eq B poly S]
    exact hcomp
  let αS : B →ₐ[ℂ] S := IsScalarTower.toAlgHom ℂ B S
  obtain ⟨hentry, hmem, hinv, hginl, hginr, hcrit1, hcrit2⟩ :=
    chart_kernel_graph_pair b' αS
  set Φ := Module.Grassmannian.chartBasisEquiv b' S
    (Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) S αS) with hΦdef
  set g := Module.Grassmannian.chartGraphVector b' Φ with hgdef
  set K := (Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) S αS).val.toSubmodule with hKdef
  let uS : S := algebraMap poly S (X 0)
  let vS : S := algebraMap poly S (X 1)
  have hpivot0 : ∀ a b : S, (b'.baseChange S).repr (a • g 0 + b • g 1) (Sum.inl 0) = a := by
    intro a b
    simp [map_add, map_smul, hginl]
  have hpivot1 : ∀ a b : S, (b'.baseChange S).repr (a • g 0 + b • g 1) (Sum.inl 1) = b := by
    intro a b
    simp [map_add, map_smul, hginl]
  let Vx : S ⊗[ℂ] V := (1 : S) • g 0 + uS • g 1
  let Vy : S ⊗[ℂ] V :=
    if s = t then (1 : S) • g 0 + vS • g 1 else vS • g 0 + (1 : S) • g 1
  let x : Fin 6 → S := fun i => (b.baseChange S).repr Vx i
  let y : Fin 6 → S := fun i => (b.baseChange S).repr Vy i
  have hxs : x s = 1 := by
    have h1 : (b'.baseChange S).repr Vx (Sum.inl 0) = 1 := hpivot0 1 uS
    rw [hrepr', hσ0] at h1
    exact h1
  have hx_other : x other = uS := by
    have h1 : (b'.baseChange S).repr Vx (Sum.inl 1) = uS := hpivot1 1 uS
    rw [hrepr', hσ1] at h1
    exact h1
  have hy_s : y s = if s = t then 1 else vS := by
    by_cases hst : s = t
    · rw [if_pos hst]
      have h1 : (b'.baseChange S).repr Vy (Sum.inl 0) = 1 := by
        dsimp [Vy]
        rw [if_pos hst]
        exact hpivot0 1 vS
      rw [hrepr', hσ0] at h1
      exact h1
    · rw [if_neg hst]
      have h1 : (b'.baseChange S).repr Vy (Sum.inl 0) = vS := by
        dsimp [Vy]
        rw [if_neg hst]
        exact hpivot0 vS 1
      rw [hrepr', hσ0] at h1
      exact h1
  have hy_other : y other = if s = t then vS else 1 := by
    by_cases hst : s = t
    · rw [if_pos hst]
      have h1 : (b'.baseChange S).repr Vy (Sum.inl 1) = vS := by
        dsimp [Vy]
        rw [if_pos hst]
        exact hpivot1 1 vS
      rw [hrepr', hσ1] at h1
      exact h1
    · rw [if_neg hst]
      have h1 : (b'.baseChange S).repr Vy (Sum.inl 1) = 1 := by
        dsimp [Vy]
        rw [if_neg hst]
        exact hpivot1 vS 1
      rw [hrepr', hσ1] at h1
      exact h1
  have hyt : y t = 1 := by
    by_cases hst : s = t
    · subst hst
      rw [hy_s]
      simp
    · have ht' : t = other := ht_other hst
      rw [ht', hy_other, if_neg hst]
  have hxspan : Ideal.span (Set.range x) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨s, rfl⟩) (by rw [hxs]; exact isUnit_one)
  have hyspan : Ideal.span (Set.range y) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨t, rfl⟩) (by rw [hyt]; exact isUnit_one)
  have hy_other_eq (hst : s = t) : y other = vS := by rw [hy_other, if_pos hst]
  have hys_ne (hst : s ≠ t) : y s = vS := by rw [hy_s, if_neg hst]
  have hy_other_ne (hst : s ≠ t) : y other = 1 := by rw [hy_other, if_neg hst]
  have hVxsum : Vx = ∑ i, x i ⊗ₜ[ℂ] b i := by
    conv_lhs => rw [← (b.baseChange S).sum_repr Vx]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.baseChange_apply]
    simp [x, TensorProduct.smul_tmul']
  have hVysum : Vy = ∑ i, y i ⊗ₜ[ℂ] b i := by
    conv_lhs => rw [← (b.baseChange S).sum_repr Vy]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.baseChange_apply]
    simp [y, TensorProduct.smul_tmul']
  have hVxK : Vx ∈ K := (hmem Vx).mpr ⟨1, uS, rfl⟩
  have hVyK : Vy ∈ K := by
    by_cases hst : s = t
    · exact (hmem Vy).mpr ⟨1, vS, by dsimp [Vy]; rw [if_pos hst]⟩
    · exact (hmem Vy).mpr ⟨vS, 1, by dsimp [Vy]; rw [if_neg hst]⟩
  have hspanK : Submodule.span S {Vx, Vy} = K := by
    by_cases hst : s = t
    · rw [hcrit1 Vx Vy uS vS hVxK hVyK (hpivot0 1 uS) (hpivot1 1 uS)
        (by dsimp [Vy]; rw [if_pos hst]; exact hpivot0 1 vS)
        (by dsimp [Vy]; rw [if_pos hst]; exact hpivot1 1 vS)]
      have hΔ : algebraMap poly S Δ = vS - uS := by
        dsimp [Δ, uS, vS]
        rw [if_pos hst, map_sub]
      rw [← hΔ]
      exact IsLocalization.Away.algebraMap_isUnit Δ
    · rw [hcrit2 Vx Vy uS vS hVxK hVyK (hpivot0 1 uS) (hpivot1 1 uS)
        (by dsimp [Vy]; rw [if_neg hst]; exact hpivot0 vS 1)
        (by dsimp [Vy]; rw [if_neg hst]; exact hpivot1 vS 1)]
      have hΔ : algebraMap poly S Δ = 1 - uS * vS := by
        dsimp [Δ, uS, vS]
        rw [if_neg hst, map_sub, map_one, map_mul]
      rw [← hΔ]
      exact IsLocalization.Away.algebraMap_isUnit Δ
  have hminor : x s * y other - x other * y s = algebraMap poly S Δ := by
    by_cases hst : s = t
    · have hys : y s = 1 := by
        subst hst
        exact hyt
      rw [hys, hy_other_eq hst, hxs, hx_other, one_mul, mul_one]
      dsimp [Δ, uS, vS]
      rw [if_pos hst, map_sub]
    · rw [hys_ne hst, hy_other_ne hst, hxs, hx_other, one_mul]
      dsimp [Δ, uS, vS]
      rw [if_neg hst, map_sub, map_one, map_mul]
  have hminor_unit : IsUnit (x s * y other - x other * y s) := by
    rw [hminor]
    exact IsLocalization.Away.algebraMap_isUnit Δ
  let px : Spec (CommRingCat.of S) ⟶ P5 := projectiveCoordinatePoint (R := ℂ) x hxspan
  let py : Spec (CommRingCat.of S) ⟶ P5 := projectiveCoordinatePoint (R := ℂ) y hyspan
  have hpx_base : px ≫ toBaseP5 = Spec.map (CommRingCat.ofHom (algebraMap ℂ S)) :=
    projectiveCoordinatePoint_toBase (R := ℂ) x hxspan
  have hpy_base : py ≫ toBaseP5 = Spec.map (CommRingCat.ofHom (algebraMap ℂ S)) :=
    projectiveCoordinatePoint_toBase (R := ℂ) y hyspan
  have hagree : px ≫ toBaseP5 = py ≫ toBaseP5 := hpx_base.trans hpy_base.symm
  let fProd : Spec (CommRingCat.of S) ⟶ Prod := pullback.lift px py hagree
  have hpx_fst : fProd ≫ pullback.fst toBaseP5 toBaseP5 = px := pullback.lift_fst _ _ _
  have hpy_snd : fProd ≫ pullback.snd toBaseP5 toBaseP5 = py := pullback.lift_snd _ _ _
  have hoff : Set.range fProd ⊆ (Set.range diag)ᶜ := by
    intro z hz
    rcases hz with ⟨q, rfl⟩
    intro hdiag
    rcases hdiag with ⟨yd, hyd⟩
    have hres_eq : (Spec (CommRingCat.of S)).fromSpecResidueField q ≫ px =
        (Spec (CommRingCat.of S)).fromSpecResidueField q ≫ py := by
      let eRes : Spec (Prod.residueField (fProd q)) ⟶ P5 :=
        Spec.map (Prod.residueFieldCongr hyd).hom ≫
          Spec.map (inv (diag.residueFieldMap yd)) ≫
          P5.fromSpecResidueField yd
      have heRes : eRes ≫ diag = Prod.fromSpecResidueField (fProd q) := by
        dsimp only [eRes]
        rw [Category.assoc, Category.assoc,
          ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
        rw [← Category.assoc (Spec.map (inv _)), ← Spec.map_comp, IsIso.hom_inv_id,
          Spec.map_id, Category.id_comp, Scheme.residueFieldCongr_fromSpecResidueField]
      have hL : (Spec (CommRingCat.of S)).fromSpecResidueField q ≫ fProd =
          Spec.map (fProd.residueFieldMap q) ≫ Prod.fromSpecResidueField (fProd q) :=
        (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (f := fProd) q).symm
      have hboth : Prod.fromSpecResidueField (fProd q) ≫ pullback.fst toBaseP5 toBaseP5 =
          Prod.fromSpecResidueField (fProd q) ≫ pullback.snd toBaseP5 toBaseP5 := by
        rw [← heRes, Category.assoc, pullback.diagonal_fst, Category.comp_id,
          Category.assoc, pullback.diagonal_snd, Category.comp_id]
      rw [← hpx_fst, ← hpy_snd]
      rw [← Category.assoc, ← Category.assoc, hL]
      rw [Category.assoc, Category.assoc, hboth]
    haveI : q.asIdeal.IsPrime := q.isPrime
    let κ := q.asIdeal.ResidueField
    let ρ : S →ₐ[ℂ] κ := IsScalarTower.toAlgHom ℂ S κ
    have hxκspan : Ideal.span (Set.range fun i => ρ (x i)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨s, rfl⟩)
        (by change IsUnit (ρ (x s)); rw [hxs, map_one]; exact isUnit_one)
    have hyκspan : Ideal.span (Set.range fun i => ρ (y i)) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨t, rfl⟩)
        (by change IsUnit (ρ (y t)); rw [hyt, map_one]; exact isUnit_one)
    have hmapx : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ px =
        projectiveCoordinatePoint (R := ℂ) (fun i => ρ (x i)) hxκspan :=
      projectiveCoordinatePoint_map (R := ℂ) ρ x hxspan hxκspan
    have hmapy : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ py =
        projectiveCoordinatePoint (R := ℂ) (fun i => ρ (y i)) hyκspan :=
      projectiveCoordinatePoint_map (R := ℂ) ρ y hyspan hyκspan
    have hpt : Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ px =
        Spec.map (CommRingCat.ofHom ρ.toRingHom) ≫ py := by
      have hfrom := Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField
        (R := CommRingCat.of S) q
      rw [← hfrom] at hres_eq
      exact (cancel_epi (Spec.map (Scheme.Spec.residueFieldIso (CommRingCat.of S) q).inv)).1
        (by simpa [ρ, κ] using hres_eq)
    have heq_pt : projectiveCoordinatePoint (R := ℂ) (fun i => ρ (x i)) hxκspan =
        projectiveCoordinatePoint (R := ℂ) (fun i => ρ (y i)) hyκspan := by
      rw [← hmapx, ← hmapy, hpt]
    obtain ⟨u, hu⟩ := projective_coordinate_proportional
      (fun i => ρ (x i)) (fun i => ρ (y i)) hxκspan hyκspan heq_pt
    have hminor0 : ρ (x s * y other - x other * y s) = 0 := by
      rw [map_sub, map_mul, map_mul, hu s, hu other, hxs, map_one]
      ring
    exact (hminor_unit.map ρ.toRingHom).ne_zero hminor0
  have hsub : Set.range fProd ⊆ Set.range openImm := by
    rw [Scheme.Opens.range_ι]
    exact hoff
  let gInc : Spec (CommRingCat.of S) ⟶ Inc := IsOpenImmersion.lift openImm fProd hsub
  have hg1 : gInc ≫ openImm ≫ CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5 =
      px := by
    rw [← Category.assoc,
      show gInc ≫ openImm = fProd from IsOpenImmersion.lift_fac openImm fProd hsub,
      hpx_fst]
  have hg2 : gInc ≫ openImm ≫ CategoryTheory.Limits.pullback.snd toBaseP5 toBaseP5 =
      py := by
    rw [← Category.assoc,
      show gInc ≫ openImm = fProd from IsOpenImmersion.lift_fac openImm fProd hsub,
      hpy_snd]
  have hgp1 : gInc ≫ p₁ = px := hg1
  have hgp2 : gInc ≫ p₂ = py := hg2
  have hgIncj : gInc ≫ j =
      Spec.map (CommRingCat.ofHom (algebraMap B S)) ≫ c := by
    obtain ⟨N', hN'span, hN'j⟩ := hj S x y hxspan hyspan gInc hg1 hg2
    have hN'K : N'.toSubmodule =
        (Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) S αS).val.toSubmodule := by
      rw [hN'span, ← hVxsum, ← hVysum, hspanK]
    have hN'eq : N' =
        (Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) S αS).val :=
      Module.Grassmannian.ext hN'K
    rw [hN'j, hN'eq, Module.Grassmannian.toSchemeHom_chartHomEquiv, ← hc',
      show (αS : B →+* S) = algebraMap B S from RingHom.ext fun r => rfl]
  have hUeq : U = c.opensRange := TopologicalSpace.Opens.ext rfl
  have hgIncWstd1 : (gInc ⁻¹ᵁ ((p₁ ≫ sndP) ⁻¹ᵁ Proj.basicOpen 𝒜 (X s))) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, ← Category.assoc, hgp1]
    exact projectiveCoordinatePoint_snd_preimage_basicOpen_eq_top x hxspan s
      (by rw [hxs]; exact isUnit_one)
  have hgIncWstd2 : (gInc ⁻¹ᵁ ((p₂ ≫ sndP) ⁻¹ᵁ Proj.basicOpen 𝒜 (X t))) = ⊤ := by
    rw [← Scheme.Hom.comp_preimage, ← Category.assoc, hgp2]
    exact projectiveCoordinatePoint_snd_preimage_basicOpen_eq_top y hyspan t
      (by rw [hyt]; exact isUnit_one)
  have hgIncWstd : (gInc ⁻¹ᵁ Wstd) = ⊤ := by
    refine eq_top_iff.mpr (fun pt _ => ?_)
    have h1 : pt ∈ (gInc ⁻¹ᵁ ((p₁ ≫ sndP) ⁻¹ᵁ Proj.basicOpen 𝒜 (X s))).carrier := by
      rw [hgIncWstd1]
      exact Set.mem_univ pt
    have h2 : pt ∈ (gInc ⁻¹ᵁ ((p₂ ≫ sndP) ⁻¹ᵁ Proj.basicOpen 𝒜 (X t))).carrier := by
      rw [hgIncWstd2]
      exact Set.mem_univ pt
    exact ⟨h1, h2⟩
  have hrangeW : Set.range gInc.base ⊆ W.carrier := by
    intro z hz
    rcases hz with ⟨pt, rfl⟩
    have hstd : pt ∈ (gInc ⁻¹ᵁ Wstd).carrier := by
      rw [hgIncWstd]
      exact Set.mem_univ pt
    have hjU : pt ∈ (gInc ⁻¹ᵁ (j ⁻¹ᵁ U)).carrier := by
      rw [← Scheme.Hom.comp_preimage, hgIncj, Scheme.Hom.comp_preimage, hUeq,
        Scheme.Hom.preimage_opensRange]
      exact Set.mem_univ pt
    exact ⟨hstd, hjU⟩
  have hrangeW' : Set.range gInc.base ⊆ Set.range W.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact hrangeW
  let fS : Spec (CommRingCat.of S) ⟶ W.toScheme :=
    IsOpenImmersion.lift W.ι gInc hrangeW'
  have hfSfac : fS ≫ W.ι = gInc := IsOpenImmersion.lift_fac W.ι gInc hrangeW'
  have hfSj : fS ≫ W.ι ≫ j =
      Spec.map (CommRingCat.ofHom (algebraMap B S)) ≫ c := by
    rw [← Category.assoc, hfSfac]
    exact hgIncj
  have hfS1 : fS ≫ W.ι ≫ p₁ = px := by
    rw [← Category.assoc, hfSfac]
    exact hgp1
  have hfS2 : fS ≫ W.ι ≫ p₂ = py := by
    rw [← Category.assoc, hfSfac]
    exact hgp2
  have hreprsum : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (xA : Fin 6 → A) (i : Fin 6),
      (b.baseChange A).repr (∑ k, xA k ⊗ₜ[ℂ] b k) i = xA i := by
    intro A _ _ xA i
    simp [map_sum, Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self,
      Finsupp.single_apply, Finsupp.finsetSum_apply, Finset.sum_ite_eq, Finset.mem_univ]
  have hmemK : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (α : B →ₐ[ℂ] A)
      (xA yA : Fin 6 → A)
      (hxA : Ideal.span (Set.range xA) = ⊤) (hyA : Ideal.span (Set.range yA) = ⊤)
      (a : Spec (CommRingCat.of A) ⟶ W.toScheme),
      a ≫ W.ι ≫ p₁ = projectiveCoordinatePoint (R := ℂ) xA hxA →
      a ≫ W.ι ≫ p₂ = projectiveCoordinatePoint (R := ℂ) yA hyA →
      a ≫ W.ι ≫ j = Spec.map (CommRingCat.ofHom (α : B →+* A)) ≫ c →
      (∑ i, xA i ⊗ₜ[ℂ] b i) ∈
        (Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) A α).val.toSubmodule ∧
      (∑ i, yA i ⊗ₜ[ℂ] b i) ∈
        (Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) A α).val.toSubmodule ∧
      Submodule.span A {∑ i, xA i ⊗ₜ[ℂ] b i, ∑ i, yA i ⊗ₜ[ℂ] b i} =
        (Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) A α).val.toSubmodule := by
    intro A _ _ α xA yA hxA hyA a hp1 hp2 hα
    have hp1' : (a ≫ W.ι) ≫ openImm ≫
        CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5 =
        projectiveCoordinatePoint (R := ℂ) xA hxA := by
      rw [Category.assoc]
      exact hp1
    have hp2' : (a ≫ W.ι) ≫ openImm ≫
        CategoryTheory.Limits.pullback.snd toBaseP5 toBaseP5 =
        projectiveCoordinatePoint (R := ℂ) yA hyA := by
      rw [Category.assoc]
      exact hp2
    obtain ⟨N, hNspan, hNj⟩ := hj A xA yA hxA hyA (a ≫ W.ι) hp1' hp2'
    have hNeq : N =
        (Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) A α).val := by
      apply Module.Grassmannian.toSchemeHom_injective
      rw [← hNj, Category.assoc, hα, Module.Grassmannian.toSchemeHom_chartHomEquiv, ← hc']
    have hNK : N.toSubmodule =
        (Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) A α).val.toSubmodule := by
      rw [hNeq]
    refine ⟨?_, ?_, hNspan.symm.trans hNK⟩ <;> rw [← hNK, hNspan]
    · exact Submodule.subset_span (by simp)
    · exact Submodule.subset_span (by simp)
  have hdeterm : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (α : B →ₐ[ℂ] A)
      (xA yA : Fin 6 → A)
      (hxA : Ideal.span (Set.range xA) = ⊤) (hyA : Ideal.span (Set.range yA) = ⊤)
      (a : Spec (CommRingCat.of A) ⟶ W.toScheme) (u : A),
      a ≫ W.ι ≫ p₁ = projectiveCoordinatePoint (R := ℂ) xA hxA →
      a ≫ W.ι ≫ p₂ = projectiveCoordinatePoint (R := ℂ) yA hyA →
      a ≫ W.ι ≫ j = Spec.map (CommRingCat.ofHom (α : B →+* A)) ≫ c →
      xA s = 1 → xA other = u →
      ∀ j, xA (e j) = -(α (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ
          (fun j => b' (Sum.inr j)) (b s) j) +
        u * α (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ
          (fun j => b' (Sum.inr j)) (b other) j)) := by
    intro A _ _ α xA yA hxA hyA a u hp1 hp2 hα hx1 hxu j
    obtain ⟨hentryA, hmemA, hinvA, hginlA, hginrA, hcrit1A, hcrit2A⟩ :=
      chart_kernel_graph_pair b' α
    obtain ⟨hVxmem, -, -⟩ := hmemK α xA yA hxA hyA a hp1 hp2 hα
    have hlin0 : (b'.baseChange A).repr (∑ i, xA i ⊗ₜ[ℂ] b i) (Sum.inl 0) = 1 := by
      rw [hrepr', hσ0, hreprsum, hx1]
    have hlin1 : (b'.baseChange A).repr (∑ i, xA i ⊗ₜ[ℂ] b i) (Sum.inl 1) = u := by
      rw [hrepr', hσ1, hreprsum, hxu]
    have hVxeq := hinvA _ hVxmem
    rw [hlin0, hlin1] at hVxeq
    have hcoord : (b'.baseChange A).repr (∑ i, xA i ⊗ₜ[ℂ] b i) (Sum.inr j) =
        -(α (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ
            (fun j => b' (Sum.inr j)) (b s) j) +
          u * α (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ
            (fun j => b' (Sum.inr j)) (b other) j)) := by
      rw [hVxeq]
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        hginrA]
      rw [hentryA 0 j, hentryA 1 j, hb'inl0, hb'inl1]
      ring
    have hcoord2 : (b'.baseChange A).repr (∑ i, xA i ⊗ₜ[ℂ] b i) (Sum.inr j) =
        xA (e j) := by
      rw [hrepr', hσinr j, hreprsum]
    rw [hcoord2] at hcoord
    exact hcoord
  have hdetermY : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (α : B →ₐ[ℂ] A)
      (xA yA : Fin 6 → A)
      (hxA : Ideal.span (Set.range xA) = ⊤) (hyA : Ideal.span (Set.range yA) = ⊤)
      (a : Spec (CommRingCat.of A) ⟶ W.toScheme) (v : A),
      a ≫ W.ι ≫ p₁ = projectiveCoordinatePoint (R := ℂ) xA hxA →
      a ≫ W.ι ≫ p₂ = projectiveCoordinatePoint (R := ℂ) yA hyA →
      a ≫ W.ι ≫ j = Spec.map (CommRingCat.ofHom (α : B →+* A)) ≫ c →
      (s = t → yA s = 1 ∧ yA other = v) → (s ≠ t → yA s = v ∧ yA other = 1) →
      ∀ j, yA (e j) = if s = t then
        -(α (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ
            (fun j => b' (Sum.inr j)) (b s) j) +
          v * α (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ
            (fun j => b' (Sum.inr j)) (b other) j))
      else
        -(v * α (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ
            (fun j => b' (Sum.inr j)) (b s) j) +
          α (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ
            (fun j => b' (Sum.inr j)) (b other) j)) := by
    intro A _ _ α xA yA hxA hyA a v hp1 hp2 hα hcase1 hcase2 j
    obtain ⟨hentryA, hmemA, hinvA, hginlA, hginrA, hcrit1A, hcrit2A⟩ :=
      chart_kernel_graph_pair b' α
    obtain ⟨-, hVymem, -⟩ := hmemK α xA yA hxA hyA a hp1 hp2 hα
    have hcoord2 : (b'.baseChange A).repr (∑ i, yA i ⊗ₜ[ℂ] b i) (Sum.inr j) =
        yA (e j) := by
      rw [hrepr', hσinr j, hreprsum]
    have hVy_eq := hinvA _ hVymem
    by_cases hst : s = t
    · obtain ⟨hy1, hyv⟩ := hcase1 hst
      have hlin0 : (b'.baseChange A).repr (∑ i, yA i ⊗ₜ[ℂ] b i) (Sum.inl 0) = 1 := by
        rw [hrepr', hσ0, hreprsum, hy1]
      have hlin1 : (b'.baseChange A).repr (∑ i, yA i ⊗ₜ[ℂ] b i) (Sum.inl 1) = v := by
        rw [hrepr', hσ1, hreprsum, hyv]
      rw [hlin0, hlin1] at hVy_eq
      rw [if_pos hst, ← hcoord2, hVy_eq]
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        hginrA]
      rw [hentryA 0 j, hentryA 1 j, hb'inl0, hb'inl1]
      ring
    · obtain ⟨hyv, hy1⟩ := hcase2 hst
      have hlin0 : (b'.baseChange A).repr (∑ i, yA i ⊗ₜ[ℂ] b i) (Sum.inl 0) = v := by
        rw [hrepr', hσ0, hreprsum, hyv]
      have hlin1 : (b'.baseChange A).repr (∑ i, yA i ⊗ₜ[ℂ] b i) (Sum.inl 1) = 1 := by
        rw [hrepr', hσ1, hreprsum, hy1]
      rw [hlin0, hlin1] at hVy_eq
      rw [if_neg hst, ← hcoord2, hVy_eq]
      simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        hginrA]
      rw [hentryA 0 j, hentryA 1 j, hb'inl0, hb'inl1]
      ring
  have hunit : ∀ {A : Type} [CommRing A] [Algebra ℂ A] (α : B →ₐ[ℂ] A)
      (xA yA : Fin 6 → A)
      (hxA : Ideal.span (Set.range xA) = ⊤) (hyA : Ideal.span (Set.range yA) = ⊤)
      (a : Spec (CommRingCat.of A) ⟶ W.toScheme) (u v : A),
      a ≫ W.ι ≫ p₁ = projectiveCoordinatePoint (R := ℂ) xA hxA →
      a ≫ W.ι ≫ p₂ = projectiveCoordinatePoint (R := ℂ) yA hyA →
      a ≫ W.ι ≫ j = Spec.map (CommRingCat.ofHom (α : B →+* A)) ≫ c →
      xA s = 1 → xA other = u →
      (s = t → yA s = 1 ∧ yA other = v) → (s ≠ t → yA s = v ∧ yA other = 1) →
      IsUnit ((MvPolynomial.eval₂Hom (α : B →+* A) ![u, v]) Δ) := by
    intro A _ _ α xA yA hxA hyA a u v hp1 hp2 hα hx1 hxu hcase1 hcase2
    obtain ⟨hentryA, hmemA, hinvA, hginlA, hginrA, hcrit1A, hcrit2A⟩ :=
      chart_kernel_graph_pair b' α
    obtain ⟨hVxmem, hVymem, hspan⟩ := hmemK α xA yA hxA hyA a hp1 hp2 hα
    have hVx0 : (b'.baseChange A).repr (∑ i, xA i ⊗ₜ[ℂ] b i) (Sum.inl 0) = 1 := by
      rw [hrepr', hσ0, hreprsum, hx1]
    have hVx1 : (b'.baseChange A).repr (∑ i, xA i ⊗ₜ[ℂ] b i) (Sum.inl 1) = u := by
      rw [hrepr', hσ1, hreprsum, hxu]
    by_cases hst : s = t
    · obtain ⟨hy1, hyv⟩ := hcase1 hst
      have hVy0 : (b'.baseChange A).repr (∑ i, yA i ⊗ₜ[ℂ] b i) (Sum.inl 0) = 1 := by
        rw [hrepr', hσ0, hreprsum, hy1]
      have hVy1 : (b'.baseChange A).repr (∑ i, yA i ⊗ₜ[ℂ] b i) (Sum.inl 1) = v := by
        rw [hrepr', hσ1, hreprsum, hyv]
      have hu1 : IsUnit (v - u) :=
        (hcrit1A _ _ _ _ hVxmem hVymem hVx0 hVx1 hVy0 hVy1).mp hspan
      have hev : (MvPolynomial.eval₂Hom (α : B →+* A) ![u, v]) Δ = v - u := by
        have hΔ : Δ = X 1 - X 0 := if_pos hst
        rw [hΔ, map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X',
          Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_zero]
      rw [hev]
      exact hu1
    · obtain ⟨hyv, hy1⟩ := hcase2 hst
      have hVy0 : (b'.baseChange A).repr (∑ i, yA i ⊗ₜ[ℂ] b i) (Sum.inl 0) = v := by
        rw [hrepr', hσ0, hreprsum, hyv]
      have hVy1 : (b'.baseChange A).repr (∑ i, yA i ⊗ₜ[ℂ] b i) (Sum.inl 1) = 1 := by
        rw [hrepr', hσ1, hreprsum, hy1]
      have hu1 : IsUnit (1 - u * v) :=
        (hcrit2A _ _ _ _ hVxmem hVymem hVx0 hVx1 hVy0 hVy1).mp hspan
      have hev : (MvPolynomial.eval₂Hom (α : B →+* A) ![u, v]) Δ = 1 - u * v := by
        have hΔ : Δ = 1 - X 0 * X 1 := if_neg hst
        rw [hΔ, map_sub, map_one, map_mul, MvPolynomial.eval₂Hom_X',
          MvPolynomial.eval₂Hom_X', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero]
      rw [hev]
      exact hu1
  let eU : Spec (CommRingCat.of B) ≅ U.toScheme :=
    c.isoOpensRange ≪≫ Scheme.isoOfEq G hUeq.symm
  have heUfac : eU.hom ≫ U.ι = c := by
    show (c.isoOpensRange ≪≫ Scheme.isoOfEq G hUeq.symm).hom ≫ U.ι = c
    simp only [Iso.trans_hom, Category.assoc, Scheme.isoOfEq_hom_ι,
      Scheme.Hom.isoOpensRange_hom_ι]
  have hcSpec : c ≫ Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2) =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ B)) := by
    rw [← hc', Module.Grassmannian.chartι_toSpec]
  have hjb : j ≫ Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2) =
      openImm ≫ CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 :=
    line_space_joining_map_over_base hV b j hj
  have hfactor : ∀ {A0 : CommRingCat} (a : Spec A0 ⟶ W.toScheme),
      ∃! θ : Spec A0 ⟶ Spec (CommRingCat.of S), θ ≫ fS = a :=
    joiningMapChartwise_factor (b' := b') hσ0 hσ1 hσinr ht_other rfl rfl rfl rfl hcSpec hjb rfl rfl hxspan hyspan hxs hx_other hy_s hy_other hyt hy_other_eq hys_ne
      rfl rfl hfSj hfS1 hfS2 heUfac hdeterm hdetermY hunit
  have hbij : ∀ A0 : CommRingCat,
      Function.Bijective (fun θ : Spec A0 ⟶ Spec (CommRingCat.of S) => θ ≫ fS) := by
    intro A0
    rw [Function.bijective_iff_existsUnique]
    intro a
    exact hfactor a
  haveI : IsIso fS := Scheme.isIso_of_forall_spec_bijective fS hbij
  have hWaff : IsAffineOpen W := IsAffine.of_isIso (inv fS)
  refine ⟨hU, hWaff, ⟨hle, ?_⟩⟩
  exact joiningMapChartwise_appLE_transport hle hU hWaff hmodel c eU heUfac fS hfSj
end HodgeAtoms
