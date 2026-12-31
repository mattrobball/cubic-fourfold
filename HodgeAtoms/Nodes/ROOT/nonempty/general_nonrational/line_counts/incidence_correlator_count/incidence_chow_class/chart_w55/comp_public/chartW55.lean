module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.Topology.Sheaves.Abelian
public import Oka.AlgebraicGeometry.ProjectiveSpace.Twist
import TauCeti.AlgebraicGeometry.Chow.Basic
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.CoordinateMap
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
import TauCeti.Data.Finsupp.Weight
public import TauCeti.RingTheory.TensorProduct.IsDomain
import TauCeti.Topology.Sheaves.Presheaf


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

open HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra

/-- On the standard chart `ProjectiveSpace.chart r : Spec ℂ[Fin 5] ⟶ ℙ⁵_ℂ`, the structure morphism
to `Spec ℂ`, the pullback of `xDiv r k`, and the comparison with `projectiveCoordinatePoint`. -/
lemma chart_comp_properties (r : Fin 6) :
    let P5_std := (standardProjectiveO1 5).1
    let xR : Fin 6 → MvPolynomial (Fin 5) ℂ := Fin.insertNth r 1 MvPolynomial.X
    have hxR : Ideal.span (Set.range xR) = ⊤ :=
      Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨r, by simp [xR, Fin.insertNth_apply_same]⟩) isUnit_one
    (ProjectiveSpace.chart (n := 5) (R := ℂ) r ≫ P5_std.hom =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)))) ∧
    (∀ k : Fin 6,
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 5) ℂ))).hom
        ((ProjectiveSpace.chart (n := 5) (R := ℂ) r).appLE (ProjectiveSpace.U 5 ℂ r) ⊤
          (by rw [← ProjectiveSpace.opensRange_chart]; exact le_of_eq (by simp))
          (ProjectiveSpace.xDiv r k)) = xR k) ∧
    (ProjectiveSpace.chart (n := 5) (R := ℂ) r ≫ (standardProjectiveComparison 5).hom =
        projectiveCoordinatePoint (R := ℂ) xR hxR) := by
  intro P5_std xR hxR
  have hToSpec : P5_std.hom = ProjectiveSpace.toSpec 5 ℂ := by
    change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
    rw [Proj.toSpecCoeff_def,
      show ProjectiveSpace.toSpec 5 ℂ =
        Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap ℂ (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 0))) from rfl]
  have h1 : ProjectiveSpace.chart (n := 5) (R := ℂ) r ≫ P5_std.hom =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))) := by
    rw [hToSpec]
    exact ProjectiveSpace.chart_toSpec r
  have h2 : ∀ k : Fin 6,
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 5) ℂ))).hom
        ((ProjectiveSpace.chart (n := 5) (R := ℂ) r).appLE (ProjectiveSpace.U 5 ℂ r) ⊤
          (by rw [← ProjectiveSpace.opensRange_chart]; exact le_of_eq (by simp))
          (ProjectiveSpace.xDiv r k)) = xR k := by
    intro k
    dsimp only [ProjectiveSpace.chart, ProjectiveSpace.xDiv]
    have hComp : (Spec.map (CommRingCat.ofHom (MvPolynomial.awayXEquiv ℂ r).symm.toRingHom) ≫
          Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X r)
            (MvPolynomial.isHomogeneous_X ℂ r) Nat.one_pos).appLE
          (ProjectiveSpace.U 5 ℂ r) ⊤
          (by intro x _; exact (ProjectiveSpace.opensRange_chart (n := 5) (R := ℂ) r).le ⟨x, rfl⟩)
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X r)
            (MvPolynomial.awayXDiv ℂ r k)) =
        (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 5) ℂ))).inv
          ((MvPolynomial.awayXEquiv ℂ r).symm (MvPolynomial.awayXDiv ℂ r k)) := by
      have hAppComp := congrArg (fun φ => φ
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X r)
            (MvPolynomial.awayXDiv ℂ r k)))
        (Scheme.Hom.appLE_comp_appLE
          (Spec.map (CommRingCat.ofHom (MvPolynomial.awayXEquiv ℂ r).symm.toRingHom))
          (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X r)
            (MvPolynomial.isHomogeneous_X ℂ r) Nat.one_pos)
          (ProjectiveSpace.U 5 ℂ r) ⊤ ⊤ (by
            intro x _
            exact (Proj.opensRange_awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
              (MvPolynomial.X r) (MvPolynomial.isHomogeneous_X ℂ r) Nat.one_pos).le ⟨x, rfl⟩) le_rfl)
      rw [← hAppComp]
      change (Spec.map (CommRingCat.ofHom (MvPolynomial.awayXEquiv ℂ r).symm.toRingHom)).appLE ⊤ ⊤ le_rfl
        ((Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X r)
          (MvPolynomial.isHomogeneous_X ℂ r) Nat.one_pos).appLE (ProjectiveSpace.U 5 ℂ r) ⊤ _
          (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X r)
            (MvPolynomial.awayXDiv ℂ r k))) = _
      have hAway : (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X r)
            (MvPolynomial.isHomogeneous_X ℂ r) Nat.one_pos).appLE
            (ProjectiveSpace.U 5 ℂ r) ⊤ (by
              intro x _
              exact (Proj.opensRange_awayι (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
                (MvPolynomial.X r) (MvPolynomial.isHomogeneous_X ℂ r) Nat.one_pos).le ⟨x, rfl⟩)
            (Proj.awayToSection (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X r)
              (MvPolynomial.awayXDiv ℂ r k)) =
          (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away
            (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X r)))).inv
            (MvPolynomial.awayXDiv ℂ r k) := by
        let A_C := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
        have hXr : (MvPolynomial.X r : MvPolynomial (Fin 6) ℂ) ∈ A_C 1 := MvPolynomial.isHomogeneous_X ℂ r
        let e := Proj.basicOpenIsoSpec A_C (MvPolynomial.X r) hXr Nat.one_pos
        have hTop := Proj.basicOpenToSpec_app_top A_C (MvPolynomial.X r)
        have hInvApp : Proj.awayToSection A_C (MvPolynomial.X r) ≫
            (Proj.basicOpen A_C (MvPolynomial.X r)).topIso.inv ≫ e.inv.appLE ⊤ ⊤ le_rfl =
            (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away A_C (MvPolynomial.X r)))).inv := by
          have hLeft : (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away A_C (MvPolynomial.X r)))).hom ≫
              Proj.awayToSection A_C (MvPolynomial.X r) ≫
              (Proj.basicOpen A_C (MvPolynomial.X r)).topIso.inv ≫ e.inv.appLE ⊤ ⊤ le_rfl = 𝟙 _ := by
            have h1 : (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection A_C (MvPolynomial.X r) ≫
                (Proj.basicOpen A_C (MvPolynomial.X r)).topIso.inv = e.hom.appLE ⊤ ⊤ le_rfl := by
              rw [← hTop]; rfl
            calc (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection A_C (MvPolynomial.X r) ≫
                  (Proj.basicOpen A_C (MvPolynomial.X r)).topIso.inv ≫ e.inv.appLE ⊤ ⊤ le_rfl
                = ((Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection A_C (MvPolynomial.X r) ≫
                    (Proj.basicOpen A_C (MvPolynomial.X r)).topIso.inv) ≫ e.inv.appLE ⊤ ⊤ le_rfl := by
                  simp only [Category.assoc]
              _ = e.hom.appLE ⊤ ⊤ le_rfl ≫ e.inv.appLE ⊤ ⊤ le_rfl := by rw [h1]
              _ = (e.inv ≫ e.hom).appLE ⊤ ⊤ le_rfl := Scheme.Hom.appLE_comp_appLE e.inv e.hom ⊤ ⊤ ⊤ le_rfl le_rfl
              _ = Scheme.Hom.appLE (𝟙 (Spec (CommRingCat.of (HomogeneousLocalization.Away A_C (MvPolynomial.X r)))))
                    ⊤ ⊤ le_rfl := appLE_hom_eq_of_eq (Iso.inv_hom_id e) ⊤ ⊤ _ _
              _ = 𝟙 _ := by simp [Scheme.Hom.appLE]
          calc Proj.awayToSection A_C (MvPolynomial.X r) ≫
                (Proj.basicOpen A_C (MvPolynomial.X r)).topIso.inv ≫ e.inv.appLE ⊤ ⊤ le_rfl
              = ((Scheme.ΓSpecIso _).inv ≫ (Scheme.ΓSpecIso _).hom) ≫
                Proj.awayToSection A_C (MvPolynomial.X r) ≫
                (Proj.basicOpen A_C (MvPolynomial.X r)).topIso.inv ≫ e.inv.appLE ⊤ ⊤ le_rfl := by
                rw [Iso.inv_hom_id, Category.id_comp]
            _ = (Scheme.ΓSpecIso _).inv ≫ ((Scheme.ΓSpecIso _).hom ≫
                Proj.awayToSection A_C (MvPolynomial.X r) ≫
                (Proj.basicOpen A_C (MvPolynomial.X r)).topIso.inv ≫ e.inv.appLE ⊤ ⊤ le_rfl) := by
                simp only [Category.assoc]
            _ = (Scheme.ΓSpecIso _).inv := by rw [hLeft, Category.comp_id]
        have hIotaLe : ⊤ ≤ (Proj.basicOpen A_C (MvPolynomial.X r)).ι ⁻¹ᵁ Proj.basicOpen A_C (MvPolynomial.X r) :=
          fun x _ => x.2
        have hCompAw := Scheme.Hom.appLE_comp_appLE e.inv (Proj.basicOpen A_C (MvPolynomial.X r)).ι
          (Proj.basicOpen A_C (MvPolynomial.X r)) ⊤ ⊤ hIotaLe le_rfl
        have hIotaApp : (Proj.basicOpen A_C (MvPolynomial.X r)).ι.appLE
            (Proj.basicOpen A_C (MvPolynomial.X r)) ⊤ hIotaLe =
            (Proj.basicOpen A_C (MvPolynomial.X r)).topIso.inv := by
          rw [Scheme.Opens.topIso_inv, Scheme.Hom.appLE]
          simp only [Scheme.Opens.ι_app]
          erw [← Functor.map_comp]; rfl
        have hAll : Proj.awayToSection A_C (MvPolynomial.X r) ≫
            (Proj.awayι A_C (MvPolynomial.X r) hXr Nat.one_pos).appLE
              (ProjectiveSpace.U 5 ℂ r) ⊤ (by
                intro x _
                exact (Proj.opensRange_awayι A_C (MvPolynomial.X r) hXr Nat.one_pos).le ⟨x, rfl⟩) =
            (Scheme.ΓSpecIso (CommRingCat.of (HomogeneousLocalization.Away A_C (MvPolynomial.X r)))).inv := by
          change Proj.awayToSection A_C (MvPolynomial.X r) ≫
            (e.inv ≫ (Proj.basicOpen A_C (MvPolynomial.X r)).ι).appLE
              (Proj.basicOpen A_C (MvPolynomial.X r)) ⊤ _ = _
          rw [← hCompAw, hIotaApp]
          exact hInvApp
        exact congrArg (fun φ => φ (MvPolynomial.awayXDiv ℂ r k)) hAll
      rw [hAway]
      change (Spec.map (CommRingCat.ofHom (MvPolynomial.awayXEquiv ℂ r).symm.toRingHom)).appTop
        ((Scheme.ΓSpecIso _).inv (MvPolynomial.awayXDiv ℂ r k)) = _
      have hNat := Scheme.ΓSpecIso_inv_naturality
        (CommRingCat.ofHom (MvPolynomial.awayXEquiv ℂ r).symm.toRingHom)
      exact congrArg (fun φ => φ (MvPolynomial.awayXDiv ℂ r k)) hNat.symm
    rw [hComp]
    have hInvHom := congrArg (fun φ => φ ((MvPolynomial.awayXEquiv ℂ r).symm (MvPolynomial.awayXDiv ℂ r k)))
      (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin 5) ℂ))).inv_hom_id
    simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hInvHom
    rw [hInvHom]
    obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove r k
    · simp [xR, Fin.insertNth_apply_same, MvPolynomial.awayXDiv_self]
    · simp [xR, Fin.insertNth_apply_succAbove, ← MvPolynomial.toAwayX_X, ← MvPolynomial.awayXEquiv_apply]
  refine ⟨h1, h2, ?_⟩
  -- Part 3: compare `chart r ≫ cmp.hom` and `projectiveCoordinatePoint xR hxR` on the two pullback factors!
  let R5 := MvPolynomial (Fin 5) ℂ
  let A_C := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  let A_Z := MvPolynomial.homogeneousSubmodule (Fin 6) (ULift.{0} ℤ)
  let aZ : ULift.{0} ℤ →+* ℂ := (Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom
  letI : Algebra (ULift.{0} ℤ) ℂ := aZ.toAlgebra
  apply pullback.hom_ext
  · have hFstCmp : (standardProjectiveComparison 5).hom ≫
        pullback.fst (terminal.from (Spec (.of ℂ))) (terminal.from (Proj A_Z)) = P5_std.hom := by
      have h1 : (standardProjectiveComparison 5).hom ≫
          pullback.fst (terminal.from (Spec (.of ℂ))) (terminal.from (Proj A_Z)) =
          Proj.projToSpec (Fin 6) ℂ := IsPullback.isoPullback_hom_fst _
      have hProj : P5_std.hom = Proj.projToSpec (Fin 6) ℂ := by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]
        rfl
      exact h1.trans hProj.symm
    erw [Category.assoc, hFstCmp]
    rw [h1]
    dsimp only [projectiveCoordinatePoint]
    rw [pullback.lift_fst]
  · have hSnd : (standardProjectiveComparison 5).hom ≫
        pullback.snd (terminal.from (Spec (.of ℂ))) (terminal.from (Proj A_Z)) =
        @Proj.projMap (Fin 6) (ULift.{0} ℤ) _ ℂ _ aZ.toAlgebra :=
      IsPullback.isoPullback_hom_snd _
    erw [Category.assoc, hSnd]
    dsimp only [projectiveCoordinatePoint]
    rw [pullback.lift_snd]
    -- Show `chart r = Proj.fromOfGlobalSections A_C fC hfC` where `fC : ℂ[Fin 6] →+* Γ(Spec R5, ⊤)` sends `X k ↦ (ΓSpecIso R5).inv (xR k)`!
    let fC : MvPolynomial (Fin 6) ℂ →+* Γ(Spec (.of R5), ⊤) :=
      (Scheme.ΓSpecIso (.of R5)).inv.hom.comp (MvPolynomial.aeval xR).toRingHom
    have hfC : (HomogeneousIdeal.irrelevant A_C).toIdeal.map fC = ⊤ := by
      rw [eq_top_iff, ← Ideal.map_top (Scheme.ΓSpecIso (.of R5)).inv.hom, ← hxR,
        Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      have hX := Ideal.mem_map_of_mem fC
        (HomogeneousIdeal.mem_irrelevant_of_mem A_C Nat.zero_lt_one (MvPolynomial.isHomogeneous_X ℂ k))
      simpa [fC] using hX
    have hChartFrom : ProjectiveSpace.chart (n := 5) (R := ℂ) r =
        Proj.fromOfGlobalSections A_C fC hfC := by
      have hBasic : (Spec (.of R5)).basicOpen (fC (MvPolynomial.X r)) = ⊤ := by
        have hfr : fC (MvPolynomial.X r) = 1 := by
          simp [fC, xR, Fin.insertNth_apply_same]
        rw [hfr, Scheme.basicOpen_of_isUnit _ isUnit_one]
      have hRes := Proj.fromOfGlobalSections_resLE A_C fC hfC Nat.one_pos
        (MvPolynomial.isHomogeneous_X ℂ r)
      have hIota : ((Spec (.of R5)).basicOpen (fC (MvPolynomial.X r))).ι ≫
          Proj.fromOfGlobalSections A_C fC hfC =
          Proj.toBasicOpenOfGlobalSections A_C fC rfl Nat.one_pos
            (MvPolynomial.isHomogeneous_X ℂ r) ≫
          (Proj.basicOpen A_C (MvPolynomial.X r)).ι := by
        have := congrArg (fun e => e ≫ (Proj.basicOpen A_C (MvPolynomial.X r)).ι) hRes
        simpa only [Category.assoc, Scheme.Hom.resLE_comp_ι] using this
      erw [TauCeti.ProjectiveSpectrum.toBasicOpenOfGlobalSections_eq] at hIota
      -- Since `basicOpen (fC (X r)) = ⊤`, `((Spec R5).basicOpen _).ι` is an iso, and `toSpecΓ` matches `ΓSpecIso`!
      have hTopIso : IsIso ((Spec (.of R5)).basicOpen (fC (MvPolynomial.X r))).ι :=
        ⟨⟨IsOpenImmersion.lift ((Spec (.of R5)).basicOpen (fC (MvPolynomial.X r))).ι (𝟙 _)
            (by rw [Scheme.Opens.range_ι, hBasic]; simp),
          by rw [← cancel_mono ((Spec (.of R5)).basicOpen (fC (MvPolynomial.X r))).ι,
            Category.assoc, IsOpenImmersion.lift_fac, Category.comp_id, Category.id_comp],
          IsOpenImmersion.lift_fac _ _ _⟩⟩
      rw [← cancel_epi ((Spec (.of R5)).basicOpen (fC (MvPolynomial.X r))).ι, hIota]
      dsimp only [ProjectiveSpace.chart]
      rw [Category.assoc, Category.assoc]
      have hAwayι : (Proj.basicOpenIsoSpec A_C (MvPolynomial.X r)
          (MvPolynomial.isHomogeneous_X ℂ r) Nat.one_pos).inv ≫
          (Proj.basicOpen A_C (MvPolynomial.X r)).ι =
          Proj.awayι A_C (MvPolynomial.X r) (MvPolynomial.isHomogeneous_X ℂ r) Nat.one_pos := rfl
      rw [hAwayι, ← Category.assoc, ← Category.assoc]
      congr 1
      let Uopen := (Spec (.of R5)).basicOpen (fC (MvPolynomial.X r))
      have hNatToSpec : Uopen.ι ≫ (Spec (.of R5)).toSpecΓ =
          Uopen.toSpecΓ ≫ Spec.map ((Spec (.of R5)).presheaf.map (homOfLE le_top).op) := by
        rw [Scheme.toSpecΓ_naturality Uopen.ι]
        change Uopen.toScheme.toSpecΓ ≫ Spec.map Uopen.ι.appTop =
          (Uopen.toScheme.toSpecΓ ≫ Spec.map Uopen.topIso.inv) ≫ _
        rw [Category.assoc, ← Spec.map_comp]
        congr 2
      calc Uopen.ι ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.awayXEquiv ℂ r).symm.toRingHom)
          = Uopen.ι ≫ ((Spec (.of R5)).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso (.of R5)).inv) ≫
              Spec.map (CommRingCat.ofHom (MvPolynomial.awayXEquiv ℂ r).symm.toRingHom) := by
            rw [toSpecΓ_SpecMap_ΓSpecIso_inv, Category.id_comp]
        _ = (Uopen.ι ≫ (Spec (.of R5)).toSpecΓ) ≫
              Spec.map (CommRingCat.ofHom (MvPolynomial.awayXEquiv ℂ r).symm.toRingHom ≫
                (Scheme.ΓSpecIso (.of R5)).inv) := by
            rw [Category.assoc, Category.assoc, Spec.map_comp]
        _ = Uopen.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (MvPolynomial.awayXEquiv ℂ r).symm.toRingHom ≫
              (Scheme.ΓSpecIso (.of R5)).inv ≫ (Spec (.of R5)).presheaf.map (homOfLE le_top).op) := by
            rw [hNatToSpec, Category.assoc, ← Spec.map_comp, Category.assoc]
        _ = _ := by
            congr 2
            apply CommRingCat.hom_ext
            apply RingHom.ext
            intro y
            obtain ⟨p, rfl⟩ := (MvPolynomial.awayXEquiv ℂ r).surjective y
            have hEq : (CommRingCat.ofHom (MvPolynomial.awayXEquiv ℂ r).symm.toRingHom ≫
                  (Scheme.ΓSpecIso (.of R5)).inv ≫ (Spec (.of R5)).presheaf.map (homOfLE le_top).op).hom.comp
                  (MvPolynomial.awayXEquiv ℂ r).toRingHom =
                (HomogeneousLocalization.Away.lift A_C
                  (((Spec (.of R5)).presheaf.map (homOfLE le_top).op).hom.comp fC)
                  ((Spec (.of R5)).toRingedSpace.isUnit_res_basicOpen (fC (MvPolynomial.X r)))).comp
                  (MvPolynomial.awayXEquiv ℂ r).toRingHom := by
              apply MvPolynomial.ringHom_ext
              · intro c
                change ((Spec (.of R5)).presheaf.map (homOfLE le_top).op)
                  ((Scheme.ΓSpecIso (.of R5)).inv ((MvPolynomial.awayXEquiv ℂ r).symm ((MvPolynomial.awayXEquiv ℂ r) (MvPolynomial.C c)))) = _
                rw [(MvPolynomial.awayXEquiv ℂ r).symm_apply_apply]
                simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
                  MvPolynomial.awayXEquiv_apply, MvPolynomial.toAwayX_C, MvPolynomial.awayXBase]
                erw [HomogeneousLocalization.Away.lift_algebraMap]
                simp [fC, MvPolynomial.algebraMap_eq]
              · intro i
                change ((Spec (.of R5)).presheaf.map (homOfLE le_top).op)
                  ((Scheme.ΓSpecIso (.of R5)).inv ((MvPolynomial.awayXEquiv ℂ r).symm ((MvPolynomial.awayXEquiv ℂ r) (MvPolynomial.X i)))) = _
                rw [(MvPolynomial.awayXEquiv ℂ r).symm_apply_apply]
                simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
                  MvPolynomial.awayXEquiv_apply, MvPolynomial.toAwayX_X, MvPolynomial.awayXDiv]
                rw [HomogeneousLocalization.Away.lift_mk]
                have hInv1 : ∀ {R' : Type} [CommRing R'] (x : R') (_hx : x = 1) (h : IsUnit x),
                    (↑(h.unit ^ 1)⁻¹ : R') = 1 := fun x hx h => by
                  have hu : h.unit = 1 := Units.ext ((IsUnit.unit_spec h).trans hx)
                  rw [hu, one_pow, inv_one, Units.val_one]
                rw [hInv1 _ (by simp [fC, xR, Fin.insertNth_apply_same]), mul_one]
                simp [fC, xR, Fin.insertNth_apply_succAbove]
            exact RingHom.congr_fun hEq p
    rw [hChartFrom]
    -- Apply `Proj.fromOfGlobalSections_map`!
    have hMap := Proj.fromOfGlobalSections_map
      (Proj.gradedMap (ULift.{0} ℤ) ℂ)
      (Proj.irrelevant_le_map_gradedMap (Fin 6) (ULift.{0} ℤ) ℂ)
      fC hfC
    refine hMap.trans ?_
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro z
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C, fC, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [Proj.gradedMap_apply]
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
      change (Scheme.ΓSpecIso (.of R5)).inv (MvPolynomial.C ((ULift.ringEquiv z : ℤ) : ℂ)) =
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 5) ℂ))).inv ((ULift.ringEquiv z : ℤ) : MvPolynomial (Fin 5) ℂ)
      rw [← map_intCast (MvPolynomial.C (R := ℂ) (σ := Fin 5))]
    · intro k
      simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', fC, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      erw [Proj.gradedMap_X]
      simp only [MvPolynomial.aeval_X]
      rfl

/-- Standard affine chart `Spec ℂ[Fin 5 ⊕ Fin 5] ⟶ ℙ⁵_ℂ × ℙ⁵_ℂ` covering `pr₁⁻¹(U_r) ∩ pr₂⁻¹(U_s)`. -/
def chartW55 (r s : Fin 6) :
    Spec (CommRingCat.of (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)) ⟶
      pullback (standardProjectiveO1 5).1.hom (standardProjectiveO1 5).1.hom :=
  let P5_std := (standardProjectiveO1 5).1
  Spec.map (CommRingCat.ofHom (MvPolynomial.tensorEquivSum ℂ (Fin 5) (Fin 5) ℂ).toRingHom) ≫
    (pullbackSpecIso ℂ (MvPolynomial (Fin 5) ℂ) (MvPolynomial (Fin 5) ℂ)).inv ≫
    pullback.map _ _ P5_std.hom P5_std.hom
      (ProjectiveSpace.chart (n := 5) (R := ℂ) r)
      (ProjectiveSpace.chart (n := 5) (R := ℂ) s) (𝟙 (Spec (CommRingCat.of ℂ)))
      (by rw [Category.comp_id]; exact (chart_comp_properties r).1.symm)
      (by rw [Category.comp_id]; exact (chart_comp_properties s).1.symm)

def uCoord (r : Fin 6) : Fin 6 → MvPolynomial (Fin 5 ⊕ Fin 5) ℂ :=
  Fin.insertNth r 1 (fun i => MvPolynomial.X (Sum.inl i))

def vCoord (s : Fin 6) : Fin 6 → MvPolynomial (Fin 5 ⊕ Fin 5) ℂ :=
  Fin.insertNth s 1 (fun j => MvPolynomial.X (Sum.inr j))

def dehomog2 (r s : Fin 6) :
    MvPolynomial (Fin 6 ⊕ Fin 6) ℂ →ₐ[ℂ] MvPolynomial (Fin 5 ⊕ Fin 5) ℂ :=
  MvPolynomial.aeval (Sum.elim (uCoord r) (vCoord s))

def chartMinor (r s a b : Fin 6) : MvPolynomial (Fin 5 ⊕ Fin 5) ℂ :=
  uCoord r a * vCoord s b - uCoord r b * vCoord s a

instance chart_isOpenImmersion (r : Fin 6) :
    IsOpenImmersion (ProjectiveSpace.chart (n := 5) (R := ℂ) r) := by
  unfold ProjectiveSpace.chart
  haveI : IsIso (Spec.map (CommRingCat.ofHom (MvPolynomial.awayXEquiv ℂ r).symm.toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso (MvPolynomial.awayXEquiv ℂ r).symm.toCommRingCatIso.op).hom)
  infer_instance

instance chartW55_isOpenImmersion (r s : Fin 6) : IsOpenImmersion (chartW55 r s) := by
  let P5_std := (standardProjectiveO1 5).1
  let fA : Spec (CommRingCat.of (MvPolynomial (Fin 5) ℂ)) ⟶ Spec (CommRingCat.of ℂ) :=
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ)))
  let ch (k : Fin 6) : Spec (CommRingCat.of (MvPolynomial (Fin 5) ℂ)) ⟶ P5_std.left :=
    ProjectiveSpace.chart (n := 5) (R := ℂ) k
  have hIsoTensor : IsIso (Spec.map (CommRingCat.ofHom (MvPolynomial.tensorEquivSum ℂ (Fin 5) (Fin 5) ℂ).toRingHom)) :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso (MvPolynomial.tensorEquivSum ℂ (Fin 5) (Fin 5) ℂ).toCommRingCatIso.op).hom)
  have hr : fA ≫ 𝟙 (Spec (CommRingCat.of ℂ)) = ch r ≫ P5_std.hom := by
    rw [Category.comp_id]; exact (chart_comp_properties r).1.symm
  have hs : fA ≫ 𝟙 (Spec (CommRingCat.of ℂ)) = ch s ≫ P5_std.hom := by
    rw [Category.comp_id]; exact (chart_comp_properties s).1.symm
  have hr' : fA = ch r ≫ P5_std.hom := (chart_comp_properties r).1.symm
  have hs' : fA = ch s ≫ P5_std.hom := (chart_comp_properties s).1.symm
  have hFactor : pullback.map fA fA P5_std.hom P5_std.hom
      (ch r) (ch s) (𝟙 (Spec (CommRingCat.of ℂ))) hr hs =
      pullback.map fA fA P5_std.hom fA (ch r) (𝟙 _) (𝟙 _) hr
        (by rw [Category.id_comp, Category.comp_id]) ≫
      pullback.map P5_std.hom fA P5_std.hom P5_std.hom (𝟙 _) (ch s) (𝟙 _)
        (by rw [Category.id_comp, Category.comp_id]) hs := by
    apply pullback.hom_ext
    · simp [pullback.map]
    · simp [pullback.map]
  have hPb1 : IsPullback
      (pullback.map fA fA P5_std.hom fA (ch r) (𝟙 _) (𝟙 _) hr
        (by rw [Category.id_comp, Category.comp_id]))
      (pullback.fst fA fA)
      (pullback.fst P5_std.hom fA)
      (ch r) := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp)
      (fun c => pullback.lift c.snd (c.fst ≫ pullback.snd P5_std.hom fA) (by
        have hc : c.fst ≫ pullback.fst P5_std.hom fA = c.snd ≫ ch r := c.condition
        calc c.snd ≫ fA = c.snd ≫ ch r ≫ P5_std.hom := by rw [← hr']
          _ = (c.snd ≫ ch r) ≫ P5_std.hom := (Category.assoc _ _ _).symm
          _ = (c.fst ≫ pullback.fst P5_std.hom fA) ≫ P5_std.hom := by rw [← hc]
          _ = c.fst ≫ pullback.fst P5_std.hom fA ≫ P5_std.hom := Category.assoc _ _ _
          _ = c.fst ≫ pullback.snd P5_std.hom fA ≫ fA := by rw [pullback.condition]
          _ = (c.fst ≫ pullback.snd P5_std.hom fA) ≫ fA := (Category.assoc _ _ _).symm))
      (fun c => by
        have hc : c.fst ≫ pullback.fst P5_std.hom fA = c.snd ≫ ch r := c.condition
        apply pullback.hom_ext
        · simp [pullback.map, hc]
        · simp)
      (fun c => by simp)
      (fun c m hm1 hm2 => by
        apply pullback.hom_ext
        · simpa using hm2
        · have := congrArg (· ≫ pullback.snd P5_std.hom fA) hm1
          simpa [pullback.map] using this))
  have hPb2 : IsPullback
      (pullback.map P5_std.hom fA P5_std.hom P5_std.hom (𝟙 _) (ch s) (𝟙 _)
        (by rw [Category.id_comp, Category.comp_id]) hs)
      (pullback.snd P5_std.hom fA)
      (pullback.snd P5_std.hom P5_std.hom)
      (ch s) := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp)
      (fun c => pullback.lift (c.fst ≫ pullback.fst P5_std.hom P5_std.hom) c.snd (by
        have hc : c.fst ≫ pullback.snd P5_std.hom P5_std.hom = c.snd ≫ ch s := c.condition
        calc (c.fst ≫ pullback.fst P5_std.hom P5_std.hom) ≫ P5_std.hom
            = c.fst ≫ pullback.fst P5_std.hom P5_std.hom ≫ P5_std.hom := Category.assoc _ _ _
          _ = c.fst ≫ pullback.snd P5_std.hom P5_std.hom ≫ P5_std.hom := by rw [pullback.condition]
          _ = (c.fst ≫ pullback.snd P5_std.hom P5_std.hom) ≫ P5_std.hom := (Category.assoc _ _ _).symm
          _ = (c.snd ≫ ch s) ≫ P5_std.hom := by rw [hc]
          _ = c.snd ≫ ch s ≫ P5_std.hom := Category.assoc _ _ _
          _ = c.snd ≫ fA := by rw [← hs']))
      (fun c => by
        have hc : c.fst ≫ pullback.snd P5_std.hom P5_std.hom = c.snd ≫ ch s := c.condition
        apply pullback.hom_ext
        · simp
        · simp [pullback.map, hc])
      (fun c => by simp)
      (fun c m hm1 hm2 => by
        apply pullback.hom_ext
        · have := congrArg (· ≫ pullback.fst P5_std.hom P5_std.hom) hm1
          simpa [pullback.map] using this
        · simpa using hm2))
  have hMapOpen : IsOpenImmersion (pullback.map fA fA P5_std.hom P5_std.hom
      (ch r) (ch s) (𝟙 (Spec (CommRingCat.of ℂ))) hr hs) := by
    rw [hFactor]
    have : IsOpenImmersion (pullback.map fA fA P5_std.hom fA (ch r) (𝟙 _) (𝟙 _) hr
        (by rw [Category.id_comp, Category.comp_id])) :=
      MorphismProperty.of_isPullback hPb1.flip (chart_isOpenImmersion r)
    have : IsOpenImmersion (pullback.map P5_std.hom fA P5_std.hom P5_std.hom (𝟙 _) (ch s) (𝟙 _)
        (by rw [Category.id_comp, Category.comp_id]) hs) :=
      MorphismProperty.of_isPullback hPb2.flip (chart_isOpenImmersion s)
    infer_instance
  unfold chartW55
  exact inferInstance



end HodgeAtoms.IncidenceChowClass
end
end
