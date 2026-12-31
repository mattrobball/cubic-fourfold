module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.affine_bundle_basis_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.affine_trivialization.lift_global_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.pullback_sections_bijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_locus.hilbert_graph_relative_projective_public.relativeProjectiveO1_chart_twisting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.linear_forms_twisting
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.GlobalSections
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Polynomial.Basic
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.HilbertGraph

local notation "Base" => Spec (CommRingCat.of ℂ)

private theorem exists_linearEquiv_sections_of_isIso {X Y B : Scheme.{0}} (c : Y ⟶ X) [IsIso c]
    (q : X ⟶ B) (M : X.Modules) (N : Y.Modules) (τ : (Scheme.Modules.pullback c).obj M ≅ N) :
    ∃ Φ : Γ((Scheme.Modules.pushforward q).obj M, ⊤) ≃ₗ[Γ(B, ⊤)]
        Γ((Scheme.Modules.pushforward (c ≫ q)).obj N, ⊤),
      ∀ s : Γ(M, ⊤), Φ s = τ.hom.app ⊤ (c.pullbackSectionsLE M ⊤ ⊤ le_top s) := by
  let Φ : Γ((Scheme.Modules.pushforward q).obj M, ⊤) →ₗ[Γ(B, ⊤)]
      Γ((Scheme.Modules.pushforward (c ≫ q)).obj N, ⊤) :=
    { toFun := fun s => τ.hom.app ⊤ (c.pullbackSectionsLE M ⊤ ⊤ le_top s)
      map_add' := fun x y =>
        (congrArg (τ.hom.app ⊤) (map_add (c.pullbackSectionsLE M ⊤ ⊤ le_top) x y)).trans
          (map_add _ _ _)
      map_smul' := fun a s => by
        refine (congrArg (τ.hom.app ⊤)
          ((c.pullbackSectionsLE M ⊤ ⊤ le_top).map_smulₛₗ (q.appTop a) s)).trans ?_
        have h1 : c.appLE ⊤ ⊤ le_top = c.appTop := (Scheme.Hom.app_eq_appLE c).symm
        exact (Scheme.Modules.Hom.app_smul τ.hom _ _).trans
          (congrArg (fun z : Γ(Y, ⊤) => z • τ.hom.app ⊤ (c.pullbackSectionsLE M ⊤ ⊤ le_top s))
            (ConcreteCategory.congr_hom h1 (q.appTop a))) }
  have hbij : Function.Bijective Φ :=
    (ConcreteCategory.bijective_of_isIso (τ.hom.app ⊤)).comp
      (bijective_pullbackSectionsLE_top c M _)
  exact ⟨LinearEquiv.ofBijective Φ hbij, fun _ => rfl⟩

private theorem exists_linearEquiv_of_basis_ulift {ι R F M N P : Type*} [Finite ι] [CommRing R]
    [AddCommGroup F] [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R F] [Module R M] [Module R N] [Module R P]
    (bF : Module.Basis ι R F) (b1 : Module.Basis (ULift.{0} ι) R M) (L : M →ₗ[R] N)
    (hL : Function.Bijective L) (Φ : P ≃ₗ[R] N) :
    ∃ Ψ : F ≃ₗ[R] P, ∀ j, Φ (Ψ (bF j)) = L (b1 (ULift.up j)) := by
  refine ⟨bF.equiv ((b1.map ((LinearEquiv.ofBijective L hL).trans Φ.symm)).reindex Equiv.ulift)
    (Equiv.refl ι), fun j => ?_⟩
  rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.reindex_apply,
    Module.Basis.map_apply, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

/-- The line bundle `𝒪(1)` of relative projective space over `Spec ℂ` is the twisting sheaf on the
chart given by the coordinate basis, and its direct image is free on the coordinate sections. -/
@[blueprint "relative_projective_coordinate_frame"]
theorem relativeProjectiveCoordinates (e : ℕ) :
    let E := relativeProjectiveCarrier Base e
    let J := ULift.{0} (Fin (e + 1))
    letI : E.IsQuasicoherent := (QuasicoherentSheaf.free Base J).property
    let chart := affineBundleBasisComparison Base E J
      (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) J (op ⊤))
    let grading := MvPolynomial.homogeneousSubmodule J Γ(Base, ⊤)
    let Q := relativeProjectiveE Base e
    let O1 := relativeProjectiveO1 Base e
    ∃ (twist : (Scheme.Modules.pullback chart.hom).obj O1.obj ≅
        Proj.twistingSheaf grading 1)
      (coordinates : SheafOfModules.free (R := (Base).ringCatSheaf) (Fin (e + 1)) ≅
        (Scheme.Modules.pushforward Q.hom).obj O1.obj),
      ∀ j : Fin (e + 1), (twist.hom.app ⊤)
        (chart.hom.pullbackSectionsLE O1.obj ⊤ ⊤ (by simp)
          ((Scheme.Modules.Hom.app (X := Base) coordinates.hom ⊤)
            (TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤) j))) =
        Proj.toTwistingSheaf grading (n := 1) (j := 1) rfl ⊤
          ⟨MvPolynomial.X (ULift.up j), MvPolynomial.isHomogeneous_X _ _⟩ := by
  intro E J chart grading Q O1
  let bJ : Module.Basis J Γ(Base, ⊤) Γ(E, ⊤) :=
    TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) J (op ⊤)
  obtain ⟨twist⟩ := relativeProjectiveO1_pullback_chart_twisting e J bJ
  have hchartQ : chart.hom ≫ Q.hom =
      Proj.toSpecCoeff grading ≫ Spec.map (Scheme.ΓSpecIso (.of ℂ)).inv :=
    relativeProjectiveO1_chart_hom_comp_projectiveBundleπ e J bJ
  let qh : Q.left ⟶ Base := Q.hom
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_sections_of_isIso (B := Base) chart.hom qh O1.obj
    (Proj.twistingSheaf grading 1) twist
  have hp : ∀ c : Γ(Base, ⊤), (chart.hom ≫ qh).appTop c =
      (Proj.toSpecCoeff grading).appTop ((Scheme.ΓSpecIso (.of Γ(Base, ⊤))).inv c) := by
    intro c
    have key : (Spec.map (Scheme.ΓSpecIso (.of ℂ)).inv).appTop c =
        (Scheme.ΓSpecIso (.of Γ(Base, ⊤))).inv c := by
      have hkey := ConcreteCategory.congr_hom
        (Scheme.ΓSpecIso_inv_naturality (Scheme.ΓSpecIso (.of ℂ)).inv)
        ((Scheme.ΓSpecIso (.of ℂ)).hom c)
      simp only [ConcreteCategory.comp_apply, Iso.inv_hom_id_apply, Iso.hom_inv_id_apply] at hkey
      exact hkey.symm
    rw [show chart.hom ≫ qh = Proj.toSpecCoeff grading ≫ Spec.map (Scheme.ΓSpecIso (.of ℂ)).inv from
      hchartQ, Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply, key]
  let lin : grading 1 →ₗ[Γ(Base, ⊤)]
      Γ((Scheme.Modules.pushforward (chart.hom ≫ qh)).obj
        (Proj.twistingSheaf grading 1), ⊤) :=
    { toFun := fun r => Proj.toTwistingSheaf grading (n := 1) (j := 1) rfl ⊤ r
      map_add' := fun x y => map_add (Proj.toTwistingSheaf grading (n := 1) (j := 1) rfl ⊤) x y
      map_smul' := fun c r => by
        have h1 := Proj.toSpecCoeff_appTop_smul_toTwistingSheaf grading
          (n := 1) (j := 1) rfl c r
        rw [← hp c] at h1
        exact h1.symm }
  have hlin : Function.Bijective lin :=
    bijective_toTwistingSheaf_top_mvPolynomial J Γ(Base, ⊤)
  let b1 : Module.Basis J Γ(Base, ⊤) (MvPolynomial.homogeneousSubmodule J Γ(Base, ⊤) 1) :=
    TauCeti.homogeneousSubmoduleOneBasis
  let bFree := TauCeti.SheafOfModules.freeBasis (R := (Base).sheaf) (Fin (e + 1)) (op ⊤)
  obtain ⟨Ψ, hΨ⟩ := exists_linearEquiv_of_basis_ulift (R := Γ(Base, ⊤)) bFree b1 lin hlin Φ
  haveI : SheafOfModules.IsQuasicoherent ((Scheme.Modules.pushforward qh).obj O1.obj) := by
    infer_instance
  obtain ⟨Ehom, hEhomIso, hEhom⟩ :=
    affine_lift_global_sections_iso Base
      (SheafOfModules.free (R := (Base).ringCatSheaf) (Fin (e + 1)))
      ((Scheme.Modules.pushforward qh).obj O1.obj) Ψ
  refine ⟨twist, @asIso _ _ _ _ Ehom hEhomIso, fun j => ?_⟩
  have hcoord : (Scheme.Modules.Hom.app (X := Base) (@asIso _ _ _ _ Ehom hEhomIso).hom ⊤)
      (bFree j) = Ψ (bFree j) := hEhom (bFree j)
  have h1 : b1 (ULift.up j) =
      ⟨MvPolynomial.X (ULift.up j), MvPolynomial.isHomogeneous_X _ _⟩ :=
    TauCeti.homogeneousSubmoduleOneBasis_apply _
  have h2 := hΨ j
  rw [h1] at h2
  exact (congrArg (fun t => twist.hom.app ⊤
    (chart.hom.pullbackSectionsLE O1.obj ⊤ ⊤ (by simp) t)) hcoord).trans
    ((hΦ (Ψ (bFree j))).symm.trans h2)

end HodgeAtoms.HilbertGraph
