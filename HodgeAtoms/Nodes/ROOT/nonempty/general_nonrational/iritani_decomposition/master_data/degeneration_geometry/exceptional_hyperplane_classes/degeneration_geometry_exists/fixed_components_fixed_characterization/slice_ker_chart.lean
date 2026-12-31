module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction
public import Hironaka.Scheme.BlowUp.Transform.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_setup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.centre_comap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_action
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Pullbacks
import StacksFrontier.AlgebraicGeometry.FormalScheme.FormalSpectrumFpqcSheaf
import StacksFrontier.AlgebraicGeometry.Morphisms.Affine.BaseChange
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import StacksFrontier.AlgebraicGeometry.Morphisms.EtaleNeighbourhood.AffineBaseChange
import StacksFrontier.AlgebraicGeometry.Smooth.LiftTorsor
import StacksFrontier.AlgebraicGeometry.Smooth.CotangentRestrictNatural
import Oka.RingTheory.MvPolynomial.HomogeneousLocalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.chart_kernel

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory MvPolynomial
open scoped AlgebraicGeometry MonObj TensorProduct
open _root_.AlgebraicGeometry

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Cn[" X "," I "]" => masterBlowupCentre X I
local notation "slice[" X "," e "]" =>
  CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ e)
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "π₂" => pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))
set_option hygiene false in
local notation "D0" => π₂ ⁻¹ᵁ Proj.basicOpen 𝒜 (MvPolynomial.X (0 : Fin 2))
local notation "V[" XX "," AA "]" => pullback ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom)
local notation "inclV[" XX "," AA "]" => (pullback.lift
  (pullback.fst ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom) ≫ (AA).1.ι)
  (pullback.snd ((AA).1.ι ≫ (XX).hom) ((D0).ι ≫ (PL).hom) ≫ (D0).ι)
  (by simp only [Category.assoc, pullback.condition]; exact (Category.assoc _ _ _).symm) :
  V[XX,AA] ⟶ (XX ⊗ PL).left)
local notation "UA[" XX "," AA "]" =>
  (pullback.fst (XX).hom (PL).hom) ⁻¹ᵁ (AA).1 ⊓ (pullback.snd (XX).hom (PL).hom) ⁻¹ᵁ D0

theorem slicePreimageUA (X : Over S) (A : X.left.affineOpens) :
    (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left ⁻¹ᵁ UA[X,A] = A.1 := by
  obtain ⟨h1, h2⟩ := sliceEndpointFstSnd X (0 : Fin 2)
  have e1 : (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left ⁻¹ᵁ
      ((pullback.fst X.hom (PL).hom) ⁻¹ᵁ A.1) = A.1 := by
    refine (Scheme.Hom.comp_preimage _ _ _).symm.trans ?_
    exact (congrArg (fun f : X.left ⟶ X.left => f ⁻¹ᵁ A.1) h1).trans (by simp)
  have e2 : (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left ⁻¹ᵁ
      ((pullback.snd X.hom (PL).hom) ⁻¹ᵁ D0) = ⊤ := by
    refine (Scheme.Hom.comp_preimage _ _ _).symm.trans ?_
    refine (congrArg (fun f : X.left ⟶ (PL).left => f ⁻¹ᵁ D0) h2).trans ?_
    exact top_le_iff.mp (fun x _ => plChartEndpointZeroPreimage (Set.mem_univ (X.hom x)))
  rw [Scheme.Hom.preimage_inf]
  exact (congrArg₂ (· ⊓ ·) e1 e2).trans (inf_top_eq _)

theorem slice_appLE_fst (X : Over S) (A : X.left.affineOpens) (a : Γ(X.left, A.1)) :
    (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.appLE UA[X,A] A.1
        (slicePreimageUA X A).ge
      ((pullback.fst X.hom (PL).hom).appLE A.1 UA[X,A] inf_le_left a) = a := by
  have h := Scheme.Hom.appLE_comp_appLE
    (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left
    (pullback.fst X.hom (PL).hom) A.1 UA[X,A] A.1 inf_le_left (slicePreimageUA X A).ge
  have hid : ∀ (f : X.left ⟶ X.left) (_ : f = 𝟙 _) (e : A.1 ≤ f ⁻¹ᵁ A.1),
      f.appLE A.1 A.1 e = 𝟙 _ := by
    rintro _ rfl e
    ext x
    simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      Scheme.Hom.id_app, CommRingCat.hom_id, RingHom.id_apply]
    have hmapid : X.left.presheaf.map (homOfLE e).op = 𝟙 Γ(X.left, 𝟙 X.left ⁻¹ᵁ A.1) := by
      rw [show (homOfLE e).op = 𝟙 (Opposite.op (𝟙 X.left ⁻¹ᵁ A.1)) from Subsingleton.elim _ _]
      exact CategoryTheory.Functor.map_id _ _
    rw [hmapid]
    rfl
  rw [hid _ (sliceEndpointFstSnd X (0 : Fin 2)).1] at h
  exact congrArg (fun φ => φ.hom a) h

theorem endpoint_appLE_s0 :
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left.appLE D0 ⊤
      plChartEndpointZeroPreimage plChartS0 = 0 := by
  have eD : (⊤ : (D0).toScheme.Opens) ≤ (D0).ι ⁻¹ᵁ D0 := by
    intro x _
    rw [Scheme.Hom.mem_preimage]
    have hyr : (D0).ι x ∈ Set.range (D0).ι := ⟨x, rfl⟩
    rwa [Scheme.Opens.range_ι] at hyr
  have hcast : ∀ (U : (PL).left.Opens) (h : U = D0) (e : (⊤ : (D0).toScheme.Opens) ≤ (D0).ι ⁻¹ᵁ U)
      (w : Γ((PL).left, D0)),
      (D0).ι.appLE U ⊤ e ((eqToHom (congrArg (fun U => Γ((PL).left, U)) h.symm)).hom w) =
        (D0).ι.appLE D0 ⊤ eD w := by
    rintro U rfl e w
    rfl
  have hres : (D0).ι.appLE D0 ⊤ eD plChartS0 =
      plChartD0Iso.hom.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of
        (ℂ ⊗[ℤ] HomogeneousLocalization.Away 𝒜 (MvPolynomial.X (0 : Fin 2))))).inv.hom
        (1 ⊗ₜ[ℤ] plChartTA)) := by
    rw [← plChartRestrictPsi_apply, ← plChartPsiAlgEquiv_apply, plChartPsiAlgEquiv_s0]
    exact (hcast _ plChartImageTop (Scheme.Hom.preimage_image_eq (D0).ι ⊤).ge plChartS0).symm.trans
      (RingHom.congr_fun (congrArg CommRingCat.Hom.hom ((D0).ι.appIso_hom' ⊤)) _).symm
  have h := Scheme.Hom.appLE_comp_appLE plChartEndpoint (D0).ι D0 ⊤ ⊤ eD le_top
  have h' := congrArg (fun φ => φ.hom plChartS0) h
  simp only [plChartEndpointIota, CommRingCat.hom_comp, RingHom.comp_apply,
    Stacks.Smooth.appLE_top_top] at h'
  refine h'.symm.trans ?_
  exact (congrArg _ hres).trans plChartEndpoint_appTop_s0

theorem slice_appLE_snd_s0 (X : Over S) (A : X.left.affineOpens) :
    (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.appLE UA[X,A] A.1
        (slicePreimageUA X A).ge
      ((pullback.snd X.hom (PL).hom).appLE D0 UA[X,A] inf_le_right plChartS0) = 0 := by
  have h := Scheme.Hom.appLE_comp_appLE
    (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left
    (pullback.snd X.hom (PL).hom) D0 UA[X,A] A.1 inf_le_right (slicePreimageUA X A).ge
  have h2 := Scheme.Hom.appLE_comp_appLE X.hom
    (scalingActionEndpoint (B := S) (0 : Fin 2)).left D0 ⊤ A.1 plChartEndpointZeroPreimage le_top
  have hcongr : ∀ (f g : X.left ⟶ (PL).left) (_ : f = g) (e : A.1 ≤ f ⁻¹ᵁ D0)
      (e' : A.1 ≤ g ⁻¹ᵁ D0), f.appLE D0 A.1 e = g.appLE D0 A.1 e' := by
    rintro f _ rfl e e'
    rfl
  have h3 := h.trans ((hcongr _ _ (sliceEndpointFstSnd X (0 : Fin 2)).2 _ _).trans h2.symm)
  refine (congrArg (fun φ => φ.hom plChartS0) h3).trans ?_
  exact (congrArg (X.hom.appLE ⊤ A.1 le_top).hom endpoint_appLE_s0).trans (map_zero _)

theorem sliceKer_ideal_map (X : Over S) (A : X.left.affineOpens) (hD0 : IsAffineOpen D0) :
    ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.ker.ideal
      ⟨UA[X,A], prodChartUIsAffineOpen X A⟩).map (prodChartRingIso X A).toRingHom =
      Ideal.span {(1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0} := by
  haveI : IsSeparated (PL).hom :=
    inferInstanceAs (IsSeparated (ProjectiveSpace.toBase (Fin 2) S))
  haveI : IsSeparated (pullback.fst X.hom (PL).hom) := inferInstance
  haveI : IsClosedImmersion (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ (sliceEndpointFstSnd X (0 : Fin 2)).1
  let E := ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.appLE UA[X,A] A.1
    (slicePreimageUA X A).ge).hom.comp (prodChartRingIso X A).symm.toRingHom
  have hE : RingHom.ker E = Ideal.span {(1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] plChartS0} := by
    refine ker_eq_span_s0 X A E (fun a => ?_) ?_
    · have h := slice_appLE_fst X A a
      rw [← prodChartRingIso_fstpull X A a]
      simpa [E] using h
    · have h := slice_appLE_snd_s0 X A
      rw [← prodChartRingIso_sndpull X A hD0 plChartS0]
      simpa [E] using h
  rw [← hE, Scheme.Hom.ker_apply]
  have hk : RingHom.ker ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.app
        UA[X,A]).hom =
      RingHom.ker ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.appLE UA[X,A] A.1
        (slicePreimageUA X A).ge).hom := by
    have aux : ∀ (W : X.left.Opens)
        (e : (slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left ⁻¹ᵁ UA[X,A] = W),
        RingHom.ker ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.app
          UA[X,A]).hom =
        RingHom.ker ((slice[X, scalingActionEndpoint (B := S) (0 : Fin 2)]).left.appLE
          UA[X,A] W e.ge).hom := by
      rintro _ rfl
      rw [Scheme.Hom.appLE_eq_app]
    exact aux _ (slicePreimageUA X A)
  refine (congrArg (Ideal.map (prodChartRingIso X A).toRingHom) hk).trans ?_
  ext t
  constructor
  · intro ht
    obtain ⟨y, hy, rfl⟩ := (Ideal.mem_map_iff_of_surjective _
      (prodChartRingIso X A).surjective).mp ht
    rw [RingHom.mem_ker] at hy ⊢
    simpa [E] using hy
  · intro ht
    refine (Ideal.mem_map_iff_of_surjective _ (prodChartRingIso X A).surjective).mpr
      ⟨(prodChartRingIso X A).symm t, ?_, by simp⟩
    rw [RingHom.mem_ker] at ht ⊢
    simpa [E] using ht

end HodgeAtoms
