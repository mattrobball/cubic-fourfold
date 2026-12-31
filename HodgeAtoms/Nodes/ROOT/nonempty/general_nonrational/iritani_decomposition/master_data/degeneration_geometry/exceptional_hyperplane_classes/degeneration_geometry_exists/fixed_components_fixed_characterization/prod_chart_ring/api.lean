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
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.prod_chart_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.fixed_components_fixed_characterization.pl_chart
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

theorem isoSpec_hom_appTop_apply {Y : Scheme.{0}} {U : Y.Opens} (hU : IsAffineOpen U)
    (eU : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U) (a : Γ(Y, U)) :
    (hU.isoSpec.hom).appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of Γ(Y, U))).inv.hom a) =
      (U.ι).appLE U ⊤ eU a := by
  have hiso2 : hU.isoSpec.hom = U.toSpecΓ := IsAffineOpen.isoSpec_hom hU
  rw [hiso2, Scheme.Opens.toSpecΓ_appTop]
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  have hid : ∀ e : U ≤ (𝟙 Y) ⁻¹ᵁ U,
      Scheme.Hom.appLE (𝟙 Y) U U e = 𝟙 Γ(Y, U) := by
    intro e
    ext x
    simp only [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply,
      Scheme.Hom.id_app, CommRingCat.hom_id, RingHom.id_apply]
    have hmapid : Y.presheaf.map (homOfLE e).op =
        𝟙 Γ(Y, 𝟙 Y ⁻¹ᵁ U) := by
      rw [show (homOfLE e).op = 𝟙 (Opposite.op (𝟙 Y ⁻¹ᵁ U)) from
        Subsingleton.elim _ _]
      exact CategoryTheory.Functor.map_id _ _
    rw [hmapid]
    rfl
  have htop : (U.topIso).inv = (U.ι).appLE U ⊤ eU := by
    have hle : U ≤ (𝟙 Y) ⁻¹ᵁ U := by simp
    have hle2 : (⊤ : (U.toScheme).Opens) ≤ (U.ι ≫ 𝟙 Y) ⁻¹ᵁ U := by
      simpa using eU
    have h := Stacks.Smooth.appLE_comp_topIso_inv (𝟙 Y) U hle hle2
    rw [hid] at h
    simp only [Category.id_comp, Category.comp_id] at h
    exact h
  rw [htop]
  congr 1
  change (Scheme.ΓSpecIso Γ(Y, U)).hom.hom
    ((Scheme.ΓSpecIso Γ(Y, U)).inv.hom a) = a
  have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Iso.inv_hom_id (Scheme.ΓSpecIso Γ(Y, U)))) a
  simpa only [CommRingCat.hom_comp, CommRingCat.hom_id, RingHom.comp_apply,
    RingHom.id_apply] using h2

theorem prodChartRingIso_apply (X : Over S) (A : X.left.affineOpens)
    (eUA : (⊤ : (UA[X,A]).toScheme.Opens) ≤ (UA[X,A]).ι ⁻¹ᵁ UA[X,A]) :
    ∀ w : Γ((X ⊗ PL).left, UA[X,A]),
      prodChartRingIso X A w = (Scheme.ΓSpecIso (CommRingCat.of
        (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)))).hom.hom
        ((prodChartViso X A).inv.appTop
          (((Classical.choose (prodChartIsoExists X A)).hom).appTop
            (((UA[X,A]).ι).appLE UA[X,A] ⊤ eUA w))) := by
  have hUAeq : UA[X,A] = (UA[X,A]).ι ''ᵁ ⊤ := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Opens.opensRange_ι]
  have hΓ : ∀ {U V : ((X ⊗ PL).left).Opens} (h : U = V) (w : Γ((X ⊗ PL).left, U)),
      ((X ⊗ PL).left).presheaf.map (eqToHom h.symm).op w =
        (eqToHom (congrArg (fun U => Γ((X ⊗ PL).left, U)) h)).hom w := by
    intro U V h w
    cases h
    simp
  have hmap : ∀ w : Γ((X ⊗ PL).left, UA[X,A]),
      ((UA[X,A]).ι).appLE ((UA[X,A]).ι ''ᵁ ⊤) ⊤
          (Scheme.Hom.preimage_image_eq (UA[X,A]).ι ⊤).ge
          ((eqToIso (congrArg (fun U => Γ((X ⊗ PL).left, U)) hUAeq)).hom w) =
        ((UA[X,A]).ι).appLE UA[X,A] ⊤ eUA w := by
    intro w
    have heq : (eqToIso (congrArg (fun U => Γ((X ⊗ PL).left, U)) hUAeq)).hom w =
        ((X ⊗ PL).left).presheaf.map (eqToHom hUAeq.symm).op w := (hΓ hUAeq w).symm
    rw [heq]
    have h := congrArg (fun φ : Γ((X ⊗ PL).left, UA[X,A]) ⟶
        Γ((UA[X,A]).toScheme, ⊤) => φ w)
      (Scheme.Hom.map_appLE' (UA[X,A]).ι eUA hUAeq.symm)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    exact h
  intro w
  change (((eqToIso _) ≪≫ (UA[X,A]).ι.appIso ⊤ ≪≫
    Scheme.Γ.mapIso (Classical.choose (prodChartIsoExists X A)).op ≪≫
    (Scheme.Γ.mapIso (prodChartViso X A).op).symm ≪≫
    (Scheme.ΓSpecIso (CommRingCat.of (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0))))).hom.hom) w = _
  simp only [Iso.trans_hom, CommRingCat.hom_comp, RingHom.comp_apply,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, Scheme.Γ_map, Iso.op_hom, Iso.op_inv,
    Opposite.unop_op, Quiver.Hom.unop_op, Scheme.Hom.appIso_hom']
  rw [hmap]
  have hmor : (Scheme.Γ.mapIso (Classical.choose (prodChartIsoExists X A)).op ≪≫
      (Scheme.Γ.mapIso (prodChartViso X A).op).symm ≪≫
      Scheme.ΓSpecIso (CommRingCat.of
        (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)))).hom =
    (Classical.choose (prodChartIsoExists X A)).hom.appTop ≫
      (prodChartViso X A).inv.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of
        (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)))).hom := by
    rw [Iso.trans_hom]
    congr 1
  have h2 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom hmor)
    (((UA[X,A]).ι).appLE UA[X,A] ⊤ eUA w)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  exact h2

theorem prodChartRingIso_sndpull (X : Over S) (A : X.left.affineOpens)
    (hD0 : IsAffineOpen D0) (d : Γ((PL).left, D0)) :
    prodChartRingIso X A
        ((pullback.snd X.hom (PL).hom).appLE D0 UA[X,A] inf_le_right d) =
      (1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] d := by
  have eUA : (⊤ : (UA[X,A]).toScheme.Opens) ≤ (UA[X,A]).ι ⁻¹ᵁ UA[X,A] := by
    intro x _
    rw [Scheme.Hom.mem_preimage]
    have hyr : (UA[X,A]).ι x ∈ Set.range (UA[X,A]).ι := ⟨x, rfl⟩
    rwa [Scheme.Opens.range_ι] at hyr
  have eD : (⊤ : (D0).toScheme.Opens) ≤ (D0).ι ⁻¹ᵁ D0 := by
    intro x _
    rw [Scheme.Hom.mem_preimage]
    have hyr : (D0).ι x ∈ Set.range (D0).ι := ⟨x, rfl⟩
    rwa [Scheme.Opens.range_ι] at hyr
  have hinclSnd : ((Classical.choose (prodChartIsoExists X A)).hom ≫ (UA[X,A]).ι) ≫
      pullback.snd X.hom (PL).hom =
      pullback.snd ((A).1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom) ≫ (D0).ι := by
    rw [Classical.choose_spec (prodChartIsoExists X A), pullback.lift_snd]
    rfl
  have happ : ((Classical.choose (prodChartIsoExists X A)).hom).appTop
        (((UA[X,A]).ι).appLE UA[X,A] ⊤ eUA
          ((pullback.snd X.hom (PL).hom).appLE D0 UA[X,A] inf_le_right d)) =
      (pullback.snd ((A).1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom)).appTop
        ((D0).ι.appLE D0 ⊤ eD d) := by
    have h0 := Scheme.Hom.appLE_comp_appLE (UA[X,A]).ι (pullback.snd X.hom (PL).hom)
      D0 UA[X,A] ⊤ inf_le_right eUA
    have h1 := Scheme.Hom.appLE_comp_appLE (Classical.choose (prodChartIsoExists X A)).hom
      ((UA[X,A]).ι ≫ pullback.snd X.hom (PL).hom) D0 ⊤ ⊤ (eUA.trans (fun _ h => h.2)) le_top
    have h2 := Scheme.Hom.appLE_comp_appLE
      (pullback.snd ((A).1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom)) (D0).ι D0 ⊤ ⊤ eD le_top
    have hc : ∀ (f g : V[X,A] ⟶ (PL).left) (_ : f = g) (e : ⊤ ≤ f ⁻¹ᵁ D0) (e' : ⊤ ≤ g ⁻¹ᵁ D0),
        f.appLE D0 ⊤ e = g.appLE D0 ⊤ e' := by
      rintro f _ rfl e e'
      rfl
    have H := ((congrArg (· ≫ (Classical.choose (prodChartIsoExists X A)).hom.appLE ⊤ ⊤ le_top)
      h0).trans (h1.trans (hc _ _ ((Category.assoc _ _ _).symm.trans hinclSnd) _ _))).trans h2.symm
    have h := congrArg (fun φ : Γ((PL).left, D0) ⟶ Γ(V[X,A], ⊤) => φ.hom d) H
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, Stacks.Smooth.appLE_top_top] at h
    exact h
  rw [prodChartRingIso_apply X A eUA, happ]
  have hnat : ∀ {R1 S1 : Type} [CommRing R1] [CommRing S1] (φ : R1 →+* S1) (r : R1),
      (Spec.map (CommRingCat.ofHom φ)).appTop.hom
          ((Scheme.ΓSpecIso (CommRingCat.of R1)).inv.hom r) =
        (Scheme.ΓSpecIso (CommRingCat.of S1)).inv.hom (φ r) := by
    intro R1 S1 _ _ φ r
    have h := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))) r
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    exact h.symm
  have hσ : (prodChartViso X A).hom.appTop.hom
        ((Scheme.ΓSpecIso _).inv.hom ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] d)) =
      (pullback.snd ((A).1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom)).appTop
        ((D0).ι.appLE D0 ⊤ eD d) := by
    have h := congrArg (fun φ : V[X,A] ⟶ Spec (CommRingCat.of Γ((PL).left, D0)) =>
      φ.appTop ((Scheme.ΓSpecIso (CommRingCat.of Γ((PL).left, D0))).inv.hom d))
      (prodChartViso_hom_snd_spec X A hD0)
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at h
    rw [hnat] at h
    exact h.trans ((congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso
      (CommRingCat.of Γ((PL).left, D0))).inv.hom d))
      (Scheme.Hom.comp_appTop (pullback.snd ((A).1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom))
        hD0.isoSpec.hom)).trans
      (congrArg (pullback.snd ((A).1.ι ≫ X.hom) ((D0).ι ≫ (PL).hom)).appTop.hom
        (isoSpec_hom_appTop_apply hD0 eD d)))
  rw [← hσ]
  have hinv : (prodChartViso X A).inv.appTop
        ((prodChartViso X A).hom.appTop
          ((Scheme.ΓSpecIso _).inv.hom ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] d))) =
      (Scheme.ΓSpecIso _).inv.hom ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] d) := by
    have h2 : ((prodChartViso X A).inv ≫ (prodChartViso X A).hom).appTop
        ((Scheme.ΓSpecIso _).inv.hom ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] d)) =
        (Scheme.ΓSpecIso _).inv.hom ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] d) := by
      rw [Iso.inv_hom_id]
      simp
    rw [Scheme.Hom.comp_appTop] at h2
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
    exact h2
  rw [hinv]
  have h3 := RingHom.congr_fun (congrArg CommRingCat.Hom.hom
    (Iso.inv_hom_id (Scheme.ΓSpecIso (CommRingCat.of
      (Γ(X.left, A.1) ⊗[ℂ] Γ((PL).left, D0)))))) ((1 : Γ(X.left, A.1)) ⊗ₜ[ℂ] d)
  simpa [CommRingCat.hom_comp, RingHom.comp_apply] using h3

set_option backward.isDefEq.respectTransparency false in
/-- Restricting sections from `D0` to the open subscheme agrees with
`prodChartRestrictD0`. -/
theorem appLE_D0_eq_prodChartRestrictD0
    (e : (⊤ : (D0).toScheme.Opens) ≤ (D0).ι ⁻¹ᵁ (D0 : (PL).left.Opens)) :
    ((D0).ι).appLE D0 ⊤ e = prodChartRestrictD0.hom := by
  have hR : prodChartRestrictD0.hom =
      (eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)).hom ≫
        ((D0).ι.appIso ⊤).hom := by
    unfold prodChartRestrictD0
    rfl
  rw [hR, Scheme.Hom.appIso_hom']
  have hcast :
      (PL).left.presheaf.map (eqToHom plChartImageTop).op =
        (eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)).hom := by
    rw [CategoryTheory.eqToHom_op, CategoryTheory.eqToHom_map]
    simp [eqToIso]
  rw [← hcast]
  have hmap := Scheme.Hom.map_appLE' ((D0).ι)
    (U := (D0 : (PL).left.Opens)) (U' := (D0).ι ''ᵁ ⊤) (V := (⊤ : (D0).toScheme.Opens))
    e plChartImageTop
  exact hmap.symm
/-- Unfolding of `prodChartRestrictD0` into the change of opens and restriction
isomorphism. -/
theorem prodChartRestrictD0_hom_eq :
    prodChartRestrictD0.hom =
      (eqToIso (congrArg (fun U => Γ((PL).left, U)) plChartImageTop.symm)).hom ≫
        ((D0).ι.appIso ⊤).hom := by
  unfold prodChartRestrictD0
  rfl

end HodgeAtoms
