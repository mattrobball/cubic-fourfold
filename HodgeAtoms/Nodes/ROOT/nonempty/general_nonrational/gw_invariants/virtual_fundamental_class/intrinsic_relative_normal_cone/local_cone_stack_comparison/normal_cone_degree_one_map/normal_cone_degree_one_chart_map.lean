module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal.ambient_gluing

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.AlgebraicGeometry.RelativeSpec.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open MonoidalCategory HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.normal_cone_from_graded_ideal
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Transparent abbreviation for the glued relative spectrum of the associated graded
ideals of `i`: a pure renaming, used so that the chart lemmas below can name it. -/
private abbrev coneGluingData {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] :=
  Scheme.AffineZariskiSite.relativeGluingData (gradedStructureMap_coequifibered i.ker)

private instance coneCoverIsOpenImmersion {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) : IsOpenImmersion ((coneGluingData i).cover.f ⟨W.1, W.2⟩) :=
  Scheme.AffineZariskiSite.isOpenImmersion_relativeGluingData_cover_f _ _

private theorem conePreimageEq {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) :
    (coneGluingData i).toBase ⁻¹ᵁ W.1 =
      ((coneGluingData i).cover.f ⟨W.1, W.2⟩).opensRange :=
  Scheme.AffineZariskiSite.relativeGluingData_toBase_preimage _ _

/-- The degree-one section on the affine chart over `W`: the class of `t` in degree one
of the associated graded ring. -/
private def coneChartSec {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) (t : Γ(i.ker.sheaf, W.1)) :
    Γ((coneGluingData i).cover.X ⟨W.1, W.2⟩, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of ((i.ker.ideal W).AssociatedGraded))).inv
    (Ideal.AssociatedGraded.mk (i.ker.ideal W) 1
      ⟨Scheme.Modules.Hom.app i.ker.sheafι W.1 t, by
        have hmem := i.ker.sheafι_app_mem W.1 t
        rw [i.ker.sections_eq_ideal W] at hmem
        rwa [pow_one]⟩)

private theorem coneChartSec_eq {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) (t : Γ(i.ker.sheaf, W.1)) :
    coneChartSec i W t =
      (Scheme.ΓSpecIso (CommRingCat.of ((i.ker.ideal W).AssociatedGraded))).inv
        (Ideal.AssociatedGraded.mk (i.ker.ideal W) 1
          ⟨Scheme.Modules.Hom.app i.ker.sheafι W.1 t, by
            have hmem := i.ker.sheafι_app_mem W.1 t
            rw [i.ker.sections_eq_ideal W] at hmem
            rwa [pow_one]⟩) := rfl

/-- The degree-one section transported to the preimage of `W` in the glued scheme along
the chart open immersion. -/
private def coneLocalSec {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) (t : Γ(i.ker.sheaf, W.1)) :
    Γ((coneGluingData i).glued, (coneGluingData i).toBase ⁻¹ᵁ W.1) :=
  (coneGluingData i).glued.presheaf.map
    (eqToHom ((conePreimageEq i W).trans (Scheme.Hom.image_top_eq_opensRange _).symm)).op
    ((((coneGluingData i).cover.f ⟨W.1, W.2⟩).appIso ⊤).inv (coneChartSec i W t))

private theorem coneLocalSec_eq {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) (t : Γ(i.ker.sheaf, W.1)) :
    coneLocalSec i W t = (coneGluingData i).glued.presheaf.map
      (eqToHom ((conePreimageEq i W).trans (Scheme.Hom.image_top_eq_opensRange _).symm)).op
      ((((coneGluingData i).cover.f ⟨W.1, W.2⟩).appIso ⊤).inv (coneChartSec i W t)) := rfl

private theorem conePreimageTop {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) :
    ((coneGluingData i).cover.f ⟨W.1, W.2⟩) ⁻¹ᵁ ((coneGluingData i).toBase ⁻¹ᵁ W.1) = ⊤ := by
  rw [conePreimageEq]
  exact Scheme.Hom.preimage_opensRange _

/-- The local section has the required chart value. -/
private theorem coneLocalSec_chart {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) (t : Γ(i.ker.sheaf, W.1))
    (h : ((coneGluingData i).cover.f ⟨W.1, W.2⟩) ⁻¹ᵁ
      ((coneGluingData i).toBase ⁻¹ᵁ W.1) = ⊤) :
    ((coneGluingData i).cover.X ⟨W.1, W.2⟩).presheaf.map (eqToHom h.symm).op
      (((coneGluingData i).cover.f ⟨W.1, W.2⟩).app
        ((coneGluingData i).toBase ⁻¹ᵁ W.1) (coneLocalSec i W t)) =
      coneChartSec i W t := by
  rw [coneLocalSec_eq]
  simp
  rw [← Functor.map_comp_apply]
  have happ := ConcreteCategory.congr_hom
    (Scheme.Hom.appIso_inv_app_presheafMap ((coneGluingData i).cover.f ⟨W.1, W.2⟩) ⊤)
    (coneChartSec i W t)
  simp only [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at happ
  convert happ using 2

private theorem coneChartSec_add {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) (t₁ t₂ : Γ(i.ker.sheaf, W.1)) :
    coneChartSec i W (t₁ + t₂) = coneChartSec i W t₁ + coneChartSec i W t₂ := by
  simp only [coneChartSec_eq]
  show ((Scheme.ΓSpecIso (CommRingCat.of ((i.ker.ideal W).AssociatedGraded))).inv.hom)
      (Ideal.AssociatedGraded.mk (i.ker.ideal W) 1 _) =
    ((Scheme.ΓSpecIso (CommRingCat.of ((i.ker.ideal W).AssociatedGraded))).inv.hom)
      (Ideal.AssociatedGraded.mk (i.ker.ideal W) 1 _) +
    ((Scheme.ΓSpecIso (CommRingCat.of ((i.ker.ideal W).AssociatedGraded))).inv.hom)
      (Ideal.AssociatedGraded.mk (i.ker.ideal W) 1 _)
  rw [← map_add, ← map_add]
  congr 2
  apply Subtype.ext
  simp only [AddMemClass.coe_add, map_add]
  exact rfl

private theorem coneChartSec_zero {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) : coneChartSec i W (0 : Γ(i.ker.sheaf, W.1)) = 0 := by
  have h := coneChartSec_add i W (0 : Γ(i.ker.sheaf, W.1)) 0
  rw [add_zero] at h
  have h2 : coneChartSec i W 0 + coneChartSec i W 0 = coneChartSec i W 0 + 0 := by
    rw [← h, add_zero]
  exact add_left_cancel h2

private theorem coneChartSec_smul {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) (r : Γ(P, W.1)) (t : Γ(i.ker.sheaf, W.1)) :
    coneChartSec i W (r • t) =
      (Scheme.ΓSpecIso (CommRingCat.of ((i.ker.ideal W).AssociatedGraded))).inv
        (algebraMap Γ(P, W.1) ((i.ker.ideal W).AssociatedGraded) r *
          Ideal.AssociatedGraded.mk (i.ker.ideal W) 1
            ⟨Scheme.Modules.Hom.app i.ker.sheafι W.1 t, by
              have hmem := i.ker.sheafι_app_mem W.1 t
              rw [i.ker.sections_eq_ideal W] at hmem
              rwa [pow_one]⟩) := by
  simp only [coneChartSec_eq]
  congr 1
  rw [← Algebra.smul_def, ← map_smul]
  congr 1
  apply Subtype.ext
  simp only [Submodule.coe_smul]
  exact Scheme.Modules.Hom.app_smul _ _ _

/-- Transporting a section over the preimage of `W` to the chart is injective. -/
private theorem coneChartInj {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens)
    (h : ((coneGluingData i).cover.f ⟨W.1, W.2⟩) ⁻¹ᵁ
      ((coneGluingData i).toBase ⁻¹ᵁ W.1) = ⊤) :
    Function.Injective (fun s : Γ((coneGluingData i).glued,
        (coneGluingData i).toBase ⁻¹ᵁ W.1) =>
      ((coneGluingData i).cover.X ⟨W.1, W.2⟩).presheaf.map (eqToHom h.symm).op
        (((coneGluingData i).cover.f ⟨W.1, W.2⟩).app
          ((coneGluingData i).toBase ⁻¹ᵁ W.1) s)) := by
  haveI : IsIso (((coneGluingData i).cover.f ⟨W.1, W.2⟩).app
      ((coneGluingData i).toBase ⁻¹ᵁ W.1)) :=
    ((coneGluingData i).cover.f ⟨W.1, W.2⟩).isIso_app _ (conePreimageEq i W).le
  haveI : IsIso (((coneGluingData i).cover.X ⟨W.1, W.2⟩).presheaf.map
      (eqToHom h.symm).op) :=
    Functor.map_isIso _ _
  exact (ConcreteCategory.bijective_of_isIso _).1.comp
    (ConcreteCategory.bijective_of_isIso _).1

private theorem coneLocalSec_add {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) (t₁ t₂ : Γ(i.ker.sheaf, W.1)) :
    coneLocalSec i W (t₁ + t₂) = coneLocalSec i W t₁ + coneLocalSec i W t₂ := by
  apply coneChartInj i W (conePreimageTop i W)
  dsimp only
  rw [coneLocalSec_chart i W _ (conePreimageTop i W), map_add, map_add,
    coneLocalSec_chart i W t₁ (conePreimageTop i W),
    coneLocalSec_chart i W t₂ (conePreimageTop i W), coneChartSec_add]

private theorem coneLocalSec_zero {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) : coneLocalSec i W (0 : Γ(i.ker.sheaf, W.1)) = 0 := by
  apply coneChartInj i W (conePreimageTop i W)
  dsimp only
  rw [coneLocalSec_chart i W _ (conePreimageTop i W), map_zero, map_zero, coneChartSec_zero]

/-- The pullback of a base section to the chart is the degree-zero class. -/
private theorem coneπChart {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) (r : Γ(P, W.1)) :
    ((coneGluingData i).cover.X ⟨W.1, W.2⟩).presheaf.map
        (eqToHom (conePreimageTop i W).symm).op
      (((coneGluingData i).cover.f ⟨W.1, W.2⟩).app
        ((coneGluingData i).toBase ⁻¹ᵁ W.1) ((coneGluingData i).toBase.app W.1 r)) =
      (Scheme.ΓSpecIso (CommRingCat.of ((i.ker.ideal W).AssociatedGraded))).inv
        (algebraMap Γ(P, W.1) ((i.ker.ideal W).AssociatedGraded) r) := by
  have hcomp : (coneGluingData i).cover.f ⟨W.1, W.2⟩ ≫ (coneGluingData i).toBase =
      Spec.map (CommRingCat.ofHom
        (algebraMap Γ(P, W.1) ((i.ker.ideal W).AssociatedGraded))) ≫
        (⟨W.1, W.2⟩ : P.AffineZariskiSite).property.fromSpec :=
    Scheme.AffineZariskiSite.relativeGluingData_cover_f_toBase _ _
  have e1 : ((coneGluingData i).cover.X ⟨W.1, W.2⟩).presheaf.map
        (eqToHom (conePreimageTop i W).symm).op
      (((coneGluingData i).cover.f ⟨W.1, W.2⟩).app
        ((coneGluingData i).toBase ⁻¹ᵁ W.1) ((coneGluingData i).toBase.app W.1 r)) =
      (((coneGluingData i).cover.f ⟨W.1, W.2⟩ ≫ (coneGluingData i).toBase).appLE
        W.1 ⊤ (conePreimageTop i W).ge) r := by
    simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [Subsingleton.elim ((eqToHom (conePreimageTop i W).symm).op)
      ((homOfLE (conePreimageTop i W).ge).op)]
    rfl
  rw [e1]
  have hnat := ConcreteCategory.congr_hom
    (@Scheme.Hom.appLE_ΓSpecIso_hom_naturality Γ(P, W.1)
      (CommRingCat.of ((i.ker.ideal W).AssociatedGraded)) P
      (⟨W.1, W.2⟩ : P.AffineZariskiSite).property.fromSpec
      (Spec.map (CommRingCat.ofHom
          (algebraMap Γ(P, W.1) ((i.ker.ideal W).AssociatedGraded))) ≫
        (⟨W.1, W.2⟩ : P.AffineZariskiSite).property.fromSpec)
      (CommRingCat.ofHom (algebraMap Γ(P, W.1) ((i.ker.ideal W).AssociatedGraded))) rfl
      W.1 ((⟨W.1, W.2⟩ : P.AffineZariskiSite).property.fromSpec_preimage_self).ge
      (by simp [AlgebraicGeometry.IsAffineOpen.fromSpec_preimage_self])) r
  simp only [ConcreteCategory.comp_apply] at hnat
  have hfrom : (Scheme.ΓSpecIso Γ(P, W.1)).hom
      (((⟨W.1, W.2⟩ : P.AffineZariskiSite).property.fromSpec).appLE W.1 ⊤
        ((⟨W.1, W.2⟩ : P.AffineZariskiSite).property.fromSpec_preimage_self).ge r) = r := by
    simp only [Scheme.Hom.appLE, AlgebraicGeometry.IsAffineOpen.fromSpec_app_self,
      ConcreteCategory.comp_apply]
    rw [← Functor.map_comp_apply,
      Subsingleton.elim ((eqToHom (⟨W.1, W.2⟩ :
          P.AffineZariskiSite).property.fromSpec_preimage_self).op ≫
        (homOfLE ((⟨W.1, W.2⟩ : P.AffineZariskiSite).property.fromSpec_preimage_self).ge).op)
        (𝟙 _)]
    simp
  have happ : (((coneGluingData i).cover.f ⟨W.1, W.2⟩ ≫ (coneGluingData i).toBase).appLE
        W.1 ⊤ (conePreimageTop i W).ge) r =
      ((Spec.map (CommRingCat.ofHom
            (algebraMap Γ(P, W.1) ((i.ker.ideal W).AssociatedGraded))) ≫
          (⟨W.1, W.2⟩ : P.AffineZariskiSite).property.fromSpec).appLE W.1 ⊤
        (by simp [AlgebraicGeometry.IsAffineOpen.fromSpec_preimage_self])) r := by
    have key : ∀ (φ ψ : (coneGluingData i).cover.X ⟨W.1, W.2⟩ ⟶ P), φ = ψ →
        ∀ (e₁ : ⊤ ≤ φ ⁻¹ᵁ W.1) (e₂ : ⊤ ≤ ψ ⁻¹ᵁ W.1),
        φ.appLE W.1 ⊤ e₁ = ψ.appLE W.1 ⊤ e₂ := by
      intro φ ψ hφ e₁ e₂
      subst hφ
      rfl
    exact ConcreteCategory.congr_hom (key _ _ hcomp _ _) r
  rw [happ]
  apply (ConcreteCategory.bijective_of_isIso
    (Scheme.ΓSpecIso (CommRingCat.of ((i.ker.ideal W).AssociatedGraded))).hom).1
  simp only [ConcreteCategory.comp_apply, CategoryTheory.Iso.hom_inv_id,
    ConcreteCategory.id_apply]
  refine hnat.trans ?_
  rw [hfrom]
  simp

set_option backward.isDefEq.respectTransparency false in
private theorem coneLocalSec_restrict {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    {Z W : P.AffineZariskiSite} (k : Z ⟶ W) (t : Γ(i.ker.sheaf, W.val)) :
    (coneGluingData i).glued.presheaf.map
        (homOfLE ((coneGluingData i).toBase.preimage_mono
          (Scheme.AffineZariskiSite.toOpens_mono k.le))).op (coneLocalSec i W t) =
      coneLocalSec i Z (i.ker.sheaf.presheaf.map
        (homOfLE (Scheme.AffineZariskiSite.toOpens_mono k.le)).op t) := by
  apply coneChartInj i Z (conePreimageTop i Z)
  dsimp only
  have hfZ : (coneGluingData i).cover.f ⟨Z.val, Z.property⟩ =
      (coneGluingData i).functor.map k ≫ (coneGluingData i).cover.f ⟨W.val, W.property⟩ :=
    (colimit.w _ _).symm
  have htrans : (coneGluingData i).functor.map k =
      Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
        (P.presheaf.map (homOfLE (Scheme.AffineZariskiSite.toOpens_mono k.le)).op).hom
        (Ideal.map_le_iff_le_comap.1
          (le_of_eq (i.ker.map_ideal (Scheme.AffineZariskiSite.toOpens_mono k.le)))))) := rfl
  have key : ∀ (φ ψ : (coneGluingData i).cover.X ⟨Z.val, Z.property⟩ ⟶ (coneGluingData i).glued),
      φ = ψ → ∀ (eφ : φ ⁻¹ᵁ ((coneGluingData i).toBase ⁻¹ᵁ Z.val) = ⊤)
        (eψ : ψ ⁻¹ᵁ ((coneGluingData i).toBase ⁻¹ᵁ Z.val) = ⊤)
        (s : Γ((coneGluingData i).glued, (coneGluingData i).toBase ⁻¹ᵁ Z.val)),
      ((coneGluingData i).cover.X ⟨Z.val, Z.property⟩).presheaf.map (eqToHom eφ.symm).op
        (φ.app ((coneGluingData i).toBase ⁻¹ᵁ Z.val) s) =
      ((coneGluingData i).cover.X ⟨Z.val, Z.property⟩).presheaf.map (eqToHom eψ.symm).op
        (ψ.app ((coneGluingData i).toBase ⁻¹ᵁ Z.val) s) := by
    intro φ ψ hφ eφ eψ s
    subst hφ
    rfl
  have eψ : ((coneGluingData i).functor.map k ≫
        (coneGluingData i).cover.f ⟨W.val, W.property⟩) ⁻¹ᵁ
      ((coneGluingData i).toBase ⁻¹ᵁ Z.val) = ⊤ := by
    rw [← hfZ]
    exact conePreimageTop i Z
  rw [key _ _ hfZ (conePreimageTop i Z) eψ]
  simp only [Scheme.Hom.comp_app, ConcreteCategory.comp_apply]
  rw [coneLocalSec_chart i Z _ (conePreimageTop i Z)]
  have hnat : ((coneGluingData i).cover.f ⟨W.val, W.property⟩).app
        ((coneGluingData i).toBase ⁻¹ᵁ Z.val)
        ((coneGluingData i).glued.presheaf.map
          (homOfLE ((coneGluingData i).toBase.preimage_mono
            (Scheme.AffineZariskiSite.toOpens_mono k.le))).op (coneLocalSec i W t)) =
      ((coneGluingData i).cover.X ⟨W.val, W.property⟩).presheaf.map
        (homOfLE (((coneGluingData i).cover.f ⟨W.val, W.property⟩).preimage_mono
          ((coneGluingData i).toBase.preimage_mono
            (Scheme.AffineZariskiSite.toOpens_mono k.le)))).op
        (((coneGluingData i).cover.f ⟨W.val, W.property⟩).app
          ((coneGluingData i).toBase ⁻¹ᵁ W.val) (coneLocalSec i W t)) :=
    ConcreteCategory.congr_hom (Scheme.Hom.naturality _ (homOfLE _).op) _
  erw [hnat]
  have hy : ((coneGluingData i).cover.f ⟨W.val, W.property⟩).app
        ((coneGluingData i).toBase ⁻¹ᵁ W.val) (coneLocalSec i W t) =
      ((coneGluingData i).cover.X ⟨W.val, W.property⟩).presheaf.map
        (eqToHom (conePreimageTop i W)).op (coneChartSec i W t) := by
    rw [← coneLocalSec_chart i W t (conePreimageTop i W), ← Functor.map_comp_apply,
      Subsingleton.elim ((eqToHom (conePreimageTop i W).symm).op ≫
        (eqToHom (conePreimageTop i W)).op) (𝟙 _)]
    simp
  show ((coneGluingData i).functor.map k).appLE _ ⊤ _ _ = coneChartSec i Z _
  simp only [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE, ConcreteCategory.comp_apply]
  have hspec : ∀ m : (i.ker.ideal ⟨W.val, W.property⟩).AssociatedGraded,
      (Spec.map (CommRingCat.ofHom (Ideal.AssociatedGraded.map
          (P.presheaf.map (homOfLE (Scheme.AffineZariskiSite.toOpens_mono k.le)).op).hom
          (Ideal.map_le_iff_le_comap.1
            (le_of_eq (i.ker.map_ideal (Scheme.AffineZariskiSite.toOpens_mono k.le))))))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of
          ((i.ker.ideal ⟨W.val, W.property⟩).AssociatedGraded))).inv m) =
      (Scheme.ΓSpecIso (CommRingCat.of
        ((i.ker.ideal ⟨Z.val, Z.property⟩).AssociatedGraded))).inv
        (Ideal.AssociatedGraded.map
          (P.presheaf.map (homOfLE (Scheme.AffineZariskiSite.toOpens_mono k.le)).op).hom
          (Ideal.map_le_iff_le_comap.1
            (le_of_eq (i.ker.map_ideal (Scheme.AffineZariskiSite.toOpens_mono k.le)))) m) := by
    intro m
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom
        (R := (i.ker.ideal ⟨W.val, W.property⟩).AssociatedGraded)
        (S := (i.ker.ideal ⟨Z.val, Z.property⟩).AssociatedGraded)
        (Ideal.AssociatedGraded.map
          (P.presheaf.map (homOfLE (Scheme.AffineZariskiSite.toOpens_mono k.le)).op).hom
          (Ideal.map_le_iff_le_comap.1
            (le_of_eq (i.ker.map_ideal (Scheme.AffineZariskiSite.toOpens_mono k.le)))))))
      ((Scheme.ΓSpecIso (CommRingCat.of
        ((i.ker.ideal ⟨W.val, W.property⟩).AssociatedGraded))).inv m)
    apply (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso _).hom).1
    simp only [ConcreteCategory.comp_apply, CategoryTheory.Iso.inv_hom_id_apply] at hnat ⊢
    exact hnat
  have happTop : ((coneGluingData i).functor.map k).appTop (coneChartSec i W t) =
      coneChartSec i Z (i.ker.sheaf.presheaf.map
        (homOfLE (Scheme.AffineZariskiSite.toOpens_mono k.le)).op t) := by
    rw [htrans, coneChartSec_eq]
    refine (hspec _).trans ?_
    rw [Ideal.AssociatedGraded.map_mk, coneChartSec_eq]
    congr 2
    apply Subtype.ext
    exact (i.ker.sheafι_app_map (homOfLE (Scheme.AffineZariskiSite.toOpens_mono k.le)) t).symm
  rw [hy]
  simp only [← ConcreteCategory.comp_apply, Scheme.Hom.map_appLE, ConcreteCategory.comp_apply]
  exact happTop

set_option backward.isDefEq.respectTransparency false in
private theorem coneSec_existsUnique {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (Uo : P.Opens) (t : Γ(i.ker.sheaf, Uo)) :
    ∃! s : Γ((coneGluingData i).glued, (coneGluingData i).toBase ⁻¹ᵁ Uo),
      ∀ (V : P.affineOpens) (hV : V.1 ≤ Uo),
        (coneGluingData i).glued.presheaf.map
            (homOfLE ((coneGluingData i).toBase.preimage_mono hV)).op s =
          coneLocalSec i V (i.ker.sheaf.presheaf.map (homOfLE hV).op t) := by
  have hcover : (coneGluingData i).toBase ⁻¹ᵁ Uo ≤
      iSup (fun V : {V : P.affineOpens // V.1 ≤ Uo} =>
        (coneGluingData i).toBase ⁻¹ᵁ V.1.1) := by
    intro x hx
    obtain ⟨W, hWaff, hxW, hWsub⟩ :=
      exists_isAffineOpen_mem_and_subset (show (coneGluingData i).toBase x ∈ Uo from hx)
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨⟨W, hWaff⟩, by exact fun y hy => hWsub hy⟩, hxW⟩
  have hcompat : TopCat.Presheaf.IsCompatible (coneGluingData i).glued.presheaf
      (fun V : {V : P.affineOpens // V.1 ≤ Uo} => (coneGluingData i).toBase ⁻¹ᵁ V.1.1)
      (fun V => coneLocalSec i V.1 (i.ker.sheaf.presheaf.map (homOfLE V.2).op t)) := by
    intro V W'
    apply TopCat.Sheaf.eq_of_locally_eq'
      (⟨(coneGluingData i).glued.presheaf, (coneGluingData i).glued.IsSheaf⟩ :
        TopCat.Sheaf CommRingCat.{u} ((coneGluingData i).glued : TopCat))
      (fun (j : Σ Z : P.AffineZariskiSite, (Z ⟶ ⟨V.1.1, V.1.2⟩) × (Z ⟶ ⟨W'.1.1, W'.1.2⟩)) =>
        (coneGluingData i).toBase ⁻¹ᵁ j.1.val)
      ((coneGluingData i).toBase ⁻¹ᵁ V.1.1 ⊓ (coneGluingData i).toBase ⁻¹ᵁ W'.1.1)
      (fun j => homOfLE ((coneGluingData i).toBase.preimage_mono
        (le_inf (Scheme.AffineZariskiSite.toOpens_mono j.2.1.le)
          (Scheme.AffineZariskiSite.toOpens_mono j.2.2.le))))
      (by
        intro y hy
        obtain ⟨f, g, heq, hyf⟩ := exists_basicOpen_le_affine_inter V.1.2 W'.1.2
          ((coneGluingData i).toBase y) ⟨hy.1, hy.2⟩
        exact TopologicalSpace.Opens.mem_iSup.mpr
          ⟨⟨⟨P.basicOpen f, V.1.2.basicOpen f⟩,
            homOfLE (Scheme.AffineZariskiSite.basicOpen_le (⟨V.1.1, V.1.2⟩ : P.AffineZariskiSite) f),
            homOfLE ⟨g, heq.symm⟩⟩, hyf⟩)
    intro j
    have e1 : (coneGluingData i).glued.presheaf.map
          (homOfLE ((coneGluingData i).toBase.preimage_mono
            (le_inf (Scheme.AffineZariskiSite.toOpens_mono j.2.1.le)
              (Scheme.AffineZariskiSite.toOpens_mono j.2.2.le)))).op
          ((coneGluingData i).glued.presheaf.map
            (homOfLE (inf_le_left (a := (coneGluingData i).toBase ⁻¹ᵁ V.1.1)
              (b := (coneGluingData i).toBase ⁻¹ᵁ W'.1.1))).op
            (coneLocalSec i V.1 (i.ker.sheaf.presheaf.map (homOfLE V.2).op t))) =
        coneLocalSec i j.1 (i.ker.sheaf.presheaf.map
          (homOfLE (le_trans (Scheme.AffineZariskiSite.toOpens_mono j.2.1.le) V.2)).op t) := by
      calc (coneGluingData i).glued.presheaf.map
              (homOfLE ((coneGluingData i).toBase.preimage_mono
                (le_inf (Scheme.AffineZariskiSite.toOpens_mono j.2.1.le)
                  (Scheme.AffineZariskiSite.toOpens_mono j.2.2.le)))).op
              ((coneGluingData i).glued.presheaf.map
                (homOfLE (inf_le_left (a := (coneGluingData i).toBase ⁻¹ᵁ V.1.1)
                  (b := (coneGluingData i).toBase ⁻¹ᵁ W'.1.1))).op
                (coneLocalSec i V.1 (i.ker.sheaf.presheaf.map (homOfLE V.2).op t))) =
            (coneGluingData i).glued.presheaf.map
              ((homOfLE (inf_le_left (a := (coneGluingData i).toBase ⁻¹ᵁ V.1.1)
                  (b := (coneGluingData i).toBase ⁻¹ᵁ W'.1.1))).op ≫
                (homOfLE ((coneGluingData i).toBase.preimage_mono
                  (le_inf (Scheme.AffineZariskiSite.toOpens_mono j.2.1.le)
                    (Scheme.AffineZariskiSite.toOpens_mono j.2.2.le)))).op)
              (coneLocalSec i V.1 (i.ker.sheaf.presheaf.map (homOfLE V.2).op t)) :=
          (Functor.map_comp_apply ..).symm
        _ = (coneGluingData i).glued.presheaf.map
              (homOfLE ((coneGluingData i).toBase.preimage_mono
                (Scheme.AffineZariskiSite.toOpens_mono j.2.1.le))).op
              (coneLocalSec i V.1 (i.ker.sheaf.presheaf.map (homOfLE V.2).op t)) :=
          ConcreteCategory.congr_hom (congrArg (coneGluingData i).glued.presheaf.map (Subsingleton.elim _ _)) _
        _ = coneLocalSec i j.1 (i.ker.sheaf.presheaf.map
              (homOfLE (Scheme.AffineZariskiSite.toOpens_mono j.2.1.le)).op
              (i.ker.sheaf.presheaf.map (homOfLE V.2).op t)) :=
          coneLocalSec_restrict i j.2.1 _
        _ = coneLocalSec i j.1 (i.ker.sheaf.presheaf.map
              (homOfLE (le_trans (Scheme.AffineZariskiSite.toOpens_mono j.2.1.le) V.2)).op t) := by
          congr 1
          exact (Functor.map_comp_apply ..).symm.trans (ConcreteCategory.congr_hom (congrArg i.ker.sheaf.presheaf.map (Subsingleton.elim _ _)) _)
    have e2 : (coneGluingData i).glued.presheaf.map
          (homOfLE ((coneGluingData i).toBase.preimage_mono
            (le_inf (Scheme.AffineZariskiSite.toOpens_mono j.2.1.le)
              (Scheme.AffineZariskiSite.toOpens_mono j.2.2.le)))).op
          ((coneGluingData i).glued.presheaf.map
            (homOfLE (inf_le_right (a := (coneGluingData i).toBase ⁻¹ᵁ V.1.1)
              (b := (coneGluingData i).toBase ⁻¹ᵁ W'.1.1))).op
            (coneLocalSec i W'.1 (i.ker.sheaf.presheaf.map (homOfLE W'.2).op t))) =
        coneLocalSec i j.1 (i.ker.sheaf.presheaf.map
          (homOfLE (le_trans (Scheme.AffineZariskiSite.toOpens_mono j.2.2.le) W'.2)).op t) := by
      calc (coneGluingData i).glued.presheaf.map
              (homOfLE ((coneGluingData i).toBase.preimage_mono
                (le_inf (Scheme.AffineZariskiSite.toOpens_mono j.2.1.le)
                  (Scheme.AffineZariskiSite.toOpens_mono j.2.2.le)))).op
              ((coneGluingData i).glued.presheaf.map
                (homOfLE (inf_le_right (a := (coneGluingData i).toBase ⁻¹ᵁ V.1.1)
                  (b := (coneGluingData i).toBase ⁻¹ᵁ W'.1.1))).op
                (coneLocalSec i W'.1 (i.ker.sheaf.presheaf.map (homOfLE W'.2).op t))) =
            (coneGluingData i).glued.presheaf.map
              ((homOfLE (inf_le_right (a := (coneGluingData i).toBase ⁻¹ᵁ V.1.1)
                  (b := (coneGluingData i).toBase ⁻¹ᵁ W'.1.1))).op ≫
                (homOfLE ((coneGluingData i).toBase.preimage_mono
                  (le_inf (Scheme.AffineZariskiSite.toOpens_mono j.2.1.le)
                    (Scheme.AffineZariskiSite.toOpens_mono j.2.2.le)))).op)
              (coneLocalSec i W'.1 (i.ker.sheaf.presheaf.map (homOfLE W'.2).op t)) :=
          (Functor.map_comp_apply ..).symm
        _ = (coneGluingData i).glued.presheaf.map
              (homOfLE ((coneGluingData i).toBase.preimage_mono
                (Scheme.AffineZariskiSite.toOpens_mono j.2.2.le))).op
              (coneLocalSec i W'.1 (i.ker.sheaf.presheaf.map (homOfLE W'.2).op t)) :=
          ConcreteCategory.congr_hom (congrArg (coneGluingData i).glued.presheaf.map (Subsingleton.elim _ _)) _
        _ = coneLocalSec i j.1 (i.ker.sheaf.presheaf.map
              (homOfLE (Scheme.AffineZariskiSite.toOpens_mono j.2.2.le)).op
              (i.ker.sheaf.presheaf.map (homOfLE W'.2).op t)) :=
          coneLocalSec_restrict i j.2.2 _
        _ = coneLocalSec i j.1 (i.ker.sheaf.presheaf.map
              (homOfLE (le_trans (Scheme.AffineZariskiSite.toOpens_mono j.2.2.le) W'.2)).op t) := by
          congr 1
          exact (Functor.map_comp_apply ..).symm.trans (ConcreteCategory.congr_hom (congrArg i.ker.sheaf.presheaf.map (Subsingleton.elim _ _)) _)
    erw [e1, e2]
  obtain ⟨s, hs, huniq⟩ := TopCat.Sheaf.existsUnique_gluing'
    (⟨(coneGluingData i).glued.presheaf, (coneGluingData i).glued.IsSheaf⟩ :
      TopCat.Sheaf CommRingCat.{u} ((coneGluingData i).glued : TopCat))
    (fun V : {V : P.affineOpens // V.1 ≤ Uo} => (coneGluingData i).toBase ⁻¹ᵁ V.1.1)
    ((coneGluingData i).toBase ⁻¹ᵁ Uo)
    (fun V => homOfLE ((coneGluingData i).toBase.preimage_mono V.2))
    hcover
    (fun V => coneLocalSec i V.1 (i.ker.sheaf.presheaf.map (homOfLE V.2).op t))
    hcompat
  exact ⟨s, fun V hV => hs ⟨V, hV⟩, fun s' hs' => huniq s' (fun V => hs' V.1 V.2)⟩

/-- The glued degree-one section over an arbitrary open, chosen from the unique gluing. -/
private def coneSec {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (Uo : P.Opens) (t : Γ(i.ker.sheaf, Uo)) :
    Γ((coneGluingData i).glued, (coneGluingData i).toBase ⁻¹ᵁ Uo) :=
  Classical.choose (coneSec_existsUnique i Uo t)

private theorem coneSec_spec {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (Uo : P.Opens) (t : Γ(i.ker.sheaf, Uo)) (V : P.affineOpens) (hV : V.1 ≤ Uo) :
    (coneGluingData i).glued.presheaf.map
        (homOfLE ((coneGluingData i).toBase.preimage_mono hV)).op (coneSec i Uo t) =
      coneLocalSec i V (i.ker.sheaf.presheaf.map (homOfLE hV).op t) :=
  (Classical.choose_spec (coneSec_existsUnique i Uo t)).1 V hV

private theorem coneSec_unique {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (Uo : P.Opens) (t : Γ(i.ker.sheaf, Uo))
    (s : Γ((coneGluingData i).glued, (coneGluingData i).toBase ⁻¹ᵁ Uo))
    (hs : ∀ (V : P.affineOpens) (hV : V.1 ≤ Uo),
      (coneGluingData i).glued.presheaf.map
          (homOfLE ((coneGluingData i).toBase.preimage_mono hV)).op s =
        coneLocalSec i V (i.ker.sheaf.presheaf.map (homOfLE hV).op t)) :
    s = coneSec i Uo t :=
  (Classical.choose_spec (coneSec_existsUnique i Uo t)).2 s hs

private theorem coneSec_zero {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (Uo : P.Opens) : coneSec i Uo (0 : Γ(i.ker.sheaf, Uo)) = 0 := by
  refine (coneSec_unique i Uo 0 0 ?_).symm
  intro V hV
  simp [coneLocalSec_zero]

private theorem coneSec_add {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (Uo : P.Opens) (t₁ t₂ : Γ(i.ker.sheaf, Uo)) :
    coneSec i Uo (t₁ + t₂) = coneSec i Uo t₁ + coneSec i Uo t₂ := by
  refine (coneSec_unique i Uo (t₁ + t₂) _ ?_).symm
  intro V hV
  rw [map_add, coneSec_spec i Uo t₁ V hV, coneSec_spec i Uo t₂ V hV, ← coneLocalSec_add]
  have htsum : (i.ker.sheaf.presheaf.map (homOfLE hV).op) t₁ +
        (i.ker.sheaf.presheaf.map (homOfLE hV).op) t₂ =
      (i.ker.sheaf.presheaf.map (homOfLE hV).op) (t₁ + t₂) := by simp
  rw [htsum]

private theorem coneSec_naturality {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    {Uo Vo : P.Opens} (hle : Uo ≤ Vo) (t : Γ(i.ker.sheaf, Vo)) :
    coneSec i Uo (i.ker.sheaf.presheaf.map (homOfLE hle).op t) =
      (coneGluingData i).glued.presheaf.map
        (homOfLE ((coneGluingData i).toBase.preimage_mono hle)).op (coneSec i Vo t) := by
  refine (coneSec_unique i Uo _ _ ?_).symm
  intro W hW
  have ht : i.ker.sheaf.presheaf.map (homOfLE (hW.trans hle)).op t =
      i.ker.sheaf.presheaf.map (homOfLE hW).op
        (i.ker.sheaf.presheaf.map (homOfLE hle).op t) :=
    (ConcreteCategory.congr_hom (congrArg _
      (Subsingleton.elim ((homOfLE (hW.trans hle)).op)
        ((homOfLE hle).op ≫ (homOfLE hW).op))) _).trans (Functor.map_comp_apply ..)
  calc (coneGluingData i).glued.presheaf.map
          (homOfLE ((coneGluingData i).toBase.preimage_mono hW)).op
          ((coneGluingData i).glued.presheaf.map
            (homOfLE ((coneGluingData i).toBase.preimage_mono hle)).op (coneSec i Vo t)) =
        (coneGluingData i).glued.presheaf.map
          (homOfLE ((coneGluingData i).toBase.preimage_mono (hW.trans hle))).op
          (coneSec i Vo t) :=
      (Functor.map_comp_apply ..).symm.trans
        (ConcreteCategory.congr_hom (congrArg _ (Subsingleton.elim _ _)) _)
    _ = coneLocalSec i W (i.ker.sheaf.presheaf.map (homOfLE (hW.trans hle)).op t) :=
      coneSec_spec i Vo t W _
    _ = coneLocalSec i W (i.ker.sheaf.presheaf.map (homOfLE hW).op
          (i.ker.sheaf.presheaf.map (homOfLE hle).op t)) := by rw [ht]

private theorem coneLocalSec_smul {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (W : P.affineOpens) (r : Γ(P, W.1)) (t : Γ(i.ker.sheaf, W.1)) :
    coneLocalSec i W (r • t) = ((coneGluingData i).toBase.app W.1 r) • coneLocalSec i W t := by
  apply coneChartInj i W (conePreimageTop i W)
  dsimp only
  rw [coneLocalSec_chart i W _ (conePreimageTop i W), coneChartSec_smul, smul_eq_mul,
    map_mul, map_mul, map_mul, coneπChart, coneLocalSec_chart i W t (conePreimageTop i W),
    coneChartSec_eq]
  rfl

private theorem coneSec_smul {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i]
    (Uo : P.Opens) (r : Γ(P, Uo)) (t : Γ(i.ker.sheaf, Uo)) :
    coneSec i Uo (r • t) = ((coneGluingData i).toBase.app Uo r) • coneSec i Uo t := by
  refine (coneSec_unique i Uo (r • t) _ ?_).symm
  intro W hW
  have hnat : (coneGluingData i).glued.presheaf.map
        (homOfLE ((coneGluingData i).toBase.preimage_mono hW)).op
        ((coneGluingData i).toBase.app Uo r) =
      (coneGluingData i).toBase.app W.1 (P.presheaf.map (homOfLE hW).op r) :=
    (ConcreteCategory.congr_hom
      (Scheme.Hom.naturality (coneGluingData i).toBase (homOfLE hW).op) r).symm
  calc (coneGluingData i).glued.presheaf.map
          (homOfLE ((coneGluingData i).toBase.preimage_mono hW)).op
          (((coneGluingData i).toBase.app Uo r) • coneSec i Uo t) =
        ((coneGluingData i).toBase.app W.1 (P.presheaf.map (homOfLE hW).op r)) •
          (coneGluingData i).glued.presheaf.map
            (homOfLE ((coneGluingData i).toBase.preimage_mono hW)).op (coneSec i Uo t) := by
        rw [smul_eq_mul, map_mul, hnat, smul_eq_mul]
    _ = ((coneGluingData i).toBase.app W.1 (P.presheaf.map (homOfLE hW).op r)) •
          coneLocalSec i W (i.ker.sheaf.presheaf.map (homOfLE hW).op t) := by
        rw [coneSec_spec i Uo t W hW]
    _ = coneLocalSec i W (i.ker.sheaf.presheaf.map (homOfLE hW).op (r • t)) := by
        rw [← coneLocalSec_smul,
          show (P.presheaf.map (homOfLE hW).op) r •
              (i.ker.sheaf.presheaf.map (homOfLE hW).op) t =
            (i.ker.sheaf.presheaf.map (homOfLE hW).op) (r • t) from
            (PresheafOfModules.map_smul (M := i.ker.sheaf.val) (homOfLE hW).op r t).symm]

/-- The degree-one chart map on the ambient scheme: a morphism from the ideal sheaf
`i.ker.sheaf` to the pushforward of the structure sheaf of the glued relative spectrum
`D` along `D.toBase`, whose value on an affine open `W` of `P`, pulled back to the
chart `Spec (gr_{I(W)} Γ(W, O_P))`, is the degree-one class of the section. -/
@[blueprint "normal_cone_degree_one_chart_map"]
theorem normalConeDegreeOneChartMap
    {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] :
    ∃ ψ : i.ker.sheaf ⟶ (Scheme.Modules.pushforward
        (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).toBase).obj
        (𝟙_ (Scheme.Modules (Scheme.AffineZariskiSite.relativeGluingData
          (gradedStructureMap_coequifibered i.ker)).glued)),
      ∀ (W : P.affineOpens) (t : Γ(i.ker.sheaf, W.1))
        (h : ((Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered i.ker)).cover.f ⟨W.1, W.2⟩) ⁻¹ᵁ
          ((Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1) = ⊤),
        ((Scheme.AffineZariskiSite.relativeGluingData
            (gradedStructureMap_coequifibered i.ker)).cover.X ⟨W.1, W.2⟩).presheaf.map
            (eqToHom h.symm).op
          (((Scheme.AffineZariskiSite.relativeGluingData
              (gradedStructureMap_coequifibered i.ker)).cover.f ⟨W.1, W.2⟩).app
            ((Scheme.AffineZariskiSite.relativeGluingData
              (gradedStructureMap_coequifibered i.ker)).toBase ⁻¹ᵁ W.1)
            (ψ.app W.1 t)) =
          (Scheme.ΓSpecIso _).inv (Ideal.AssociatedGraded.mk (i.ker.ideal W) 1
            ⟨Scheme.Modules.Hom.app i.ker.sheafι W.1 t, by
              have hmem := i.ker.sheafι_app_mem W.1 t
              rw [i.ker.sections_eq_ideal W] at hmem
              rwa [pow_one]⟩) := by
  refine ⟨⟨PresheafOfModules.homMk
      { app := fun Uo => AddCommGrpCat.ofHom
          { toFun := coneSec i Uo.unop
            map_zero' := coneSec_zero i Uo.unop
            map_add' := coneSec_add i Uo.unop }
        naturality {Uo Vo} f := by
          ext s
          exact coneSec_naturality i f.unop.le s }
      ?_⟩, ?_⟩
  · intro Uo r s
    show coneSec i Uo.unop (r • s) =
      ((coneGluingData i).toBase.app Uo.unop r) • coneSec i Uo.unop s
    exact coneSec_smul i Uo.unop r s
  · intro W t h
    have hsecW : coneSec i W.1 t = coneLocalSec i W t := by
      have hspec := coneSec_spec i W.1 t W le_rfl
      simpa using hspec
    show ((coneGluingData i).cover.X ⟨W.1, W.2⟩).presheaf.map (eqToHom h.symm).op
        (((coneGluingData i).cover.f ⟨W.1, W.2⟩).app
          ((coneGluingData i).toBase ⁻¹ᵁ W.1) (coneSec i W.1 t)) = _
    rw [hsecW, coneLocalSec_chart i W t h, coneChartSec_eq]
    rfl

end HodgeAtoms.Stack
