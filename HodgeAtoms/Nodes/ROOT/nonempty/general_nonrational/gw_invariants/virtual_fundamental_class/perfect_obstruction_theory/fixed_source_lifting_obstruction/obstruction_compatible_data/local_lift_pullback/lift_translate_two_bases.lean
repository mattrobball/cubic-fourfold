module

public meta import HodgeAtoms.Blueprint.Attr
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Torsor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_chart_action_public.squareZeroSchemeLiftPerturbation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.perturbation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal.lift_change.ideal_sections

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  HodgeAtoms.Nodes.«def».c.square_zero_thickening
open Scheme.Modules

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

set_option backward.isDefEq.respectTransparency false in
/-- Base change of the ideal-module identification along a map between two square-zero
thickenings of bases: the pull of the ideal map equals the paste of the chart maps. -/
theorem liftTranslate_twoBases_paste
    {T₁ T₁' T₂ T₂' A₁ A₁' A₂ A₂' : Scheme.{u}}
    (i₁ : T₁ ⟶ T₁') (i₂ : T₂ ⟶ T₂')
    (a : T₁ ⟶ T₂) (a' : T₁' ⟶ T₂') (ha : a ≫ i₂ = i₁ ≫ a')
    (k : ((Scheme.Modules.pullback a').obj i₂.ker.sheaf) ⟶ i₁.ker.sheaf)
    (hk : k ≫ i₁.ker.sheafι =
      i₂.ker.pullbackSheafHom a' ≫ (i₂.ker.comap a').sheafι)
    (p₁ : A₁ ⟶ T₁) (r₁ : A₁' ⟶ T₁') (j₁ : A₁ ⟶ A₁') (h₁ : j₁ ≫ r₁ = p₁ ≫ i₁)
    (p₂ : A₂ ⟶ T₂) (r₂ : A₂' ⟶ T₂') (j₂ : A₂ ⟶ A₂') (h₂ : j₂ ≫ r₂ = p₂ ≫ i₂)
    (u : A₁ ⟶ A₂) (u' : A₁' ⟶ A₂')
    (hu : u ≫ p₂ = p₁ ≫ a) (hu' : u' ≫ r₂ = r₁ ≫ a')
    (he : u ≫ j₂ = j₁ ≫ u')
    (δ : (Scheme.Modules.pullback u').obj ((i₂.ker.comap r₂).sheaf) ⟶
      (i₁.ker.comap r₁).sheaf)
    (hδ : ∀ (U : A₂'.Opens) (s : Γ((i₂.ker.comap r₂).sheaf, U)),
      (i₁.ker.comap r₁).sheafι.app (u' ⁻¹ᵁ U)
          (δ.app (u' ⁻¹ᵁ U) (u'.pullbackSections (i₂.ker.comap r₂).sheaf U s)) =
        (Scheme.Hom.app u' U) ((i₂.ker.comap r₂).sheafι.app U s)) :
    let J₂ : T₂.Modules := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
    let J₁ : T₁.Modules := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
    let I₂' : A₂'.IdealSheafData := i₂.ker.comap r₂
    let I₁' : A₁'.IdealSheafData := i₁.ker.comap r₁
    let m : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁ :=
      (Scheme.Modules.pullbackComp a i₂).hom.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullbackCongr ha).hom.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullback i₁).map k
    let φ₂ : (((Scheme.Modules.pullback p₂).obj J₂)) ⟶
        (Scheme.Modules.pullback j₂).obj I₂'.sheaf :=
      (pullbackCompIsoOfCommSq (CommSq.mk h₂.symm)).hom.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullback j₂).map (i₂.ker.pullbackSheafHom r₂)
    let φ₁ : (Scheme.Modules.pullback p₁).obj J₁ ⟶
        (Scheme.Modules.pullback j₁).obj I₁'.sheaf :=
      (pullbackCompIsoOfCommSq (CommSq.mk h₁.symm)).hom.app i₁.ker.sheaf ≫
        (Scheme.Modules.pullback j₁).map (i₁.ker.pullbackSheafHom r₁)
    let χ : (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback j₂).obj I₂'.sheaf) ⟶
        (Scheme.Modules.pullback j₁).obj I₁'.sheaf :=
      (pullbackCompIsoOfCommSq (CommSq.mk he)).hom.app I₂'.sheaf ≫
        (Scheme.Modules.pullback j₁).map δ
    (Scheme.Modules.pullbackComp p₁ a).hom.app J₂ ≫
        (Scheme.Modules.pullbackCongr hu).inv.app J₂ ≫
        (Scheme.Modules.pullbackComp u p₂).inv.app J₂ ≫
        (Scheme.Modules.pullback u).map φ₂ ≫ χ =
      (Scheme.Modules.pullback p₁).map m ≫ φ₁ := by
  intro J₂ J₁ I₂' I₁' m φ₂ φ₁ χ
  have pullbackCongr_sectionsLE :
      ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (M : Y.Modules)
        (U : Y.Opens) (W : X.Opens) (hW : W ≤ f ⁻¹ᵁ U) (hW' : W ≤ g ⁻¹ᵁ U)
        (s : Γ(M, U)),
        ((Scheme.Modules.pullbackCongr h).hom.app M).app W
            (Scheme.Hom.pullbackSectionsLE f M U W hW s) =
          Scheme.Hom.pullbackSectionsLE g M U W hW' s := by
    intro X Y f g h M U W hW hW' s
    subst h
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
      NatTrans.id_app]
    rfl
  have pullbackCongr_inv_sectionsLE :
      ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (M : Y.Modules)
        (U : Y.Opens) (W : X.Opens) (hW : W ≤ g ⁻¹ᵁ U) (hW' : W ≤ f ⁻¹ᵁ U)
        (s : Γ(M, U)),
        ((Scheme.Modules.pullbackCongr h).inv.app M).app W
            (Scheme.Hom.pullbackSectionsLE g M U W hW s) =
          Scheme.Hom.pullbackSectionsLE f M U W hW' s := by
    intro X Y f g h M U W hW hW' s
    subst h
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_inv, NatTrans.id_app]
    rfl
  let e2 : (Scheme.Modules.pullback ((p₁ ≫ a) ≫ i₂)).obj i₂.ker.sheaf ⟶
      (Scheme.Modules.pullback p₁).obj ((Scheme.Modules.pullback a).obj J₂) :=
    (Scheme.Modules.pullbackComp (p₁ ≫ a) i₂).inv.app i₂.ker.sheaf ≫
      (Scheme.Modules.pullbackComp p₁ a).inv.app J₂
  apply (cancel_epi e2).mp
  refine Scheme.Modules.pullback_hom_ext (g := (p₁ ≫ a) ≫ i₂)
    (M := i₂.ker.sheaf) ?_
  intro U s
  let U₂ : T₂.Opens := i₂ ⁻¹ᵁ U
  let U₁ : T₁.Opens := a ⁻¹ᵁ U₂
  let O : A₁.Opens := p₁ ⁻¹ᵁ U₁
  let O₂ : A₂.Opens := p₂ ⁻¹ᵁ U₂
  let O₂' : A₂'.Opens := r₂ ⁻¹ᵁ U
  let O₁' : T₁'.Opens := a' ⁻¹ᵁ U
  let R₁ : A₁'.Opens := r₁ ⁻¹ᵁ O₁'
  have hU₁_le : U₁ ≤ i₁ ⁻¹ᵁ O₁' := by
    change U₁ ≤ (i₁ ≫ a') ⁻¹ᵁ U
    rw [← ha]
    exact le_rfl
  have hO_final : O ≤ j₁ ⁻¹ᵁ R₁ := by
    change O ≤ (j₁ ≫ r₁) ⁻¹ᵁ O₁'
    rw [h₁]
    change p₁ ⁻¹ᵁ U₁ ≤ p₁ ⁻¹ᵁ (i₁ ⁻¹ᵁ O₁')
    exact p₁.preimage_mono hU₁_le
  have hO_u : O ≤ (u ≫ p₂) ⁻¹ᵁ U₂ := by
    rw [hu]
    exact le_rfl
  have hO₂_j : O₂ ≤ j₂ ⁻¹ᵁ O₂' := by
    change O₂ ≤ (j₂ ≫ r₂) ⁻¹ᵁ U
    rw [h₂]
    exact le_rfl
  have hR₁_u' : R₁ ≤ u' ⁻¹ᵁ O₂' := by
    change R₁ ≤ (u' ≫ r₂) ⁻¹ᵁ U
    rw [hu']
    exact le_rfl
  let sJ : Γ(J₂, U₂) := i₂.pullbackSections i₂.ker.sheaf U s
  let tK : Γ(((Scheme.Modules.pullback a').obj i₂.ker.sheaf), O₁') :=
    a'.pullbackSections i₂.ker.sheaf U s
  let t₁K : Γ(i₁.ker.sheaf, O₁') := k.app O₁' tK
  let sB : Γ(I₁'.sheaf, R₁) :=
    (i₁.ker.pullbackSheafHom r₁).app R₁
      (r₁.pullbackSectionsLE i₁.ker.sheaf O₁' R₁ le_rfl t₁K)
  let t₂sec : Γ(I₂'.sheaf, O₂') :=
    (i₂.ker.pullbackSheafHom r₂).app O₂'
      (r₂.pullbackSectionsLE i₂.ker.sheaf U O₂' le_rfl s)
  let sA : Γ(I₁'.sheaf, R₁) :=
    δ.app R₁ (u'.pullbackSectionsLE I₂'.sheaf O₂' R₁ hR₁_u' t₂sec)
  let x0 : Γ((Scheme.Modules.pullback ((p₁ ≫ a) ≫ i₂)).obj i₂.ker.sheaf,
      ((p₁ ≫ a) ≫ i₂) ⁻¹ᵁ U) :=
    ((p₁ ≫ a) ≫ i₂).pullbackSections i₂.ker.sheaf U s
  -- the common value on the base sections
  have hstep1 :
      (((Scheme.Modules.pullbackComp (p₁ ≫ a) i₂).inv.app i₂.ker.sheaf).app O)
        ((((p₁ ≫ a) ≫ i₂).pullbackSections i₂.ker.sheaf U) s) =
      (p₁ ≫ a).pullbackSections J₂ U₂ sJ :=
    Scheme.Hom.pullbackSections_comp (g := i₂) (M := i₂.ker.sheaf) (U := U)
      (f := p₁ ≫ a) s
  have hcancel2 :
      ((Scheme.Modules.pullbackComp p₁ a).hom.app J₂).app O
        (((Scheme.Modules.pullbackComp p₁ a).inv.app J₂).app O
          ((p₁ ≫ a).pullbackSections J₂ U₂ sJ)) =
      (p₁ ≫ a).pullbackSections J₂ U₂ sJ := by
    have hid := Iso.inv_hom_id_app (Scheme.Modules.pullbackComp p₁ a) J₂
    have h := congrArg (fun φ : ((Scheme.Modules.pullback (p₁ ≫ a)).obj J₂) ⟶
        ((Scheme.Modules.pullback (p₁ ≫ a)).obj J₂) =>
        Scheme.Modules.Hom.app φ O ((p₁ ≫ a).pullbackSections J₂ U₂ sJ)) hid
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h
    exact h
  -- right side
  have hstep2 :
      ((Scheme.Modules.pullback p₁).map m).app O
        (((Scheme.Modules.pullbackComp p₁ a).inv.app J₂).app O
          ((p₁ ≫ a).pullbackSections J₂ U₂ sJ)) =
      p₁.pullbackSections J₁ U₁ (m.app U₁ (a.pullbackSections J₂ U₂ sJ)) := by
    have h := Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections
      (f := p₁) (g := a) (M := J₂) (N := J₁)
      (P := (Scheme.Modules.pullback p₁).obj J₁)
      (α := m) (β := 𝟙 ((Scheme.Modules.pullback p₁).obj J₁)) (W := U₂) (s := sJ)
    rw [CategoryTheory.Category.comp_id, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, Scheme.Modules.Hom.id_app,
      CategoryTheory.ConcreteCategory.id_apply] at h
    exact h
  have hm1 :
      ((Scheme.Modules.pullbackComp a i₂).hom.app i₂.ker.sheaf).app U₁
        (a.pullbackSections J₂ U₂ sJ) =
      (a ≫ i₂).pullbackSections i₂.ker.sheaf U s := by
    have hsec : a.pullbackSections J₂ U₂ sJ =
        a.pullbackSectionsLE J₂ U₂ (a ⁻¹ᵁ (i₂ ⁻¹ᵁ U)) le_rfl
          (i₂.pullbackSectionsLE i₂.ker.sheaf U U₂ le_rfl s) := by
      dsimp only [sJ, U₂]
      rw [Scheme.Hom.pullbackSectionsLE_self]
      rw [Scheme.Hom.pullbackSectionsLE_self]
    rw [hsec]
    have h := Scheme.Hom.pullbackSectionsLE_comp_hom (g := i₂) (M := i₂.ker.sheaf)
      (U := U) (f := a) (V := U₂) (hV := le_rfl) (W := U₁) (hW := le_rfl) (s := s)
    rw [← Scheme.Hom.pullbackSectionsLE_self (g := a ≫ i₂) (M := i₂.ker.sheaf) (U := U) (s := s)]
    simpa only [U₁, U₂, Scheme.Hom.comp_preimage] using h
  have hm2 :
      ((Scheme.Modules.pullbackCongr ha).hom.app i₂.ker.sheaf).app U₁
        ((a ≫ i₂).pullbackSections i₂.ker.sheaf U s) =
      (i₁ ≫ a').pullbackSectionsLE i₂.ker.sheaf U U₁ hU₁_le s := by
    have hsec : (a ≫ i₂).pullbackSections i₂.ker.sheaf U s =
        (a ≫ i₂).pullbackSectionsLE i₂.ker.sheaf U ((a ≫ i₂) ⁻¹ᵁ U) le_rfl s := by
      rw [Scheme.Hom.pullbackSectionsLE_self]
    rw [hsec]
    exact pullbackCongr_sectionsLE ha i₂.ker.sheaf U U₁ le_rfl hU₁_le s
  have hm3 :
      ((Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf).app U₁
        ((i₁ ≫ a').pullbackSectionsLE i₂.ker.sheaf U U₁ hU₁_le s) =
      i₁.pullbackSectionsLE ((Scheme.Modules.pullback a').obj i₂.ker.sheaf) O₁' U₁ hU₁_le tK := by
    have h := Scheme.Hom.pullbackSectionsLE_comp (g := a') (M := i₂.ker.sheaf)
      (U := U) (f := i₁) (V := O₁') (hV := le_rfl) (W := U₁) (hW := hU₁_le) (s := s)
    simpa only [tK, O₁', Scheme.Hom.pullbackSectionsLE_self] using h
  have hm4 :
      ((Scheme.Modules.pullback i₁).map k).app U₁
        (i₁.pullbackSectionsLE ((Scheme.Modules.pullback a').obj i₂.ker.sheaf) O₁' U₁ hU₁_le tK) =
      i₁.pullbackSectionsLE i₁.ker.sheaf O₁' U₁ hU₁_le t₁K :=
    Scheme.Hom.pullbackSectionsLE_naturality (g := i₁)
      (M := ((Scheme.Modules.pullback a').obj i₂.ker.sheaf)) (U := O₁') (V := U₁)
      (hV := hU₁_le) (N := i₁.ker.sheaf) (φ := k) (s := tK)
  have hmval :
      m.app U₁ (a.pullbackSections J₂ U₂ sJ) =
      i₁.pullbackSectionsLE i₁.ker.sheaf O₁' U₁ hU₁_le t₁K := by
    dsimp only [m, t₁K]
    change (((Scheme.Modules.pullback i₁).map k).app U₁
      ((((Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf).app U₁)
        ((((Scheme.Modules.pullbackCongr ha).hom.app i₂.ker.sheaf).app U₁)
          ((((Scheme.Modules.pullbackComp a i₂).hom.app i₂.ker.sheaf).app U₁)
            (a.pullbackSections J₂ U₂ sJ))))) =
      i₁.pullbackSectionsLE i₁.ker.sheaf O₁' U₁ hU₁_le (k.app O₁' tK)
    rw [hm1, hm2, hm3, hm4]
  have hφ₁step :
      ((pullbackCompIsoOfCommSq (CommSq.mk h₁.symm)).hom.app i₁.ker.sheaf).app O
        (p₁.pullbackSectionsLE J₁ U₁ O le_rfl
          (i₁.pullbackSectionsLE i₁.ker.sheaf O₁' U₁ hU₁_le t₁K)) =
      j₁.pullbackSectionsLE ((Scheme.Modules.pullback r₁).obj i₁.ker.sheaf) R₁ O hO_final
        (r₁.pullbackSectionsLE i₁.ker.sheaf O₁' R₁ le_rfl t₁K) :=
    Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE
      (CommSq.mk h₁.symm) i₁.ker.sheaf O₁' U₁ hU₁_le R₁ le_rfl O le_rfl hO_final t₁K
  have hφ₁val :
      φ₁.app O (p₁.pullbackSections J₁ U₁ (m.app U₁ (a.pullbackSections J₂ U₂ sJ))) =
      j₁.pullbackSectionsLE I₁'.sheaf R₁ O hO_final sB := by
    dsimp only [φ₁]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hmval]
    have hself : p₁.pullbackSections J₁ U₁
        (i₁.pullbackSectionsLE i₁.ker.sheaf O₁' U₁ hU₁_le t₁K) =
        p₁.pullbackSectionsLE J₁ U₁ O le_rfl
          (i₁.pullbackSectionsLE i₁.ker.sheaf O₁' U₁ hU₁_le t₁K) := by
      simp only [U₁, U₂, O, O₂, O₂', O₁', R₁, sJ, tK, t₂sec, Scheme.Hom.pullbackSectionsLE_self]
    rw [hself]
    erw [hφ₁step]
    exact Scheme.Hom.pullbackSectionsLE_naturality (g := j₁)
      (M := ((Scheme.Modules.pullback r₁).obj i₁.ker.sheaf)) (U := R₁) (V := O)
      (hV := hO_final) (N := I₁'.sheaf) (φ := i₁.ker.pullbackSheafHom r₁)
      (s := r₁.pullbackSectionsLE i₁.ker.sheaf O₁' R₁ le_rfl t₁K)
  have hRval :
      ((e2 ≫ ((Scheme.Modules.pullback p₁).map m ≫ φ₁)).app O) x0 =
      j₁.pullbackSectionsLE I₁'.sheaf R₁ O hO_final sB := by
    dsimp only [e2, x0]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    erw [hstep1, hstep2, hφ₁val]
  -- left side
  let s_p2 : Γ((Scheme.Modules.pullback p₂).obj J₂, O₂) :=
    p₂.pullbackSectionsLE J₂ U₂ O₂ le_rfl sJ
  have hL2 :
      (((Scheme.Modules.pullbackCongr hu).inv.app J₂).app O)
        ((p₁ ≫ a).pullbackSections J₂ U₂ sJ) =
      (u ≫ p₂).pullbackSectionsLE J₂ U₂ O hO_u sJ := by
    have hsec : (p₁ ≫ a).pullbackSections J₂ U₂ sJ =
        (p₁ ≫ a).pullbackSectionsLE J₂ U₂ ((p₁ ≫ a) ⁻¹ᵁ U₂) le_rfl sJ := by
      rw [Scheme.Hom.pullbackSectionsLE_self]
    rw [hsec]
    exact pullbackCongr_inv_sectionsLE hu J₂ U₂ O le_rfl hO_u sJ
  have hL3 :
      ((Scheme.Modules.pullbackComp u p₂).inv.app J₂).app O
        ((u ≫ p₂).pullbackSectionsLE J₂ U₂ O hO_u sJ) =
      u.pullbackSectionsLE (((Scheme.Modules.pullback p₂).obj J₂)) O₂ O hO_u s_p2 := by
    have h := Scheme.Hom.pullbackSectionsLE_comp (g := p₂) (M := J₂)
      (U := U₂) (f := u) (V := O₂) (hV := le_rfl) (W := O) (hW := hO_u) (s := sJ)
    simpa only [s_p2] using h
  have hL4 :
      ((Scheme.Modules.pullback u).map φ₂).app O
        (u.pullbackSectionsLE (((Scheme.Modules.pullback p₂).obj J₂)) O₂ O hO_u s_p2) =
      u.pullbackSectionsLE ((Scheme.Modules.pullback j₂).obj I₂'.sheaf) O₂ O hO_u
        (φ₂.app O₂ s_p2) :=
    Scheme.Hom.pullbackSectionsLE_naturality (g := u)
      (M := (((Scheme.Modules.pullback p₂).obj J₂))) (U := O₂) (V := O) (hV := hO_u)
      (N := (Scheme.Modules.pullback j₂).obj I₂'.sheaf) (φ := φ₂) (s := s_p2)
  have hφ₂step :
      ((pullbackCompIsoOfCommSq (CommSq.mk h₂.symm)).hom.app i₂.ker.sheaf).app O₂
        (p₂.pullbackSectionsLE J₂ U₂ O₂ le_rfl
          (i₂.pullbackSectionsLE i₂.ker.sheaf U U₂ le_rfl s)) =
      j₂.pullbackSectionsLE ((Scheme.Modules.pullback r₂).obj i₂.ker.sheaf) O₂' O₂ hO₂_j
        (r₂.pullbackSectionsLE i₂.ker.sheaf U O₂' le_rfl s) :=
    Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE
      (CommSq.mk h₂.symm) i₂.ker.sheaf U U₂ le_rfl O₂' le_rfl O₂ le_rfl hO₂_j s
  have hφ₂val :
      φ₂.app O₂ s_p2 = j₂.pullbackSectionsLE I₂'.sheaf O₂' O₂ hO₂_j t₂sec := by
    dsimp only [φ₂, s_p2, sJ, t₂sec]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    have hself : i₂.pullbackSections i₂.ker.sheaf U s =
        i₂.pullbackSectionsLE i₂.ker.sheaf U U₂ le_rfl s := by
      simp only [U₁, U₂, O, O₂, O₂', O₁', R₁, sJ, tK, t₂sec, Scheme.Hom.pullbackSectionsLE_self]
    erw [hself, hφ₂step]
    exact Scheme.Hom.pullbackSectionsLE_naturality (g := j₂)
      (M := ((Scheme.Modules.pullback r₂).obj i₂.ker.sheaf)) (U := O₂') (V := O₂)
      (hV := hO₂_j) (N := I₂'.sheaf) (φ := i₂.ker.pullbackSheafHom r₂)
      (s := r₂.pullbackSectionsLE i₂.ker.sheaf U O₂' le_rfl s)
  have hχstep :
      ((pullbackCompIsoOfCommSq (CommSq.mk he)).hom.app I₂'.sheaf).app O
        (u.pullbackSectionsLE ((Scheme.Modules.pullback j₂).obj I₂'.sheaf) O₂ O hO_u
          (j₂.pullbackSectionsLE I₂'.sheaf O₂' O₂ hO₂_j t₂sec)) =
      j₁.pullbackSectionsLE ((Scheme.Modules.pullback u').obj I₂'.sheaf) R₁ O hO_final
        (u'.pullbackSectionsLE I₂'.sheaf O₂' R₁ hR₁_u' t₂sec) :=
    Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE
      (CommSq.mk he) I₂'.sheaf O₂' O₂ hO₂_j R₁ hR₁_u' O hO_u hO_final t₂sec
  have hL5 :
      χ.app O
        (u.pullbackSectionsLE ((Scheme.Modules.pullback j₂).obj I₂'.sheaf) O₂ O hO_u
          (j₂.pullbackSectionsLE I₂'.sheaf O₂' O₂ hO₂_j t₂sec)) =
      j₁.pullbackSectionsLE I₁'.sheaf R₁ O hO_final sA := by
    dsimp only [χ]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    erw [hχstep]
    exact Scheme.Hom.pullbackSectionsLE_naturality (g := j₁)
      (M := (Scheme.Modules.pullback u').obj I₂'.sheaf) (U := R₁) (V := O)
      (hV := hO_final) (N := I₁'.sheaf) (φ := δ)
      (s := u'.pullbackSectionsLE I₂'.sheaf O₂' R₁ hR₁_u' t₂sec)
  have hLval :
      ((e2 ≫ ((Scheme.Modules.pullbackComp p₁ a).hom.app J₂ ≫
        (Scheme.Modules.pullbackCongr hu).inv.app J₂ ≫
        (Scheme.Modules.pullbackComp u p₂).inv.app J₂ ≫
        (Scheme.Modules.pullback u).map φ₂ ≫ χ)).app O) x0 =
      j₁.pullbackSectionsLE I₁'.sheaf R₁ O hO_final sA := by
    dsimp only [e2, x0]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    erw [hstep1, hcancel2, hL2, hL3, hL4, hφ₂val, hL5]
  have hsAB : sA = sB := by
    apply Scheme.IdealSheafData.sheafι_app_injective (I := I₁') R₁
    have hA := sheafι_app_pullbackSectionsLE u' I₂' I₁' δ hδ O₂' R₁ hR₁_u' t₂sec
    have hB : I₁'.sheafι.app R₁ sB = r₁.app O₁' (i₁.ker.sheafι.app O₁' t₁K) := by
      dsimp only [sB]
      simp only [U₁, U₂, O, O₂, O₂', O₁', R₁, sJ, tK, t₂sec, Scheme.Hom.pullbackSectionsLE_self]
      exact sheafι_pullbackSheafHom_app_pullbackSections r₁ i₁.ker O₁' t₁K
    have hC : I₁'.sheafι.app R₁ sA =
        u'.appLE O₂' R₁ hR₁_u'
          (r₂.app U (i₂.ker.sheafι.app U s)) := by
      rw [show I₁'.sheafι.app R₁ sA =
          u'.appLE O₂' R₁ hR₁_u' (I₂'.sheafι.app O₂' t₂sec) from hA]
      congr 1
      dsimp only [t₂sec]
      simp only [U₁, U₂, O, O₂, O₂', O₁', R₁, sJ, tK, t₂sec, Scheme.Hom.pullbackSectionsLE_self]
      exact sheafι_pullbackSheafHom_app_pullbackSections r₂ i₂.ker U s
    have hD : I₁'.sheafι.app R₁ sB =
        r₁.appLE O₁' R₁ le_rfl (a'.appLE U O₁' le_rfl (i₂.ker.sheafι.app U s)) := by
      rw [hB, Scheme.Hom.appLE_eq_app (f := r₁) (U := O₁')]
      congr 1
      dsimp only [t₁K, tK]
      simp only [U₁, U₂, O, O₂, O₂', O₁', R₁, sJ, tK, t₂sec, Scheme.Hom.pullbackSectionsLE_self]
      have hkapp := congrArg (fun φ => Scheme.Modules.Hom.app φ O₁'
        (a'.pullbackSections i₂.ker.sheaf U s)) hk
      simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hkapp
      rw [hkapp, Scheme.Hom.appLE_eq_app (f := a') (U := U)]
      exact sheafι_pullbackSheafHom_app_pullbackSections a' i₂.ker U s
    rw [hC, hD]
    let z : Γ(T₂', U) := i₂.ker.sheafι.app U s
    have hle0 : u' ⁻¹ᵁ (r₂ ⁻¹ᵁ U) ≤ r₁ ⁻¹ᵁ (a' ⁻¹ᵁ U) := by
      rw [← Scheme.Hom.comp_preimage u' r₂ U, ← Scheme.Hom.comp_preimage r₁ a' U, hu']
    have hmap := app_app_map_of_comp_eq (f := u') (g := r₂) (f' := r₁) (g' := a')
      hu' U z hle0
    -- rewrite the left side using the definition of appLE
    have hLdef : u'.appLE O₂' R₁ hR₁_u' (r₂.app U z) =
        A₁'.presheaf.map (homOfLE hR₁_u').op (u'.app O₂' (r₂.app U z)) := rfl
    have hRdef : r₁.appLE O₁' R₁ le_rfl (a'.appLE U O₁' le_rfl z) =
        r₁.app O₁' (a'.app U z) := by
      rw [Scheme.Hom.appLE_eq_app (f := r₁) (U := O₁')]
      rw [Scheme.Hom.appLE_eq_app (f := a') (U := U)]
    rw [hLdef, hRdef, ← hmap]
    change (A₁'.presheaf.map (homOfLE hle0).op ≫
      A₁'.presheaf.map (homOfLE hR₁_u').op)
        (r₁.app O₁' (a'.app U z)) = r₁.app O₁' (a'.app U z)
    rw [← Functor.map_comp]
    have hcomp : (homOfLE hle0).op ≫ (homOfLE hR₁_u').op = 𝟙 _ := Subsingleton.elim _ _
    rw [hcomp, A₁'.presheaf.map_id]
    rfl
  change ((e2 ≫ ((Scheme.Modules.pullbackComp p₁ a).hom.app J₂ ≫
      (Scheme.Modules.pullbackCongr hu).inv.app J₂ ≫
      (Scheme.Modules.pullbackComp u p₂).inv.app J₂ ≫
      (Scheme.Modules.pullback u).map φ₂ ≫ χ)).app O) x0 =
    ((e2 ≫ ((Scheme.Modules.pullback p₁).map m ≫ φ₁)).app O) x0
  rw [hLval, hRval, hsAB]

set_option backward.isDefEq.respectTransparency false in
/-- Base change of the perturbation equation along a map between two square-zero
thickenings of bases (with a map of ideals). -/
theorem liftTranslate_twoBases
    {B Y T₁ T₁' T₂ T₂' A₁ A₁' A₂ A₂' : Scheme.{u}}
    (q : Y ⟶ B)
    (i₁ : T₁ ⟶ T₁') (i₂ : T₂ ⟶ T₂')
    (a : T₁ ⟶ T₂) (a' : T₁' ⟶ T₂') (ha : a ≫ i₂ = i₁ ≫ a')
    (k : ((Scheme.Modules.pullback a').obj i₂.ker.sheaf) ⟶ i₁.ker.sheaf)
    (hk : k ≫ i₁.ker.sheafι =
      i₂.ker.pullbackSheafHom a' ≫ (i₂.ker.comap a').sheafι)
    (p₁ : A₁ ⟶ T₁) (r₁ : A₁' ⟶ T₁') (j₁ : A₁ ⟶ A₁') (h₁ : j₁ ≫ r₁ = p₁ ≫ i₁)
    (p₂ : A₂ ⟶ T₂) (r₂ : A₂' ⟶ T₂') (j₂ : A₂ ⟶ A₂') (h₂ : j₂ ≫ r₂ = p₂ ≫ i₂)
    (u : A₁ ⟶ A₂) (u' : A₁' ⟶ A₂')
    (hu : u ≫ p₂ = p₁ ≫ a) (hu' : u' ≫ r₂ = r₁ ≫ a')
    (he : u ≫ j₂ = j₁ ≫ u')
    (hj₁ : IsSquareZeroThickening j₁) (hI₁ : j₁.ker = i₁.ker.comap r₁)
    (f₂ : A₂ ⟶ Y) (g₂ t₂ : A₂' ⟶ Y)
    (hg₂ : j₂ ≫ g₂ = f₂) (ht₂ : j₂ ≫ t₂ = f₂)
    (f₁ : A₁ ⟶ Y) (g₁ t₁ : A₁' ⟶ Y)
    (hg₁ : j₁ ≫ g₁ = f₁) (ht₁ : j₁ ≫ t₁ = f₁)
    (hf : u ≫ f₂ = f₁) (hg₁' : u' ≫ g₂ = g₁) :
    let Ω : Y.Modules := (HodgeAtoms.schemeDifferentialPair q).1
    let J₂ : T₂.Modules := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
    let J₁ : T₁.Modules := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
    let I₂' : A₂'.IdealSheafData := i₂.ker.comap r₂
    let I₁' : A₁'.IdealSheafData := i₁.ker.comap r₁
    let m : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁ :=
      (Scheme.Modules.pullbackComp a i₂).hom.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullbackCongr ha).hom.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullback i₁).map k
    let φ₂ : (((Scheme.Modules.pullback p₂).obj J₂)) ⟶
        (Scheme.Modules.pullback j₂).obj I₂'.sheaf :=
      (pullbackCompIsoOfCommSq (CommSq.mk h₂.symm)).hom.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullback j₂).map (i₂.ker.pullbackSheafHom r₂)
    let φ₁ : (Scheme.Modules.pullback p₁).obj J₁ ⟶
        (Scheme.Modules.pullback j₁).obj I₁'.sheaf :=
      (pullbackCompIsoOfCommSq (CommSq.mk h₁.symm)).hom.app i₁.ker.sheaf ≫
        (Scheme.Modules.pullback j₁).map (i₁.ker.pullbackSheafHom r₁)
    ∀ (θ₂ : (Scheme.Modules.pullback f₂).obj Ω ⟶ (((Scheme.Modules.pullback p₂).obj J₂)))
      (θ₁ : (Scheme.Modules.pullback f₁).obj Ω ⟶ (Scheme.Modules.pullback p₁).obj J₁),
      θ₁ = (Scheme.Modules.pullbackCongr hf).inv.app Ω ≫
        (Scheme.Modules.pullbackComp u f₂).inv.app Ω ≫
        (Scheme.Modules.pullback u).map θ₂ ≫
        (Scheme.Modules.pullbackComp u p₂).hom.app J₂ ≫
        (Scheme.Modules.pullbackCongr hu).hom.app J₂ ≫
        (Scheme.Modules.pullbackComp p₁ a).inv.app J₂ ≫
        (Scheme.Modules.pullback p₁).map m →
      liftPerturbation q j₂ I₂' f₂ g₂ t₂ (θ₂ ≫ φ₂) →
      liftPerturbation q j₁ I₁' f₁ g₁ t₁ (θ₁ ≫ φ₁) →
      u' ≫ t₂ = t₁ := by
  intro Ω J₂ J₁ I₂' I₁' m φ₂ φ₁ θ₂ θ₁ hθ hA₂ hA₁
  have hJK : i₂.ker.comap a' ≤ i₁.ker := by
    rw [Scheme.IdealSheafData.le_def]
    intro U s hs
    rw [← Scheme.IdealSheafData.sections_eq_ideal (I := i₂.ker.comap a') U] at hs
    rw [← Scheme.IdealSheafData.sections_eq_ideal (I := i₁.ker) U]
    have hrange : s ∈ Set.range (Scheme.Modules.Hom.app
        (i₂.ker.comap a').sheafι (U : T₁'.Opens)) := by
      rw [Scheme.IdealSheafData.range_sheafι_app]
      exact hs
    obtain ⟨t, rfl⟩ := hrange
    let ι₁ : (Scheme.Hom.ker i₁).sheaf ⟶ Scheme.Modules.unit T₁' := i₁.ker.sheafι
    let ι₂ : (i₂.ker.comap a').sheaf ⟶ Scheme.Modules.unit T₁' :=
      (i₂.ker.comap a').sheafι
    have hk' : k ≫ ι₁ = i₂.ker.pullbackSheafHom a' ≫ ι₂ := hk
    have hcomp : ι₂ ≫ cokernel.π ι₁ = 0 := by
      have h1 : i₂.ker.pullbackSheafHom a' ≫ (ι₂ ≫ cokernel.π ι₁) = 0 := by
        calc i₂.ker.pullbackSheafHom a' ≫ (ι₂ ≫ cokernel.π ι₁)
            = (i₂.ker.pullbackSheafHom a' ≫ ι₂) ≫ cokernel.π ι₁ := by rw [Category.assoc]
          _ = (k ≫ ι₁) ≫ cokernel.π ι₁ := by rw [← hk']
          _ = k ≫ (ι₁ ≫ cokernel.π ι₁) := by rw [Category.assoc]
          _ = 0 := by simp [cokernel.condition]
      have h2 : i₂.ker.pullbackSheafHom a' ≫ (ι₂ ≫ cokernel.π ι₁) =
          i₂.ker.pullbackSheafHom a' ≫ 0 := by rw [h1]; simp
      exact (cancel_epi (i₂.ker.pullbackSheafHom a')).mp h2
    let h : (i₂.ker.comap a').sheaf ⟶ (Scheme.Hom.ker i₁).sheaf :=
      Abelian.monoLift ι₁ ι₂ hcomp
    have hh : h ≫ ι₁ = ι₂ := Abelian.monoLift_comp _ _ _
    have hh_app : i₁.ker.sheafι.app (U : T₁'.Opens) (h.app (U : T₁'.Opens) t) =
        (i₂.ker.comap a').sheafι.app (U : T₁'.Opens) t := by
      have := congrArg (fun φ => Scheme.Modules.Hom.app φ (U : T₁'.Opens) t) hh
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at this
      exact this
    rw [← hh_app]
    exact Scheme.IdealSheafData.sheafι_app_mem i₁.ker (U : T₁'.Opens) _
  have hle_chart : I₂'.comap u' ≤ I₁' := by
    have him : I₂'.comap u' = (i₂.ker.comap a').comap r₁ := by
      dsimp only [I₂']
      rw [← Scheme.IdealSheafData.comap_comp (I := i₂.ker),
        hu', Scheme.IdealSheafData.comap_comp (I := i₂.ker)]
    rw [him]
    dsimp only [I₁']
    exact Scheme.IdealSheafData.comap_mono r₁ hJK
  obtain ⟨δ, hδ⟩ := exists_pullback_sheaf_hom_of_comap_le u' I₂' I₁' hle_chart
  have hsurj₁ : Surjective j₁ := by
    haveI : IsClosedImmersion j₁ := hj₁.1
    have hnil : IsNilpotent (Scheme.Hom.ker j₁) := by
      exact ⟨2, by simpa only [pow_two] using hj₁.2⟩
    letI : TauCeti.AlgebraicGeometry.IsThickening j₁ :=
      TauCeti.AlgebraicGeometry.isThickening_of_isNilpotent_ker j₁ hnil
    infer_instance
  -- The ideal paste identity.
  let χ : (Scheme.Modules.pullback u).obj ((Scheme.Modules.pullback j₂).obj I₂'.sheaf) ⟶
      (Scheme.Modules.pullback j₁).obj I₁'.sheaf :=
    (pullbackCompIsoOfCommSq (CommSq.mk he)).hom.app I₂'.sheaf ≫
      (Scheme.Modules.pullback j₁).map δ
  have hpaste :
      (Scheme.Modules.pullbackComp p₁ a).hom.app J₂ ≫
        (Scheme.Modules.pullbackCongr hu).inv.app J₂ ≫
        (Scheme.Modules.pullbackComp u p₂).inv.app J₂ ≫
        (Scheme.Modules.pullback u).map φ₂ ≫ χ =
      (Scheme.Modules.pullback p₁).map m ≫ φ₁ := by
    exact liftTranslate_twoBases_paste i₁ i₂ a a' ha k hk p₁ r₁ j₁ h₁ p₂ r₂ j₂ h₂
      u u' hu hu' he δ hδ

  -- Transfer the target perturbation to the source chart.
  let θtarget : (Scheme.Modules.pullback f₁).obj Ω ⟶
      (Scheme.Modules.pullback (u ≫ j₂)).obj I₂'.sheaf :=
    (Scheme.Modules.pullbackCongr hf).inv.app Ω ≫
      (Scheme.Modules.pullbackComp u f₂).inv.app Ω ≫
      (Scheme.Modules.pullback u).map (θ₂ ≫ φ₂) ≫
      (Scheme.Modules.pullbackComp u j₂).hom.app I₂'.sheaf
  have hθeq : θ₁ ≫ φ₁ =
      θtarget ≫ (Scheme.Modules.pullbackCongr he).hom.app I₂'.sheaf ≫
        (Scheme.Modules.pullbackComp j₁ u').inv.app I₂'.sheaf ≫
        (Scheme.Modules.pullback j₁).map δ := by
    have hθ' : θ₁ ≫ φ₁ =
        (Scheme.Modules.pullbackCongr hf).inv.app Ω ≫
          (Scheme.Modules.pullbackComp u f₂).inv.app Ω ≫
          (Scheme.Modules.pullback u).map θ₂ ≫
          (Scheme.Modules.pullbackComp u p₂).hom.app J₂ ≫
          (Scheme.Modules.pullbackCongr hu).hom.app J₂ ≫
          (Scheme.Modules.pullbackComp p₁ a).inv.app J₂ ≫
          (Scheme.Modules.pullback p₁).map m ≫ φ₁ := by
      have := congrArg (fun f => f ≫ φ₁) hθ
      simpa only [Category.assoc] using this
    have hpm :
        (Scheme.Modules.pullbackComp p₁ a).inv.app J₂ ≫
          ((Scheme.Modules.pullback p₁).map m ≫ φ₁) =
        (Scheme.Modules.pullbackCongr hu).inv.app J₂ ≫
          (Scheme.Modules.pullbackComp u p₂).inv.app J₂ ≫
          (Scheme.Modules.pullback u).map φ₂ ≫
          ((pullbackCompIsoOfCommSq (CommSq.mk he)).hom.app I₂'.sheaf ≫
            (Scheme.Modules.pullback j₁).map δ) := by
      rw [← hpaste]
      rw [← Category.assoc ((Scheme.Modules.pullbackComp p₁ a).inv.app J₂)
        ((Scheme.Modules.pullbackComp p₁ a).hom.app J₂)]
      rw [Iso.inv_hom_id_app]
      rw [Category.id_comp]
    rw [hθ', hpm]
    rw [show (pullbackCompIsoOfCommSq (CommSq.mk he)).hom.app I₂'.sheaf =
        (Scheme.Modules.pullbackComp u j₂).hom.app I₂'.sheaf ≫
          (Scheme.Modules.pullbackCongr he).hom.app I₂'.sheaf ≫
          (Scheme.Modules.pullbackComp j₁ u').inv.app I₂'.sheaf from
      Scheme.Modules.pullbackCompIsoOfCommSq_hom_app _ I₂'.sheaf]
    rw [Iso.hom_inv_id_app_assoc (Scheme.Modules.pullbackCongr hu) J₂]
    rw [Iso.hom_inv_id_app_assoc (Scheme.Modules.pullbackComp u p₂) J₂]
    rw [← Functor.map_comp_assoc (Scheme.Modules.pullback u) θ₂ φ₂]
    dsimp only [θtarget]
    simp only [Category.assoc]
  let θsource : (Scheme.Modules.pullback f₁).obj Ω ⟶
      (Scheme.Modules.pullback j₁).obj I₁'.sheaf :=
    θtarget ≫ (Scheme.Modules.pullbackCongr he).hom.app I₂'.sheaf ≫
      (Scheme.Modules.pullbackComp j₁ u').inv.app I₂'.sheaf ≫
      (Scheme.Modules.pullback j₁).map δ
  have hPulled : liftPerturbation q j₁ I₁' f₁ (u' ≫ g₂) (u' ≫ t₂) θsource := by
    refine liftPerturbation_intro q fun U W hU x => ?_
    intro Ω' dx
    let R := g₂ ⁻¹ᵁ U
    have hR : j₂ ⁻¹ᵁ R ≤ f₂ ⁻¹ᵁ U := preimage_preimage_le_of_comp_eq hg₂ U
    have hlg₁ : j₁ ≫ (u' ≫ g₂) = f₁ := by
      calc j₁ ≫ (u' ≫ g₂) = j₁ ≫ g₁ := by rw [hg₁']
        _ = f₁ := hg₁
    have hW : W ≤ u' ⁻¹ᵁ R :=
      le_preimage_of_preimage_le_of_comp_eq (i := j₁) (a := f₁) (b := u' ≫ g₂)
        hlg₁ hU
    obtain ⟨eg, et, v, hv, hv'⟩ := liftPerturbation_apply q hA₂ U R hR x
    let v' := δ.app W (u'.pullbackSectionsLE I₂'.sheaf R W hW v)
    refine ⟨hW, hW.trans (u'.preimage_mono et), v', ?_, ?_⟩
    · have h1 : (u' ≫ t₂).appLE U W (hW.trans (u'.preimage_mono et)) x =
          u'.appLE R W hW (t₂.appLE U R et x) := by
        rw [← Scheme.Hom.appLE_comp_appLE u' t₂ U R W et hW]
        rfl
      have h2 : (u' ≫ g₂).appLE U W hW x =
          u'.appLE R W hW (g₂.appLE U R eg x) := by
        rw [← Scheme.Hom.appLE_comp_appLE u' g₂ U R W eg hW]
        rfl
      rw [h1, h2, hv, map_add]
      exact congrArg _ (sheafι_app_pullbackSectionsLE u' I₂' I₁' δ hδ R W hW v).symm
    · let M : Y.Modules := (HodgeAtoms.schemeDifferentialPair q).1
      let msec : Γ(M, U) := (HodgeAtoms.schemeDifferentialPair q).2.d x
      have hdx_eq : f₁.pullbackSectionsLE M U (j₁ ⁻¹ᵁ W) hU msec = dx := by
        rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSections_apply]
        rfl
      let Rsmall : A₂.Opens := j₂ ⁻¹ᵁ R
      let P : A₁.Opens := (u ≫ j₂) ⁻¹ᵁ R
      have hP_u : P ≤ u ⁻¹ᵁ Rsmall := le_rfl
      have hP_R : P ≤ (u ≫ j₂) ⁻¹ᵁ R := le_rfl
      have hP_le : P ≤ f₁ ⁻¹ᵁ U := by
        have h := u.preimage_mono hR
        rw [← hf]
        exact h
      have hPj : j₁ ⁻¹ᵁ W ≤ P := by
        dsimp only [P]
        rw [he, Scheme.Hom.comp_preimage]
        exact j₁.preimage_mono hW
      have hpc : (Scheme.Modules.pullbackCongr hf).inv.app Ω =
          (Scheme.Modules.pullbackCongr hf.symm).hom.app Ω := by
        rw [Scheme.Modules.pullbackCongr, Scheme.Modules.pullbackCongr]
        rfl
      have hfull :
          θtarget.app P (f₁.pullbackSectionsLE M U P hP_le msec) =
          (u ≫ j₂).pullbackSectionsLE I₂'.sheaf R P hP_R v := by
        dsimp only [θtarget]
        rw [hpc]
        have hθ₂ :
            (θ₂ ≫ φ₂).app Rsmall
              (f₂.pullbackSectionsLE M U Rsmall hR msec) =
            j₂.pullbackSectionsLE I₂'.sheaf R Rsmall le_rfl v := by
          have hself : j₂.pullbackSectionsLE I₂'.sheaf R Rsmall le_rfl v =
              j₂.pullbackSections I₂'.sheaf R v := by
            dsimp only [Rsmall]
            exact Scheme.Hom.pullbackSectionsLE_self j₂ I₂'.sheaf R v
          rw [hself, Scheme.Hom.pullbackSections_apply j₂ I₂'.sheaf R v]
          have harg : f₂.pullbackSectionsLE M U Rsmall hR msec =
              (((Scheme.Modules.pullback f₂).obj Ω).val.map (homOfLE hR).op)
                (((Scheme.Modules.pullbackPushforwardAdjunction f₂).unit.app Ω).app U
                  ((HodgeAtoms.schemeDifferentialPair q).2.d x)) := by
            simp only [Rsmall, M, msec, Scheme.Hom.pullbackSectionsLE_apply,
              Scheme.Hom.pullbackSections_apply]
            rfl
          rw [harg]
          exact hv'.symm
        have hPre :
            (((Scheme.Modules.pullbackCongr hf.symm).hom.app Ω ≫
              (Scheme.Modules.pullbackComp u f₂).inv.app Ω) |>.app P)
              (f₁.pullbackSectionsLE M U P hP_le msec) =
            u.pullbackSectionsLE (((Scheme.Modules.pullback f₂).obj M)) Rsmall P
              hP_u
              (f₂.pullbackSectionsLE M U Rsmall hR msec) := by
          have h := pullback_regroup_app_pullbackSectionsLE (e := hf.symm) (M := M)
            (δ := 𝟙 (((Scheme.Modules.pullback f₂).obj M))) U Rsmall hR P hP_le
            hP_u msec
          rw [CategoryTheory.Functor.map_id] at h
          simp only [CategoryTheory.Category.comp_id,
            Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
            Scheme.Modules.Hom.id_app, CategoryTheory.ConcreteCategory.id_apply] at h
          exact h
        simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hPre ⊢
        rw [hPre]
        erw [Scheme.Hom.pullbackSectionsLE_naturality (g := u)
          (M := ((Scheme.Modules.pullback f₂).obj M)) (U := Rsmall) (V := P)
          (hV := hP_u)
          (N := (Scheme.Modules.pullback j₂).obj I₂'.sheaf)
          (φ := θ₂ ≫ φ₂)
          (s := f₂.pullbackSectionsLE M U Rsmall hR msec)]
        rw [hθ₂]
        exact Scheme.Hom.pullbackSectionsLE_comp_hom (g := j₂) (M := I₂'.sheaf)
          (U := R) (f := u) (V := Rsmall) (hV := le_rfl) (W := P) (hW := le_rfl)
          (s := v)
      have hfullSections :
          θtarget.app ((u ≫ j₂) ⁻¹ᵁ R)
              (f₁.pullbackSectionsLE M U ((u ≫ j₂) ⁻¹ᵁ R) hP_le msec) =
            (u ≫ j₂).pullbackSections I₂'.sheaf R v := by
        simpa only [P, Scheme.Hom.pullbackSectionsLE_self] using hfull
      have hPjval :
          θtarget.app (j₁ ⁻¹ᵁ W) (f₁.pullbackSectionsLE M U (j₁ ⁻¹ᵁ W) hU msec) =
          (u ≫ j₂).pullbackSectionsLE I₂'.sheaf R (j₁ ⁻¹ᵁ W) hPj v :=
        app_pullbackSectionsLE_of_app_pullbackSections (a := f₁) (k := u ≫ j₂)
          (M := M) (N := I₂'.sheaf) θtarget U R hP_le msec v hfullSections
            (j₁ ⁻¹ᵁ W) hPj hU
      have hreg := pullback_regroup_app_pullbackSectionsLE (e := he) (M := I₂'.sheaf)
        (δ := δ) R W hW (j₁ ⁻¹ᵁ W) hPj (le_rfl : j₁ ⁻¹ᵁ W ≤ j₁ ⁻¹ᵁ W) v
      have hcalc : θsource.app (j₁ ⁻¹ᵁ W) (f₁.pullbackSectionsLE M U (j₁ ⁻¹ᵁ W) hU msec) =
          j₁.pullbackSectionsLE I₁'.sheaf W (j₁ ⁻¹ᵁ W) le_rfl v' := by
        dsimp only [θsource]
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
        rw [hPjval]
        exact hreg
      rw [← hdx_eq]
      rw [hcalc, Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSections_apply]
  have ht₂' : j₁ ≫ (u' ≫ t₂) = f₁ := by
    calc j₁ ≫ (u' ≫ t₂) = (j₁ ≫ u') ≫ t₂ := by rw [Category.assoc]
      _ = (u ≫ j₂) ≫ t₂ := by rw [← he]
      _ = u ≫ (j₂ ≫ t₂) := by rw [Category.assoc]
      _ = u ≫ f₂ := by rw [ht₂]
      _ = f₁ := hf
  have hPulled' : liftPerturbation q j₁ I₁' f₁ g₁ (u' ≫ t₂) (θ₁ ≫ φ₁) := by
    rw [hθeq, ← hg₁']
    exact hPulled
  have hφ₁_exp : φ₁ =
      (Scheme.Modules.pullbackComp p₁ i₁).hom.app i₁.ker.sheaf ≫
        (Scheme.Modules.pullbackCongr h₁.symm).hom.app i₁.ker.sheaf ≫
        (Scheme.Modules.pullbackComp j₁ r₁).inv.app i₁.ker.sheaf ≫
        (Scheme.Modules.pullback j₁).map (i₁.ker.pullbackSheafHom r₁) := by
    dsimp only [φ₁]
    rw [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
    simp only [Category.assoc]
  have hA₁' : liftPerturbation q j₁ I₁' f₁ g₁ t₁
      (θ₁ ≫ ((Scheme.Modules.pullbackComp p₁ i₁).hom.app i₁.ker.sheaf ≫
        (Scheme.Modules.pullbackCongr h₁.symm).hom.app i₁.ker.sheaf ≫
        (Scheme.Modules.pullbackComp j₁ r₁).inv.app i₁.ker.sheaf ≫
        (Scheme.Modules.pullback j₁).map (i₁.ker.pullbackSheafHom r₁))) := by
    rw [← hφ₁_exp]
    exact hA₁
  have hPulled'' : liftPerturbation q j₁ I₁' f₁ g₁ (u' ≫ t₂)
      (θ₁ ≫ ((Scheme.Modules.pullbackComp p₁ i₁).hom.app i₁.ker.sheaf ≫
        (Scheme.Modules.pullbackCongr h₁.symm).hom.app i₁.ker.sheaf ≫
        (Scheme.Modules.pullbackComp j₁ r₁).inv.app i₁.ker.sheaf ≫
        (Scheme.Modules.pullback j₁).map (i₁.ker.pullbackSheafHom r₁))) := by
    rw [← hφ₁_exp]
    exact hPulled'
  exact liftPerturbation_unique q i₁ p₁ r₁ j₁ h₁ hj₁ hI₁ f₁ g₁ (u' ≫ t₂) t₁
    hg₁ ht₂' ht₁ θ₁ hPulled'' hA₁'

end HodgeAtoms.Stack
