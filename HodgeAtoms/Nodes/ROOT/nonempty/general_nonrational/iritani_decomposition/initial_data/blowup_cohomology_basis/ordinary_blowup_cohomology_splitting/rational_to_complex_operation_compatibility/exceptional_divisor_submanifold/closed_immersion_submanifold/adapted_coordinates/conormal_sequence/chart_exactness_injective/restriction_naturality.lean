module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.conormal_to_pullback_differentials_map
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Restriction.Basic

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency.types false in
private lemma conormalToPullbackDifferentialsMap_comp_app_pullbackSections_gen
    {R : Type u} [CommRing R] (W Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of R))
    (i : W ⟶ Y) [IsClosedImmersion i]
    (U : Y.Opens) (s : Γ(i.ker.sheaf, U)) :
    letI : Y.Over (Spec (CommRingCat.of R)) := ⟨pY⟩
    let eCon : Iso (C := W.Modules) i.conormal.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) :=
      i.conormalObjIsoPullbackKer
    Scheme.Modules.Hom.app (eCon.inv ≫ conormalToPullbackDifferentialsMap W Y pY i) (i ⁻¹ᵁ U)
        (i.pullbackSections i.ker.sheaf U s) =
      i.pullbackSections (Y.relativeDifferentials R) U
        ((Y.universalDerivation R).d (X := op U) (i.ker.sheafι.app U s)) := by
  let : Y.Over (Spec (CommRingCat.of R)) := ⟨pY⟩
  let eCon : Iso (C := W.Modules) i.conormal.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) :=
    i.conormalObjIsoPullbackKer
  set Ω := Y.relativeDifferentials R
  set adj := Scheme.Modules.pullbackPushforwardAdjunction i
  set η := adj.unit.app (SheafOfModules.unit Y.ringCatSheaf)
  set I : Y.Modules := Limits.kernel η
  set ψ : I ⟶ (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj Ω) :=
    Classical.choose (ExistsUnique.exists
      (conormalToPullbackDifferentialsAdjointMapExistsUnique W Y pY i))
  have hψ : ∀ (U : Y.Opens) (s : Γ(I, U)),
      ψ.app U s = ((adj.unit.app Ω).app U)
        ((Y.universalDerivation R).d (X := op U) ((Limits.kernel.ι η).app U s)) :=
    Classical.choose_spec (ExistsUnique.exists
      (conormalToPullbackDifferentialsAdjointMapExistsUnique W Y pY i))
  have hsheafι : i.ker.sheafι ≫ η = 0 := by
    rw [← cancel_mono ((Scheme.Modules.pushforward i).map
      (Scheme.Modules.pullbackObjUnitIso i).hom), Limits.zero_comp]
    have η_comp : η ≫ (Scheme.Modules.pushforward i).map (Scheme.Modules.pullbackObjUnitIso i).hom =
        SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom := by
      rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
        Adjunction.homEquiv_unit]
      rfl
    erw [Category.assoc, η_comp]
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.Hom.ext
    funext V
    ext t
    exact (Scheme.Hom.mem_ker_sections_iff i).1 (i.ker.sheafι_app_mem V.unop t)
  let l : i.ker.sheaf ⟶ I := Limits.kernel.lift η i.ker.sheafι hsheafι
  have hiso : eCon.inv ≫ (HodgeAtoms.conormalSheafKernelUnitIso i).hom =
      (Scheme.Modules.pullback i).map l := by
    dsimp [HodgeAtoms.conormalSheafKernelUnitIso, eCon]
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hcomp : eCon.inv ≫ conormalToPullbackDifferentialsMap W Y pY i =
      (adj.homEquiv i.ker.sheaf ((Scheme.Modules.pullback i).obj Ω)).symm (l ≫ ψ) := by
    dsimp [conormalToPullbackDifferentialsMap]
    rw [← Category.assoc, hiso]
    exact (adj.homEquiv_naturality_left_symm l ψ).symm
  dsimp only
  rw [hcomp]
  have hunit := (adj.homEquiv i.ker.sheaf ((Scheme.Modules.pullback i).obj Ω)).apply_symm_apply (l ≫ ψ)
  rw [Adjunction.homEquiv_unit] at hunit
  rw [Scheme.Hom.pullbackSections_apply]
  have h' := congrArg (fun f : i.ker.sheaf ⟶ (Scheme.Modules.pushforward i).obj
      ((Scheme.Modules.pullback i).obj Ω) ↦ f.app U) hunit
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at h'
  have h1 := ConcreteCategory.congr_hom h' s
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1
  have hkl : (Limits.kernel.ι η).app U (l.app U s) = i.ker.sheafι.app U s := by
    have hk := congrArg (fun f : i.ker.sheaf ⟶ SheafOfModules.unit Y.ringCatSheaf ↦ f.app U)
      (Limits.kernel.lift_ι η i.ker.sheafι hsheafι)
    rw [Scheme.Modules.Hom.comp_app] at hk
    exact ConcreteCategory.congr_hom hk s
  refine h1.trans ?_
  rw [ConcreteCategory.comp_apply, hψ U (l.app U s), hkl]
  exact (Scheme.Hom.pullbackSections_apply i Ω U _).symm

set_option backward.isDefEq.respectTransparency.types false in
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.chart_exactness.injective.restriction_naturality"]
theorem conormal_sequence_chart_exactness_restriction_naturality
    {R : Type u} [CommRing R] (W Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of R))
    (pW : W ⟶ Spec (CommRingCat.of R))
    (i : W ⟶ Y)
    (hcomp : i ≫ pY = pW)
    [IsClosedImmersion i]
    (U : Y.Opens) :
    let V : W.Opens := i ⁻¹ᵁ U
    let iU : (V : Scheme) ⟶ (U : Scheme) := i ∣_ U
    letI : IsClosedImmersion iU := by infer_instance
    Function.Injective
        ((conormalToPullbackDifferentialsMap (V : Scheme) (U : Scheme)
          (U.ι ≫ pY) iU).app ⊤) →
      Function.Injective
        ((conormalToPullbackDifferentialsMap W Y pY i).app V) := by
  intro V iU hInj
  let : Y.Over (Spec (CommRingCat.of R)) := ⟨pY⟩
  let : (U : Scheme).Over (Spec (CommRingCat.of R)) := ⟨U.ι ≫ pY⟩
  have : U.ι.IsOver (Spec (CommRingCat.of R)) := ⟨rfl⟩
  have hsq_eq : iU ≫ U.ι = V.ι ≫ i := morphismRestrict_ι i U
  let sq : CommSq iU V.ι U.ι i := ⟨hsq_eq⟩
  let θ := Scheme.Modules.pullbackCompIsoOfCommSq sq
  have hsymm : ∀ {X : Scheme.{u}} (I : X.IdealSheafData) (O : X.Opens) (x : I.sections O),
      I.sheafι.app O ((I.sheafSectionsEquiv O).symm x) = x.1 := fun I O x => by
    rw [← Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply, LinearEquiv.apply_symm_apply]
  -- Step 1: Identify `iU.ker.sheaf` with `(i.ker.sheaf).restrict U.ι` via `U.ι.appIso`.
  have hker_iff : ∀ (W' : (U : Scheme).Opens) (a : Γ(U, W')),
      (U.ι.appIso W').inv a ∈ i.ker.sections (U.ι ''ᵁ W') ↔ a ∈ iU.ker.sections W' := by
    intro W' a
    rw [Scheme.Hom.mem_ker_sections_iff, Scheme.Hom.mem_ker_sections_iff]
    have hpre : i ⁻¹ᵁ (U.ι ''ᵁ W') = V.ι ''ᵁ (iU ⁻¹ᵁ W') := by
      ext x
      constructor
      · intro hx
        obtain ⟨u, huW', hu⟩ := hx
        have hxV : x ∈ V := by
          change i x ∈ U
          rw [← hu]
          exact u.2
        refine ⟨⟨x, hxV⟩, ?_, rfl⟩
        change iU ⟨x, hxV⟩ ∈ W'
        have h1 : U.ι (iU ⟨x, hxV⟩) = U.ι u := by
          have := congrArg (fun φ => φ ⟨x, hxV⟩) hsq_eq
          simpa [Scheme.Hom.comp_apply] using this.trans hu.symm
        exact (U.ι.isOpenEmbedding.injective h1) ▸ huW'
      · rintro ⟨v, hv, rfl⟩
        refine ⟨iU v, hv, ?_⟩
        simpa [Scheme.Hom.comp_apply] using congrArg (fun φ => φ v) hsq_eq
    have hcomm_app :
        (U.ι.appIso W').inv ≫ i.app (U.ι ''ᵁ W') ≫
          W.presheaf.map (eqToHom hpre.symm).op ≫ (V.ι.appIso (iU ⁻¹ᵁ W')).hom =
        iU.app W' := by
      rw [← cancel_epi (U.ι.appIso W').hom, Iso.hom_inv_id_assoc]
      have hLE_eq : ∀ {A B : Scheme.{u}} {f g : A ⟶ B} (h : f = g) (O₁ : B.Opens) (O₂ : A.Opens)
          (h1 : O₂ ≤ f ⁻¹ᵁ O₁) (h2 : O₂ ≤ g ⁻¹ᵁ O₁), f.appLE O₁ O₂ h1 = g.appLE O₁ O₂ h2 := by
        intro A B f g h
        subst h
        intros
        rfl
      have hL : (U.ι.appIso W').hom ≫ iU.app W' =
          (iU ≫ U.ι).appLE (U.ι ''ᵁ W') (iU ⁻¹ᵁ W') (by
            intro x hx; change U.ι (iU x) ∈ U.ι ''ᵁ W'; exact ⟨iU x, hx, rfl⟩) := by
        have h1 : (U.ι.appIso W').hom =
            U.ι.appLE (U.ι ''ᵁ W') W' (U.ι.preimage_image_eq W').ge := by
          rw [Scheme.Hom.appIso_hom]; rfl
        rw [h1, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
      have hR : i.app (U.ι ''ᵁ W') ≫ W.presheaf.map (eqToHom hpre.symm).op ≫
            (V.ι.appIso (iU ⁻¹ᵁ W')).hom =
          (V.ι ≫ i).appLE (U.ι ''ᵁ W') (iU ⁻¹ᵁ W') (by
            intro x hx
            change i (V.ι x) ∈ U.ι ''ᵁ W'
            have : i (V.ι x) = U.ι (iU x) := by
              simpa [Scheme.Hom.comp_apply] using (congrArg (fun φ => φ x) hsq_eq).symm
            rw [this]
            exact ⟨iU x, hx, rfl⟩) := by
        have h1 : i.app (U.ι ''ᵁ W') ≫ W.presheaf.map (eqToHom hpre.symm).op =
            i.appLE (U.ι ''ᵁ W') (V.ι ''ᵁ (iU ⁻¹ᵁ W')) hpre.ge := rfl
        have h2 : (V.ι.appIso (iU ⁻¹ᵁ W')).hom =
            V.ι.appLE (V.ι ''ᵁ (iU ⁻¹ᵁ W')) (iU ⁻¹ᵁ W') (V.ι.preimage_image_eq _).ge := by
          rw [Scheme.Hom.appIso_hom]; rfl
        rw [← Category.assoc, h1, h2, Scheme.Hom.appLE_comp_appLE]
      rw [hL, hR]
      exact hLE_eq hsq_eq.symm _ _ _ _
    have hval := ConcreteCategory.congr_hom hcomm_app a
    simp only [ConcreteCategory.comp_apply] at hval
    constructor
    · intro h
      rw [← hval, h, map_zero, map_zero]
    · intro h
      rw [h] at hval
      have h1 := (ConcreteCategory.bijective_of_isIso (V.ι.appIso (iU ⁻¹ᵁ W')).hom).injective
        (hval.trans (map_zero _).symm)
      exact (ConcreteCategory.bijective_of_isIso (W.presheaf.map (eqToHom hpre.symm).op)).injective
        (h1.trans (map_zero _).symm)
  have hker_mem_hom : ∀ (W' : (U : Scheme).Opens) (s : Γ(iU.ker.sheaf, W')),
      (U.ι.appIso W').inv (iU.ker.sheafι.app W' s) ∈ i.ker.sections (U.ι ''ᵁ W') := fun W' s =>
    (hker_iff W' _).mpr (iU.ker.sheafι_app_mem W' s)
  have hker_mem_inv : ∀ (W' : (U : Scheme).Opens) (t : Γ(i.ker.sheaf, U.ι ''ᵁ W')),
      (U.ι.appIso W').hom (i.ker.sheafι.app (U.ι ''ᵁ W') t) ∈ iU.ker.sections W' := fun W' t => by
    rw [← hker_iff W', Iso.hom_inv_id_apply]
    exact i.ker.sheafι_app_mem (U.ι ''ᵁ W') t
  let fHom : ∀ W' : (U : Scheme).Opens, Γ(iU.ker.sheaf, W') →+ Γ((i.ker.sheaf).restrict U.ι, W') :=
    fun W' =>
      { toFun := fun s => (i.ker.sheaf.restrictAppIso U.ι W').inv
          ((i.ker.sheafSectionsEquiv (U.ι ''ᵁ W')).symm
            ⟨(U.ι.appIso W').inv (iU.ker.sheafι.app W' s), hker_mem_hom W' s⟩)
        map_zero' := by
          have h0 : (⟨(U.ι.appIso W').inv (iU.ker.sheafι.app W' 0), hker_mem_hom W' 0⟩ :
              i.ker.sections (U.ι ''ᵁ W')) = 0 := Subtype.ext (by simp; rfl)
          rw [h0, map_zero, map_zero]
        map_add' := fun s₁ s₂ => by
          have ha : (⟨(U.ι.appIso W').inv (iU.ker.sheafι.app W' (s₁ + s₂)),
              hker_mem_hom W' (s₁ + s₂)⟩ : i.ker.sections (U.ι ''ᵁ W')) =
              ⟨(U.ι.appIso W').inv (iU.ker.sheafι.app W' s₁), hker_mem_hom W' s₁⟩ +
              ⟨(U.ι.appIso W').inv (iU.ker.sheafι.app W' s₂), hker_mem_hom W' s₂⟩ :=
            Subtype.ext (by simp; rfl)
          rw [ha, map_add, map_add] }
  let eKer₀Hom : iU.ker.sheaf ⟶ (i.ker.sheaf).restrict U.ι :=
    ⟨PresheafOfModules.homMk
      { app := fun W' => AddCommGrpCat.ofHom (fHom W'.unop)
        naturality := fun {W₁ W₂} j => by
          ext s
          apply (ConcreteCategory.bijective_of_isIso
            (i.ker.sheaf.restrictAppIso U.ι W₂.unop).hom).injective
          apply (i.ker.sheafSectionsEquiv (U.ι ''ᵁ W₂.unop)).injective
          apply Subtype.ext
          rw [Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply,
            Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply]
          change i.ker.sheafι.app (U.ι ''ᵁ W₂.unop)
              ((i.ker.sheaf.restrictAppIso U.ι W₂.unop).hom (fHom W₂.unop
                (iU.ker.sheaf.presheaf.map j s))) =
            i.ker.sheafι.app (U.ι ''ᵁ W₂.unop)
              ((i.ker.sheaf.restrictAppIso U.ι W₂.unop).hom
                (((i.ker.sheaf).restrict U.ι).presheaf.map j (fHom W₁.unop s)))
          have h2 : (i.ker.sheaf.restrictAppIso U.ι W₂.unop).hom
              (((i.ker.sheaf).restrict U.ι).presheaf.map j (fHom W₁.unop s)) =
              i.ker.sheaf.presheaf.map (U.ι.opensFunctor.map j.unop).op
                ((i.ker.sheaf.restrictAppIso U.ι W₁.unop).hom (fHom W₁.unop s)) := rfl
          rw [h2, Scheme.IdealSheafData.sheafι_app_map]
          simp only [fHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Iso.inv_hom_id_apply, hsymm]
          have hmapU : iU.ker.sheafι.app W₂.unop (iU.ker.sheaf.presheaf.map j s) =
              (U : Scheme).presheaf.map j (iU.ker.sheafι.app W₁.unop s) :=
            Scheme.IdealSheafData.sheafι_app_map (I := iU.ker) j.unop s
          rw [hmapU]
          exact ConcreteCategory.congr_hom (U.ι.appIso_inv_naturality j)
            (iU.ker.sheafι.app W₁.unop s) }
      (fun W' r s => by
        apply (ConcreteCategory.bijective_of_isIso
          (i.ker.sheaf.restrictAppIso U.ι W'.unop).hom).injective
        apply (i.ker.sheafSectionsEquiv (U.ι ''ᵁ W'.unop)).injective
        apply Subtype.ext
        rw [Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply,
          Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply]
        let r' : Γ(U, W'.unop) := r
        let s' : Γ(iU.ker.sheaf, W'.unop) := s
        change i.ker.sheafι.app (U.ι ''ᵁ W'.unop)
            ((i.ker.sheaf.restrictAppIso U.ι W'.unop).hom (fHom W'.unop (r' • s'))) =
          i.ker.sheafι.app (U.ι ''ᵁ W'.unop)
            ((i.ker.sheaf.restrictAppIso U.ι W'.unop).hom (r' • fHom W'.unop s'))
        have hr : (i.ker.sheaf.restrictAppIso U.ι W'.unop).hom (r' • fHom W'.unop s') =
            (U.ι.appIso W'.unop).inv r' •
              (i.ker.sheaf.restrictAppIso U.ι W'.unop).hom (fHom W'.unop s') := rfl
        rw [hr, Scheme.Modules.Hom.app_smul]
        simp only [fHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Iso.inv_hom_id_apply, hsymm,
          Scheme.Modules.Hom.app_smul]
        let a : Γ(U, W'.unop) := iU.ker.sheafι.app W'.unop s'
        change (U.ι.appIso W'.unop).inv (r' * a) =
          (U.ι.appIso W'.unop).inv r' * (U.ι.appIso W'.unop).inv a
        exact map_mul _ _ _)⟩
  let fInv : ∀ W' : (U : Scheme).Opens, Γ((i.ker.sheaf).restrict U.ι, W') →+ Γ(iU.ker.sheaf, W') :=
    fun W' =>
      { toFun := fun t => (iU.ker.sheafSectionsEquiv W').symm
          ⟨(U.ι.appIso W').hom (i.ker.sheafι.app (U.ι ''ᵁ W')
            ((i.ker.sheaf.restrictAppIso U.ι W').hom t)), hker_mem_inv W' _⟩
        map_zero' := by
          have h0 : (⟨(U.ι.appIso W').hom (i.ker.sheafι.app (U.ι ''ᵁ W')
              ((i.ker.sheaf.restrictAppIso U.ι W').hom 0)), hker_mem_inv W' _⟩ :
              iU.ker.sections W') = 0 := Subtype.ext (by simp; rfl)
          rw [h0, map_zero]
        map_add' := fun t₁ t₂ => by
          have ha : (⟨(U.ι.appIso W').hom (i.ker.sheafι.app (U.ι ''ᵁ W')
              ((i.ker.sheaf.restrictAppIso U.ι W').hom (t₁ + t₂))), hker_mem_inv W' _⟩ :
              iU.ker.sections W') =
              ⟨(U.ι.appIso W').hom (i.ker.sheafι.app (U.ι ''ᵁ W')
                ((i.ker.sheaf.restrictAppIso U.ι W').hom t₁)), hker_mem_inv W' _⟩ +
              ⟨(U.ι.appIso W').hom (i.ker.sheafι.app (U.ι ''ᵁ W')
                ((i.ker.sheaf.restrictAppIso U.ι W').hom t₂)), hker_mem_inv W' _⟩ :=
            Subtype.ext (by simp; rfl)
          rw [ha, map_add] }
  let eKer₀Inv : (i.ker.sheaf).restrict U.ι ⟶ iU.ker.sheaf :=
    ⟨PresheafOfModules.homMk
      { app := fun W' => AddCommGrpCat.ofHom (fInv W'.unop)
        naturality := fun {W₁ W₂} j => by
          ext t
          apply (iU.ker.sheafSectionsEquiv W₂.unop).injective
          apply Subtype.ext
          rw [Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply,
            Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply]
          change iU.ker.sheafι.app W₂.unop
              (fInv W₂.unop (((i.ker.sheaf).restrict U.ι).presheaf.map j t)) =
            iU.ker.sheafι.app W₂.unop (iU.ker.sheaf.presheaf.map j (fInv W₁.unop t))
          have h2 : (i.ker.sheaf.restrictAppIso U.ι W₂.unop).hom
              (((i.ker.sheaf).restrict U.ι).presheaf.map j t) =
              i.ker.sheaf.presheaf.map (U.ι.opensFunctor.map j.unop).op
                ((i.ker.sheaf.restrictAppIso U.ι W₁.unop).hom t) := rfl
          have hmap : iU.ker.sheafι.app W₂.unop (iU.ker.sheaf.presheaf.map j (fInv W₁.unop t)) =
              (U : Scheme).presheaf.map j (iU.ker.sheafι.app W₁.unop (fInv W₁.unop t)) :=
            Scheme.IdealSheafData.sheafι_app_map (I := iU.ker) j.unop (fInv W₁.unop t)
          refine Eq.trans ?_ hmap.symm
          simp only [fInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hsymm, h2]
          have hmapY := Scheme.IdealSheafData.sheafι_app_map (I := i.ker)
            (U.ι.opensFunctor.map j.unop) ((i.ker.sheaf.restrictAppIso U.ι W₁.unop).hom t)
          rw [hmapY]
          exact ConcreteCategory.congr_hom (U.ι.appIso_hom_naturality j)
            (i.ker.sheafι.app (U.ι ''ᵁ W₁.unop)
              ((i.ker.sheaf.restrictAppIso U.ι W₁.unop).hom t)) }
      (fun W' r t => by
        apply (iU.ker.sheafSectionsEquiv W'.unop).injective
        apply Subtype.ext
        rw [Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply,
          Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply]
        let r' : Γ(U, W'.unop) := r
        let t' : Γ((i.ker.sheaf).restrict U.ι, W'.unop) := t
        change iU.ker.sheafι.app W'.unop (fInv W'.unop (r' • t')) =
          iU.ker.sheafι.app W'.unop (r' • fInv W'.unop t')
        have hr : (i.ker.sheaf.restrictAppIso U.ι W'.unop).hom (r' • t') =
            (U.ι.appIso W'.unop).inv r' • (i.ker.sheaf.restrictAppIso U.ι W'.unop).hom t' := rfl
        rw [Scheme.Modules.Hom.app_smul]
        simp only [fInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hsymm, hr,
          Scheme.Modules.Hom.app_smul]
        change (U.ι.appIso W'.unop).hom ((U.ι.appIso W'.unop).inv r' * _) =
          r' * (U.ι.appIso W'.unop).hom _
        rw [map_mul, Iso.inv_hom_id_apply])⟩
  let eKer₀ : iU.ker.sheaf ≅ (i.ker.sheaf).restrict U.ι :=
    { hom := eKer₀Hom
      inv := eKer₀Inv
      hom_inv_id := by
        apply Scheme.Modules.hom_ext
        intro W'
        ext s
        apply (iU.ker.sheafSectionsEquiv W').injective
        apply Subtype.ext
        rw [Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply,
          Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply]
        change iU.ker.sheafι.app W' (fInv W' (fHom W' s)) = iU.ker.sheafι.app W' s
        simp only [fInv, fHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hsymm, Iso.inv_hom_id_apply]
      inv_hom_id := by
        apply Scheme.Modules.hom_ext
        intro W'
        ext t
        apply (ConcreteCategory.bijective_of_isIso
          (i.ker.sheaf.restrictAppIso U.ι W').hom).injective
        apply (i.ker.sheafSectionsEquiv (U.ι ''ᵁ W')).injective
        apply Subtype.ext
        rw [Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply,
          Scheme.IdealSheafData.coe_sheafSectionsEquiv_apply]
        change i.ker.sheafι.app (U.ι ''ᵁ W')
            ((i.ker.sheaf.restrictAppIso U.ι W').hom (fHom W' (fInv W' t))) =
          i.ker.sheafι.app (U.ι ''ᵁ W') ((i.ker.sheaf.restrictAppIso U.ι W').hom t)
        simp only [fHom, fInv, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Iso.inv_hom_id_apply, hsymm,
          Iso.hom_inv_id_apply] }
  -- Step 2: Build sheaf isos `α`, `β` on `(V : Scheme)` and check compatibility on pulled-back sections.
  let eKer : iU.ker.sheaf ≅ (Scheme.Modules.pullback U.ι).obj i.ker.sheaf :=
    eKer₀ ≪≫ (Scheme.Modules.restrictFunctorIsoPullback U.ι).app i.ker.sheaf
  let eΩ : (U : Scheme).relativeDifferentials R ≅
      (Scheme.Modules.pullback U.ι).obj (Y.relativeDifferentials R) :=
    (TauCeti.AlgebraicGeometry.relativeDifferentialsRestrictIso R U.ι).symm ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback U.ι).app (Y.relativeDifferentials R)
  let α : (Scheme.Modules.pullback iU).obj iU.ker.sheaf ≅
      (Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) :=
    (Scheme.Modules.pullback iU).mapIso eKer ≪≫ θ.app i.ker.sheaf
  let β : (Scheme.Modules.pullback iU).obj ((U : Scheme).relativeDifferentials R) ≅
      (Scheme.Modules.pullback V.ι).obj ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials R)) :=
    (Scheme.Modules.pullback iU).mapIso eΩ ≪≫ θ.app (Y.relativeDifferentials R)
  let eCon : Iso (C := W.Modules) i.conormal.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) :=
    i.conormalObjIsoPullbackKer
  let eConU : Iso (C := (V : Scheme).Modules) iU.conormal.obj
      ((Scheme.Modules.pullback iU).obj iU.ker.sheaf) := iU.conormalObjIsoPullbackKer
  let fKer : Quiver.Hom (V := W.Modules) ((Scheme.Modules.pullback i).obj i.ker.sheaf)
      ((Scheme.Modules.pullback i).obj (Y.relativeDifferentials R)) :=
    eCon.inv ≫ conormalToPullbackDifferentialsMap W Y pY i
  let fUKer : Quiver.Hom (V := (V : Scheme).Modules) ((Scheme.Modules.pullback iU).obj iU.ker.sheaf)
      ((Scheme.Modules.pullback iU).obj ((U : Scheme).relativeDifferentials R)) :=
    eConU.inv ≫ conormalToPullbackDifferentialsMap (V : Scheme) (U : Scheme) (U.ι ≫ pY) iU
  have hsquare : α.hom ≫ (Scheme.Modules.pullback V.ι).map fKer = fUKer ≫ β.hom := by
    apply Scheme.Modules.pullback_hom_ext
    intro W' s
    let s' : Γ(i.ker.sheaf, U.ι ''ᵁ W') :=
      (i.ker.sheafSectionsEquiv (U.ι ''ᵁ W')).symm
        ⟨(U.ι.appIso W').inv (iU.ker.sheafι.app W' s), hker_mem_hom W' s⟩
    have hs'_val : i.ker.sheafι.app (U.ι ''ᵁ W') s' =
        (U.ι.appIso W').inv (iU.ker.sheafι.app W' s) := hsymm i.ker (U.ι ''ᵁ W') _
    have heKer_s : eKer.hom.app W' s =
        U.ι.pullbackSectionsLE i.ker.sheaf (U.ι ''ᵁ W') W' (U.ι.preimage_image_eq W').ge s' := by
      have h0 : eKer.hom.app W' s =
          ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app i.ker.sheaf).app W'
            (fHom W' s) :=
        ConcreteCategory.congr_hom
          (Scheme.Modules.Hom.comp_app eKer₀.hom
            ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app i.ker.sheaf) (U := W')) s
      rw [h0]
      exact Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv _ U.ι W' s'
    have heΩ_d : eΩ.hom.app W' ((U.toScheme.universalDerivation R).d (X := op W')
        (iU.ker.sheafι.app W' s)) =
        U.ι.pullbackSectionsLE (Y.relativeDifferentials R) (U.ι ''ᵁ W') W'
          (U.ι.preimage_image_eq W').ge
          ((Y.universalDerivation R).d (X := op (U.ι ''ᵁ W')) (i.ker.sheafι.app (U.ι ''ᵁ W') s')) := by
      have h0 : eΩ.hom.app W' ((U.toScheme.universalDerivation R).d (X := op W')
          (iU.ker.sheafι.app W' s)) =
          ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app
            (Y.relativeDifferentials R)).app W'
          ((TauCeti.AlgebraicGeometry.relativeDifferentialsRestrictIso R U.ι).inv.app W'
            ((U.toScheme.universalDerivation R).d (X := op W') (iU.ker.sheafι.app W' s))) :=
        ConcreteCategory.congr_hom
          (Scheme.Modules.Hom.comp_app
            (TauCeti.AlgebraicGeometry.relativeDifferentialsRestrictIso R U.ι).inv
            ((Scheme.Modules.restrictFunctorIsoPullback U.ι).hom.app (Y.relativeDifferentials R))
            (U := W')) _
      rw [h0, TauCeti.AlgebraicGeometry.relativeDifferentialsRestrictIso_inv_app_d, ← hs'_val]
      exact Scheme.Modules.restrictFunctorIsoPullback_hom_app_restrictAppIso_inv
        (Y.relativeDifferentials R) U.ι W' _
    have hO' : iU ⁻¹ᵁ W' ≤ V.ι ⁻¹ᵁ (i ⁻¹ᵁ (U.ι ''ᵁ W')) := by
      intro v hv
      change i (V.ι v) ∈ U.ι ''ᵁ W'
      have h1 : i (V.ι v) = U.ι (iU v) := by
        simpa [Scheme.Hom.comp_apply] using (congrArg (fun φ => φ v) hsq_eq).symm
      rw [h1]
      exact ⟨iU v, hv, rfl⟩
    -- Evaluate LHS
    have hLHS : (α.hom ≫ (Scheme.Modules.pullback V.ι).map fKer).app (iU ⁻¹ᵁ W')
        (iU.pullbackSections iU.ker.sheaf W' s) =
        V.ι.pullbackSectionsLE _ (i ⁻¹ᵁ (U.ι ''ᵁ W')) (iU ⁻¹ᵁ W') hO'
          (i.pullbackSections (Y.relativeDifferentials R) (U.ι ''ᵁ W')
            ((Y.universalDerivation R).d (X := op (U.ι ''ᵁ W'))
              (i.ker.sheafι.app (U.ι ''ᵁ W') s'))) := by
      simp only [α, θ, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Scheme.Modules.Hom.comp_app,
        ConcreteCategory.comp_apply]
      rw [Scheme.Hom.pullbackSections_naturality, heKer_s, ← Scheme.Hom.pullbackSectionsLE_self iU]
      rw [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE sq i.ker.sheaf
        (U.ι ''ᵁ W') W' (U.ι.preimage_image_eq W').ge (i ⁻¹ᵁ (U.ι ''ᵁ W')) le_rfl
        (iU ⁻¹ᵁ W') le_rfl hO' s']
      rw [Scheme.Hom.pullbackSectionsLE_naturality, Scheme.Hom.pullbackSectionsLE_self]
      rw [conormalToPullbackDifferentialsMap_comp_app_pullbackSections_gen W Y pY i (U.ι ''ᵁ W') s']
    -- Evaluate RHS
    have hRHS : (fUKer ≫ β.hom).app (iU ⁻¹ᵁ W') (iU.pullbackSections iU.ker.sheaf W' s) =
        V.ι.pullbackSectionsLE _ (i ⁻¹ᵁ (U.ι ''ᵁ W')) (iU ⁻¹ᵁ W') hO'
          (i.pullbackSections (Y.relativeDifferentials R) (U.ι ''ᵁ W')
            ((Y.universalDerivation R).d (X := op (U.ι ''ᵁ W'))
              (i.ker.sheafι.app (U.ι ''ᵁ W') s'))) := by
      simp only [β, θ, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Scheme.Modules.Hom.comp_app,
        ConcreteCategory.comp_apply]
      rw [conormalToPullbackDifferentialsMap_comp_app_pullbackSections_gen
        (V : Scheme) (U : Scheme) (U.ι ≫ pY) iU W' s]
      rw [Scheme.Hom.pullbackSections_naturality, heΩ_d, ← Scheme.Hom.pullbackSectionsLE_self iU]
      rw [Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE sq
        (Y.relativeDifferentials R) (U.ι ''ᵁ W') W' (U.ι.preimage_image_eq W').ge
        (i ⁻¹ᵁ (U.ι ''ᵁ W')) le_rfl (iU ⁻¹ᵁ W') le_rfl hO' _]
      rw [Scheme.Hom.pullbackSectionsLE_self]
    exact hLHS.trans hRHS.symm
  -- Step 3: Transfer injectivity at `⊤` on `V` back to `V` on `W`.
  have hfUKer_inj : Function.Injective (fUKer.app ⊤) := by
    intro x y hxy
    have hx : fUKer.app ⊤ x =
        (conormalToPullbackDifferentialsMap (V : Scheme) (U : Scheme) (U.ι ≫ pY) iU).app ⊤
          (eConU.inv.app ⊤ x) :=
      ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app eConU.inv _ (U := ⊤)) x
    have hy : fUKer.app ⊤ y =
        (conormalToPullbackDifferentialsMap (V : Scheme) (U : Scheme) (U.ι ≫ pY) iU).app ⊤
          (eConU.inv.app ⊤ y) :=
      ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app eConU.inv _ (U := ⊤)) y
    rw [hx, hy] at hxy
    exact (ConcreteCategory.bijective_of_isIso (eConU.inv.app ⊤)).injective (hInj hxy)
  have hpb_fKer_inj : Function.Injective (((Scheme.Modules.pullback V.ι).map fKer).app ⊤) := by
    intro x y hxy
    obtain ⟨x', rfl⟩ := (ConcreteCategory.bijective_of_isIso (α.hom.app ⊤)).surjective x
    obtain ⟨y', rfl⟩ := (ConcreteCategory.bijective_of_isIso (α.hom.app ⊤)).surjective y
    have h1 := congrArg (fun φ => φ.app ⊤ x') hsquare
    have h2 := congrArg (fun φ => φ.app ⊤ y') hsquare
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1 h2
    have h3 : β.hom.app ⊤ (fUKer.app ⊤ x') = β.hom.app ⊤ (fUKer.app ⊤ y') := by
      rw [← h1, ← h2, hxy]
    have h4 := hfUKer_inj ((ConcreteCategory.bijective_of_isIso (β.hom.app ⊤)).injective h3)
    rw [h4]
  have hfKer_inj : Function.Injective (fKer.app V) := by
    intro x y hxy
    have hpb_x := Scheme.Hom.pullbackSectionsLE_naturality V.ι _ V ⊤ (by simp) fKer x
    have hpb_y := Scheme.Hom.pullbackSectionsLE_naturality V.ι _ V ⊤ (by simp) fKer y
    have h1 : ((Scheme.Modules.pullback V.ι).map fKer).app ⊤
        (V.ι.pullbackSectionsLE _ V ⊤ (by simp) x) =
        ((Scheme.Modules.pullback V.ι).map fKer).app ⊤
        (V.ι.pullbackSectionsLE _ V ⊤ (by simp) y) := by
      rw [hpb_x, hpb_y, hxy]
    exact (Scheme.Modules.bijective_pullbackSectionsLE_ι _ V ⊤ rfl).injective (hpb_fKer_inj h1)
  intro x y hxy
  have hcomp_app : ∀ z, fKer.app V (eCon.hom.app V z) =
      (conormalToPullbackDifferentialsMap W Y pY i).app V z := fun z => by
    have h0 : (eCon.hom ≫ fKer).app V z =
        (conormalToPullbackDifferentialsMap W Y pY i).app V z := by
      change (eCon.hom ≫ eCon.inv ≫ conormalToPullbackDifferentialsMap W Y pY i).app V z = _
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    exact (ConcreteCategory.congr_hom (Scheme.Modules.Hom.comp_app eCon.hom fKer (U := V)) z).symm.trans h0
  have h1 : fKer.app V (eCon.hom.app V x) = fKer.app V (eCon.hom.app V y) := by
    rw [hcomp_app x, hcomp_app y, hxy]
  exact (ConcreteCategory.bijective_of_isIso (eCon.hom.app V)).injective (hfKer_inj h1)

end HodgeAtoms
