module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_epi
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.conormal_to_pullback_differentials_map
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.dual_weight_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.ClosedImmersion

public noncomputable section
open CategoryTheory AlgebraicGeometry HodgeAtoms.Stack _root_.AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency.types false in
/-- The class of an ideal section maps to its differential after restriction. -/
theorem conormalDifferentialGenerator (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left] :
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    let Ω := Y.scheme.relativeDifferentials ℂ
    let z := conormalToPullbackDifferentialsMap F.scheme Y.scheme Y.structureMap i.left
    let eCon := i.left.conormalObjIsoPullbackKer
    ∀ (U : Y.scheme.Opens) (s : Γ(i.left.ker.sheaf, U)),
      Scheme.Modules.Hom.app (eCon.inv ≫ z) (i.left ⁻¹ᵁ U)
          (i.left.pullbackSections i.left.ker.sheaf U s) =
        i.left.pullbackSections Ω U
          ((Y.scheme.universalDerivation ℂ).d (X := Opposite.op U)
            (i.left.ker.sheafι.app U s)) := by
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  intro Ω z eCon U s
  set adj := Scheme.Modules.pullbackPushforwardAdjunction i.left
  set η := adj.unit.app (SheafOfModules.unit Y.scheme.ringCatSheaf)
  set I : Y.scheme.Modules := Limits.kernel η
  set ψ : I ⟶ (Scheme.Modules.pushforward i.left).obj
      ((Scheme.Modules.pullback i.left).obj Ω) :=
    Classical.choose (ExistsUnique.exists
      (conormalToPullbackDifferentialsAdjointMapExistsUnique
        F.scheme Y.scheme Y.structureMap i.left))
  have hψ : ∀ (U : Y.scheme.Opens) (s : Γ(I, U)),
      ψ.app U s = ((adj.unit.app Ω).app U)
        ((Y.scheme.universalDerivation ℂ).d (X := Opposite.op U)
          ((Limits.kernel.ι η).app U s)) :=
    Classical.choose_spec (ExistsUnique.exists
      (conormalToPullbackDifferentialsAdjointMapExistsUnique
        F.scheme Y.scheme Y.structureMap i.left))
  have hsheafι : i.left.ker.sheafι ≫ η = 0 := by
    rw [← cancel_mono ((Scheme.Modules.pushforward i.left).map
      (Scheme.Modules.pullbackObjUnitIso i.left).hom), Limits.zero_comp]
    have η_comp : η ≫ (Scheme.Modules.pushforward i.left).map
          (Scheme.Modules.pullbackObjUnitIso i.left).hom =
        SheafOfModules.unitToPushforwardObjUnit i.left.toRingCatSheafHom := by
      rw [← Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom,
        Adjunction.homEquiv_unit]
      rfl
    erw [Category.assoc, η_comp]
    apply SheafOfModules.Hom.ext
    apply PresheafOfModules.Hom.ext
    funext V
    ext t
    exact (Scheme.Hom.mem_ker_sections_iff i.left).1
      (i.left.ker.sheafι_app_mem V.unop t)
  let l : i.left.ker.sheaf ⟶ I := Limits.kernel.lift η i.left.ker.sheafι hsheafι
  have hiso : eCon.inv ≫ (HodgeAtoms.conormalSheafKernelUnitIso i.left).hom =
      (Scheme.Modules.pullback i.left).map l := by
    show eCon.inv ≫ (eCon.hom ≫ (Scheme.Modules.pullback i.left).map l) =
      (Scheme.Modules.pullback i.left).map l
    rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hcomp : eCon.inv ≫ z =
      (adj.homEquiv i.left.ker.sheaf ((Scheme.Modules.pullback i.left).obj Ω)).symm
        (l ≫ ψ) := by
    show eCon.inv ≫ ((HodgeAtoms.conormalSheafKernelUnitIso i.left).hom ≫
        (adj.homEquiv I ((Scheme.Modules.pullback i.left).obj Ω)).symm ψ) =
      (adj.homEquiv i.left.ker.sheaf ((Scheme.Modules.pullback i.left).obj Ω)).symm
        (l ≫ ψ)
    rw [← Category.assoc, hiso]
    exact (adj.homEquiv_naturality_left_symm l ψ).symm
  rw [hcomp]
  have hunit := (adj.homEquiv i.left.ker.sheaf
    ((Scheme.Modules.pullback i.left).obj Ω)).apply_symm_apply (l ≫ ψ)
  rw [Adjunction.homEquiv_unit] at hunit
  rw [Scheme.Hom.pullbackSections_apply]
  have h' := congrArg (fun f : i.left.ker.sheaf ⟶ (Scheme.Modules.pushforward i.left).obj
      ((Scheme.Modules.pullback i.left).obj Ω) ↦ f.app U) hunit
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at h'
  have h1 := ConcreteCategory.congr_hom h' s
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h1
  have hkl : (Limits.kernel.ι η).app U (l.app U s) = i.left.ker.sheafι.app U s := by
    have hk := congrArg (fun f : i.left.ker.sheaf ⟶ SheafOfModules.unit
        Y.scheme.ringCatSheaf ↦ f.app U)
      (Limits.kernel.lift_ι η i.left.ker.sheafι hsheafι)
    rw [Scheme.Modules.Hom.comp_app] at hk
    exact ConcreteCategory.congr_hom hk s
  refine h1.trans ?_
  rw [ConcreteCategory.comp_apply, hψ U (l.app U s), hkl]
  exact (Scheme.Hom.pullbackSections_apply i.left Ω U _).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Naturality of the conormal differential for a square over the identity. -/
theorem seidelConormalRestriction (Y W F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    (j : F.over ⟶ W.over) [IsClosedImmersion j.left]
    (actOver : W.over ⟶ Y.over) (ca : j.left ≫ actOver.left = 𝟙 _ ≫ i.left) :
    letI : W.scheme.Over S := ⟨W.structureMap⟩
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    letI : actOver.left.IsOver S := ⟨actOver.w⟩
    let Ω := Y.scheme.relativeDifferentials ℂ
    let V := (Scheme.Modules.pullback i.left).obj Ω
    let Φ : V ⟶ (Scheme.Modules.pullback j.left).obj (W.scheme.relativeDifferentials ℂ) :=
      (Scheme.Modules.pullbackCongr (ca.trans (Category.id_comp _)).symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp j.left actOver.left).inv.app Ω ≫
        (Scheme.Modules.pullback j.left).map (TauCeti.AlgebraicGeometry.cotangentMap ℂ actOver.left)
    let z := conormalToPullbackDifferentialsMap F.scheme Y.scheme Y.structureMap i.left
    let zW := conormalToPullbackDifferentialsMap F.scheme W.scheme W.structureMap j.left
    z ≫ Φ = (Scheme.Modules.pullbackId F.scheme).inv.app i.left.conormal.obj ≫
      conormalSquareMap ca ≫ zW := by
  dsimp only
  let : W.scheme.Over S := ⟨W.structureMap⟩
  let : Y.scheme.Over S := ⟨Y.structureMap⟩
  let : actOver.left.IsOver S := ⟨actOver.w⟩
  have hca : i.left = j.left ≫ actOver.left := (ca.trans (Category.id_comp _)).symm
  set Ω := Y.scheme.relativeDifferentials ℂ
  set z := conormalToPullbackDifferentialsMap F.scheme Y.scheme Y.structureMap i.left
  set eCon := i.left.conormalObjIsoPullbackKer
  set ΩW := W.scheme.relativeDifferentials ℂ
  set zW := conormalToPullbackDifferentialsMap F.scheme W.scheme W.structureMap j.left
  set eW := j.left.conormalObjIsoPullbackKer
  set Φmap : (Scheme.Modules.pullback i.left).obj Ω ⟶ (Scheme.Modules.pullback j.left).obj ΩW :=
    (Scheme.Modules.pullbackCongr hca).hom.app Ω ≫
      (Scheme.Modules.pullbackComp j.left actOver.left).inv.app Ω ≫
      (Scheme.Modules.pullback j.left).map
        (TauCeti.AlgebraicGeometry.cotangentMap ℂ actOver.left) with hΦdef
  show z ≫ Φmap = (Scheme.Modules.pullbackId F.scheme).inv.app i.left.conormal.obj ≫
    conormalSquareMap ca ≫ zW
  have hgen := conormalDifferentialGenerator Y F i
  have hgenLE : ∀ (U : W.scheme.Opens) (O : F.scheme.Opens) (hO : O ≤ j.left ⁻¹ᵁ U)
      (s : Γ(j.left.ker.sheaf, U)),
      Scheme.Modules.Hom.app (eW.inv ≫ zW) O
          (j.left.pullbackSectionsLE j.left.ker.sheaf U O hO s) =
        j.left.pullbackSectionsLE ΩW U O hO
          ((W.scheme.universalDerivation ℂ).d (X := Opposite.op U)
            (j.left.ker.sheafι.app U s)) := by
    intro U O hO s
    rw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.pullbackSectionsLE_apply,
      Scheme.Modules.Hom.naturality_apply, conormalDifferentialGenerator W F j U s]
  -- The ideal map of `conormalSquareMap_spec` for the square `ca`.
  obtain ⟨Φid, hΦid, -⟩ := HodgeAtoms.Stack.conormalSquareMap_spec ca
  refine (cancel_epi eCon.inv).1 ?_
  apply HodgeAtoms.pullback_hom_ext_of_affineOpens
  intro U _hU s
  -- The `actOver`-pullback of `s`, transported into the ideal sheaf by `Φid`.
  set s' := Φid.app (actOver.left ⁻¹ᵁ U)
    (actOver.left.pullbackSections i.left.ker.sheaf U s) with hs'def
  have hO : (i.left ⁻¹ᵁ U) ≤ j.left ⁻¹ᵁ (actOver.left ⁻¹ᵁ U) :=
    le_of_eq (by
      change ((𝟙 F.over.left ≫ i.left) ⁻¹ᵁ U) = ((j.left ≫ actOver.left) ⁻¹ᵁ U)
      rw [ca])
  have hO' : (i.left ⁻¹ᵁ U) ≤ ((j.left ≫ actOver.left) ⁻¹ᵁ U) := hO
  set T := j.left.pullbackSectionsLE ΩW (actOver.left ⁻¹ᵁ U) (i.left ⁻¹ᵁ U) hO
    ((W.scheme.universalDerivation ℂ).d (X := Opposite.op (actOver.left ⁻¹ᵁ U))
      (actOver.left.app U (i.left.ker.sheafι.app U s))) with hTdef
  have hιs' : (j.left.ker.sheafι.val.app (Opposite.op (actOver.left ⁻¹ᵁ U))).hom s' =
      (actOver.left.appLE U (actOver.left ⁻¹ᵁ U) le_rfl).hom
        (i.left.ker.sheafι.app U s) := by
    show Scheme.Modules.Hom.app j.left.ker.sheafι (actOver.left ⁻¹ᵁ U) s' =
      (actOver.left.appLE U (actOver.left ⁻¹ᵁ U) le_rfl).hom
        (i.left.ker.sheafι.app U s)
    have key : Scheme.Modules.Hom.app j.left.ker.sheafι (actOver.left ⁻¹ᵁ U) s' =
        (Scheme.Modules.pullbackObjUnitIso actOver.left).hom.app
          (actOver.left ⁻¹ᵁ U)
          (((Scheme.Modules.pullback actOver.left).map i.left.ker.sheafι).app
            (actOver.left ⁻¹ᵁ U)
            (actOver.left.pullbackSections i.left.ker.sheaf U s)) :=
      congrArg (fun ψ => Scheme.Modules.Hom.app ψ (actOver.left ⁻¹ᵁ U)
        (actOver.left.pullbackSections i.left.ker.sheaf U s)) hΦid
    refine key.trans ?_
    erw [Scheme.Hom.pullbackSections_naturality]
    have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε actOver.left U
      (i.left.ker.sheafι.app U s)
    simp only [Scheme.Modules.sectionsFunctor_ε] at hε
    rw [Scheme.Hom.appLE_eq_app]
    exact hε
  have hg' : (j.left.ker.sheafι.val.app (Opposite.op (actOver.left ⁻¹ᵁ U))).hom s' =
      (actOver.left.appLE U (actOver.left ⁻¹ᵁ U) le_rfl).hom
        ((i.left.ker.sheafι.val.app (Opposite.op U)).hom s) := hιs'
  -- Left side: `Φmap` applied to the differential of `s`.
  have hcong : ((Scheme.Modules.pullbackCongr hca).hom.app Ω).app (i.left ⁻¹ᵁ U)
        (i.left.pullbackSections Ω U
          ((Y.scheme.universalDerivation ℂ).d (X := Opposite.op U)
            (i.left.ker.sheafι.app U s))) =
      (j.left ≫ actOver.left).pullbackSectionsLE Ω U (i.left ⁻¹ᵁ U) hO'
        ((Y.scheme.universalDerivation ℂ).d (X := Opposite.op U)
          (i.left.ker.sheafι.app U s)) := by
    rw [← Scheme.Hom.pullbackSectionsLE_self]
    exact Scheme.Hom.pullbackSectionsLE_congr i.left Ω U (i.left ⁻¹ᵁ U) le_rfl hca _
  have hcompstep : ((Scheme.Modules.pullbackComp j.left actOver.left).inv.app Ω).app
        (i.left ⁻¹ᵁ U)
        ((j.left ≫ actOver.left).pullbackSectionsLE Ω U (i.left ⁻¹ᵁ U) hO'
          ((Y.scheme.universalDerivation ℂ).d (X := Opposite.op U)
            (i.left.ker.sheafι.app U s))) =
      j.left.pullbackSectionsLE ((Scheme.Modules.pullback actOver.left).obj Ω)
        (actOver.left ⁻¹ᵁ U) (i.left ⁻¹ᵁ U) hO
        (actOver.left.pullbackSections Ω U
          ((Y.scheme.universalDerivation ℂ).d (X := Opposite.op U)
            (i.left.ker.sheafι.app U s))) := by
    exact (Scheme.Hom.pullbackSectionsLE_comp actOver.left Ω U j.left
      (actOver.left ⁻¹ᵁ U) le_rfl hO _).trans
      (congrArg (j.left.pullbackSectionsLE ((Scheme.Modules.pullback actOver.left).obj Ω)
        (actOver.left ⁻¹ᵁ U) (i.left ⁻¹ᵁ U) hO)
        (Scheme.Hom.pullbackSectionsLE_self actOver.left Ω U _))
  have hmapstep : ((Scheme.Modules.pullback j.left).map
        (TauCeti.AlgebraicGeometry.cotangentMap ℂ actOver.left)).app (i.left ⁻¹ᵁ U)
        (j.left.pullbackSectionsLE ((Scheme.Modules.pullback actOver.left).obj Ω)
          (actOver.left ⁻¹ᵁ U) (i.left ⁻¹ᵁ U) hO
          (actOver.left.pullbackSections Ω U
            ((Y.scheme.universalDerivation ℂ).d (X := Opposite.op U)
              (i.left.ker.sheafι.app U s)))) = T := by
    refine (Scheme.Hom.pullbackSectionsLE_naturality j.left
      ((Scheme.Modules.pullback actOver.left).obj Ω) (actOver.left ⁻¹ᵁ U) (i.left ⁻¹ᵁ U) hO
      (TauCeti.AlgebraicGeometry.cotangentMap ℂ actOver.left) _).trans ?_
    rw [hTdef]
    exact congrArg _ (TauCeti.AlgebraicGeometry.cotangentMap_app_pullbackSections_d ℂ
      actOver.left U _)
  have hL : Scheme.Modules.Hom.app (eCon.inv ≫ z ≫ Φmap) (i.left ⁻¹ᵁ U)
        (i.left.pullbackSections i.left.ker.sheaf U s) = T := by
    have e1 : Scheme.Modules.Hom.app (eCon.inv ≫ z ≫ Φmap) (i.left ⁻¹ᵁ U)
          (i.left.pullbackSections i.left.ker.sheaf U s) =
        Φmap.app (i.left ⁻¹ᵁ U)
          (Scheme.Modules.Hom.app (eCon.inv ≫ z) (i.left ⁻¹ᵁ U)
            (i.left.pullbackSections i.left.ker.sheaf U s)) := rfl
    rw [e1, hgen U s, hΦdef]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [hcong, hcompstep]
    exact hmapstep
  -- Right side: the square map sends the class of `s` to the class of `s'`.
  have hId : ((Scheme.Modules.pullbackId F.scheme).inv.app i.left.conormal.obj).app
        (i.left ⁻¹ᵁ U)
        (Scheme.Modules.Hom.app eCon.inv (i.left ⁻¹ᵁ U)
          (i.left.pullbackSections i.left.ker.sheaf U s)) =
      Scheme.Hom.pullbackSectionsLE (𝟙 F.scheme) i.left.conormal.obj (i.left ⁻¹ᵁ U)
        (i.left ⁻¹ᵁ U) le_rfl
        (Scheme.Modules.Hom.app eCon.inv (i.left ⁻¹ᵁ U)
          (i.left.pullbackSections i.left.ker.sheaf U s)) := by
    have h2 : ((Scheme.Modules.pullbackId F.scheme).inv.app i.left.conormal.obj).app
          (i.left ⁻¹ᵁ U)
          (Scheme.Modules.Hom.app eCon.inv (i.left ⁻¹ᵁ U)
            (i.left.pullbackSections i.left.ker.sheaf U s)) =
        Scheme.Hom.pullbackSections (𝟙 F.scheme) i.left.conormal.obj (i.left ⁻¹ᵁ U)
          (Scheme.Modules.Hom.app eCon.inv (i.left ⁻¹ᵁ U)
            (i.left.pullbackSections i.left.ker.sheaf U s)) := by
      conv_lhs => rw [← Scheme.Hom.pullbackSections_id i.left.conormal.obj
        (i.left ⁻¹ᵁ U)
        (Scheme.Modules.Hom.app eCon.inv (i.left ⁻¹ᵁ U)
          (i.left.pullbackSections i.left.ker.sheaf U s))]
      exact congrArg (fun ψ => Scheme.Modules.Hom.app ψ (i.left ⁻¹ᵁ U)
        (Scheme.Hom.pullbackSections (𝟙 F.scheme) i.left.conormal.obj (i.left ⁻¹ᵁ U) _))
        ((Scheme.Modules.pullbackId F.scheme).hom_inv_id_app i.left.conormal.obj)
    rw [h2]
    exact (Scheme.Hom.pullbackSectionsLE_self (𝟙 F.scheme) i.left.conormal.obj
      (i.left ⁻¹ᵁ U) _).symm
  have hsq : (conormalSquareMap ca).app (i.left ⁻¹ᵁ U)
        (Scheme.Hom.pullbackSectionsLE (𝟙 F.scheme) i.left.conormal.obj (i.left ⁻¹ᵁ U)
          (i.left ⁻¹ᵁ U) le_rfl
          (Scheme.Modules.Hom.app eCon.inv (i.left ⁻¹ᵁ U)
            (i.left.pullbackSections i.left.ker.sheaf U s))) =
      Scheme.Modules.Hom.app eW.inv (i.left ⁻¹ᵁ U)
        (j.left.pullbackSectionsLE j.left.ker.sheaf (actOver.left ⁻¹ᵁ U) (i.left ⁻¹ᵁ U) hO
          s') :=
    HodgeAtoms.conormalSquareMap_app_pullbackSectionsLE ca U (actOver.left ⁻¹ᵁ U) le_rfl
      s s' hg' (i.left ⁻¹ᵁ U) le_rfl hO
  have hz' : zW.app (i.left ⁻¹ᵁ U)
        (Scheme.Modules.Hom.app eW.inv (i.left ⁻¹ᵁ U)
          (j.left.pullbackSectionsLE j.left.ker.sheaf (actOver.left ⁻¹ᵁ U) (i.left ⁻¹ᵁ U) hO
            s')) = T := by
    have hιs'' : Scheme.Modules.Hom.app j.left.ker.sheafι (actOver.left ⁻¹ᵁ U) s' =
        actOver.left.app U (i.left.ker.sheafι.app U s) := by
      have h := hιs'
      rw [Scheme.Hom.appLE_eq_app] at h
      exact h
    have h1 := hgenLE (actOver.left ⁻¹ᵁ U) (i.left ⁻¹ᵁ U) hO s'
    rw [hιs''] at h1
    rw [hTdef]
    exact h1
  have hR : Scheme.Modules.Hom.app (eCon.inv ≫ (Scheme.Modules.pullbackId F.scheme).inv.app
        i.left.conormal.obj ≫ conormalSquareMap ca ≫ zW) (i.left ⁻¹ᵁ U)
        (i.left.pullbackSections i.left.ker.sheaf U s) = T := by
    have e1 : Scheme.Modules.Hom.app (eCon.inv ≫ (Scheme.Modules.pullbackId F.scheme).inv.app
          i.left.conormal.obj ≫ conormalSquareMap ca ≫ zW) (i.left ⁻¹ᵁ U)
          (i.left.pullbackSections i.left.ker.sheaf U s) =
        zW.app (i.left ⁻¹ᵁ U)
          ((conormalSquareMap ca).app (i.left ⁻¹ᵁ U)
            (((Scheme.Modules.pullbackId F.scheme).inv.app i.left.conormal.obj).app
              (i.left ⁻¹ᵁ U)
              (Scheme.Modules.Hom.app eCon.inv (i.left ⁻¹ᵁ U)
                (i.left.pullbackSections i.left.ker.sheaf U s)))) := rfl
    rw [e1, hId, hsq, hz']
  exact hL.trans hR.symm

/-- Naturality of the conormal differential for a square over the identity. -/
theorem bigJFixed_conormal_naturality (Y F : SmoothProjectiveComplexVariety)
    (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    (actOver : Y.over ⟶ Y.over) (ca : i.left ≫ actOver.left = 𝟙 _ ≫ i.left) :
    letI : Y.scheme.Over S := ⟨Y.structureMap⟩
    letI : actOver.left.IsOver S := ⟨actOver.w⟩
    let Ω := Y.scheme.relativeDifferentials ℂ
    let V := (Scheme.Modules.pullback i.left).obj Ω
    let Φ : V ⟶ V :=
      (Scheme.Modules.pullbackCongr (ca.trans (Category.id_comp _)).symm).hom.app Ω ≫
        (Scheme.Modules.pullbackComp i.left actOver.left).inv.app Ω ≫
        (Scheme.Modules.pullback i.left).map (TauCeti.AlgebraicGeometry.cotangentMap ℂ actOver.left)
    let z := conormalToPullbackDifferentialsMap F.scheme Y.scheme Y.structureMap i.left
    z ≫ Φ = (Scheme.Modules.pullbackId F.scheme).inv.app i.left.conormal.obj ≫
      conormalSquareMap ca ≫ z := by
  exact seidelConormalRestriction Y Y F i i actOver ca

end HodgeAtoms
