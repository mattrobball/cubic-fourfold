module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
public import StacksFrontier.AlgebraicGeometry.RegularIdealSheaf.Immersion
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.SmoothTargetPermanence
import TauCeti.AlgebraicGeometry.NormalCone.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.master_fixed_normal_z.conormal_exact_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack

namespace HodgeAtoms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Both maps of the conormal sequence intertwine the ambient and
fibre actions on a fixed family. -/
theorem seidelEndConormalEquivariance {F W E : Over S} (s : F ⟶ W) (j : W ⟶ E)
    [IsClosedImmersion s.left] [IsClosedImmersion j.left] [IsClosedImmersion (s ≫ j).left]
    (aE : E.left ⟶ E.left) (aW : W.left ⟶ W.left)
    (caE : (s ≫ j).left ≫ aE = 𝟙 _ ≫ (s ≫ j).left)
    (caW : s.left ≫ aW = 𝟙 _ ≫ s.left)
    (caJ : j.left ≫ aE = aW ≫ j.left) :
    (((Scheme.Modules.pullbackComp (𝟙 F.left) s.left).hom.app _ ≫
        (Scheme.Modules.pullbackCongr caW.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp s.left aW).inv.app _ ≫
        (Scheme.Modules.pullback s.left).map (conormalSquareMap caJ) :
        (Scheme.Modules.pullback (𝟙 F.left)).obj
          ((Scheme.Modules.pullback s.left).obj j.left.conormal.obj) ⟶
          (Scheme.Modules.pullback s.left).obj j.left.conormal.obj) ≫
      conormalSquareMap (i := j.left) (i' := s.left ≫ j.left) (h := s.left) (q := 𝟙 E.left)
        (Category.comp_id (s.left ≫ j.left)) =
    (Scheme.Modules.pullback (𝟙 F.left)).map
      (conormalSquareMap (i := j.left) (i' := s.left ≫ j.left) (h := s.left) (q := 𝟙 E.left)
        (Category.comp_id (s.left ≫ j.left))) ≫ conormalSquareMap caE) ∧
    (conormalSquareMap caE ≫
          ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
            conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left) (q := j.left)
              (Category.id_comp (s.left ≫ j.left)).symm) =
        (Scheme.Modules.pullback (𝟙 F.left)).map
          ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
            conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left) (q := j.left)
              (Category.id_comp (s.left ≫ j.left)).symm) ≫ conormalSquareMap caW) := by
  have hcommαa : ((Scheme.Modules.pullbackComp (𝟙 F.left) s.left).hom.app _ ≫
        (Scheme.Modules.pullbackCongr caW.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp s.left aW).inv.app _ ≫
        (Scheme.Modules.pullback s.left).map (conormalSquareMap caJ) :
        (Scheme.Modules.pullback (𝟙 F.left)).obj
          ((Scheme.Modules.pullback s.left).obj j.left.conormal.obj) ⟶
          (Scheme.Modules.pullback s.left).obj j.left.conormal.obj) ≫
      conormalSquareMap (i := j.left) (i' := s.left ≫ j.left) (h := s.left) (q := 𝟙 E.left)
        (Category.comp_id (s.left ≫ j.left)) =
    (Scheme.Modules.pullback (𝟙 F.left)).map
      (conormalSquareMap (i := j.left) (i' := s.left ≫ j.left) (h := s.left) (q := 𝟙 E.left)
        (Category.comp_id (s.left ≫ j.left))) ≫ conormalSquareMap caE := by
    have hc1 : (s.left ≫ j.left) ≫ (𝟙 E.left ≫ aE) = (s.left ≫ aW) ≫ j.left := by
      simp only [Category.id_comp, Category.assoc]
      rw [caJ]
    have hc2 : (s.left ≫ j.left) ≫ (aE ≫ 𝟙 E.left) = (𝟙 F.left ≫ s.left) ≫ j.left := by
      rw [Category.comp_id, Category.id_comp]
      exact caE.trans (Category.id_comp _)
    have hp1 := conormalSquareMap_pasting caJ (Category.comp_id (s.left ≫ j.left)) hc1
    have hp2 := conormalSquareMap_pasting (Category.comp_id (s.left ≫ j.left)) caE hc2
    have hcg := conormalSquareMap_congr hc1 hc2
      (by rw [Category.id_comp, Category.comp_id]) caW
    have hcc : (Scheme.Modules.pullbackCongr caW.symm).hom.app j.left.conormal.obj ≫
        (Scheme.Modules.pullbackCongr caW).hom.app j.left.conormal.obj = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    have hstep : (Scheme.Modules.pullbackCongr caW.symm).hom.app j.left.conormal.obj ≫
        conormalSquareMap hc1 = conormalSquareMap hc2 := by
      rw [hcg, ← Category.assoc, hcc]
      exact Category.id_comp _
    rw [Category.assoc, Category.assoc, Category.assoc, hp1, Iso.inv_hom_id_app_assoc]
    simp only [Category.id_comp]
    rw [hstep, ← hp2]
  refine ⟨hcommαa, ?_⟩
  have hc3 : s.left ≫ (aW ≫ j.left) =
      (𝟙 F.left ≫ 𝟙 F.left) ≫ (s.left ≫ j.left) := by
    rw [← caJ, Category.id_comp, ← Category.assoc]
    exact caE
  have hc4 : s.left ≫ (j.left ≫ aE) =
      (𝟙 F.left ≫ 𝟙 F.left) ≫ (s.left ≫ j.left) := by
    rw [Category.id_comp, ← Category.assoc]
    exact caE
  have hp3 : (Scheme.Modules.pullback (𝟙 F.left)).map
        (conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left) (q := j.left)
          (Category.id_comp (s.left ≫ j.left)).symm) ≫ conormalSquareMap caW =
      (Scheme.Modules.pullbackComp (𝟙 F.left) (𝟙 F.left)).hom.app
        (s.left ≫ j.left).conormal.obj ≫ conormalSquareMap hc3 :=
    conormalSquareMap_pasting
      (show s.left ≫ j.left = 𝟙 F.left ≫ (s.left ≫ j.left) from
        (Category.id_comp (s.left ≫ j.left)).symm) caW hc3
  have hp4 : (Scheme.Modules.pullback (𝟙 F.left)).map (conormalSquareMap caE) ≫
        conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left) (q := j.left)
          (Category.id_comp (s.left ≫ j.left)).symm =
      (Scheme.Modules.pullbackComp (𝟙 F.left) (𝟙 F.left)).hom.app
        (s ≫ j).left.conormal.obj ≫ conormalSquareMap hc4 :=
    conormalSquareMap_pasting caE
      (show s.left ≫ j.left = 𝟙 F.left ≫ (s.left ≫ j.left) from
        (Category.id_comp (s.left ≫ j.left)).symm) hc4
  have hcc : (Scheme.Modules.pullbackCongr
        (rfl : (𝟙 F.left ≫ 𝟙 F.left) = (𝟙 F.left ≫ 𝟙 F.left))).hom.app
        (s.left ≫ j.left).conormal.obj = 𝟙 _ := by
    simp [Scheme.Modules.pullbackCongr]
  have hstep : conormalSquareMap hc3 = conormalSquareMap hc4 := by
    have hcg := conormalSquareMap_congr hc3 hc4 caJ.symm rfl
    rw [hcg, hcc]
    exact Category.id_comp _
  have hinv : (Scheme.Modules.pullbackId F.left).inv.app
        ((Scheme.Modules.pullback (𝟙 F.left)).obj (s.left ≫ j.left).conormal.obj) =
      (Scheme.Modules.pullback (𝟙 F.left)).map
        ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj) := by
    apply (cancel_epi ((Scheme.Modules.pullbackId F.left).inv.app
      (s.left ≫ j.left).conormal.obj)).mp
    show (Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
        (Scheme.Modules.pullbackId F.left).inv.app
          ((Scheme.Modules.pullback (𝟙 F.left)).obj (s.left ≫ j.left).conormal.obj) =
      (Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
        (Scheme.Modules.pullback (𝟙 F.left)).map
          ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj)
    exact (Scheme.Modules.pullbackId F.left).inv.naturality _
  have hcommβa : conormalSquareMap caE ≫
        ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
          conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left) (q := j.left)
            (Category.id_comp (s.left ≫ j.left)).symm) =
      (Scheme.Modules.pullback (𝟙 F.left)).map
        ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
          conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left) (q := j.left)
            (Category.id_comp (s.left ≫ j.left)).symm) ≫ conormalSquareMap caW := by
    have hnat1 : conormalSquareMap caE ≫
          (Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj =
        (Scheme.Modules.pullbackId F.left).inv.app
            ((Scheme.Modules.pullback (𝟙 F.left)).obj (s.left ≫ j.left).conormal.obj) ≫
          (Scheme.Modules.pullback (𝟙 F.left)).map (conormalSquareMap caE) :=
      (Scheme.Modules.pullbackId F.left).inv.naturality _
    calc conormalSquareMap caE ≫
          ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
            conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left)
              (q := j.left) (Category.id_comp (s.left ≫ j.left)).symm)
        = (Scheme.Modules.pullbackId F.left).inv.app
            ((Scheme.Modules.pullback (𝟙 F.left)).obj (s.left ≫ j.left).conormal.obj) ≫
          (Scheme.Modules.pullback (𝟙 F.left)).map (conormalSquareMap caE) ≫
          conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left)
            (q := j.left) (Category.id_comp (s.left ≫ j.left)).symm := by
          rw [← Category.assoc, hnat1, Category.assoc]
      _ = (Scheme.Modules.pullbackId F.left).inv.app
            ((Scheme.Modules.pullback (𝟙 F.left)).obj (s.left ≫ j.left).conormal.obj) ≫
          (Scheme.Modules.pullbackComp (𝟙 F.left) (𝟙 F.left)).hom.app
            (s.left ≫ j.left).conormal.obj ≫ conormalSquareMap hc4 := by
          simp only [hp4, Over.comp_left]
      _ = (Scheme.Modules.pullback (𝟙 F.left)).map
            ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj) ≫
          (Scheme.Modules.pullbackComp (𝟙 F.left) (𝟙 F.left)).hom.app
            (s.left ≫ j.left).conormal.obj ≫ conormalSquareMap hc4 := by
          rw [hinv]
      _ = (Scheme.Modules.pullback (𝟙 F.left)).map
            ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj) ≫
          (Scheme.Modules.pullbackComp (𝟙 F.left) (𝟙 F.left)).hom.app
            (s.left ≫ j.left).conormal.obj ≫ conormalSquareMap hc3 := by
          rw [← hstep]
      _ = (Scheme.Modules.pullback (𝟙 F.left)).map
            ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj) ≫
          (Scheme.Modules.pullback (𝟙 F.left)).map
            (conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left)
              (q := j.left) (Category.id_comp (s.left ≫ j.left)).symm) ≫
          conormalSquareMap caW := by
          rw [← hp3]
      _ = (Scheme.Modules.pullback (𝟙 F.left)).map
            ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
              conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left)
                (q := j.left) (Category.id_comp (s.left ≫ j.left)).symm) ≫
          conormalSquareMap caW := by
          rw [Functor.map_comp, Category.assoc]
  exact hcommβa

/-- Epi transfer across a composite of closed immersions along its conormal sequence. -/
theorem seidelEndMotion_epi_comp {F W E : Over S} (s : F ⟶ W) (j : W ⟶ E)
    [IsClosedImmersion s.left] [IsClosedImmersion j.left] [IsClosedImmersion (s ≫ j).left]
    (hs : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsH1RegularImmersion s.left)
    (aE : E.left ⟶ E.left) (aW : W.left ⟶ W.left)
    (caE : (s ≫ j).left ≫ aE = 𝟙 _ ≫ (s ≫ j).left)
    (cbE : (s ≫ j).left ≫ 𝟙 E.left = 𝟙 _ ≫ (s ≫ j).left)
    (caW : s.left ≫ aW = 𝟙 _ ≫ s.left) (cbW : s.left ≫ 𝟙 W.left = 𝟙 _ ≫ s.left)
    (caJ : j.left ≫ aE = aW ≫ j.left) (cbJ : j.left ≫ 𝟙 E.left = 𝟙 _ ≫ j.left)
    (hQ : Epi (conormalSquareMap caW - conormalSquareMap cbW))
    (hP : Epi (((Scheme.Modules.pullbackComp (𝟙 F.left) s.left).hom.app _ ≫
        (Scheme.Modules.pullbackCongr caW.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp s.left aW).inv.app _ ≫
        (Scheme.Modules.pullback s.left).map (conormalSquareMap caJ) :
        (Scheme.Modules.pullback (𝟙 F.left)).obj
          ((Scheme.Modules.pullback s.left).obj j.left.conormal.obj) ⟶
          (Scheme.Modules.pullback s.left).obj j.left.conormal.obj) -
      ((Scheme.Modules.pullbackComp (𝟙 F.left) s.left).hom.app _ ≫
        (Scheme.Modules.pullbackCongr (show (𝟙 F.left) ≫ s.left = s.left ≫ 𝟙 W.left by simp)).hom.app _ ≫
        (Scheme.Modules.pullbackComp s.left (𝟙 W.left)).inv.app _ ≫
        (Scheme.Modules.pullback s.left).map (conormalSquareMap cbJ) :
        (Scheme.Modules.pullback (𝟙 F.left)).obj
          ((Scheme.Modules.pullback s.left).obj j.left.conormal.obj) ⟶
          (Scheme.Modules.pullback s.left).obj j.left.conormal.obj))) :
    Epi (conormalSquareMap caE - conormalSquareMap cbE) := by
  haveI : Epi (conormalSquareMap caW - conormalSquareMap cbW) := hQ
  haveI := hP
  obtain ⟨w, hSE, -⟩ := conormalSequence_shortExact_locallySplit s.left j.left hs
  obtain ⟨hcommαa, hcommβa⟩ := seidelEndConormalEquivariance s j aE aW caE caW caJ
  obtain ⟨hcommαb, hcommβb⟩ := seidelEndConormalEquivariance s j _ _ cbE cbW cbJ
  have hcommα : (((Scheme.Modules.pullbackComp (𝟙 F.left) s.left).hom.app _ ≫
        (Scheme.Modules.pullbackCongr caW.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp s.left aW).inv.app _ ≫
        (Scheme.Modules.pullback s.left).map (conormalSquareMap caJ) :
        (Scheme.Modules.pullback (𝟙 F.left)).obj
          ((Scheme.Modules.pullback s.left).obj j.left.conormal.obj) ⟶
          (Scheme.Modules.pullback s.left).obj j.left.conormal.obj) -
      ((Scheme.Modules.pullbackComp (𝟙 F.left) s.left).hom.app _ ≫
        (Scheme.Modules.pullbackCongr (show (𝟙 F.left) ≫ s.left = s.left ≫ 𝟙 W.left by simp)).hom.app _ ≫
        (Scheme.Modules.pullbackComp s.left (𝟙 W.left)).inv.app _ ≫
        (Scheme.Modules.pullback s.left).map (conormalSquareMap cbJ) :
        (Scheme.Modules.pullback (𝟙 F.left)).obj
          ((Scheme.Modules.pullback s.left).obj j.left.conormal.obj) ⟶
          (Scheme.Modules.pullback s.left).obj j.left.conormal.obj)) ≫
      conormalSquareMap (i := j.left) (i' := s.left ≫ j.left) (h := s.left) (q := 𝟙 E.left)
        (Category.comp_id (s.left ≫ j.left)) =
    (Scheme.Modules.pullback (𝟙 F.left)).map
      (conormalSquareMap (i := j.left) (i' := s.left ≫ j.left) (h := s.left) (q := 𝟙 E.left)
        (Category.comp_id (s.left ≫ j.left))) ≫
      (conormalSquareMap caE - conormalSquareMap cbE) := by
    rw [Preadditive.sub_comp, hcommαa, hcommαb, Preadditive.comp_sub]
  -- β commutation, difference form
  have hcommβ : (conormalSquareMap caE - conormalSquareMap cbE) ≫
        ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
          conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left) (q := j.left)
            (Category.id_comp (s.left ≫ j.left)).symm) =
    (Scheme.Modules.pullback (𝟙 F.left)).map
        ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
          conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left) (q := j.left)
            (Category.id_comp (s.left ≫ j.left)).symm) ≫
      (conormalSquareMap caW - conormalSquareMap cbW) := by
    rw [Preadditive.sub_comp, hcommβa, hcommβb, Preadditive.comp_sub]
  refine ⟨fun {T} u v huv => ?_⟩
  have hd : (conormalSquareMap caE - conormalSquareMap cbE) ≫ (u - v) = 0 := by
    rw [Preadditive.comp_sub, huv, sub_self]
  have hαd : conormalSquareMap (i := j.left) (i' := s.left ≫ j.left) (h := s.left) (q := 𝟙 E.left)
        (Category.comp_id (s.left ≫ j.left)) ≫ (u - v) = 0 := by
    apply (cancel_epi (((Scheme.Modules.pullbackComp (𝟙 F.left) s.left).hom.app _ ≫
        (Scheme.Modules.pullbackCongr caW.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp s.left aW).inv.app _ ≫
        (Scheme.Modules.pullback s.left).map (conormalSquareMap caJ) :
        (Scheme.Modules.pullback (𝟙 F.left)).obj
          ((Scheme.Modules.pullback s.left).obj j.left.conormal.obj) ⟶
          (Scheme.Modules.pullback s.left).obj j.left.conormal.obj) -
      ((Scheme.Modules.pullbackComp (𝟙 F.left) s.left).hom.app _ ≫
        (Scheme.Modules.pullbackCongr (show (𝟙 F.left) ≫ s.left = s.left ≫ 𝟙 W.left by simp)).hom.app _ ≫
        (Scheme.Modules.pullbackComp s.left (𝟙 W.left)).inv.app _ ≫
        (Scheme.Modules.pullback s.left).map (conormalSquareMap cbJ) :
        (Scheme.Modules.pullback (𝟙 F.left)).obj
          ((Scheme.Modules.pullback s.left).obj j.left.conormal.obj) ⟶
          (Scheme.Modules.pullback s.left).obj j.left.conormal.obj))).mp
    show _ ≫ (conormalSquareMap (i := j.left) (i' := s.left ≫ j.left) (h := s.left) (q := 𝟙 E.left)
        (Category.comp_id (s.left ≫ j.left)) ≫ (u - v)) = _ ≫ 0
    rw [← Category.assoc, hcommα, Category.assoc, hd, Limits.comp_zero, Limits.comp_zero]
  obtain ⟨d', hd'⟩ := Limits.CokernelCofork.IsColimit.desc' hSE.gIsCokernel (u - v) hαd
  have hd'2 : ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
        conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left) (q := j.left)
          (Category.id_comp (s.left ≫ j.left)).symm) ≫ d' = u - v := hd'
  have hβepi : Epi ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
        conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left) (q := j.left)
          (Category.id_comp (s.left ≫ j.left)).symm) := hSE.epi_g
  haveI := hβepi
  have hmapβ : Epi ((Scheme.Modules.pullback (𝟙 F.left)).map
        ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
          conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left) (q := j.left)
            (Category.id_comp (s.left ≫ j.left)).symm)) :=
    Functor.map_epi _ _
  haveI := hmapβ
  have hd'0 : (conormalSquareMap caW - conormalSquareMap cbW) ≫ d' = 0 := by
    apply (cancel_epi ((Scheme.Modules.pullback (𝟙 F.left)).map
        ((Scheme.Modules.pullbackId F.left).inv.app (s.left ≫ j.left).conormal.obj ≫
          conormalSquareMap (i := s.left ≫ j.left) (i' := s.left) (h := 𝟙 F.left) (q := j.left)
            (Category.id_comp (s.left ≫ j.left)).symm))).mp
    show _ ≫ ((conormalSquareMap caW - conormalSquareMap cbW) ≫ d') = _ ≫ 0
    rw [← Category.assoc, ← hcommβ, Category.assoc, hd'2, hd, Limits.comp_zero]
  have hd'00 : d' = 0 := by
    apply (cancel_epi (conormalSquareMap caW - conormalSquareMap cbW)).mp
    show _ ≫ d' = _ ≫ 0
    rw [hd'0, Limits.comp_zero]
  have huv0 : u - v = 0 := by
    rw [← hd'2, hd'00, Limits.comp_zero]
  exact sub_eq_zero.mp huv0


/-- Epi transfer across precomposition with an isomorphism of sources. -/
theorem seidelEndMotion_epi_comp_iso {F F0 Y : Over S} (φ : F ≅ F0) (i0 : F0 ⟶ Y)
    [IsClosedImmersion i0.left] [IsClosedImmersion φ.hom.left]
    [IsClosedImmersion (φ.hom ≫ i0).left] (a : Y.left ⟶ Y.left)
    (ca0 : i0.left ≫ a = 𝟙 _ ≫ i0.left) (cb0 : i0.left ≫ 𝟙 Y.left = 𝟙 _ ≫ i0.left)
    (h : Epi (conormalSquareMap ca0 - conormalSquareMap cb0)) :
    ∃ (ca : (φ.hom ≫ i0).left ≫ a = 𝟙 _ ≫ (φ.hom ≫ i0).left)
      (cb : (φ.hom ≫ i0).left ≫ 𝟙 Y.left = 𝟙 _ ≫ (φ.hom ≫ i0).left),
      Epi (conormalSquareMap ca - conormalSquareMap cb) := by
  have ca : (φ.hom ≫ i0).left ≫ a = 𝟙 _ ≫ (φ.hom ≫ i0).left := by
    simp only [Over.comp_left, Category.assoc, ca0, Category.id_comp]
  have cb : (φ.hom ≫ i0).left ≫ 𝟙 Y.left = 𝟙 _ ≫ (φ.hom ≫ i0).left := by
    simp only [Over.comp_left, Category.assoc, cb0, Category.id_comp]
  refine ⟨ca, cb, ?_⟩
  have hs : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsH1RegularImmersion φ.hom.left :=
    Stacks.AlgebraicGeometry.RegularIdealSheaf.isH1RegularImmersion_of_isOpenImmersion _
  have caW : φ.hom.left ≫ 𝟙 F0.left = 𝟙 _ ≫ φ.hom.left := by
    rw [Category.comp_id, Category.id_comp]
  have cbW : φ.hom.left ≫ 𝟙 F0.left = 𝟙 _ ≫ φ.hom.left := caW
  have hQ : Epi (conormalSquareMap caW - conormalSquareMap cbW) :=
    Limits.IsZero.epi (Scheme.Hom.isZero_conormal_obj φ.hom.left) _
  have hP : Epi (((Scheme.Modules.pullbackComp (𝟙 F.left) φ.hom.left).hom.app _ ≫
        (Scheme.Modules.pullbackCongr caW.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp φ.hom.left (𝟙 F0.left)).inv.app _ ≫
        (Scheme.Modules.pullback φ.hom.left).map (conormalSquareMap ca0) :
        (Scheme.Modules.pullback (𝟙 F.left)).obj
          ((Scheme.Modules.pullback φ.hom.left).obj i0.left.conormal.obj) ⟶
          (Scheme.Modules.pullback φ.hom.left).obj i0.left.conormal.obj) -
      ((Scheme.Modules.pullbackComp (𝟙 F.left) φ.hom.left).hom.app _ ≫
        (Scheme.Modules.pullbackCongr (show (𝟙 F.left) ≫ φ.hom.left = φ.hom.left ≫ 𝟙 F0.left by simp)).hom.app _ ≫
        (Scheme.Modules.pullbackComp φ.hom.left (𝟙 F0.left)).inv.app _ ≫
        (Scheme.Modules.pullback φ.hom.left).map (conormalSquareMap cb0) :
        (Scheme.Modules.pullback (𝟙 F.left)).obj
          ((Scheme.Modules.pullback φ.hom.left).obj i0.left.conormal.obj) ⟶
          (Scheme.Modules.pullback φ.hom.left).obj i0.left.conormal.obj)) := by
    show Epi (((Scheme.Modules.pullbackComp (𝟙 F.left) φ.hom.left).hom.app _ ≫
          (Scheme.Modules.pullbackCongr caW.symm).hom.app _ ≫
          (Scheme.Modules.pullbackComp φ.hom.left (𝟙 F0.left)).inv.app _ ≫
          (Scheme.Modules.pullback φ.hom.left).map (conormalSquareMap ca0) :
          (Scheme.Modules.pullback (𝟙 F.left)).obj
            ((Scheme.Modules.pullback φ.hom.left).obj i0.left.conormal.obj) ⟶
            (Scheme.Modules.pullback φ.hom.left).obj i0.left.conormal.obj) -
        ((Scheme.Modules.pullbackComp (𝟙 F.left) φ.hom.left).hom.app _ ≫
          (Scheme.Modules.pullbackCongr caW.symm).hom.app _ ≫
          (Scheme.Modules.pullbackComp φ.hom.left (𝟙 F0.left)).inv.app _ ≫
          (Scheme.Modules.pullback φ.hom.left).map (conormalSquareMap cb0) :
          (Scheme.Modules.pullback (𝟙 F.left)).obj
            ((Scheme.Modules.pullback φ.hom.left).obj i0.left.conormal.obj) ⟶
            (Scheme.Modules.pullback φ.hom.left).obj i0.left.conormal.obj))
    rw [← Preadditive.comp_sub, ← Preadditive.comp_sub, ← Preadditive.comp_sub,
      ← Functor.map_sub]
    haveI := h
    haveI : Epi ((Scheme.Modules.pullback φ.hom.left).map
        (conormalSquareMap ca0 - conormalSquareMap cb0)) := Functor.map_epi _ _
    infer_instance
  exact seidelEndMotion_epi_comp φ.hom i0 hs a (𝟙 F0.left) ca cb caW cbW ca0 cb0 hQ hP

end HodgeAtoms
