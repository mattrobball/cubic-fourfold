module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_difference_on_affine_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.cocycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.idealPullbackSheafHom_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_cartesian_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_flat_conormal_iso
import StacksFrontier.AlgebraicGeometry.Topologies.FpqcOverSiteDichotomy
import StacksFrontier.AlgebraicGeometry.RelativeCech.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" f:arg => Scheme.Modules.pullback f
local notation "PBComp" f:arg g:arg => Scheme.Modules.pullbackComp f g

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the conormal comparison for a cartesian square under pullback of the
square: pulling the comparison of one square back along `ζ` and composing with the
comparison of the pullback square gives the comparison of the pulled-back square. -/
@[blueprint "relative_ambient_difference_add_compose_chartwise_conormal_pullback"]
theorem conormalCartesianMap_pullback_addCompose
    {U' P' W' Z D ZD : Scheme.{u}} {i' : U' ⟶ P'} [IsClosedImmersion i']
    {j : Z ⟶ W'} {g : Z ⟶ U'} [IsClosedImmersion j] {r' : W' ⟶ P'}
    (cart : IsPullback j g r' i')
    {d : D ⟶ W'} {jD : ZD ⟶ D} {gD : ZD ⟶ U'} [IsClosedImmersion jD]
    (cartD : IsPullback jD gD (d ≫ r') i')
    {ζ : ZD ⟶ Z} (cart' : IsPullback jD ζ d j) (hgD : ζ ≫ g = gD) :
    (PBComp ζ g).hom.app i'.conormal.obj ≫
        (Scheme.Modules.pullbackCongr hgD).hom.app i'.conormal.obj ≫
        conormalCartesianMap cartD =
      (PB ζ).map (conormalCartesianMap cart) ≫ conormalCartesianMap cart' := by
  have hcongr : ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (M : Y.Modules),
      (Scheme.Modules.pullbackCongr h).hom.app M =
        eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj M) h) := by
    intro X Y f g h M; subst h; simp [Scheme.Modules.pullbackCongr]
  have hcongcomp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) {a b : Y ⟶ Z} (p : a = b)
      (M : Z.Modules) {W : X.Modules} (t : (Scheme.Modules.pullback (f ≫ b)).obj M ⟶ W),
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackCongr p).hom.app M) ≫
          (Scheme.Modules.pullbackComp f b).hom.app M ≫ t =
        (Scheme.Modules.pullbackComp f a).hom.app M ≫
          (Scheme.Modules.pullbackCongr (congrArg (fun k => f ≫ k) p)).hom.app M ≫ t := by
    intro X Y Z f a b p M W t; subst p; simp [Scheme.Modules.pullbackCongr]
  have hψcongr : ∀ {Y X : Scheme.{u}} {I I' : Y.IdealSheafData} (h : I = I') (f : X ⟶ Y),
      (Scheme.Modules.pullback f).map (eqToHom (congrArg Scheme.IdealSheafData.sheaf h)) ≫
          I'.pullbackSheafHom f =
        I.pullbackSheafHom f ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf (congrArg (·.comap f) h)) := by
    intro Y X I I' h f; cases h; simp
  subst hgD
  simp only [conormalCartesianMap_eq, Functor.map_comp, Category.assoc]
  simp only [← CategoryTheory.Functor.map_comp_assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  have hrfl : ∀ (M : U'.Modules),
      (Scheme.Modules.pullbackCongr (rfl : ζ ≫ g = ζ ≫ g)).hom.app M = 𝟙 _ := by
    intro M; simp [Scheme.Modules.pullbackCongr]
  rw [hrfl, Category.id_comp]
  have hS1 : ∀ {W : ZD.Modules} (t : (PB ((ζ ≫ g) ≫ i')).obj i'.ker.sheaf ⟶ W),
      (PBComp ζ g).hom.app i'.conormal.obj ≫
          (PB (ζ ≫ g)).map (Scheme.Hom.conormalObjIsoPullbackKer i').hom ≫
            (PBComp (ζ ≫ g) i').hom.app i'.ker.sheaf ≫ t =
        (PB ζ).map ((PB g).map (Scheme.Hom.conormalObjIsoPullbackKer i').hom) ≫
          (PBComp ζ g).hom.app ((PB i').obj i'.ker.sheaf) ≫
            (PBComp (ζ ≫ g) i').hom.app i'.ker.sheaf ≫ t := by
    intro W t
    simp only [← (Scheme.Modules.pullbackComp ζ g).hom.naturality_assoc
      (Scheme.Hom.conormalObjIsoPullbackKer i').hom
      ((PBComp (ζ ≫ g) i').hom.app i'.ker.sheaf ≫ t), CategoryTheory.Functor.comp_map]
  have hS2 : ∀ {W : ZD.Modules} (t : (PB (jD ≫ (d ≫ r'))).obj i'.ker.sheaf ⟶ W),
      (PBComp ζ g).hom.app ((PB i').obj i'.ker.sheaf) ≫
          (PBComp (ζ ≫ g) i').hom.app i'.ker.sheaf ≫
            (Scheme.Modules.pullbackCongr cartD.w.symm).hom.app i'.ker.sheaf ≫ t =
        (PB ζ).map ((PBComp g i').hom.app i'.ker.sheaf) ≫
          (PBComp ζ (g ≫ i')).hom.app i'.ker.sheaf ≫
            eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
              (Category.assoc ζ g i')).symm.trans
              (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm)) ≫ t := by
    intro W t
    have hsplit : (Scheme.Modules.pullbackCongr cartD.w.symm).hom.app i'.ker.sheaf =
        eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
          (Category.assoc ζ g i')) ≫
          eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
            (Category.assoc ζ g i')).symm.trans
            (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm)) := by
      rw [hcongr]; exact (eqToHom_trans _ _).symm
    rw [hsplit]
    exact (AlgebraicGeometry.Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app_assoc
      ζ g i' i'.ker.sheaf
      (eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
        (Category.assoc ζ g i')).symm.trans
        (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm)) ≫ t)).symm
  have hS3 : ∀ {W : ZD.Modules} (t : (PB (jD ≫ (d ≫ r'))).obj i'.ker.sheaf ⟶ W),
      (PBComp ζ (g ≫ i')).hom.app i'.ker.sheaf ≫
          eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
            (Category.assoc ζ g i')).symm.trans
            (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm)) ≫ t =
        (PB ζ).map ((Scheme.Modules.pullbackCongr cart.w.symm).hom.app i'.ker.sheaf) ≫
          (PBComp ζ (j ≫ r')).hom.app i'.ker.sheaf ≫
            eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
              (congrArg (fun k => ζ ≫ k) cart.w.symm)).symm.trans
              ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
                (Category.assoc ζ g i')).symm.trans
                (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm))) ≫ t := by
    intro W t
    have hsplit : eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
          (Category.assoc ζ g i')).symm.trans
          (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm)) =
        (Scheme.Modules.pullbackCongr (congrArg (fun k => ζ ≫ k) cart.w.symm)).hom.app i'.ker.sheaf ≫
          eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
            (congrArg (fun k => ζ ≫ k) cart.w.symm)).symm.trans
            ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
              (Category.assoc ζ g i')).symm.trans
              (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm))) := by
      rw [hcongr]; exact (eqToHom_trans _ _).symm
    rw [hsplit, Category.assoc ((Scheme.Modules.pullbackCongr (congrArg (fun k => ζ ≫ k) cart.w.symm)).hom.app i'.ker.sheaf) _ t, ← hcongcomp ζ cart.w.symm i'.ker.sheaf
      (eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
        (congrArg (fun k => ζ ≫ k) cart.w.symm)).symm.trans
        ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
          (Category.assoc ζ g i')).symm.trans
          (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm))) ≫ t)]
  have hS4 : ∀ {W : ZD.Modules} (t : (PB jD).obj ((PB (d ≫ r')).obj i'.ker.sheaf) ⟶ W),
      (PBComp ζ (j ≫ r')).hom.app i'.ker.sheaf ≫
          eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
            (congrArg (fun k => ζ ≫ k) cart.w.symm)).symm.trans
            ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
              (Category.assoc ζ g i')).symm.trans
              (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm))) ≫
          (PBComp jD (d ≫ r')).inv.app i'.ker.sheaf ≫ t =
        (PB ζ).map ((PBComp j r').inv.app i'.ker.sheaf) ≫
          (PBComp ζ j).hom.app ((PB r').obj i'.ker.sheaf) ≫
            (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app ((PB r').obj i'.ker.sheaf) ≫
            (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
            (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf) ≫ t := by
    intro W t
    have h229 : (PBComp jD (d ≫ r')).inv.app i'.ker.sheaf ≫
          (PB jD).map ((PBComp d r').inv.app i'.ker.sheaf) =
        eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
          (Category.assoc jD d r')).symm) ≫
          (PBComp (jD ≫ d) r').inv.app i'.ker.sheaf ≫
          (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) :=
      AlgebraicGeometry.Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app jD d r' i'.ker.sheaf
    have hcancel : eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
          (Category.assoc jD d r')) ≫
        eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
          (Category.assoc jD d r')).symm) = 𝟙 _ := by
      rw [eqToHom_trans]; exact eqToHom_refl _ _
    have key0 : eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
          (Category.assoc jD d r')) ≫ (PBComp jD (d ≫ r')).inv.app i'.ker.sheaf =
        (PBComp (jD ≫ d) r').inv.app i'.ker.sheaf ≫
          (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
          (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf) := by
      have key : (eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
            (Category.assoc jD d r')) ≫ (PBComp jD (d ≫ r')).inv.app i'.ker.sheaf) ≫
            (PB jD).map ((PBComp d r').inv.app i'.ker.sheaf) =
          ((PBComp (jD ≫ d) r').inv.app i'.ker.sheaf ≫
            (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
            (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf)) ≫
            (PB jD).map ((PBComp d r').inv.app i'.ker.sheaf) := by
        rw [Category.assoc (eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
            (Category.assoc jD d r'))) ((PBComp jD (d ≫ r')).inv.app i'.ker.sheaf)
            ((PB jD).map ((PBComp d r').inv.app i'.ker.sheaf)), h229,
          ← Category.assoc (eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
            (Category.assoc jD d r')))
            (eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
              (Category.assoc jD d r')).symm))
            ((PBComp (jD ≫ d) r').inv.app i'.ker.sheaf ≫
              (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf)),
          hcancel, Category.id_comp]
        simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
          CategoryTheory.Functor.map_id, Category.comp_id]
        erw [CategoryTheory.Functor.map_id, Category.comp_id]
      exact (cancel_mono ((PB jD).map ((PBComp d r').inv.app i'.ker.sheaf))).mp key
    have hinv0 : eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
            (congrArg (fun k => ζ ≫ k) cart.w.symm)).symm.trans
            ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
              (Category.assoc ζ g i')).symm.trans
              (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm))) ≫
          (PBComp jD (d ≫ r')).inv.app i'.ker.sheaf =
        (Scheme.Modules.pullbackCongr (show ζ ≫ (j ≫ r') = (jD ≫ d) ≫ r' from by
          rw [← cart'.w.symm, Category.assoc])).hom.app i'.ker.sheaf ≫
          (PBComp (jD ≫ d) r').inv.app i'.ker.sheaf ≫
          (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
          (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf) := by
      have heq : eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
            (congrArg (fun k => ζ ≫ k) cart.w.symm)).symm.trans
            ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
              (Category.assoc ζ g i')).symm.trans
              (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm))) =
          (Scheme.Modules.pullbackCongr (show ζ ≫ (j ≫ r') = (jD ≫ d) ≫ r' from by
            rw [← cart'.w.symm, Category.assoc])).hom.app i'.ker.sheaf ≫
            eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
              (Category.assoc jD d r')) := by
        rw [hcongr]; exact (eqToHom_trans _ _).symm
      calc eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
              (congrArg (fun k => ζ ≫ k) cart.w.symm)).symm.trans
              ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
                (Category.assoc ζ g i')).symm.trans
                (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm))) ≫
            (PBComp jD (d ≫ r')).inv.app i'.ker.sheaf
          = (Scheme.Modules.pullbackCongr (show ζ ≫ (j ≫ r') = (jD ≫ d) ≫ r' from by
              rw [← cart'.w.symm, Category.assoc])).hom.app i'.ker.sheaf ≫
              eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
                (Category.assoc jD d r')) ≫ (PBComp jD (d ≫ r')).inv.app i'.ker.sheaf := by
            rw [heq, Category.assoc]
        _ = (Scheme.Modules.pullbackCongr (show ζ ≫ (j ≫ r') = (jD ≫ d) ≫ r' from by
              rw [← cart'.w.symm, Category.assoc])).hom.app i'.ker.sheaf ≫
              (PBComp (jD ≫ d) r').inv.app i'.ker.sheaf ≫
              (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
              (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf) :=
            congrArg (fun φ => (Scheme.Modules.pullbackCongr (show ζ ≫ (j ≫ r') = (jD ≫ d) ≫ r' from by
              rw [← cart'.w.symm, Category.assoc])).hom.app i'.ker.sheaf ≫ φ) key0
    have hinv : ∀ {W' : ZD.Modules} (t' : (PB jD).obj ((PB (d ≫ r')).obj i'.ker.sheaf) ⟶ W'),
        eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
            (congrArg (fun k => ζ ≫ k) cart.w.symm)).symm.trans
            ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
              (Category.assoc ζ g i')).symm.trans
              (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm))) ≫
            (PBComp jD (d ≫ r')).inv.app i'.ker.sheaf ≫ t' =
          (Scheme.Modules.pullbackCongr (show ζ ≫ (j ≫ r') = (jD ≫ d) ≫ r' from by
            rw [← cart'.w.symm, Category.assoc])).hom.app i'.ker.sheaf ≫
            (PBComp (jD ≫ d) r').inv.app i'.ker.sheaf ≫
            (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
            (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf) ≫ t' := by
      intro W' t'
      rw [← Category.assoc (eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
            (congrArg (fun k => ζ ≫ k) cart.w.symm)).symm.trans
            ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
              (Category.assoc ζ g i')).symm.trans
              (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm))))
          ((PBComp jD (d ≫ r')).inv.app i'.ker.sheaf) t', hinv0]
      simp only [Category.assoc]
    calc (PBComp ζ (j ≫ r')).hom.app i'.ker.sheaf ≫
          eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
            (congrArg (fun k => ζ ≫ k) cart.w.symm)).symm.trans
            ((congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf)
              (Category.assoc ζ g i')).symm.trans
              (congrArg (fun k => (Scheme.Modules.pullback k).obj i'.ker.sheaf) cartD.w.symm))) ≫
          (PBComp jD (d ≫ r')).inv.app i'.ker.sheaf ≫ t
        = (PBComp ζ (j ≫ r')).hom.app i'.ker.sheaf ≫
            (Scheme.Modules.pullbackCongr (show ζ ≫ (j ≫ r') = (jD ≫ d) ≫ r' from by
              rw [← cart'.w.symm, Category.assoc])).hom.app i'.ker.sheaf ≫
            (PBComp (jD ≫ d) r').inv.app i'.ker.sheaf ≫
            (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
            (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf) ≫ t := by
          rw [hinv]
      _ = (PB ζ).map ((PBComp j r').inv.app i'.ker.sheaf) ≫
            (PBComp ζ j).hom.app ((PB r').obj i'.ker.sheaf) ≫
            (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app ((PB r').obj i'.ker.sheaf) ≫
            (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
            (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf) ≫ t :=
          AlgebraicGeometry.Scheme.Modules.pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app_assoc
            ζ j r' cart'.w.symm i'.ker.sheaf
            ((PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
              (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf) ≫ t)
  have h5a1 : (PBComp d r').hom.app i'.ker.sheaf ≫ i'.ker.pullbackSheafHom (d ≫ r') =
      (PB d).map (i'.ker.pullbackSheafHom r') ≫ (i'.ker.comap r').pullbackSheafHom d ≫
        eqToHom ((congrArg Scheme.IdealSheafData.sheaf (i'.ker.comap_comp d r')).symm) := by
    have hI := idealPullbackSheafHom_comp i'.ker r' d
    have hI' : ((PBComp d r').inv.app i'.ker.sheaf ≫
          (PB d).map (i'.ker.pullbackSheafHom r')) ≫ (i'.ker.comap r').pullbackSheafHom d =
        i'.ker.pullbackSheafHom (d ≫ r') ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf (i'.ker.comap_comp d r')) := by
      rw [Category.assoc]; exact hI
    calc (PBComp d r').hom.app i'.ker.sheaf ≫ i'.ker.pullbackSheafHom (d ≫ r')
        = (PBComp d r').hom.app i'.ker.sheaf ≫
            ((PBComp d r').inv.app i'.ker.sheaf ≫ (PB d).map (i'.ker.pullbackSheafHom r') ≫
              (i'.ker.comap r').pullbackSheafHom d ≫
              eqToHom ((congrArg Scheme.IdealSheafData.sheaf (i'.ker.comap_comp d r')).symm)) := by
          congr 1
          calc i'.ker.pullbackSheafHom (d ≫ r')
              = (i'.ker.pullbackSheafHom (d ≫ r') ≫
                  eqToHom (congrArg Scheme.IdealSheafData.sheaf (i'.ker.comap_comp d r'))) ≫
                  eqToHom ((congrArg Scheme.IdealSheafData.sheaf (i'.ker.comap_comp d r')).symm) := by
                rw [Category.assoc,
                  show eqToHom (congrArg Scheme.IdealSheafData.sheaf (i'.ker.comap_comp d r')) ≫
                      eqToHom ((congrArg Scheme.IdealSheafData.sheaf (i'.ker.comap_comp d r')).symm) = 𝟙 _ from by
                    rw [eqToHom_trans]; exact eqToHom_refl _ _, Category.comp_id]
            _ = (PBComp d r').inv.app i'.ker.sheaf ≫ (PB d).map (i'.ker.pullbackSheafHom r') ≫
                  (i'.ker.comap r').pullbackSheafHom d ≫
                  eqToHom ((congrArg Scheme.IdealSheafData.sheaf (i'.ker.comap_comp d r')).symm) := by
                rw [← hI']; simp only [Category.assoc]
      _ = (PB d).map (i'.ker.pullbackSheafHom r') ≫ (i'.ker.comap r').pullbackSheafHom d ≫
            eqToHom ((congrArg Scheme.IdealSheafData.sheaf (i'.ker.comap_comp d r')).symm) := by
          rw [← Category.assoc ((PBComp d r').hom.app i'.ker.sheaf)
            ((PBComp d r').inv.app i'.ker.sheaf)
            ((PB d).map (i'.ker.pullbackSheafHom r') ≫ (i'.ker.comap r').pullbackSheafHom d ≫
              eqToHom ((congrArg Scheme.IdealSheafData.sheaf (i'.ker.comap_comp d r')).symm)),
            Iso.hom_inv_id_app, Category.id_comp]
  have harg : (PB d).map (i'.ker.pullbackSheafHom r') ≫ (i'.ker.comap r').pullbackSheafHom d ≫
        eqToHom ((congrArg Scheme.IdealSheafData.sheaf (i'.ker.comap_comp d r')).symm) ≫
        eqToHom (congrArg Scheme.IdealSheafData.sheaf
          (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cartD).symm) =
      (PB d).map (i'.ker.pullbackSheafHom r' ≫
        eqToHom (congrArg Scheme.IdealSheafData.sheaf
          (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm)) ≫
        j.ker.pullbackSheafHom d ≫
        eqToHom (congrArg Scheme.IdealSheafData.sheaf
          (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm) := by
    rw [CategoryTheory.Functor.map_comp,
      Category.assoc ((PB d).map (i'.ker.pullbackSheafHom r'))
        ((PB d).map (eqToHom (congrArg Scheme.IdealSheafData.sheaf
          (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm)))
        (j.ker.pullbackSheafHom d ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf
            (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm)),
      ← Category.assoc ((PB d).map (eqToHom (congrArg Scheme.IdealSheafData.sheaf
          (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm)))
        (j.ker.pullbackSheafHom d)
        (eqToHom (congrArg Scheme.IdealSheafData.sheaf
          (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm)),
      hψcongr (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm d,
      Category.assoc ((i'.ker.comap r').pullbackSheafHom d) _
        (eqToHom (congrArg Scheme.IdealSheafData.sheaf
          (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm)),
      eqToHom_trans, eqToHom_trans]
  have hmid : (PBComp ζ j).hom.app ((PB r').obj i'.ker.sheaf) ≫
        (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app ((PB r').obj i'.ker.sheaf) ≫
        (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
        (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf ≫ i'.ker.pullbackSheafHom (d ≫ r') ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf
            (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cartD).symm)) =
      (PB ζ).map ((PB j).map (i'.ker.pullbackSheafHom r' ≫
        eqToHom (congrArg Scheme.IdealSheafData.sheaf
          (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm))) ≫
        (PBComp ζ j).hom.app j.ker.sheaf ≫
        (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app j.ker.sheaf ≫
        (PBComp jD d).inv.app j.ker.sheaf ≫
        (PB jD).map (j.ker.pullbackSheafHom d ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf
            (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm)) := by
    calc (PBComp ζ j).hom.app ((PB r').obj i'.ker.sheaf) ≫
          (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app ((PB r').obj i'.ker.sheaf) ≫
          (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
          (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf ≫ i'.ker.pullbackSheafHom (d ≫ r') ≫
            eqToHom (congrArg Scheme.IdealSheafData.sheaf
              (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cartD).symm))
        = (PBComp ζ j).hom.app ((PB r').obj i'.ker.sheaf) ≫
            (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app ((PB r').obj i'.ker.sheaf) ≫
            (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
            (PB jD).map ((PB d).map (i'.ker.pullbackSheafHom r') ≫
              (i'.ker.comap r').pullbackSheafHom d ≫
              eqToHom ((congrArg Scheme.IdealSheafData.sheaf (i'.ker.comap_comp d r')).symm) ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf
                (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cartD).symm)) := by
          rw [← Category.assoc ((PBComp d r').hom.app i'.ker.sheaf)
            (i'.ker.pullbackSheafHom (d ≫ r'))
            (eqToHom (congrArg Scheme.IdealSheafData.sheaf
              (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cartD).symm)), h5a1]
          simp only [Category.assoc]
      _ = (PBComp ζ j).hom.app ((PB r').obj i'.ker.sheaf) ≫
            (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app ((PB r').obj i'.ker.sheaf) ≫
            (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
            (PB jD).map ((PB d).map (i'.ker.pullbackSheafHom r' ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf
                (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm)) ≫
              j.ker.pullbackSheafHom d ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf
                (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm)) := by
          rw [harg]
      _ = (PBComp ζ j).hom.app ((PB r').obj i'.ker.sheaf) ≫
            (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app ((PB r').obj i'.ker.sheaf) ≫
            (PB (jD ≫ d)).map (i'.ker.pullbackSheafHom r' ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf
                (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm)) ≫
            (PBComp jD d).inv.app j.ker.sheaf ≫
            (PB jD).map (j.ker.pullbackSheafHom d ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf
                (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm)) := by
          rw [CategoryTheory.Functor.map_comp (Scheme.Modules.pullback jD) ((PB d).map (i'.ker.pullbackSheafHom r' ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf
                (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm)))
              (j.ker.pullbackSheafHom d ≫
                eqToHom (congrArg Scheme.IdealSheafData.sheaf
                  (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm)),
            ← CategoryTheory.Functor.comp_map,
            ← (Scheme.Modules.pullbackComp jD d).inv.naturality_assoc
              (i'.ker.pullbackSheafHom r' ≫
                eqToHom (congrArg Scheme.IdealSheafData.sheaf
                  (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm))
              ((PB jD).map (j.ker.pullbackSheafHom d ≫
                eqToHom (congrArg Scheme.IdealSheafData.sheaf
                  (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm)))]
      _ = (PBComp ζ j).hom.app ((PB r').obj i'.ker.sheaf) ≫
            (PB (ζ ≫ j)).map (i'.ker.pullbackSheafHom r' ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf
                (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm)) ≫
            (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app j.ker.sheaf ≫
            (PBComp jD d).inv.app j.ker.sheaf ≫
            (PB jD).map (j.ker.pullbackSheafHom d ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf
                (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm)) := by
          rw [← (Scheme.Modules.pullbackCongr cart'.w.symm).hom.naturality_assoc
            (i'.ker.pullbackSheafHom r' ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf
                (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm))
            ((PBComp jD d).inv.app j.ker.sheaf ≫
              (PB jD).map (j.ker.pullbackSheafHom d ≫
                eqToHom (congrArg Scheme.IdealSheafData.sheaf
                  (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm)))]
      _ = (PB ζ).map ((PB j).map (i'.ker.pullbackSheafHom r' ≫
            eqToHom (congrArg Scheme.IdealSheafData.sheaf
              (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm))) ≫
            (PBComp ζ j).hom.app j.ker.sheaf ≫
            (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app j.ker.sheaf ≫
            (PBComp jD d).inv.app j.ker.sheaf ≫
            (PB jD).map (j.ker.pullbackSheafHom d ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf
                (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm)) := by
          rw [← (Scheme.Modules.pullbackComp ζ j).hom.naturality_assoc
            (i'.ker.pullbackSheafHom r' ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf
                (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm))
            ((Scheme.Modules.pullbackCongr cart'.w.symm).hom.app j.ker.sheaf ≫
              (PBComp jD d).inv.app j.ker.sheaf ≫
              (PB jD).map (j.ker.pullbackSheafHom d ≫
                eqToHom (congrArg Scheme.IdealSheafData.sheaf
                  (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm))),
            CategoryTheory.Functor.comp_map]
  rw [hS1, hS2, hS3, hS4]
  simp only [← CategoryTheory.Functor.map_comp_assoc]
  have hmid' : (PBComp ζ j).hom.app ((PB r').obj i'.ker.sheaf) ≫
        (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app ((PB r').obj i'.ker.sheaf) ≫
        (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
        (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf ≫ i'.ker.pullbackSheafHom (d ≫ r') ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf
            (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cartD).symm)) ≫
        (Scheme.Hom.conormalObjIsoPullbackKer jD).inv =
      ((PB ζ).map ((PB j).map (i'.ker.pullbackSheafHom r' ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf
            (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm))) ≫
        (PBComp ζ j).hom.app j.ker.sheaf ≫
        (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app j.ker.sheaf ≫
        (PBComp jD d).inv.app j.ker.sheaf ≫
        (PB jD).map (j.ker.pullbackSheafHom d ≫
          eqToHom (congrArg Scheme.IdealSheafData.sheaf
            (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm))) ≫
        (Scheme.Hom.conormalObjIsoPullbackKer jD).inv := by
    calc (PBComp ζ j).hom.app ((PB r').obj i'.ker.sheaf) ≫
          (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app ((PB r').obj i'.ker.sheaf) ≫
          (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
          (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf ≫ i'.ker.pullbackSheafHom (d ≫ r') ≫
            eqToHom (congrArg Scheme.IdealSheafData.sheaf
              (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cartD).symm)) ≫
          (Scheme.Hom.conormalObjIsoPullbackKer jD).inv
        = ((PBComp ζ j).hom.app ((PB r').obj i'.ker.sheaf) ≫
            (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app ((PB r').obj i'.ker.sheaf) ≫
            (PBComp jD d).inv.app ((PB r').obj i'.ker.sheaf) ≫
            (PB jD).map ((PBComp d r').hom.app i'.ker.sheaf ≫ i'.ker.pullbackSheafHom (d ≫ r') ≫
              eqToHom (congrArg Scheme.IdealSheafData.sheaf
                (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cartD).symm))) ≫
            (Scheme.Hom.conormalObjIsoPullbackKer jD).inv := by
          simp only [Category.assoc]
      _ = ((PB ζ).map ((PB j).map (i'.ker.pullbackSheafHom r' ≫
            eqToHom (congrArg Scheme.IdealSheafData.sheaf
              (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i' cart).symm))) ≫
          (PBComp ζ j).hom.app j.ker.sheaf ≫
          (Scheme.Modules.pullbackCongr cart'.w.symm).hom.app j.ker.sheaf ≫
          (PBComp jD d).inv.app j.ker.sheaf ≫
          (PB jD).map (j.ker.pullbackSheafHom d ≫
            eqToHom (congrArg Scheme.IdealSheafData.sheaf
              (Scheme.IdealSheafData.ker_eq_comap_of_isPullback j cart').symm))) ≫
          (Scheme.Hom.conormalObjIsoPullbackKer jD).inv := by
          rw [hmid]
  rw [hmid']
  simp only [← CategoryTheory.Functor.map_comp_assoc, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem relativeAmbientDescentHead_addCompose
    {P U U' P' W W' Z : Scheme.{u}} [IsAffine W] [IsAffine W']
    {i : U ⟶ P} {i' : U' ⟶ P'} [IsClosedImmersion i']
    (h : U' ⟶ U) (r : W ⟶ P) {r' : W' ⟶ P'}
    {j : Z ⟶ W'} {g : Z ⟶ U'} [IsClosedImmersion j] (cart : IsPullback j g r' i')
    (R : CommRingCat.{u}) (s : W ⟶ Spec R) (f₀ f₁ : W' ⟶ W)
    (hs : f₀ ≫ s = f₁ ≫ s) (hf : j ≫ f₀ = j ≫ f₁)
    (comm : (g ≫ h) ≫ i = (j ≫ f₀) ≫ r)
    (Ω : P.Modules)
    (e : letI : W.Over (Spec R) := ⟨s⟩; (PB r).obj Ω ≅ W.relativeDifferentials R)
    (Δ : (PB h).obj ((PB i).obj Ω) ⟶ i'.conormal.obj)
    {ι : Type u} {D : ι → Scheme.{u}}
    (d : ∀ k, D k ⟶ W') (ζ : ∀ k, pullback (d k ≫ r') i' ⟶ Z)
    (hζj : ∀ k, ζ k ≫ j = pullback.fst (d k ≫ r') i' ≫ d k)
    (hζg : ∀ k, ζ k ≫ g = pullback.snd (d k ≫ r') i') (k : ι) (e1 : (pullback.snd (d k ≫ r') i' ≫ h) ≫ i = ζ k ≫ ((j ≫ f₀) ≫ r)) :
    ∀ {W : (pullback (d k ≫ r') i').Modules}
      (t : (PB (ζ k)).obj ((PB ((j ≫ f₀) ≫ r)).obj Ω) ⟶ W),
      (PB (ζ k)).map ((PBComp g h).hom.app ((PB i).obj Ω)) ≫
          (PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
          (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t =
        (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
          (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
          (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
          (PBComp ((pullback.snd (d k ≫ r') i') ≫ h) i).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr e1).hom.app Ω ≫
          (PBComp (ζ k) ((j ≫ f₀) ≫ r)).inv.app Ω ≫ t := by
  intro W t
  have hcongr : ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (M : Y.Modules),
      (Scheme.Modules.pullbackCongr h).hom.app M =
        eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj M) h) := by
    intro X Y f g h M; subst h; simp [Scheme.Modules.pullbackCongr]
  have hcongcomp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) {a b : Y ⟶ Z} (p : a = b)
      (M : Z.Modules) {W : X.Modules} (t : (Scheme.Modules.pullback (f ≫ b)).obj M ⟶ W),
      (Scheme.Modules.pullback f).map ((Scheme.Modules.pullbackCongr p).hom.app M) ≫
          (Scheme.Modules.pullbackComp f b).hom.app M ≫ t =
        (Scheme.Modules.pullbackComp f a).hom.app M ≫
          (Scheme.Modules.pullbackCongr (congrArg (fun k => f ≫ k) p)).hom.app M ≫ t := by
    intro X Y Z f a b p M W t; subst p; simp [Scheme.Modules.pullbackCongr]
  have e1 : (pullback.snd (d k ≫ r') i' ≫ h) ≫ i = ζ k ≫ ((j ≫ f₀) ≫ r) := by
    rw [← hζg k, Category.assoc (ζ k) g h, Category.assoc, comm]
  have ph2 : ζ k ≫ (g ≫ h) = pullback.snd (d k ≫ r') i' ≫ h := by
    rw [← Category.assoc (ζ k) g h, hζg k]
  have h260 := Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app (hζg k) h ((PB i).obj Ω)
  have h260' : (PBComp (ζ k ≫ g) h).hom.app ((PB i).obj Ω) ≫
        eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
          (congrArg (fun k => k ≫ h) (hζg k))) =
      (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
        (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) := h260.symm
  have h260_2 := Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app ph2 i Ω
  have h260_2' : (PBComp (ζ k ≫ (g ≫ h)) i).hom.app Ω ≫
        eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
          (congrArg (fun k => k ≫ i) ph2)) =
      (Scheme.Modules.pullbackCongr ph2).hom.app ((PB i).obj Ω) ≫
        (PBComp ((pullback.snd (d k ≫ r') i') ≫ h) i).hom.app Ω := h260_2.symm
  have hAssoc2t : ∀ {W' : (pullback (d k ≫ r') i').Modules}
      (t' : (PB (ζ k ≫ ((g ≫ h) ≫ i))).obj Ω ⟶ W'),
      (PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω) ≫
          (PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
          (PBComp (ζ k) ((g ≫ h) ≫ i)).hom.app Ω ≫ t' =
        (PBComp (ζ k ≫ (g ≫ h)) i).hom.app Ω ≫
          eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
            (Category.assoc (ζ k) (g ≫ h) i)) ≫ t' := by
    intro W' t'
    calc (PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω) ≫
          (PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
          (PBComp (ζ k) ((g ≫ h) ≫ i)).hom.app Ω ≫ t'
        = (PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω) ≫
            ((PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
              (PBComp (ζ k) ((g ≫ h) ≫ i)).hom.app Ω) ≫ t' := by
          simp only [Category.assoc]
      _ = (PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω) ≫
            ((PBComp (ζ k) (g ≫ h)).hom.app ((PB i).obj Ω) ≫
              (PBComp (ζ k ≫ (g ≫ h)) i).hom.app Ω ≫
              eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                (Category.assoc (ζ k) (g ≫ h) i))) ≫ t' := by
          erw [AlgebraicGeometry.Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app
            (ζ k) (g ≫ h) i Ω]
      _ = (PBComp (ζ k ≫ (g ≫ h)) i).hom.app Ω ≫
            eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
              (Category.assoc (ζ k) (g ≫ h) i)) ≫ t' := by
          simp only [Category.assoc]
          rw [← Category.assoc ((PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω))
            ((PBComp (ζ k) (g ≫ h)).hom.app ((PB i).obj Ω))
            ((PBComp (ζ k ≫ (g ≫ h)) i).hom.app Ω ≫
              eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                (Category.assoc (ζ k) (g ≫ h) i)) ≫ t'),
            Iso.inv_hom_id_app, Category.id_comp]
  have hcancel_e1congr : eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
        (congrArg (fun k => k ≫ h) (hζg k))).symm.trans
        (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
          (Category.assoc (ζ k) g h))) ≫
      (Scheme.Modules.pullbackCongr ph2).hom.app ((PB i).obj Ω) = 𝟙 _ := by
    rw [hcongr, eqToHom_trans]; exact eqToHom_refl _ _
  calc (PB (ζ k)).map ((PBComp g h).hom.app ((PB i).obj Ω)) ≫
        (PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
        (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t
      = (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
          (PBComp (ζ k ≫ g) h).hom.app ((PB i).obj Ω) ≫
          eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
            (Category.assoc (ζ k) g h)) ≫
          (PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω) ≫
          (PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
          (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t := by
        calc (PB (ζ k)).map ((PBComp g h).hom.app ((PB i).obj Ω)) ≫
              (PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
              (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t
            = (PB (ζ k)).map ((PBComp g h).hom.app ((PB i).obj Ω)) ≫
                (PBComp (ζ k) (g ≫ h)).hom.app ((PB i).obj Ω) ≫
                (PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω) ≫
                (PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
                (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t := by
              rw [← Category.assoc ((PBComp (ζ k) (g ≫ h)).hom.app ((PB i).obj Ω))
                ((PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω))
                ((PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
                  (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t),
                Iso.hom_inv_id_app, Category.id_comp]
          _ = (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
                (PBComp (ζ k ≫ g) h).hom.app ((PB i).obj Ω) ≫
                eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                  (Category.assoc (ζ k) g h)) ≫
                (PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω) ≫
                (PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
                (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t := by
              rw [← Category.assoc ((PB (ζ k)).map ((PBComp g h).hom.app ((PB i).obj Ω)))
                ((PBComp (ζ k) (g ≫ h)).hom.app ((PB i).obj Ω))
                ((PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω) ≫
                  (PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
                  (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t),
                AlgebraicGeometry.Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app (ζ k) g h ((PB i).obj Ω)]
              simp only [Category.assoc]
    _ = (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
          (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
          (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
          eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
            (congrArg (fun k => k ≫ h) (hζg k))).symm.trans
            (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
              (Category.assoc (ζ k) g h))) ≫
          (PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω) ≫
          (PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
          (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t := by
        have hsplit : eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
              (Category.assoc (ζ k) g h)) =
            eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
              (congrArg (fun k => k ≫ h) (hζg k))) ≫
            eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
              (congrArg (fun k => k ≫ h) (hζg k))).symm.trans
              (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                (Category.assoc (ζ k) g h))) := (eqToHom_trans _ _).symm
        rw [hsplit]
        simp only [Category.assoc]
        rw [← Category.assoc ((PBComp (ζ k ≫ g) h).hom.app ((PB i).obj Ω))
          (eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
            (congrArg (fun k => k ≫ h) (hζg k))))
          (eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
            (congrArg (fun k => k ≫ h) (hζg k))).symm.trans
            (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
              (Category.assoc (ζ k) g h))) ≫
            (PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω) ≫
            (PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
            (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t)]
        rw [h260']
        simp only [Category.assoc]
    _ = (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
          (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
          (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
          eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
            (congrArg (fun k => k ≫ h) (hζg k))).symm.trans
            (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
              (Category.assoc (ζ k) g h))) ≫
          (PBComp (ζ k ≫ (g ≫ h)) i).hom.app Ω ≫
          eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
            (Category.assoc (ζ k) (g ≫ h) i)) ≫
          (PBComp (ζ k) ((g ≫ h) ≫ i)).inv.app Ω ≫
          (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t := by
        calc (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
              (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
              (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
              eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                (congrArg (fun k => k ≫ h) (hζg k))).symm.trans
                (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                  (Category.assoc (ζ k) g h))) ≫
              (PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω) ≫
              (PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
              (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t
            = (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
                (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
                (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
                eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                  (congrArg (fun k => k ≫ h) (hζg k))).symm.trans
                  (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                    (Category.assoc (ζ k) g h))) ≫
                (PBComp (ζ k) (g ≫ h)).inv.app ((PB i).obj Ω) ≫
                (PB (ζ k)).map ((PBComp (g ≫ h) i).hom.app Ω) ≫
                (PBComp (ζ k) ((g ≫ h) ≫ i)).hom.app Ω ≫
                (PBComp (ζ k) ((g ≫ h) ≫ i)).inv.app Ω ≫
                (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t := by
              rw [← Category.assoc ((PBComp (ζ k) ((g ≫ h) ≫ i)).hom.app Ω)
                ((PBComp (ζ k) ((g ≫ h) ≫ i)).inv.app Ω)
                ((PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t),
                Iso.hom_inv_id_app, Category.id_comp]
          _ = (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
                (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
                (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
                eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                  (congrArg (fun k => k ≫ h) (hζg k))).symm.trans
                  (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                    (Category.assoc (ζ k) g h))) ≫
                (PBComp (ζ k ≫ (g ≫ h)) i).hom.app Ω ≫
                eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                  (Category.assoc (ζ k) (g ≫ h) i)) ≫
                (PBComp (ζ k) ((g ≫ h) ≫ i)).inv.app Ω ≫
                (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t := by
              rw [hAssoc2t]
    _ = (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
          (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
          (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
          (PBComp ((pullback.snd (d k ≫ r') i') ≫ h) i).hom.app Ω ≫
          eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
            (congrArg (fun k => k ≫ i) ph2)).symm.trans
            (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
              (Category.assoc (ζ k) (g ≫ h) i))) ≫
          (PBComp (ζ k) ((g ≫ h) ≫ i)).inv.app Ω ≫
          (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t := by
        have hsplit2 : eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
              (Category.assoc (ζ k) (g ≫ h) i)) =
            eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
              (congrArg (fun k => k ≫ i) ph2)) ≫
            eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
              (congrArg (fun k => k ≫ i) ph2)).symm.trans
              (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                (Category.assoc (ζ k) (g ≫ h) i))) := (eqToHom_trans _ _).symm
        calc (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
              (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
              (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
              eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                (congrArg (fun k => k ≫ h) (hζg k))).symm.trans
                (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                  (Category.assoc (ζ k) g h))) ≫
              (PBComp (ζ k ≫ (g ≫ h)) i).hom.app Ω ≫
              eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                (Category.assoc (ζ k) (g ≫ h) i)) ≫
              (PBComp (ζ k) ((g ≫ h) ≫ i)).inv.app Ω ≫
              (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t
            = (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
                (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
                (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
                eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                  (congrArg (fun k => k ≫ h) (hζg k))).symm.trans
                  (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                    (Category.assoc (ζ k) g h))) ≫
                (Scheme.Modules.pullbackCongr ph2).hom.app ((PB i).obj Ω) ≫
                (PBComp ((pullback.snd (d k ≫ r') i') ≫ h) i).hom.app Ω ≫
                eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                  (congrArg (fun k => k ≫ i) ph2)).symm.trans
                  (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                    (Category.assoc (ζ k) (g ≫ h) i))) ≫
                (PBComp (ζ k) ((g ≫ h) ≫ i)).inv.app Ω ≫
                (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t := by
              rw [hsplit2]
              simp only [Category.assoc]
              rw [← Category.assoc ((PBComp (ζ k ≫ (g ≫ h)) i).hom.app Ω)
                (eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                  (congrArg (fun k => k ≫ i) ph2)))
                (eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                  (congrArg (fun k => k ≫ i) ph2)).symm.trans
                  (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                    (Category.assoc (ζ k) (g ≫ h) i))) ≫
                  (PBComp (ζ k) ((g ≫ h) ≫ i)).inv.app Ω ≫
                  (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t)]
              rw [h260_2']
              simp only [Category.assoc]
          _ = (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
                (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
                (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
                (PBComp ((pullback.snd (d k ≫ r') i') ≫ h) i).hom.app Ω ≫
                eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                  (congrArg (fun k => k ≫ i) ph2)).symm.trans
                  (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                    (Category.assoc (ζ k) (g ≫ h) i))) ≫
                (PBComp (ζ k) ((g ≫ h) ≫ i)).inv.app Ω ≫
                (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t := by
              rw [← Category.assoc
                (eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                  (congrArg (fun k => k ≫ h) (hζg k))).symm.trans
                  (congrArg (fun k => (Scheme.Modules.pullback k).obj ((PB i).obj Ω))
                    (Category.assoc (ζ k) g h))))
                ((Scheme.Modules.pullbackCongr ph2).hom.app ((PB i).obj Ω))
                ((PBComp ((pullback.snd (d k ≫ r') i') ≫ h) i).hom.app Ω ≫
                  eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                    (congrArg (fun k => k ≫ i) ph2)).symm.trans
                    (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                      (Category.assoc (ζ k) (g ≫ h) i))) ≫
                  (PBComp (ζ k) ((g ≫ h) ≫ i)).inv.app Ω ≫
                  (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t),
                hcancel_e1congr, Category.id_comp]
    _ = (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
          (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
          (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
          (PBComp ((pullback.snd (d k ≫ r') i') ≫ h) i).hom.app Ω ≫
          (Scheme.Modules.pullbackCongr e1).hom.app Ω ≫
          (PBComp (ζ k) ((j ≫ f₀) ≫ r)).inv.app Ω ≫ t := by
        have h270 := AlgebraicGeometry.Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app
          (ζ k) comm Ω
        have hcongr' : eqToHom (((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
              (congrArg (fun k => k ≫ i) ph2)).symm.trans
              (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                (Category.assoc (ζ k) (g ≫ h) i))).trans
              (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                (congrArg (fun m => ζ k ≫ m) comm))) =
            (Scheme.Modules.pullbackCongr e1).hom.app Ω := (hcongr e1 Ω).symm
        calc (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
              (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
              (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
              (PBComp ((pullback.snd (d k ≫ r') i') ≫ h) i).hom.app Ω ≫
              eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                (congrArg (fun k => k ≫ i) ph2)).symm.trans
                (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                  (Category.assoc (ζ k) (g ≫ h) i))) ≫
              (PBComp (ζ k) ((g ≫ h) ≫ i)).inv.app Ω ≫
              (PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω) ≫ t
            = (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
                (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
                (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
                (PBComp ((pullback.snd (d k ≫ r') i') ≫ h) i).hom.app Ω ≫
                eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                  (congrArg (fun k => k ≫ i) ph2)).symm.trans
                  (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                    (Category.assoc (ζ k) (g ≫ h) i))) ≫
                (eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                  (congrArg (fun m => ζ k ≫ m) comm)) ≫
                  (PBComp (ζ k) ((j ≫ f₀) ≫ r)).inv.app Ω) ≫ t := by
              rw [← Category.assoc ((PBComp (ζ k) ((g ≫ h) ≫ i)).inv.app Ω)
                ((PB (ζ k)).map ((Scheme.Modules.pullbackCongr comm).hom.app Ω)) t, h270]
          _ = (PBComp (ζ k) g).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
                (Scheme.Modules.pullbackCongr (hζg k)).hom.app ((PB h).obj ((PB i).obj Ω)) ≫
                (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
                (PBComp ((pullback.snd (d k ≫ r') i') ≫ h) i).hom.app Ω ≫
                (Scheme.Modules.pullbackCongr e1).hom.app Ω ≫
                (PBComp (ζ k) ((j ≫ f₀) ≫ r)).inv.app Ω ≫ t := by
              simp only [Category.assoc]
              rw [← Category.assoc
                (eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                  (congrArg (fun k => k ≫ i) ph2)).symm.trans
                  (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                    (Category.assoc (ζ k) (g ≫ h) i))))
                (eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
                  (congrArg (fun m => ζ k ≫ m) comm)))
                ((PBComp (ζ k) ((j ≫ f₀) ≫ r)).inv.app Ω ≫ t),
                eqToHom_trans, hcongr']

set_option backward.isDefEq.respectTransparency false in
private theorem relativeAmbientDescentComm_addCompose
    {P U U' P' W W' Z : Scheme.{u}} [IsAffine W] [IsAffine W']
    {i : U ⟶ P} {i' : U' ⟶ P'} [IsClosedImmersion i']
    (h : U' ⟶ U) (r : W ⟶ P) {r' : W' ⟶ P'}
    {j : Z ⟶ W'} {g : Z ⟶ U'} [IsClosedImmersion j] (cart : IsPullback j g r' i')
    (R : CommRingCat.{u}) (s : W ⟶ Spec R) (f₀ f₁ : W' ⟶ W)
    (hs : f₀ ≫ s = f₁ ≫ s) (hf : j ≫ f₀ = j ≫ f₁)
    (comm : (g ≫ h) ≫ i = (j ≫ f₀) ≫ r)
    (Ω : P.Modules)
    (e : letI : W.Over (Spec R) := ⟨s⟩; (PB r).obj Ω ≅ W.relativeDifferentials R)
    (Δ : (PB h).obj ((PB i).obj Ω) ⟶ i'.conormal.obj)
    {ι : Type u} {D : ι → Scheme.{u}}
    (d : ∀ k, D k ⟶ W') (ζ : ∀ k, pullback (d k ≫ r') i' ⟶ Z)
    (hζj : ∀ k, ζ k ≫ j = pullback.fst (d k ≫ r') i' ≫ d k)
    (hζg : ∀ k, ζ k ≫ g = pullback.snd (d k ≫ r') i') (hcart' : ∀ k, IsPullback (pullback.fst (d k ≫ r') i') (ζ k) (d k) j) (k : ι) (e1 : (pullback.snd (d k ≫ r') i' ≫ h) ≫ i = ζ k ≫ ((j ≫ f₀) ≫ r)) :
    (Scheme.Modules.pullbackCongr e1).hom.app Ω ≫
        (PBComp (ζ k) ((j ≫ f₀) ≫ r)).inv.app Ω ≫
        (PB (ζ k)).map ((PBComp (j ≫ f₀) r).inv.app Ω) ≫
        (PB (ζ k)).map ((PBComp j f₀).inv.app ((PB r).obj Ω)) ≫
        (PB (ζ k)).map ((PB j).map ((PB f₀).map e.hom)) ≫
        (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
        conormalCartesianMap (hcart' k) =
      (Scheme.Modules.pullbackCongr (e1.trans (Category.assoc (ζ k) (j ≫ f₀) r).symm)).hom.app Ω ≫
        (PBComp (ζ k ≫ (j ≫ f₀)) r).inv.app Ω ≫
        (PBComp (ζ k) (j ≫ f₀)).inv.app ((PB r).obj Ω) ≫
        (PB (ζ k)).map ((PBComp j f₀).inv.app ((PB r).obj Ω)) ≫
        (PB (ζ k)).map ((PB j).map ((PB f₀).map e.hom)) ≫
        (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
        conormalCartesianMap (hcart' k) := by
  have hcongr : ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (M : Y.Modules),
      (Scheme.Modules.pullbackCongr h).hom.app M =
        eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj M) h) := by
    intro X Y f g h M; subst h; simp [Scheme.Modules.pullbackCongr]
  have commDk : (pullback.snd (d k ≫ r') i' ≫ h) ≫ i =
      (pullback.fst (d k ≫ r') i' ≫ (d k ≫ f₀)) ≫ r := by
    have e1 : (pullback.snd (d k ≫ r') i' ≫ h) ≫ i = ζ k ≫ ((j ≫ f₀) ≫ r) := by
      rw [← hζg k, Category.assoc (ζ k) g h, Category.assoc, comm]
    rw [e1, ← Category.assoc (pullback.fst (d k ≫ r') i') (d k) f₀, ← hζj k,
      Category.assoc (ζ k) j f₀, Category.assoc (ζ k) (j ≫ f₀) r]
  have h229 := AlgebraicGeometry.Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
    (ζ k) (j ≫ f₀) r Ω
  have hcongr2 : (Scheme.Modules.pullbackCongr e1).hom.app Ω ≫
        eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
          (Category.assoc (ζ k) (j ≫ f₀) r)).symm) =
      (Scheme.Modules.pullbackCongr (e1.trans (Category.assoc (ζ k) (j ≫ f₀) r).symm)).hom.app Ω := by
    exact (congrArg (· ≫ eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
        (Category.assoc (ζ k) (j ≫ f₀) r)).symm)) (hcongr e1 Ω)).trans
      ((eqToHom_trans _ _).trans (hcongr (e1.trans (Category.assoc (ζ k) (j ≫ f₀) r).symm) Ω).symm)
  calc (Scheme.Modules.pullbackCongr e1).hom.app Ω ≫
        (PBComp (ζ k) ((j ≫ f₀) ≫ r)).inv.app Ω ≫
        (PB (ζ k)).map ((PBComp (j ≫ f₀) r).inv.app Ω) ≫
        (PB (ζ k)).map ((PBComp j f₀).inv.app ((PB r).obj Ω)) ≫
        (PB (ζ k)).map ((PB j).map ((PB f₀).map e.hom)) ≫
        (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
        conormalCartesianMap (hcart' k)
      = (Scheme.Modules.pullbackCongr e1).hom.app Ω ≫
          eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
            (Category.assoc (ζ k) (j ≫ f₀) r)).symm) ≫
          (PBComp (ζ k ≫ (j ≫ f₀)) r).inv.app Ω ≫
          (PBComp (ζ k) (j ≫ f₀)).inv.app ((PB r).obj Ω) ≫
          (PB (ζ k)).map ((PBComp j f₀).inv.app ((PB r).obj Ω)) ≫
          (PB (ζ k)).map ((PB j).map ((PB f₀).map e.hom)) ≫
          (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
          conormalCartesianMap (hcart' k) := by
        rw [← Category.assoc ((PBComp (ζ k) ((j ≫ f₀) ≫ r)).inv.app Ω)
          ((PB (ζ k)).map ((PBComp (j ≫ f₀) r).inv.app Ω))
          ((PB (ζ k)).map ((PBComp j f₀).inv.app ((PB r).obj Ω)) ≫
            (PB (ζ k)).map ((PB j).map ((PB f₀).map e.hom)) ≫
            (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
            conormalCartesianMap (hcart' k)), h229]
        simp only [Category.assoc]
    _ = (Scheme.Modules.pullbackCongr (e1.trans (Category.assoc (ζ k) (j ≫ f₀) r).symm)).hom.app Ω ≫
          (PBComp (ζ k ≫ (j ≫ f₀)) r).inv.app Ω ≫
          (PBComp (ζ k) (j ≫ f₀)).inv.app ((PB r).obj Ω) ≫
          (PB (ζ k)).map ((PBComp j f₀).inv.app ((PB r).obj Ω)) ≫
          (PB (ζ k)).map ((PB j).map ((PB f₀).map e.hom)) ≫
          (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
          conormalCartesianMap (hcart' k) := by
        rw [← Category.assoc ((Scheme.Modules.pullbackCongr e1).hom.app Ω)
          (eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj Ω)
            (Category.assoc (ζ k) (j ≫ f₀) r)).symm))
          ((PBComp (ζ k ≫ (j ≫ f₀)) r).inv.app Ω ≫
            (PBComp (ζ k) (j ≫ f₀)).inv.app ((PB r).obj Ω) ≫
            (PB (ζ k)).map ((PBComp j f₀).inv.app ((PB r).obj Ω)) ≫
            (PB (ζ k)).map ((PB j).map ((PB f₀).map e.hom)) ≫
            (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
            conormalCartesianMap (hcart' k)), hcongr2]



set_option backward.isDefEq.respectTransparency false in
/-- Étale-local descent of the chartwise difference condition in the two lift slots:
if the condition holds on every member of an affine étale family whose closed pullbacks
cover the closed locus, it holds on the original chart. -/
@[blueprint "relative_ambient_difference_add_compose_chartwise_descent"]
theorem isRelativeDifferenceOnAffineChart_of_etale_family_addCompose
    {P U U' P' W W' Z : Scheme.{u}} [IsAffine W] [IsAffine W']
    {i : U ⟶ P} {i' : U' ⟶ P'} [IsClosedImmersion i']
    (h : U' ⟶ U) (r : W ⟶ P) {r' : W' ⟶ P'}
    {j : Z ⟶ W'} {g : Z ⟶ U'} [IsClosedImmersion j] (cart : IsPullback j g r' i')
    (R : CommRingCat.{u}) (s : W ⟶ Spec R) (f₀ f₁ : W' ⟶ W)
    (hs : f₀ ≫ s = f₁ ≫ s) (hf : j ≫ f₀ = j ≫ f₁)
    (comm : (g ≫ h) ≫ i = (j ≫ f₀) ≫ r)
    (Ω : P.Modules)
    (e : letI : W.Over (Spec R) := ⟨s⟩; (PB r).obj Ω ≅ W.relativeDifferentials R)
    (Δ : (PB h).obj ((PB i).obj Ω) ⟶ i'.conormal.obj)
    {ι : Type u} {D : ι → Scheme.{u}} (hDaff : ∀ k, IsAffine (D k))
    (d : ∀ k, D k ⟶ W') (hdEt : ∀ k, Etale (d k))
    (ζ : ∀ k, pullback (d k ≫ r') i' ⟶ Z)
    (hζj : ∀ k, ζ k ≫ j = pullback.fst (d k ≫ r') i' ≫ d k)
    (hζg : ∀ k, ζ k ≫ g = pullback.snd (d k ≫ r') i')
    (hsurj : ∀ z : Z, ∃ k, ∃ y : ↥(pullback (d k ≫ r') i'), ζ k y = z)
    (hD : ∀ k, letI : IsAffine (D k) := hDaff k
      IsRelativeDifferenceOnAffineChart h r (IsPullback.of_hasPullback (d k ≫ r') i') R s
        (d k ≫ f₀) (d k ≫ f₁)
        (by rw [Category.assoc, Category.assoc, hs])
        (by
          rw [← Category.assoc, ← Category.assoc, ← hζj k, Category.assoc, Category.assoc, hf])
        (by
          have e1 : (pullback.snd (d k ≫ r') i' ≫ h) ≫ i = ζ k ≫ ((j ≫ f₀) ≫ r) := by
            rw [← hζg k, Category.assoc (ζ k) g h, Category.assoc, comm]
          rw [e1, ← Category.assoc (pullback.fst (d k ≫ r') i') (d k) f₀, ← hζj k,
            Category.assoc (ζ k) j f₀, Category.assoc (ζ k) (j ≫ f₀) r])
        Ω e Δ) :
    IsRelativeDifferenceOnAffineChart h r cart R s f₀ f₁ hs hf comm Ω e Δ := by
  have hcongr : ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) (M : Y.Modules),
      (Scheme.Modules.pullbackCongr h).hom.app M =
        eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj M) h) := by
    intro X Y f g h M; subst h; simp [Scheme.Modules.pullbackCongr]
  have hinvcongr : ∀ {X Y Z W : Scheme.{u}} (a b : X ⟶ Y) (p : a = b) (f : Y ⟶ Z)
      (M : Z.Modules) {W' : X.Modules} (t : (Scheme.Modules.pullback b).obj ((Scheme.Modules.pullback f).obj M) ⟶ W'),
      (Scheme.Modules.pullbackComp a f).inv.app M ≫
          (Scheme.Modules.pullbackCongr p).hom.app ((Scheme.Modules.pullback f).obj M) ≫ t =
        (Scheme.Modules.pullbackCongr (congrArg (fun k => k ≫ f) p)).hom.app M ≫
          (Scheme.Modules.pullbackComp b f).inv.app M ≫ t := by
    intro X Y Z W a b p f M W' t; subst p; simp [Scheme.Modules.pullbackCongr]
  have hcart' : ∀ k, IsPullback (pullback.fst (d k ≫ r') i') (ζ k) (d k) j := by
    intro k
    refine IsPullback.of_bot (h₁₁ := pullback.fst (d k ≫ r') i') (v₁₁ := ζ k)
      (v₁₂ := d k) (h₂₁ := j) (h₃₁ := i') (v₂₁ := g) (v₂₂ := r') ?_ (hζj k).symm cart
    rw [hζg k]
    exact IsPullback.of_hasPullback (d k ≫ r') i'
  have hζet : ∀ k, Etale (ζ k) :=
    fun k => MorphismProperty.IsStableUnderBaseChange.of_isPullback (hcart' k) (hdEt k)
  haveI : ∀ k, Flat (ζ k) := fun k => by haveI := hζet k; infer_instance
  show (PB g).map Δ ≫ conormalCartesianMap cart =
    (PBComp g h).hom.app ((PB i).obj Ω) ≫ (PBComp (g ≫ h) i).hom.app Ω ≫
      (Scheme.Modules.pullbackCongr comm).hom.app Ω ≫ (PBComp (j ≫ f₀) r).inv.app Ω ≫
      (PBComp j f₀).inv.app ((PB r).obj Ω) ≫ (PB j).map ((PB f₀).map e.hom) ≫
      (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose
  apply hom_ext_of_flat_family_addCompose ζ hsurj
  intro k
  haveI : Flat (d k) := by haveI := hdEt k; infer_instance
  haveI : IsIso (conormalCartesianMap (hcart' k)) :=
    relativeAmbientDifferenceFlatConormalIso (hcart' k)
  apply (cancel_mono (conormalCartesianMap (hcart' k))).mp
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [← CategoryTheory.Functor.comp_map,
    ← conormalCartesianMap_pullback_addCompose cart (IsPullback.of_hasPullback (d k ≫ r') i')
      (hcart' k) (hζg k),
    (Scheme.Modules.pullbackComp (ζ k) g).hom.naturality_assoc Δ
      ((Scheme.Modules.pullbackCongr (hζg k)).hom.app i'.conormal.obj ≫
        conormalCartesianMap (IsPullback.of_hasPullback (d k ≫ r') i')),
    (Scheme.Modules.pullbackCongr (hζg k)).hom.naturality_assoc Δ
      (conormalCartesianMap (IsPullback.of_hasPullback (d k ≫ r') i'))]
  have e1 : (pullback.snd (d k ≫ r') i' ≫ h) ≫ i = ζ k ≫ ((j ≫ f₀) ≫ r) := by
    rw [← hζg k, Category.assoc (ζ k) g h, Category.assoc, comm]
  rw [relativeAmbientDescentHead_addCompose h r cart R s f₀ f₁ hs hf comm Ω e Δ d ζ hζj hζg k e1]
  rw [relativeAmbientDescentComm_addCompose h r cart R s f₀ f₁ hs hf comm Ω e Δ d ζ hζj hζg hcart' k e1]
  have ph : ζ k ≫ (j ≫ f₀) = pullback.fst (d k ≫ r') i' ≫ (d k ≫ f₀) := by
    rw [← Category.assoc (ζ k) j f₀, hζj k, Category.assoc]
  letI : W.Over (Spec R) := ⟨s⟩
  have hA56 : (PBComp j f₀).inv.app ((PB r).obj Ω) ≫
        (PB j).map ((PB f₀).map e.hom) =
      (PB (j ≫ f₀)).map e.hom ≫ (PBComp j f₀).inv.app (W.relativeDifferentials R) := by
    rw [← CategoryTheory.Functor.comp_map, ← (Scheme.Modules.pullbackComp j f₀).inv.naturality e.hom]
  have hR3seg1 :    (PBComp (ζ k) (j ≫ f₀)).inv.app ((PB r).obj Ω) ≫
        (PB (ζ k)).map ((PBComp j f₀).inv.app ((PB r).obj Ω)) ≫
        (PB (ζ k)).map ((PB j).map ((PB f₀).map e.hom)) ≫
        (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
        conormalCartesianMap (hcart' k) =
      (Scheme.Modules.pullbackCongr ph).hom.app ((PB r).obj Ω) ≫
        (PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).inv.app ((PB r).obj Ω) ≫
        (PB (pullback.fst (d k ≫ r') i')).map ((PB (d k ≫ f₀)).map e.hom) ≫
        (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
          (W.relativeDifferentials R) ≫
        (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
        (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
        conormalCartesianMap (hcart' k) := by
    calc (PBComp (ζ k) (j ≫ f₀)).inv.app ((PB r).obj Ω) ≫
          (PB (ζ k)).map ((PBComp j f₀).inv.app ((PB r).obj Ω)) ≫
          (PB (ζ k)).map ((PB j).map ((PB f₀).map e.hom)) ≫
          (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
          conormalCartesianMap (hcart' k)
        = (PBComp (ζ k) (j ≫ f₀)).inv.app ((PB r).obj Ω) ≫
            (PB (ζ k)).map ((PB (j ≫ f₀)).map e.hom) ≫
            (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
            (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
            conormalCartesianMap (hcart' k) := by
          rw [← CategoryTheory.Functor.map_comp_assoc, hA56, CategoryTheory.Functor.map_comp]
          simp only [Category.assoc]
      _ = (Scheme.Modules.pullbackCongr ph).hom.app ((PB r).obj Ω) ≫
            (PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).inv.app ((PB r).obj Ω) ≫
            (PB (pullback.fst (d k ≫ r') i')).map ((PB (d k ≫ f₀)).map e.hom) ≫
            (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
              (W.relativeDifferentials R) ≫
            (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
            (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
            conormalCartesianMap (hcart' k) := by
          have hΦseg : (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                ((PB r).obj Ω) ≫
              (PB (ζ k)).map ((PB (j ≫ f₀)).map e.hom) ≫
              (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
              (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
              conormalCartesianMap (hcart' k) =
            (PB (pullback.fst (d k ≫ r') i')).map ((PB (d k ≫ f₀)).map e.hom) ≫
              (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                (W.relativeDifferentials R) ≫
              (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
              (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
              conormalCartesianMap (hcart' k) := by
            calc (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                  ((PB r).obj Ω) ≫
                (PB (ζ k)).map ((PB (j ≫ f₀)).map e.hom) ≫
                (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
                (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                conormalCartesianMap (hcart' k)
                = (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                  ((PB r).obj Ω) ≫
                  (PB (ζ k)).map ((PB (j ≫ f₀)).map e.hom) ≫
                  (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).hom.app
                    (W.relativeDifferentials R) ≫
                  (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                    (W.relativeDifferentials R) ≫
                  (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
                  (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                  conormalCartesianMap (hcart' k) := by
                  rw [← Category.assoc
                    ((AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).hom.app
                      (W.relativeDifferentials R))
                    ((AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                      (W.relativeDifferentials R))
                    ((PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
                      (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                      conormalCartesianMap (hcart' k)), Iso.hom_inv_id_app, Category.id_comp]
              _ = (PB (pullback.fst (d k ≫ r') i')).map ((PB (d k ≫ f₀)).map e.hom) ≫
                    (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                      (W.relativeDifferentials R) ≫
                    (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
                    (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                    conormalCartesianMap (hcart' k) := by
                  rw [← CategoryTheory.Functor.comp_map,
                    ← (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.naturality_assoc
                      e.hom
                      ((AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).hom.app
                        (W.relativeDifferentials R) ≫
                        (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                          (W.relativeDifferentials R) ≫
                        (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
                        (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                        conormalCartesianMap (hcart' k)),
                    ← Category.assoc
                      ((AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                        (W.relativeDifferentials R))
                      ((AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).hom.app
                        (W.relativeDifferentials R))
                      ((AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                        (W.relativeDifferentials R) ≫
                        (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
                        (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                        conormalCartesianMap (hcart' k)),
                    Iso.inv_hom_id_app, Category.id_comp, CategoryTheory.Functor.comp_map]
          calc (PBComp (ζ k) (j ≫ f₀)).inv.app ((PB r).obj Ω) ≫
                (PB (ζ k)).map ((PB (j ≫ f₀)).map e.hom) ≫
                (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
                (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                conormalCartesianMap (hcart' k)
              = (PBComp (ζ k) (j ≫ f₀)).inv.app ((PB r).obj Ω) ≫
                  (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).hom.app
                    ((PB r).obj Ω) ≫
                  (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                    ((PB r).obj Ω) ≫
                  (PB (ζ k)).map ((PB (j ≫ f₀)).map e.hom) ≫
                  (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
                  (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                  conormalCartesianMap (hcart' k) := by
                rw [← Category.assoc
                  ((AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).hom.app
                    ((PB r).obj Ω))
                  ((AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                    ((PB r).obj Ω))
                  ((PB (ζ k)).map ((PB (j ≫ f₀)).map e.hom) ≫
                    (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
                    (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                    conormalCartesianMap (hcart' k)), Iso.hom_inv_id_app, Category.id_comp]
            _ = (PBComp (ζ k) (j ≫ f₀)).inv.app ((PB r).obj Ω) ≫
                  ((PBComp (ζ k) (j ≫ f₀)).hom.app ((PB r).obj Ω) ≫
                    (Scheme.Modules.pullbackCongr ph).hom.app ((PB r).obj Ω) ≫
                    (PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).inv.app ((PB r).obj Ω)) ≫
                  (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                    ((PB r).obj Ω) ≫
                  (PB (ζ k)).map ((PB (j ≫ f₀)).map e.hom) ≫
                  (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
                  (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                  conormalCartesianMap (hcart' k) := by
                rw [AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq_hom_app]
            _ = (Scheme.Modules.pullbackCongr ph).hom.app ((PB r).obj Ω) ≫
                  (PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).inv.app ((PB r).obj Ω) ≫
                  (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                    ((PB r).obj Ω) ≫
                  (PB (ζ k)).map ((PB (j ≫ f₀)).map e.hom) ≫
                  (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
                  (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                  conormalCartesianMap (hcart' k) := by
                simp only [Category.assoc]
                rw [← Category.assoc ((PBComp (ζ k) (j ≫ f₀)).inv.app ((PB r).obj Ω))
                  ((PBComp (ζ k) (j ≫ f₀)).hom.app ((PB r).obj Ω))
                  ((Scheme.Modules.pullbackCongr ph).hom.app ((PB r).obj Ω) ≫
                    (PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).inv.app ((PB r).obj Ω) ≫
                    (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                      ((PB r).obj Ω) ≫
                    (PB (ζ k)).map ((PB (j ≫ f₀)).map e.hom) ≫
                    (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
                    (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                    conormalCartesianMap (hcart' k)), Iso.inv_hom_id_app, Category.id_comp]
            _ = (Scheme.Modules.pullbackCongr ph).hom.app ((PB r).obj Ω) ≫
                  (PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).inv.app ((PB r).obj Ω) ≫
                  (PB (pullback.fst (d k ≫ r') i')).map ((PB (d k ≫ f₀)).map e.hom) ≫
                  (AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq (CommSq.mk ph)).inv.app
                    (W.relativeDifferentials R) ≫
                  (PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)) ≫
                  (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                  conormalCartesianMap (hcart' k) := by
                rw [hΦseg]
  rw [hR3seg1]
  rw [AlgebraicGeometry.Scheme.Modules.pullbackCompIsoOfCommSq_inv_app]
  simp only [Category.assoc]
  have h229RD := AlgebraicGeometry.Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
    (ζ k) j f₀ (W.relativeDifferentials R)
  rw [← Category.assoc ((PBComp (ζ k) (j ≫ f₀)).inv.app (W.relativeDifferentials R))
    ((PB (ζ k)).map ((PBComp j f₀).inv.app (W.relativeDifferentials R)))
    ((PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
      conormalCartesianMap (hcart' k)), h229RD]
  simp only [Category.assoc]
  have hcongrinv : ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (p : f = g) (M : Y.Modules),
      (Scheme.Modules.pullbackCongr p).inv.app M =
        (Scheme.Modules.pullbackCongr p.symm).hom.app M := by
    intro X Y f g p M; subst p; simp [Scheme.Modules.pullbackCongr]
  have hhomcongr : ∀ {X Y Z W : Scheme.{u}} (a b : X ⟶ Y) (p : a = b) (f : Y ⟶ Z)
      (M : Z.Modules) {W' : X.Modules} (t : (Scheme.Modules.pullback (b ≫ f)).obj M ⟶ W'),
      (Scheme.Modules.pullbackComp a f).hom.app M ≫
          (Scheme.Modules.pullbackCongr (congrArg (fun k => k ≫ f) p)).hom.app M ≫ t =
        (Scheme.Modules.pullbackCongr p).hom.app ((Scheme.Modules.pullback f).obj M) ≫
          (Scheme.Modules.pullbackComp b f).hom.app M ≫ t := by
    intro X Y Z W a b p f M W' t; subst p; simp [Scheme.Modules.pullbackCongr]
  have htrans : (Scheme.Modules.pullbackCongr ph).inv.app (W.relativeDifferentials R) ≫
        eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
          (Category.assoc (ζ k) j f₀)).symm) =
      eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R)) ph.symm).trans
        ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
          (Category.assoc (ζ k) j f₀)).symm)) := by
    rw [hcongrinv ph (W.relativeDifferentials R), hcongr ph.symm (W.relativeDifferentials R), eqToHom_trans]
  have hU3 :    (PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).hom.app (W.relativeDifferentials R) ≫
        (Scheme.Modules.pullbackCongr ph).inv.app (W.relativeDifferentials R) ≫
        eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
          (Category.assoc (ζ k) j f₀)).symm) ≫
        (PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R) ≫
        (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
        (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
        conormalCartesianMap (hcart' k) =
      (PB (pullback.fst (d k ≫ r') i')).map ((PBComp (d k) f₀).inv.app (W.relativeDifferentials R)) ≫
        (PBComp (pullback.fst (d k ≫ r') i') (d k)).hom.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
        (Scheme.Modules.pullbackCongr (hcart' k).w).hom.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
        (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
        (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
        conormalCartesianMap (hcart' k) := by
    calc (PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).hom.app (W.relativeDifferentials R) ≫
          (Scheme.Modules.pullbackCongr ph).inv.app (W.relativeDifferentials R) ≫
          eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
            (Category.assoc (ζ k) j f₀)).symm) ≫
          (PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R) ≫
          (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
          (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
          conormalCartesianMap (hcart' k)
        = (PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).hom.app (W.relativeDifferentials R) ≫
            eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R)) ph.symm).trans
              ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
                (Category.assoc (ζ k) j f₀)).symm)) ≫
            (PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R) ≫
            (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
            (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
            conormalCartesianMap (hcart' k) := by
          rw [← Category.assoc ((Scheme.Modules.pullbackCongr ph).inv.app (W.relativeDifferentials R))
            (eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
              (Category.assoc (ζ k) j f₀)).symm))
            ((PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R) ≫
              (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
              (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
              conormalCartesianMap (hcart' k)), htrans]
      _ = (PB (pullback.fst (d k ≫ r') i')).map ((PBComp (d k) f₀).inv.app (W.relativeDifferentials R)) ≫
            (PB (pullback.fst (d k ≫ r') i')).map ((PBComp (d k) f₀).hom.app (W.relativeDifferentials R)) ≫
            (PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).hom.app (W.relativeDifferentials R) ≫
            eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R)) ph.symm).trans
              ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
                (Category.assoc (ζ k) j f₀)).symm)) ≫
            (PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R) ≫
            (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
            (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
            conormalCartesianMap (hcart' k) := by
          rw [← Category.assoc ((PB (pullback.fst (d k ≫ r') i')).map ((PBComp (d k) f₀).inv.app (W.relativeDifferentials R)))
            ((PB (pullback.fst (d k ≫ r') i')).map ((PBComp (d k) f₀).hom.app (W.relativeDifferentials R)))
            ((PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).hom.app (W.relativeDifferentials R) ≫
              eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R)) ph.symm).trans
                ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
                  (Category.assoc (ζ k) j f₀)).symm)) ≫
              (PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R) ≫
              (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
              (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
              conormalCartesianMap (hcart' k))]
          erw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
      _ = (PB (pullback.fst (d k ≫ r') i')).map ((PBComp (d k) f₀).inv.app (W.relativeDifferentials R)) ≫
            (PBComp (pullback.fst (d k ≫ r') i') (d k)).hom.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
            (PBComp (pullback.fst (d k ≫ r') i' ≫ d k) f₀).hom.app (W.relativeDifferentials R) ≫
            eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
              (Category.assoc (pullback.fst (d k ≫ r') i') (d k) f₀)) ≫
            eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R)) ph.symm).trans
              ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
                (Category.assoc (ζ k) j f₀)).symm)) ≫
            (PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R) ≫
            (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
            (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
            conormalCartesianMap (hcart' k) := by
          rw [← Category.assoc ((PB (pullback.fst (d k ≫ r') i')).map ((PBComp (d k) f₀).hom.app (W.relativeDifferentials R)))
            ((PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).hom.app (W.relativeDifferentials R))
            (eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R)) ph.symm).trans
              ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
                (Category.assoc (ζ k) j f₀)).symm)) ≫
              (PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R) ≫
              (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
              (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
              conormalCartesianMap (hcart' k)),
            AlgebraicGeometry.Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app
              (pullback.fst (d k ≫ r') i') (d k) f₀ (W.relativeDifferentials R)]
          simp only [Category.assoc]
      _ = (PB (pullback.fst (d k ≫ r') i')).map ((PBComp (d k) f₀).inv.app (W.relativeDifferentials R)) ≫
            (PBComp (pullback.fst (d k ≫ r') i') (d k)).hom.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
            (PBComp (pullback.fst (d k ≫ r') i' ≫ d k) f₀).hom.app (W.relativeDifferentials R) ≫
            eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
              ((congrArg (fun m => m ≫ f₀) (hζj k).symm))) ≫
            (PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R) ≫
            (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
            (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
            conormalCartesianMap (hcart' k) := by
          have hcancel : eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
                (Category.assoc (pullback.fst (d k ≫ r') i') (d k) f₀)) ≫
              eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R)) ph.symm).trans
                ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
                  (Category.assoc (ζ k) j f₀)).symm)) =
            eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
              ((congrArg (fun m => m ≫ f₀) (hζj k).symm))) := by
            rw [eqToHom_trans]
          rw [← Category.assoc
            (eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
              (Category.assoc (pullback.fst (d k ≫ r') i') (d k) f₀)))
            (eqToHom ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R)) ph.symm).trans
              ((congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
                (Category.assoc (ζ k) j f₀)).symm)))
            ((PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R) ≫
              (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
              (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
              conormalCartesianMap (hcart' k)), hcancel]
      _ = (PB (pullback.fst (d k ≫ r') i')).map ((PBComp (d k) f₀).inv.app (W.relativeDifferentials R)) ≫
            (PBComp (pullback.fst (d k ≫ r') i') (d k)).hom.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
            (Scheme.Modules.pullbackCongr ((hζj k).symm)).hom.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
            (PBComp (ζ k ≫ j) f₀).hom.app (W.relativeDifferentials R) ≫
            (PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R) ≫
            (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
            (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
            conormalCartesianMap (hcart' k) := by
          rw [← Category.assoc ((PBComp (pullback.fst (d k ≫ r') i' ≫ d k) f₀).hom.app (W.relativeDifferentials R))
            (eqToHom (congrArg (fun k => (Scheme.Modules.pullback k).obj (W.relativeDifferentials R))
              ((congrArg (fun m => m ≫ f₀) (hζj k).symm))))
            ((PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R) ≫
              (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
              (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
              conormalCartesianMap (hcart' k))]
          simp only [Category.assoc]
          rw [← hcongr ((congrArg (fun m => m ≫ f₀) (hζj k).symm)) (W.relativeDifferentials R)]
          exact congrArg (fun φ => (PB (pullback.fst (d k ≫ r') i')).map ((PBComp (d k) f₀).inv.app (W.relativeDifferentials R)) ≫
              (PBComp (pullback.fst (d k ≫ r') i') (d k)).hom.app ((PB f₀).obj (W.relativeDifferentials R)) ≫ φ)
            (hhomcongr (W := Z) (pullback.fst (d k ≫ r') i' ≫ d k) (ζ k ≫ j) ((hζj k).symm) f₀
              (W.relativeDifferentials R)
              ((PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R) ≫
                (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
                (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
                conormalCartesianMap (hcart' k)))
      _ = (PB (pullback.fst (d k ≫ r') i')).map ((PBComp (d k) f₀).inv.app (W.relativeDifferentials R)) ≫
            (PBComp (pullback.fst (d k ≫ r') i') (d k)).hom.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
            (Scheme.Modules.pullbackCongr (hcart' k).w).hom.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
            (PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
            (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
            conormalCartesianMap (hcart' k) := by
          rw [← Category.assoc ((PBComp (ζ k ≫ j) f₀).hom.app (W.relativeDifferentials R))
            ((PBComp (ζ k ≫ j) f₀).inv.app (W.relativeDifferentials R))
            ((PBComp (ζ k) j).inv.app ((PB f₀).obj (W.relativeDifferentials R)) ≫
              (PB (ζ k)).map (affineRelativeDiagonalDifference R s f₀ f₁ j hs hf).exists.choose ≫
              conormalCartesianMap (hcart' k)), Iso.hom_inv_id_app, Category.id_comp,
            show (Scheme.Modules.pullbackCongr ((hζj k).symm)).hom.app ((PB f₀).obj (W.relativeDifferentials R)) =
              (Scheme.Modules.pullbackCongr (hcart' k).w).hom.app ((PB f₀).obj (W.relativeDifferentials R)) from rfl]
  haveI := hDaff k
  rw [hU3]
  rw [affineRelativeDiagonalDifference_addCompose_pullback R s f₀ f₁ j hs hf (d k) (pullback.fst (d k ≫ r') i') (ζ k) (hcart' k)]
  rw [hinvcongr (W := Z) (ζ k ≫ (j ≫ f₀)) (pullback.fst (d k ≫ r') i' ≫ (d k ≫ f₀)) ph r Ω ((PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).inv.app ((PB r).obj Ω) ≫ (PB (pullback.fst (d k ≫ r') i')).map ((PB (d k ≫ f₀)).map e.hom) ≫ (affineRelativeDiagonalDifference R s (d k ≫ f₀) (d k ≫ f₁) (pullback.fst (d k ≫ r') i') (by rw [Category.assoc, Category.assoc, hs]) (by rw [← Category.assoc, ← Category.assoc, ← hζj k, Category.assoc, Category.assoc, hf])).exists.choose)]
  have e1 : (pullback.snd (d k ≫ r') i' ≫ h) ≫ i = ζ k ≫ ((j ≫ f₀) ≫ r) := by
    rw [← hζg k, Category.assoc (ζ k) g h, Category.assoc, comm]
  have commDk : (pullback.snd (d k ≫ r') i' ≫ h) ≫ i =
      (pullback.fst (d k ≫ r') i' ≫ (d k ≫ f₀)) ≫ r := by
    have e1 : (pullback.snd (d k ≫ r') i' ≫ h) ≫ i = ζ k ≫ ((j ≫ f₀) ≫ r) := by
      rw [← hζg k, Category.assoc (ζ k) g h, Category.assoc, comm]
    rw [e1, ← Category.assoc (pullback.fst (d k ≫ r') i') (d k) f₀, ← hζj k,
      Category.assoc (ζ k) j f₀, Category.assoc (ζ k) (j ≫ f₀) r]
  have hcongrcomm : (Scheme.Modules.pullbackCongr (e1.trans (Category.assoc (ζ k) (j ≫ f₀) r).symm)).hom.app Ω ≫ (Scheme.Modules.pullbackCongr (congrArg (fun m => m ≫ r) ph)).hom.app Ω = (Scheme.Modules.pullbackCongr commDk).hom.app Ω := by
    rw [hcongr (e1.trans (Category.assoc (ζ k) (j ≫ f₀) r).symm) Ω,
      hcongr (congrArg (fun m => m ≫ r) ph) Ω, hcongr commDk Ω, eqToHom_trans]
  rw [← Category.assoc ((Scheme.Modules.pullbackCongr (e1.trans (Category.assoc (ζ k) (j ≫ f₀) r).symm)).hom.app Ω)
    ((Scheme.Modules.pullbackCongr (congrArg (fun m => m ≫ r) ph)).hom.app Ω) _, hcongrcomm]
  simp only [Category.assoc]
  have hs' : (d k ≫ f₀) ≫ s = (d k ≫ f₁) ≫ s := by rw [Category.assoc, Category.assoc, hs]
  have hf' : pullback.fst (d k ≫ r') i' ≫ (d k ≫ f₀) =
      pullback.fst (d k ≫ r') i' ≫ (d k ≫ f₁) := by
    rw [← Category.assoc, ← Category.assoc, ← hζj k, Category.assoc, Category.assoc, hf]
  have hDk_eq := (Iff.rfl : IsRelativeDifferenceOnAffineChart h r (IsPullback.of_hasPullback (d k ≫ r') i')
      R s (d k ≫ f₀) (d k ≫ f₁) hs' hf' commDk Ω e Δ ↔
    (PB (pullback.snd (d k ≫ r') i')).map Δ ≫ conormalCartesianMap (IsPullback.of_hasPullback (d k ≫ r') i') =
      (PBComp (pullback.snd (d k ≫ r') i') h).hom.app ((PB i).obj Ω) ≫
        (PBComp ((pullback.snd (d k ≫ r') i') ≫ h) i).hom.app Ω ≫
        (Scheme.Modules.pullbackCongr commDk).hom.app Ω ≫
        (PBComp (pullback.fst (d k ≫ r') i' ≫ (d k ≫ f₀)) r).inv.app Ω ≫
        (PBComp (pullback.fst (d k ≫ r') i') (d k ≫ f₀)).inv.app ((PB r).obj Ω) ≫
        (PB (pullback.fst (d k ≫ r') i')).map ((PB (d k ≫ f₀)).map e.hom) ≫
        (affineRelativeDiagonalDifference R s (d k ≫ f₀) (d k ≫ f₁)
          (pullback.fst (d k ≫ r') i') hs' hf').exists.choose).mp (hD k)
  rw [hDk_eq]

end HodgeAtoms.Stack
