module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautologicalInclAtPoint
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.native_pullback_sections_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautologicalInclAtPoint
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_test_pullback_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.scheme_tautological_section_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_b_taut.scheme_tautological_line_base_change_crossing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c_pullback_map_helpers.section_line_base_change

import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map

import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjTestPoint
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjTestSection

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Point compatibility of the tautological lines under base change of Deligne-Mumford
stacks: for a test point `y` of `WOver` with section `s'`, a point `x'` of `Y` mapping
to `y`, and a section `s` of `P(F)` at `x'` heterogeneously equal to the image of `s'`
under the native pullback isomorphism of section presheaves, there is an isomorphism
between the pulled-back tautological lines at `s` and `s'` intertwining the pulled-back
inclusion (through the canonical test-module comparison at `x'`) with the tautological
inclusion at the corresponding point of `P(F|_WOver)`. -/
theorem tautPointCompat {S : Scheme.{u}} (Y WOver : StackOver S)
    (hY : IsDeligneMumford Y.X) (hW : IsDeligneMumford WOver.X)
    (incl : StackOver.Hom WOver Y)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ) :
    let FW := stackFiniteLocallyFree_pullback incl.left F
    let hFW : ∀ (x : WOver.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
        (FW.pullback x).rank t = ρ :=
      fun x t => hF ((Pseudofunctor.CoGrothendieck.map incl.left).obj x) t
    let FW_et := stackFiniteLocallyFree_toEtale FW
    let hFW_et := stackFiniteLocallyFree_toEtale_hasRank hW FW ρ hFW
    let F_et := stackFiniteLocallyFree_toEtale F
    let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
    let Gsec := stackProjectiveBundleSections hW FW_et hFW_et
    let Fsec := stackProjectiveBundleSections hY F_et hF_et
    let m := Pseudofunctor.CoGrothendieck.map incl.left
    let α := nativePullbackSectionsIso Y WOver hY hW incl F hF
    ∀ (z : (stackProjectiveBundleStack WOver hW FW_et hFW_et).X.toSchPseudofunctor.CoGrothendieck),
      let y := stackProjTestPoint WOver hW FW_et hFW_et z
      let s' := stackProjTestSection WOver hW FW_et hFW_et z
      let E' := projectiveBundleTestModule hW FW_et hFW_et (projectiveBundlePoint y)
      ∀ (s : Fsec.obj (op (m.obj y))),
        s = α.hom.app (op y) s' →
        ∃ η : (FiniteLocallyFreeSheaf.pullback s.1).obj
            ((InvertibleSheaf.toFiniteLocallyFree _).obj
              (schemeTautologicalLine (dualQuasicoherent
                (projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint (m.obj y)))))) ≅
          (FiniteLocallyFreeSheaf.pullback s'.1).obj
            ((InvertibleSheaf.toFiniteLocallyFree _).obj
              (schemeTautologicalLine (dualQuasicoherent E'))),
          η.inv.hom.val.app (op ⊤) ≫
            ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s.1 _) ≫
              (Scheme.Modules.pullback s.1).map (schemeTautologicalIncl _) ≫
              (Scheme.Modules.pullbackComp s.1 _).hom.app _ ≫
              (Scheme.Modules.pullbackCongr s.2).hom.app _ ≫
              (Scheme.Modules.pullbackId (m.obj y).base).hom.app _ ≫
              (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF (m.obj y)).hom.hom).val.app (op ⊤) ≫
              ((Scheme.Modules.pullbackId (m.obj y).base).inv.app (F.pullback (m.obj y)).obj).val.app (op ⊤) ≫
              (fun (G : StackFiniteLocallyFreeModule Y.X) (x : Y.X.toSchPseudofunctor.CoGrothendieck) =>
        (G.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))) F (m.obj y)) =
          (tautologicalInclAtPoint WOver hW FW hFW z).val.app (op ⊤) ≫
            ((Scheme.Modules.pullbackId y.base).inv.app (FW.pullback y).obj).val.app (op ⊤) ≫
            (fun (G : StackFiniteLocallyFreeModule WOver.X) (x : WOver.X.toSchPseudofunctor.CoGrothendieck) =>
        (G.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))) FW y := by
  intro FW hFW FW_et hFW_et F_et hF_et Gsec Fsec m α z y s' E' s hs
  let φ := stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF
  let ψ := stackProjectiveBundle_testModuleIsoPullbackCompatible WOver hW FW hFW
  have hs_eq : s = α.hom.app (op y) s' := hs
  let E := projectiveBundleTestModule hY F_et hF_et (projectiveBundlePoint (m.obj y))
  let θ : E' ≅ E := ψ y ≪≫ (φ (m.obj y)).symm
  have hsk : s.1 = s'.1 ≫ @Scheme.Modules.projectiveBundleMap.{u} y.base y.base (𝟙 y.base)
      (dualQuasicoherent E).obj (dualQuasicoherent E').obj
      (dualQuasicoherent E).property (dualQuasicoherent E').property
      (((Scheme.Modules.pullbackId y.base).app (dualQuasicoherent E).obj ≪≫
        (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ.op)).hom)
      (IsIso.epi_of_iso
        (((Scheme.Modules.pullbackId y.base).app (dualQuasicoherent E).obj ≪≫
          (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso
            (FiniteLocallyFreeSheaf.dualFunctor.mapIso θ.op)).hom)) := by
    have hnat := nativePullbackSectionsIso_hom_app_val Y WOver hY hW incl F hF y s'
    rw [hs_eq]
    exact hnat.trans (congrArg (fun k => s'.1 ≫ k)
      (projectiveBundleTestPullbackPoint_val_hom incl.left hW hY FW_et F_et hFW_et hF_et y θ))
  have hsk2 : s.1 = s'.1 ≫ @Scheme.Modules.projectiveBundleMap.{u} y.base y.base (𝟙 y.base)
      (dualQuasicoherent E).obj (dualQuasicoherent E').obj
      (dualQuasicoherent E).property (dualQuasicoherent E').property
      (dualPullbackIsoOfIso (𝟙 y.base) E E'
        ((FiniteLocallyFreeSheaf.pullbackId y.base).app E ≪≫ θ.symm)).hom
      (IsIso.epi_of_iso
        (dualPullbackIsoOfIso (𝟙 y.base) E E'
          ((FiniteLocallyFreeSheaf.pullbackId y.base).app E ≪≫ θ.symm)).hom) :=
    hsk.trans (congrArg (fun k => s'.1 ≫ k)
      (projectiveBundleMap_pullbackId_dual_eq E E' θ))
  obtain ⟨η, hη⟩ := schemeTautologicalLineBaseChange_section_compat E E' θ s'.1 s'.2 s.1 s.2 hsk2
  refine ⟨η, ?_⟩
  have hθφ : θ.hom.hom ≫ (φ (m.obj y)).hom.hom = (ψ y).hom.hom := by
    have h : θ.hom ≫ (φ (m.obj y)).hom = (ψ y).hom :=
      ((Category.assoc (ψ y).hom (φ (m.obj y)).inv (φ (m.obj y)).hom).trans
        (congrArg ((ψ y).hom ≫ ·) (Iso.inv_hom_id (φ (m.obj y))))).trans
        (Category.comp_id _)
    have h2 := congrArg (fun f => f.hom) h
    exact h2
  have htoCarrier :
      (fun (G : StackFiniteLocallyFreeModule WOver.X) (x : WOver.X.toSchPseudofunctor.CoGrothendieck) =>
        (G.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))) FW y =
        (fun (G : StackFiniteLocallyFreeModule Y.X) (x : Y.X.toSchPseudofunctor.CoGrothendieck) =>
        (G.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))) F (m.obj y) := by
    change (fun (G : StackFiniteLocallyFreeModule Y.X) (x : Y.X.toSchPseudofunctor.CoGrothendieck)
        (a : x ⟶ x) => (G.pullbackIso x).inv.app (op (Over.mk a))) F (m.obj y) (m.map (𝟙 y)) =
      (fun (G : StackFiniteLocallyFreeModule Y.X) (x : Y.X.toSchPseudofunctor.CoGrothendieck) =>
        (G.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))) F (m.obj y)
    have hid : m.map (𝟙 y) = 𝟙 (m.obj y) := m.map_id y
    congr
  rw [← htoCarrier]
  simp only [tautologicalInclAtPoint]
  exact (congrArg (fun f : ((FiniteLocallyFreeSheaf.pullback s'.1).obj
        ((InvertibleSheaf.toFiniteLocallyFree _).obj
          (schemeTautologicalLine (dualQuasicoherent E')))).obj ⟶ (F.pullback (m.obj y)).obj =>
      f.val.app (op ⊤) ≫
        ((Scheme.Modules.pullbackId (m.obj y).base).inv.app (F.pullback (m.obj y)).obj).val.app
          (op ⊤) ≫
        (fun (G : StackFiniteLocallyFreeModule WOver.X)
          (x : WOver.X.toSchPseudofunctor.CoGrothendieck) =>
          (G.pullbackIso x).inv.app (op (Over.mk (𝟙 x)))) FW y)
    ((congrArg (· ≫ (φ (m.obj y)).hom.hom) hη).trans
      ((Category.assoc
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj s'.1
            ((InvertibleSheaf.toFiniteLocallyFree _).obj
              (schemeTautologicalLine (dualQuasicoherent E')))) ≫
          (Scheme.Modules.pullback s'.1).map (schemeTautologicalIncl E') ≫
          (Scheme.Modules.pullbackComp s'.1 _).hom.app E'.obj ≫
          (Scheme.Modules.pullbackCongr s'.2).hom.app E'.obj ≫
          (Scheme.Modules.pullbackId (m.obj y).base).hom.app E'.obj)
        θ.hom.hom (φ (m.obj y)).hom.hom).trans (congrArg (_ ≫ ·) hθφ)))).trans rfl

end HodgeAtoms.Stack
