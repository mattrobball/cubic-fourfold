module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.conormal_iso
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_square_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.conormal_cartesian_epi
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeQuasicoherentDegreeOneQuotient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.square_map
public section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
open AlgebraicGeometry.Scheme.Modules
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

theorem seidelPullPasting {F W E B P : Scheme.{0}}
    (s : F ⟶ W) (f : W ⟶ E) (p : W ⟶ B) (π : E ⟶ P) (z : B ⟶ P)
    [IsClosedImmersion f] [IsClosedImmersion z] (sq : IsPullback f p π z)
    (aE : E ⟶ E) (aW : W ⟶ W) (a : P ⟶ P)
    (hp : aW ≫ p = p) (ha : aE ≫ π = π ≫ a)
    (ca : z ≫ a = 𝟙 _ ≫ z)
    (caW : s ≫ aW = 𝟙 _ ≫ s)
    (caJ : f ≫ aE = aW ≫ f) :
    (pullback (𝟙 F)).map ((pullback s).map (conormalSquareMap sq.w)) ≫
      (pullbackComp (𝟙 F) s).hom.app _ ≫
      (pullbackCongr caW.symm).hom.app _ ≫
      (pullbackComp s aW).inv.app _ ≫
      (pullback s).map (conormalSquareMap caJ) =
    (pullbackComp (𝟙 F) s).hom.app _ ≫
      (pullbackComp (𝟙 F ≫ s) p).hom.app z.conormal.obj ≫
      eqToHom (show (pullback ((𝟙 F ≫ s) ≫ p)).obj z.conormal.obj =
        (pullback (s ≫ p ≫ 𝟙 B)).obj z.conormal.obj by simp) ≫
      (pullbackComp s (p ≫ 𝟙 B)).inv.app _ ≫
      (pullback s).map (conormalSquareMap (show f ≫ (π ≫ a) = (p ≫ 𝟙 B) ≫ z by
        rw [← Category.assoc,sq.w,Category.assoc,ca,Category.id_comp,Category.comp_id])) := by
  have c : f ≫ aE ≫ π = (aW ≫ p) ≫ z := by
    rw [← Category.assoc,caJ,Category.assoc,sq.w,Category.assoc]
  have d : f ≫ π ≫ a = (p ≫ 𝟙 B) ≫ z := by
    rw [← Category.assoc,sq.w,Category.assoc,ca,Category.id_comp,Category.comp_id]
  have hh : aW ≫ p = p ≫ 𝟙 B := hp.trans (Category.comp_id _).symm
  let hsq : CommSq (𝟙 F) s s aW := ⟨caW.symm⟩
  have nat := (pullbackCompIsoOfCommSq hsq).hom.naturality_assoc
    (conormalSquareMap sq.w) ((pullback s).map (conormalSquareMap caJ))
  simp only [pullbackCompIsoOfCommSq_hom_app, Functor.comp_map,Category.assoc] at nat
  refine nat.trans ?_
  rw [← Functor.map_comp, conormalSquareMap_pasting sq.w caJ c,
    conormalSquareMap_congr c d ha hh, Functor.map_comp,Functor.map_comp,
    pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc,
    pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc,
    pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc,
    eqToHom_trans_assoc,eqToHom_trans_assoc]

theorem seidelEndPullMotion {F W E B P : Scheme.{0}}
    (s : F ⟶ W) (f : W ⟶ E) (p : W ⟶ B) (π : E ⟶ P) (z : B ⟶ P)
    [IsClosedImmersion f] [IsClosedImmersion z] (sq : IsPullback f p π z)
    (aE : E ⟶ E) (aW : W ⟶ W) (a : P ⟶ P)
    (hp : aW ≫ p = p) (ha : aE ≫ π = π ≫ a)
    (ca : z ≫ a = 𝟙 _ ≫ z) (cb : z ≫ 𝟙 _ = 𝟙 _ ≫ z)
    (he : Epi (conormalSquareMap ca - conormalSquareMap cb))
    (caW : s ≫ aW = 𝟙 _ ≫ s)
    (caJ : f ≫ aE = aW ≫ f) (cbJ : f ≫ 𝟙 _ = 𝟙 _ ≫ f) :
    Epi (((Scheme.Modules.pullbackComp (𝟙 F) s).hom.app _ ≫
        (Scheme.Modules.pullbackCongr caW.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp s aW).inv.app _ ≫
        (Scheme.Modules.pullback s).map (conormalSquareMap caJ) :
        (Scheme.Modules.pullback (𝟙 F)).obj
          ((Scheme.Modules.pullback s).obj f.conormal.obj) ⟶
          (Scheme.Modules.pullback s).obj f.conormal.obj) -
      ((Scheme.Modules.pullbackComp (𝟙 F) s).hom.app _ ≫
        (Scheme.Modules.pullbackCongr (show (𝟙 F) ≫ s = s ≫ 𝟙 W by simp)).hom.app _ ≫
        (Scheme.Modules.pullbackComp s (𝟙 W)).inv.app _ ≫
        (Scheme.Modules.pullback s).map (conormalSquareMap cbJ) :
        (Scheme.Modules.pullback (𝟙 F)).obj
          ((Scheme.Modules.pullback s).obj f.conormal.obj) ⟶
          (Scheme.Modules.pullback s).obj f.conormal.obj)) := by
  have h1 := seidelPullPasting s f p π z sq aE aW a hp ha ca caW caJ
  have h2 := seidelPullPasting s f p π z sq (𝟙 E) (𝟙 W) (𝟙 P)
    (Category.id_comp _) (by simp) cb (by simp) cbJ
  refine @epi_of_epi _ _ _ _ _ ((pullback (𝟙 F)).map ((pullback s).map (conormalSquareMap sq.w))) _ ?_
  have c : f ≫ π ≫ a = (p ≫ 𝟙 B) ≫ z := by
    rw [← Category.assoc,sq.w,Category.assoc,ca,Category.id_comp,Category.comp_id]
  have d : f ≫ π ≫ 𝟙 P = (p ≫ 𝟙 B) ≫ z := by simp [sq.w]
  have hepi : Epi (conormalSquareMap sq.w) := by
    rw [← conormalCartesianMap_eq_conormalSquareMap sq]
    exact conormalCartesianMap_epi sq
  have e : Epi (conormalSquareMap c - conormalSquareMap d) := by
    have := schemeModulesPullback_map_epi p (conormalSquareMap ca - conormalSquareMap cb)
    have h : Epi ((pullback p).map (conormalSquareMap ca - conormalSquareMap cb) ≫
        conormalSquareMap sq.w) := inferInstance
    rw [Functor.map_sub, Preadditive.sub_comp, conormalSquareMap_pasting ca sq.w c,
      conormalSquareMap_pasting cb sq.w d, ← Preadditive.comp_sub] at h
    exact epi_of_epi ((pullbackComp p (𝟙 B)).hom.app z.conormal.obj) _
  rw [Preadditive.comp_sub,h1,h2,← Preadditive.comp_sub,← Preadditive.comp_sub,
    ← Preadditive.comp_sub,← Preadditive.comp_sub,← Functor.map_sub]
  have := schemeModulesPullback_map_epi s (conormalSquareMap c - conormalSquareMap d)
  infer_instance
end HodgeAtoms
