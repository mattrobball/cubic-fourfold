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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.end_pull_motion
public section
open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
open AlgebraicGeometry.Scheme.Modules
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- Base change of the conormal character from a fixed point of the
base to a family of fixed points in its fibre. -/
theorem seidelEndPullCharacter {F W E B P : Scheme.{0}}
    (s : F ⟶ W) (f : W ⟶ E) (p : W ⟶ B) (π : E ⟶ P) (z : B ⟶ P)
    [IsClosedImmersion f] [IsClosedImmersion z] (sq : IsPullback f p π z)
    (aE : E ⟶ E) (aW : W ⟶ W) (a : P ⟶ P)
    (hp : aW ≫ p = p) (ha : aE ≫ π = π ≫ a)
    (ca : z ≫ a = 𝟙 _ ≫ z) (cb : z ≫ 𝟙 _ = 𝟙 _ ≫ z)
    (x : Γ(B, ⊤)) (he : conormalSquareMap ca = conormalSquareMap cb ≫
      globalSectionsSmul z.conormal.obj x)
    (caW : s ≫ aW = 𝟙 _ ≫ s)
    (caJ : f ≫ aE = aW ≫ f) (cbJ : f ≫ 𝟙 _ = 𝟙 _ ≫ f) :
    ((Scheme.Modules.pullbackComp (𝟙 F) s).hom.app _ ≫
        (Scheme.Modules.pullbackCongr caW.symm).hom.app _ ≫
        (Scheme.Modules.pullbackComp s aW).inv.app _ ≫
        (Scheme.Modules.pullback s).map (conormalSquareMap caJ) :
        (Scheme.Modules.pullback (𝟙 F)).obj
          ((Scheme.Modules.pullback s).obj f.conormal.obj) ⟶
          (Scheme.Modules.pullback s).obj f.conormal.obj) =
      ((Scheme.Modules.pullbackComp (𝟙 F) s).hom.app _ ≫
        (Scheme.Modules.pullbackCongr (show (𝟙 F) ≫ s = s ≫ 𝟙 W by simp)).hom.app _ ≫
        (Scheme.Modules.pullbackComp s (𝟙 W)).inv.app _ ≫
        (Scheme.Modules.pullback s).map (conormalSquareMap cbJ) :
        (Scheme.Modules.pullback (𝟙 F)).obj
          ((Scheme.Modules.pullback s).obj f.conormal.obj) ⟶
          (Scheme.Modules.pullback s).obj f.conormal.obj) ≫
        globalSectionsSmul _ (s.appTop (p.appTop x)) := by
  have h1 := seidelPullPasting s f p π z sq aE aW a hp ha ca caW caJ
  have h2 := seidelPullPasting s f p π z sq (𝟙 E) (𝟙 W) (𝟙 P)
    (Category.id_comp _) (by simp) cb (by simp) cbJ
  have c : f ≫ π ≫ a = (p ≫ 𝟙 B) ≫ z := by
    rw [← Category.assoc,sq.w,Category.assoc,ca,Category.id_comp,Category.comp_id]
  have d : f ≫ π ≫ 𝟙 P = (p ≫ 𝟙 B) ≫ z := by simp [sq.w]
  have hepi : Epi (conormalSquareMap sq.w) := by
    rw [← conormalCartesianMap_eq_conormalSquareMap sq]
    exact conormalCartesianMap_epi sq
  have eq : conormalSquareMap c = conormalSquareMap d ≫ globalSectionsSmul _ (p.appTop x) := by
    rw [← cancel_epi ((pullbackComp p (𝟙 B)).hom.app z.conormal.obj),
      ← Category.assoc, ← conormalSquareMap_pasting ca sq.w c,
      ← conormalSquareMap_pasting cb sq.w d, he, Functor.map_comp,
      pullback_map_globalSectionsSmul, Category.assoc, Category.assoc,
      globalSectionsSmul_naturality]
  have := schemeModulesPullback_map_epi s (conormalSquareMap sq.w)
  have := schemeModulesPullback_map_epi (𝟙 F) ((pullback s).map (conormalSquareMap sq.w))
  rw [← cancel_epi ((pullback (𝟙 F)).map ((pullback s).map (conormalSquareMap sq.w))),
    h1, ← Category.assoc _ _ (globalSectionsSmul _ (s.appTop (p.appTop x))), h2, eq, Functor.map_comp, pullback_map_globalSectionsSmul]
  simp only [Category.assoc]

end HodgeAtoms
