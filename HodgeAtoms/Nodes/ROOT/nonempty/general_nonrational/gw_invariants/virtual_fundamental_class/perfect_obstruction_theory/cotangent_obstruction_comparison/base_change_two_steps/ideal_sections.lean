module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.mate_generators
public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
local notation "SDM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism
set_option backward.isDefEq.respectTransparency false

theorem chartConormalMate_of_generators
    {U P U' P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U}
    {r : P' ⟶ P} [IsClosedImmersion i] [IsClosedImmersion i'] (sq : i' ≫ r = h ≫ i)
    {M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor))}
    {M' : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack U').toSchPseudofunctor))}
    (model : uliftModulePresheaf.{u + 1} U.ringCatSheaf.obj ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf U M)
    (model' : uliftModulePresheaf.{u + 1} U'.ringCatSheaf.obj
      ((Scheme.Modules.pullback i').obj i'.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U' M')
    (m : M ⟶ (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap h) (SDM U) (SDM U'))).obj M')
    (hk : ∀ (V : P.Opens) (x : Γ(i.ker.sheaf, V)) (x' : Γ(i'.ker.sheaf, r ⁻¹ᵁ V)),
      Scheme.Modules.Hom.app i'.ker.sheafι (r ⁻¹ᵁ V) x' =
        r.app V (Scheme.Modules.Hom.app i.ker.sheafι V x) →
      HEq (model'.hom.app (op (i' ⁻¹ᵁ (r ⁻¹ᵁ V))) (ULift.up (i'.pullbackSections i'.ker.sheaf (r ⁻¹ᵁ V) x')))
        (chartMateSection h m (i ⁻¹ᵁ V)
          (model.hom.app (op (i ⁻¹ᵁ V)) (ULift.up (i.pullbackSections i.ker.sheaf V x))))) :
    let f := (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
      conormalSquareMap sq ≫ i'.conormalObjIsoPullbackKer.hom
    ∀ (W : U.Opens) (s : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, W)),
      model'.hom.app (op (h ⁻¹ᵁ W)) (ULift.up (f.app _ (h.pullbackSections _ W s))) =
        chartMateSection h m W (model.hom.app (op W) (ULift.up s)) := by
  intro f
  apply chartMateSection_of_generators h i i.ker.sheaf _ M M' model model' m f
  intro V x
  obtain ⟨Φ, hΦ, _⟩ := conormalSquareMap_spec sq
  let x' := Φ.app _ (r.pullbackSectionsLE i.ker.sheaf V (r ⁻¹ᵁ V) le_rfl x)
  have hx : Scheme.Modules.Hom.app i'.ker.sheafι (r ⁻¹ᵁ V) x' =
      r.appLE V (r ⁻¹ᵁ V) le_rfl (Scheme.Modules.Hom.app i.ker.sheafι V x) := by
    have h2 := congrArg (fun φ => Scheme.Modules.Hom.app φ (r ⁻¹ᵁ V)
      (r.pullbackSectionsLE i.ker.sheaf V (r ⁻¹ᵁ V) le_rfl x)) hΦ
    repeat rw [Scheme.Modules.Hom.comp_app] at h2
    repeat rw [ConcreteCategory.comp_apply] at h2
    rw [Scheme.Hom.pullbackSectionsLE_naturality] at h2
    exact h2.trans (HodgeAtoms.pullbackObjUnitIso_pullbackSectionsLE r V _ le_rfl _)
  have hv : h ⁻¹ᵁ (i ⁻¹ᵁ V) = i' ⁻¹ᵁ (r ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq]
  have ha := HodgeAtoms.conormalSquareMap_app_pullbackSectionsLE sq V _ le_rfl x x' hx _ le_rfl hv.le
  rw [Scheme.Hom.pullbackSectionsLE_self] at ha
  have hn := h.pullbackSections_naturality ((Scheme.Modules.pullback i).obj i.ker.sheaf)
    (i ⁻¹ᵁ V) i.conormalObjIsoPullbackKer.inv (i.pullbackSections i.ker.sheaf V x)
  have hm := (congrArg (fun y => (conormalSquareMap sq).app _ y) hn).trans ha
  have hc := congrArg (fun φ => Scheme.Modules.Hom.app φ _
    (i'.pullbackSectionsLE i'.ker.sheaf (r ⁻¹ᵁ V) _ hv.le x')) i'.conormalObjIsoPullbackKer.inv_hom_id
  have hf : f.app _ (h.pullbackSections _ _ (i.pullbackSections i.ker.sheaf V x)) =
      i'.pullbackSectionsLE i'.ker.sheaf (r ⁻¹ᵁ V) _ hv.le x' :=
    (congrArg (fun z => Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.hom _ z) hm).trans hc
  have hb (W : U'.Opens) (e : W = i' ⁻¹ᵁ (r ⁻¹ᵁ V)) :
      HEq (model'.hom.app (op W) (ULift.up (i'.pullbackSectionsLE i'.ker.sheaf (r ⁻¹ᵁ V) W e.le x')))
        (model'.hom.app (op (i' ⁻¹ᵁ (r ⁻¹ᵁ V))) (ULift.up (i'.pullbackSections i'.ker.sheaf (r ⁻¹ᵁ V) x'))) := by
    subst W
    rw [Scheme.Hom.pullbackSectionsLE_self]
  rw [hf]
  exact eq_of_heq ((hb _ hv).trans (hk V x x' (by rw [Scheme.Hom.app_eq_appLE]; exact hx)))

end HodgeAtoms.Stack
