module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_generators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.conormal_theta

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_cartesian_generators
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_eval
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.differential_model

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.mapped_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_local

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le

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

/-- The mate formula on ideal generators extends to all conormal sections of a commuting square. -/
theorem chartConormalMate_square_sections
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
    ∀ w : Γ(i.conormal.obj, ⊤),
      chartMateSection h m ⊤ (model.hom.app (op ⊤) (ULift.up
        (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤ w))) =
      model'.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.hom ⊤
        (Scheme.Modules.Hom.app (conormalSquareMap sq) ⊤ (h.pullbackSections i.conormal.obj ⊤ w)))) := by
  intro w
  let θ := (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
    conormalSquareMap sq ≫ i'.conormalObjIsoPullbackKer.hom
  obtain ⟨k, he⟩ := exists_chartPointMate h M M' m
  refine (eq_of_heq (he _ _).symm).trans ?_
  refine Eq.trans (chartPullback_eq_of_mapped_generators i h i.ker.sheaf model θ model' k ?_ ⊤
    (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤ w)).symm ?_
  · intro V x
    obtain ⟨Φ, hΦ, _⟩ := conormalSquareMap_spec sq
    let x' := Φ.app (r ⁻¹ᵁ V) (r.pullbackSectionsLE i.ker.sheaf V (r ⁻¹ᵁ V) le_rfl x)
    have hx' : i'.ker.sheafι.app (r ⁻¹ᵁ V) x' =
        r.appLE V (r ⁻¹ᵁ V) le_rfl (i.ker.sheafι.app V x) := by
      have key : i'.ker.sheafι.app (r ⁻¹ᵁ V) x' =
          (Scheme.Modules.pullbackObjUnitIso r).hom.app (r ⁻¹ᵁ V)
            (((Scheme.Modules.pullback r).map i.ker.sheafι).app (r ⁻¹ᵁ V)
              (r.pullbackSectionsLE i.ker.sheaf V (r ⁻¹ᵁ V) le_rfl x)) :=
        congrArg (fun ψ => Scheme.Modules.Hom.app ψ (r ⁻¹ᵁ V)
          (r.pullbackSectionsLE i.ker.sheaf V (r ⁻¹ᵁ V) le_rfl x)) hΦ
      rw [key]
      erw [Scheme.Hom.pullbackSectionsLE_naturality]
      exact pullbackObjUnitIso_pullbackSectionsLE r V (r ⁻¹ᵁ V) le_rfl _
    have hcart := conormalSquareMap_app_pullbackSectionsLE sq V (r ⁻¹ᵁ V) le_rfl x x' hx'
    have hv : h ⁻¹ᵁ (i ⁻¹ᵁ V) = i' ⁻¹ᵁ (r ⁻¹ᵁ V) := by
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq]
    have ha : θ.app (h ⁻¹ᵁ (i ⁻¹ᵁ V))
        (h.pullbackSections ((Scheme.Modules.pullback i).obj i.ker.sheaf) (i ⁻¹ᵁ V)
          (i.pullbackSections i.ker.sheaf V x)) =
        i'.pullbackSectionsLE i'.ker.sheaf (r ⁻¹ᵁ V) _ hv.le x' := by
      have hnat := h.pullbackSectionsLE_naturality ((Scheme.Modules.pullback i).obj i.ker.sheaf)
        (i ⁻¹ᵁ V) _ le_rfl (N := i.conormal.obj) i.conormalObjIsoPullbackKer.inv
        (i.pullbackSections i.ker.sheaf V x)
      have hmap := (congrArg (fun y => (conormalSquareMap sq).app _ y) hnat).trans
        (hcart _ le_rfl hv.le)
      have hcancel := congrArg (fun φ => Scheme.Modules.Hom.app φ _
        (i'.pullbackSectionsLE i'.ker.sheaf (r ⁻¹ᵁ V) _ hv.le x'))
        i'.conormalObjIsoPullbackKer.inv_hom_id
      simp only [Scheme.Hom.pullbackSectionsLE_self] at hmap
      exact (congrArg (fun y => Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.hom _ y)
        hmap).trans hcancel
    have hb (W : U'.Opens) (e : W = i' ⁻¹ᵁ (r ⁻¹ᵁ V)) :
        HEq (model'.hom.app (op W) (ULift.up (i'.pullbackSectionsLE i'.ker.sheaf (r ⁻¹ᵁ V) W e.le x')))
          (model'.hom.app (op (i' ⁻¹ᵁ (r ⁻¹ᵁ V))) (ULift.up (i'.pullbackSections i'.ker.sheaf (r ⁻¹ᵁ V) x'))) := by
      subst W
      rw [Scheme.Hom.pullbackSectionsLE_self]
    have hh := hk V x x' (by rw [Scheme.Hom.app_eq_appLE]; exact hx')
    exact (congrArg (fun z => model'.hom.app (op (h ⁻¹ᵁ (i ⁻¹ᵁ V))) (ULift.up z)) ha).trans
      (eq_of_heq ((hb _ hv).trans (hh.trans (he _ _).symm)))
  · apply congrArg (fun z => model'.hom.app (op ⊤) (ULift.up z))
    have e := h.pullbackSections_naturality _ ⊤ i.conormalObjIsoPullbackKer.inv
      (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom ⊤ w)
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id] at e
    exact congrArg (fun z => Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.hom ⊤
      (Scheme.Modules.Hom.app (conormalSquareMap sq) ⊤ z)) e

end HodgeAtoms.Stack
