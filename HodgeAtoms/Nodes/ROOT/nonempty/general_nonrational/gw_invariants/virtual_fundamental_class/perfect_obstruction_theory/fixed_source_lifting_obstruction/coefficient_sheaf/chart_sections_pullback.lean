module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_map_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

open Opposite MonoidalClosed

set_option quotPrecheck false

local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject
  (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

variable {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    (J : T.Modules) (hJ : J.IsQuasicoherent)
    (X : AlgSpace.{u}) (bX : X ⟶ AlgSpace.ofScheme.obj S)
    (π : X ⟶ AlgSpace.ofScheme.obj T) (hπ : π ≫ AlgSpace.ofScheme.map b = bX)
    (f : X ⟶ AlgSpace.ofScheme.obj Y) (hf : f ≫ AlgSpace.ofScheme.map q = bX)

/-- Scheme-level naturality of the section map induced by a homomorphism between
pullbacks: it commutes with big-site restriction along a morphism over the chart base. -/
private theorem coefficientChart_pullback_natural {Uc Yc Tc : Scheme.{u}}
    (fU : Uc ⟶ Yc) (πU : Uc ⟶ Tc) (Ωm : Yc.Modules) (Jm : Tc.Modules)
    (φ : (Scheme.Modules.pullback fU).obj Ωm ⟶ (Scheme.Modules.pullback πU).obj Jm)
    {A B : Over Uc} (a : A ⟶ B)
    (s : ((Scheme.Modules.pullback (B.hom ≫ fU)).obj Ωm).presheaf.obj (op ⊤)) :
    (((Scheme.Modules.pullbackComp A.hom πU).hom.app Jm).app ⊤
      (((Scheme.Modules.pullback A.hom).map φ).app ⊤
        (((Scheme.Modules.pullbackComp A.hom fU).inv.app Ωm).app ⊤
          (Scheme.Modules.bigSectionsRestrict Ωm ((Over.map fU).map a) s)))) =
      Scheme.Modules.bigSectionsRestrict Jm ((Over.map πU).map a)
        ((((Scheme.Modules.pullbackComp B.hom πU).hom.app Jm).app ⊤
          (((Scheme.Modules.pullback B.hom).map φ).app ⊤
            (((Scheme.Modules.pullbackComp B.hom fU).inv.app Ωm).app ⊤ s)))) := by
  rw [← Scheme.Modules.bigSectionsPullbackEquiv_apply,
    ← Scheme.Modules.bigSectionsPullbackEquiv_apply,
    ← Scheme.Modules.bigSectionsPullbackEquiv_symm_apply,
    ← Scheme.Modules.bigSectionsPullbackEquiv_symm_apply,
    Scheme.Modules.bigSectionsPullbackEquiv_bigSectionsRestrict,
    ← Scheme.Modules.bigSectionsRestrict_naturality]
  have hπ := Scheme.Modules.bigSectionsPullbackEquiv_bigSectionsRestrict πU Jm a
    ((Scheme.Modules.bigSectionsPullbackEquiv πU Jm B).symm
      (((Scheme.Modules.pullback B.hom).map φ).app ⊤
        ((Scheme.Modules.bigSectionsPullbackEquiv fU Ωm B) s)))
  rw [LinearEquiv.apply_symm_apply] at hπ
  rw [← hπ, LinearEquiv.symm_apply_apply]

/-- Pullback naturality with the four structure maps identified by equalities. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientChartSection_of_hom_pullbackCongr"]
theorem coefficientChartSection_of_hom_pullbackCongr : ∀ {Uc Yc Tc : Scheme.{u}} (fUc : Uc ⟶ Yc) (πUc : Uc ⟶ Tc)
    (Ωm : Yc.Modules) (Jm : Tc.Modules)
    (φm : (Scheme.Modules.pullback fUc).obj Ωm ⟶ (Scheme.Modules.pullback πUc).obj Jm)
    {Vsch Wsch : Scheme.{u}} (v : Vsch ⟶ Uc) (w : Wsch ⟶ Uc)
    (a : Wsch ⟶ Vsch) (ha : a ≫ v = w)
    {αV : Vsch ⟶ Yc} {αW : Wsch ⟶ Yc} {βV : Vsch ⟶ Tc} {βW : Wsch ⟶ Tc}
    (hαV : αV = v ≫ fUc) (hαW : αW = w ≫ fUc)
    (hβV : βV = v ≫ πUc) (hβW : βW = w ≫ πUc)
    (s : ((Scheme.Modules.pullback αV).obj Ωm).presheaf.obj (op ⊤)),
    Scheme.Modules.bigSectionsRestrict Jm
        (Over.homMk a (by simp only [Over.mk_hom]; rw [hβV, hβW, ← Category.assoc, ha]) :
          Over.mk βW ⟶ Over.mk βV)
        ((((Scheme.Modules.pullbackCongr hαV.symm).inv.app Ωm ≫
            (Scheme.Modules.pullbackComp v fUc).inv.app Ωm ≫
            (Scheme.Modules.pullback v).map φm ≫
            (Scheme.Modules.pullbackComp v πUc).hom.app Jm ≫
            (Scheme.Modules.pullbackCongr hβV.symm).hom.app Jm).app ⊤) s) =
      ((((Scheme.Modules.pullbackCongr hαW.symm).inv.app Ωm ≫
          (Scheme.Modules.pullbackComp w fUc).inv.app Ωm ≫
          (Scheme.Modules.pullback w).map φm ≫
          (Scheme.Modules.pullbackComp w πUc).hom.app Jm ≫
          (Scheme.Modules.pullbackCongr hβW.symm).hom.app Jm).app ⊤)
        (Scheme.Modules.bigSectionsRestrict Ωm
          (Over.homMk a (by simp only [Over.mk_hom]; rw [hαV, hαW, ← Category.assoc, ha]) :
            Over.mk αW ⟶ Over.mk αV) s)) := by
  intro Uc Yc Tc fUc πUc Ωm Jm φm Vsch Wsch v w a ha αV αW βV βW hαV hαW hβV hβW s
  subst hαV
  subst hαW
  subst hβV
  subst hβW
  have hnat := coefficientChart_pullback_natural fUc πUc Ωm Jm φm
    (Over.homMk a ha : Over.mk w ⟶ Over.mk v) s
  have eΩ : (Over.homMk a (by simp only [Over.mk_hom]; rw [← Category.assoc, ha]) :
      Over.mk (w ≫ fUc) ⟶ Over.mk (v ≫ fUc)) =
      (Over.map fUc).map (Over.homMk a ha : Over.mk w ⟶ Over.mk v) := by
    apply Over.OverMorphism.ext
    rfl
  have eJ : (Over.homMk a (by simp only [Over.mk_hom]; rw [← Category.assoc, ha]) :
      Over.mk (w ≫ πUc) ⟶ Over.mk (v ≫ πUc)) =
      (Over.map πUc).map (Over.homMk a ha : Over.mk w ⟶ Over.mk v) := by
    apply Over.OverMorphism.ext
    rfl
  rw [eΩ, eJ]
  exact hnat.symm

end HodgeAtoms.Stack
