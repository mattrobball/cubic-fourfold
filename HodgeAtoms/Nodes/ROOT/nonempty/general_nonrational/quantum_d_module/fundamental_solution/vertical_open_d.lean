module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data.api
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_etale
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_scheme_map_etale
import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.GeneratingFamily
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Inverting the étale comparison on an inverse image recovers the pulled back differential. -/
theorem schemeEtaleComparison_inv_d_top {V W Y : Scheme.{u}}
    (p : V ⟶ W) (k : Y ⟶ V) [Etale k] (U : V.Opens) (r : Γ(V, U))
    (A : Y.Opens) (h : A = k ⁻¹ᵁ U) :
    let e := (schemeDifferentialPair_etaleComparison p (k ≫ p) k (𝟙 W)
      (Category.comp_id _).symm).exists.choose
    e.inv.app A ((schemeDifferentialPair (k ≫ p)).2.d (k.appLE U A h.le r)) =
      k.pullbackSectionsLE (schemeDifferentialPair p).1 U A h.le
        ((schemeDifferentialPair p).2.d r) := by
  subst A
  intro e
  erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Hom.appLE_eq_app,
    show (homOfLE (le_refl (k ⁻¹ᵁ U))).op = 𝟙 _ from rfl, CategoryTheory.Functor.map_id]
  have he : e.hom.app (k ⁻¹ᵁ U) (k.pullbackSections (schemeDifferentialPair p).1 U
      ((schemeDifferentialPair p).2.d r)) =
      (schemeDifferentialPair (k ≫ p)).2.d (k.app U r) := by
    erw [Scheme.Hom.pullbackSections_apply]
    exact (schemeDifferentialPair_etaleComparison p (k ≫ p) k (𝟙 W)
      (Category.comp_id _).symm).exists.choose_spec U r
  erw [← he, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
    e.hom_inv_id, Scheme.Modules.Hom.id_app]

/-- The chart derivation on the open subscheme is the pullback of the ordinary differential. -/
theorem ordinaryChartDerivationValue_open {W B : Scheme.{u}} (p : W ⟶ B)
    (U : W.Opens) (r : Γ(W, U)) :
    let src := (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk (𝟙 W))
    let T := (schemeEtaleComparisonFunctor W).obj (Scheme.Etale.mk U.ι)
    let k : U.toScheme ⟶ W := schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom src.chart.hom.hom)
    ordinaryChartDerivationValue src.chart p T (schemeChartToBase_etale src.chart T)
      ((representedGlobalSectionsEvaluation U.toScheme).symm
        (W.restrictFunctorΓ.inv.app (op U) r)) =
      ULift.up (k.pullbackSectionsLE (schemeDifferentialPair p).1 U ⊤
        (by have hk : k = U.ι := identityChart_schemeChartToBase_eq W U
            rw [hk]
            exact fun x _ => x.2) ((schemeDifferentialPair p).2.d r)) := by
  intro src T k
  let _ : Etale k := schemeChartToBase_etale src.chart T
  have hk : k = U.ι := identityChart_schemeChartToBase_eq W U
  have h : (⊤ : T.U.Opens) = k ⁻¹ᵁ U := by rw [hk]; exact top_unique (fun x _ => x.2) |>.symm
  have hh : k.appLE U ⊤ h.le = W.restrictFunctorΓ.inv.app (op U) := by
    revert h
    rw [hk]
    exact fun _ => Stacks.AlgebraicGeometry.Scheme.Opens.ι_appLE_top U _
  refine (ordinaryChartDerivationValue_def src.chart p T (schemeChartToBase_etale src.chart T) ((representedGlobalSectionsEvaluation U.toScheme).symm
    (W.restrictFunctorΓ.inv.app (op U) r))).trans ?_
  apply ULift.ext
  refine Eq.trans ?_ (schemeEtaleComparison_inv_d_top p k U r ⊤ h)
  let a := (representedGlobalSectionsEvaluation U.toScheme).symm
    (W.restrictFunctorΓ.inv.app (op U) r)
  have hid : globalFunctionsMap T.chart.inv.hom a = a := globalFunctionsMap_id_apply a
  have ha : representedGlobalSectionsEvaluation T.U (globalFunctionsMap T.chart.inv.hom a) =
      k.appLE U ⊤ h.le r := by
    rw [hid, hh]
    exact (representedGlobalSectionsEvaluation U.toScheme).apply_symm_apply _
  let e := (schemeDifferentialPair_etaleComparison p (k ≫ p) k (𝟙 B)
    (Category.comp_id _).symm).exists.choose
  exact congrArg (fun x => e.inv.app ⊤ ((schemeDifferentialPair (k ≫ p)).2.d x)) ha

end HodgeAtoms.Stack
