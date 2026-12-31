module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.realization_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "D[" X "]" => schemeStack_isDeligneMumford X
local notation "Z[" X "]" => normalChartEtaleModule X
local notation "P[" f "]" => Scheme.Modules.pullback f
local notation "C[" f "]" => bigJFixed_pullback_comparison f
local notation "U[" f "," X "," Y "]" => dmModulePullback (schemeStackMap f) D[Y] D[X]

open MonoidalCategory

theorem seidelRealizationUnit {X V : Scheme.{0}} (z : X ⟶ V) (t : V ⟶ X)
    (h : 𝟙 X = z ≫ t)
    (hz : schemeStackMap (𝟙 X) = (schemeStackMap z).vcomp (schemeStackMap t)) :
    let N := Z[X].obj (𝟙_ X.Modules)
    let e := fun {A B : Scheme.{0}} (f : A ⟶ B) =>
      C[f].inv.app (𝟙_ B.Modules) ≫ Z[A].map (Scheme.Modules.pullbackObjUnitIso f).hom
    (dmModulePullbackCongr D[X] D[X] hz).hom.app N ≫
      (dmModulePullbackComp (schemeStackMap z) (schemeStackMap t) D[X] D[V] D[X]).inv.app N ≫
      U[z,X,V].map (e t) ≫ e z = e (𝟙 X) := by
  intro N e
  have hh := seidelRealizationComp z t _ h (𝟙_ X.Modules) hz
  dsimp only at hh
  have ht : U[z,X,V].map (Z[V].map (Scheme.Modules.pullbackObjUnitIso t).hom) ≫
      C[z].inv.app _ = C[z].inv.app _ ≫ Z[X].map (P[z].map
        (Scheme.Modules.pullbackObjUnitIso t).hom) :=
    C[z].inv.naturality (Scheme.Modules.pullbackObjUnitIso t).hom
  have hm : (Scheme.Modules.pullbackCongr h).hom.app (𝟙_ X.Modules) ≫
      (Scheme.Modules.pullbackObjUnitIso (z ≫ t)).hom =
      (Scheme.Modules.pullbackObjUnitIso (𝟙 X)).hom := by
    have aux {a b : X ⟶ X} (ha : a = b) : (Scheme.Modules.pullbackCongr ha).hom.app (𝟙_ X.Modules) ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom = (Scheme.Modules.pullbackObjUnitIso a).hom := by
      subst b
      exact Category.id_comp _
    exact aux h
  apply (cancel_epi (C[𝟙 X].hom.app (𝟙_ X.Modules))).mp
  dsimp only [N,e]
  rw [← Category.assoc _ _ (U[z,X,V].map _ ≫ _), ← Category.assoc, hh]
  simp only [Category.assoc, Functor.map_comp]
  rw [← Category.assoc (U[z,X,V].map (C[t].hom.app _)), ← Functor.map_comp,
      Iso.hom_inv_id_app, U[z,X,V].map_id, Category.id_comp,
      ← Category.assoc (U[z,X,V].map _), ht, Category.assoc (C[z].inv.app _),
      ← Category.assoc (C[z].hom.app _), Iso.hom_inv_id_app, Category.id_comp,
      ← Category.assoc (C[𝟙 X].hom.app _), Iso.hom_inv_id_app, Category.id_comp,
      ← Z[X].map_comp _ (Scheme.Modules.pullbackObjUnitIso z).hom,
      ← Z[X].map_comp ((Scheme.Modules.pullbackComp z t).inv.app _),
      Scheme.Modules.pullbackObjUnitIso_comp, ← Z[X].map_comp, hm]
end HodgeAtoms
