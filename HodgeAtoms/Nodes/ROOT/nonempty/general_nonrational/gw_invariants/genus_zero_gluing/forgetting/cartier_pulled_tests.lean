module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_scalar_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_pull_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_scalar_tests
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack
universe u

unseal dmModulePullback in
set_option backward.isDefEq.respectTransparency false in
/-- A basis on the target chart pulls back to a basis over the functions of
the source scheme chart. -/
theorem forgettingCartier_chart_pull_basis {F X : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (V : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op V.object))
    [IsAffine V.U] [IsAffine W.U]
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent) (m : M.val.obj (op W.object))
    (hm : Function.Bijective (fun r : Γ(W.U, ⊤) => dmChartFunction W r • m)) :
    Function.Bijective (fun r : Γ(V.U, ⊤) => dmChartFunction V r •
      etaleSectionPullbackPub i hX hF M W.object V.object a m) := by
  let eV : V.object.V.obj ≅ yoneda.obj V.U :=
    ⟨V.chart.hom.hom, V.chart.inv.hom, congrArg InducedCategory.Hom.hom V.chart.hom_inv_id,
      by exact congrArg (fun φ : AlgSpace.ofScheme.obj V.U ⟶ AlgSpace.ofScheme.obj V.U => φ.hom) V.chart.inv_hom_id⟩
  let eW : W.object.V.obj ≅ yoneda.obj W.U :=
    ⟨W.chart.hom.hom, W.chart.inv.hom, congrArg InducedCategory.Hom.hom W.chart.hom_inv_id,
      by exact congrArg (fun φ : AlgSpace.ofScheme.obj W.U ⟶ AlgSpace.ofScheme.obj W.U => φ.hom) W.chart.inv_hom_id⟩
  have hw : Function.Bijective (fun r : globalFunctions W.object.V.obj =>
      chartRingSection X W.object r • m) := by
    have h := hm.comp (globalFunctionsEquivOfIso eW).bijective
    convert h using 1
    ext r
    simp only [Function.comp_apply, ← forgettingCartier_chart_ring W eW rfl,
      RingEquiv.symm_apply_apply]
  have h := forgettingCartier_pull_generator i hX hF M hM W.object
    ⟨W.U, inferInstance, ⟨W.chart⟩⟩ V.object ⟨V.U, inferInstance, ⟨V.chart⟩⟩ a m hw
  convert h.comp (globalFunctionsEquivOfIso eV).symm.bijective using 1
  ext r
  simp only [Function.comp_apply, forgettingCartier_chart_ring V eV rfl]

unseal dmModulePullback in
set_option backward.isDefEq.respectTransparency false in
/-- Compute the two section tests after pullback along any affine chart pair,
including a pair over the shifted marking. -/
theorem forgettingCartier_pulled_tests {F X : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (V : SchemeChartEtaleObjectData F.toSchPseudofunctor)
    (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op V.object))
    [IsAffine V.U] [IsAffine W.U]
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (f : M ⟶ N) (m : M.val.obj (op W.object)) (n : N.val.obj (op W.object))
    (hm : Function.Bijective (fun r : Γ(W.U, ⊤) => dmChartFunction W r • m))
    (hn : Function.Bijective (fun r : Γ(W.U, ⊤) => dmChartFunction W r • n))
    (r : Γ(W.U, ⊤)) (h : f.val.app (op W.object) m = dmChartFunction W r • n) :
    let k := (relativeChartMap i hF hX V W a).appTop r
    let φ := ((dmModulePullback i hX hF).map f).val.app (op V.object)
    (Function.Injective φ ↔ Function.Injective (fun x => x * k)) ∧
      (φ = 0 ↔ k = 0) := by
  exact forgettingCartier_scalar_tests V ((dmModulePullback i hX hF).map f) _ _
    (forgettingCartier_chart_pull_basis i hX hF V W a M hM m hm)
    (forgettingCartier_chart_pull_basis i hX hF V W a N hN n hn) _
    (forgettingCartier_scalar_pullback i hX hF V W a f m n r h)

end HodgeAtoms.Stack
