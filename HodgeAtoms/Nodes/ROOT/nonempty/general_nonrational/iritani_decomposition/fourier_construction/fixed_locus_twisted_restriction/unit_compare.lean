module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws.api
import HodgeAtoms.Nodes.def.stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlapBase
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedEquivalence
public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Sheaf MonoidalCategory Functor.Monoidal
open scoped Pseudofunctor.StrongTrans
open scoped Bicategory
attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing modulePullbackMonoidal

/-- A scalar relation on a common test gives equality of the normalized
frame morphisms on that test. -/
theorem bigJFixed_unit_compare {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (α : f ≅ g)
    (M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hW : Limits.IsTerminal W)
    (p : (sectionPairPresheaf f V hX hY).obj (op W))
    (s t : M.val.obj (op V)) (u : globalFunctions V.V.obj)
    (h : t = chartRingSection X V u • s) :
    let S := ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)
    let L := SheafOfModules.unit S
    let N := fun (k : StackInGroupoids.Hom Y X) =>
      (modulePullback _ _ (inducedEtaleRingedToposMorphism k hX hY)).obj M
    ∀ (b : L ⟶ N f) (c : L ⟶ N g) (d : L ⟶ L),
      b.val.app (op W) (1 : S.obj.obj (op W)) =
        ((etaleModuleTwoIso (Iso.refl f) hX hY).hom.app M).val.app (op W)
          (etaleSectionPullback f hX hY M V W p s) →
      c.val.app (op W) (1 : S.obj.obj (op W)) =
        ((etaleModuleTwoIso α hX hY).hom.app M).val.app (op W)
          (etaleSectionPullback f hX hY M V W p t) →
      d.val.app (op W) (1 : S.obj.obj (op W)) = chartRingSection Y W (globalFunctionsMap p.1.hom u) →
      c = d ≫ b ≫ (etaleModuleTwoIso α hX hY).hom.app M := by
  intro S L N b c d hb hc hd
  rw [etaleModuleTwoIso_refl] at hb
  change b.val.app (op W) (1 : S.obj.obj (op W)) = etaleSectionPullback f hX hY M V W p s at hb
  have he := etaleSectionPullbackPub_smul f hX hY M V W p u s
  simp only [etaleSectionPullbackPub_eq_etaleSectionPullback] at he
  let r : S.obj.obj (op W) := chartRingSection Y W (globalFunctionsMap p.1.hom u)
  have hd' : d.val.app (op W) (1 : S.obj.obj (op W)) =
      r • (show L.val.obj (op W) from (1 : S.obj.obj (op W))) := hd.trans (mul_one r).symm
  apply (Stacks.SheafOfModules.unitHomEquivOfIsTerminal hW (N g)).injective
  rw [Stacks.SheafOfModules.unitHomEquivOfIsTerminal_apply, hc,h,he]
  change _ = ((etaleModuleTwoIso α hX hY).hom.app M).val.app (op W)
    (b.val.app (op W) (d.val.app (op W) (1 : S.obj.obj (op W))))
  rw [hd',map_smul,map_smul,hb,map_smul]
end HodgeAtoms.Stack
