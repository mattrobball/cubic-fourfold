module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero

public import Mathlib.AlgebraicGeometry.Sites.Fpqc

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.hasAffineNodalSchemeCharts.api

public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

theorem nodal_chart_local_image
    {M : StackOver (Spec (.of ℂ))} {U : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M.X) (hc : hasAffineNodalSchemeCharts π)
    (A : SmoothAtlas (St M.X))
    (hf : LocallyOfFiniteType (M.atlasStr A))
    (P : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (St M.X).obj T → Prop)
    (hl : ∀ (T : Scheme.{0}) (z : (St M.X).obj ⟨op T⟩) (R : Sieve T),
      R ∈ Scheme.fppfTopology T →
      (∀ (W : Scheme.{0}) (u : W ⟶ T), R u →
        P ⟨op W⟩ (((St M.X).map u.op.toLoc).toFunctor.obj z)) → P ⟨op T⟩ z)
    (hn : ∀ (C : NodalSchemeChart π) (s : C.base ⟶ Spec (.of ℂ)) [LocallyOfFiniteType s]
      (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (St M.X).obj T)
      (t : (St (schemeStack C.base)).obj T),
      (z ≅ (C.toBase.app T).toFunctor.obj t) → P T z) :
    ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (St M.X).obj T)
      (t : (St (schemeStack A.U)).obj T), (z ≅ (A.map.app T).toFunctor.obj t) → P T z := by
  rintro ⟨T⟩ z t e
  choose C r _ het hpt hcell using (hasAffineNodalSchemeCharts_iff π).mp hc A.U A.map
  let g : T.unop ⟶ A.U := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) T t
  have ht : t = schemePt g := eq_schemePt_objEquiv T t
  have hr := ofArrows_mem_fppfTopology_of_etale r het (fun x => ⟨x, hpt x⟩)
  refine hl T.unop z _ (Scheme.fppfTopology.pullback_stable g hr) ?_
  intro V u hu
  change Sieve.ofArrows _ r (u ≫ g) at hu
  obtain ⟨Y, k, _, ⟨x⟩, hk⟩ := hu
  have : Etale (r x) := het x
  let b := LocallyDiscrete.mk (op V)
  have cmp := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (hcell x).some b)).app
    (schemePt (d := op V) k)
  refine hn (C x) (r x ≫ M.atlasStr A) b _ (schemePt k) ?_
  refine ((St M.X).map u.op.toLoc).toFunctor.mapIso e ≪≫
    (A.map.naturalityObjIso u.op.toLoc t).symm ≪≫ ?_ ≪≫ cmp
  apply (A.map.app b).toFunctor.mapIso
  apply eqToIso
  erw [ht, schemePt_map, schemeStackMap_obj_schemePt]
  exact congrArg (fun f => schemePt (d := op V) f) hk.symm

end HodgeAtoms.Stack
