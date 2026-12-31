module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.lift_geometry
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero

public import Mathlib.AlgebraicGeometry.Sites.Fpqc

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cone_embedding_chart_base_change
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.etale_local_atlas_lift

public section

namespace HodgeAtoms.Stack
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

theorem finite_type_atlas_local_image
    {M : StackOver (Spec (.of ℂ))}
    (A : SmoothAtlas (St M.X))
    (P : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (St M.X).obj T → Prop)
    (hl : ∀ (T : Scheme.{0}) (z : (St M.X).obj ⟨op T⟩) (R : Sieve T),
      R ∈ Scheme.fppfTopology T →
      (∀ (W : Scheme.{0}) (u : W ⟶ T), R u →
        P ⟨op W⟩ (((St M.X).map u.op.toLoc).toFunctor.obj z)) → P ⟨op T⟩ z)
    (ha : ∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : (St M.X).obj T)
      (t : (St (schemeStack A.U)).obj T), (z ≅ (A.map.app T).toFunctor.obj t) → P T z) :
    ∀ T z, P T z := by
  rintro ⟨T⟩ z
  let a : StackInGroupoids.Hom (schemeStack T.unop) M.X :=
    Pseudofunctor.yonedaPullbackObj.{1} (St M.X) T.unop z
  obtain ⟨W, f, s, het, hpt, _, _, hcell⟩ := SmoothAtlas.etaleLocalAtlasLiftEta M.X A a
  refine hl T.unop z _ (ofArrows_mem_fppfTopology_of_etale f het (fun x => ⟨x, hpt x⟩)) ?_
  rintro V u ⟨Y, k, _, ⟨x⟩, rfl⟩
  let b := LocallyDiscrete.mk (op V)
  let t := schemePt (d := op V) k
  let c := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp (hcell x).some b)).app t
  refine ha b _ (((schemeStackMap (s x)).app b).toFunctor.obj t) ?_
  refine (eqToIso ?_) ≪≫ c.symm
  change _ = (a.app ⟨op V⟩).toFunctor.obj (((schemeStackMap (f x)).app ⟨op V⟩).toFunctor.obj (schemePt k))
  rw [schemeStackMap_obj_schemePt]
  symm
  refine (Pseudofunctor.yonedaPullbackApp_toFunctor_obj (St M.X) T.unop z ⟨op V⟩ _).trans ?_
  rw [schemePt_eq_mk]
  rfl

end HodgeAtoms.Stack
