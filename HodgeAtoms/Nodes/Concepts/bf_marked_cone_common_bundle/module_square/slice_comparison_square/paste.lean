module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_ringed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_reindex_counit_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_first.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comp_whisker_second.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
namespace HodgeAtoms.Stack
universe u
variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
set_option backward.isDefEq.respectTransparency false in
theorem markedSlicePastePath
    {C' D' E : Type (u+1)} [SmallCategory C'] [SmallCategory D'] [SmallCategory E]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'} {H : GrothendieckTopology E}
    {R : Sheaf J CommRingCat.{u+1}} {T : Sheaf K CommRingCat.{u+1}}
    {R' : Sheaf J' CommRingCat.{u+1}} {T' : Sheaf K' CommRingCat.{u+1}}
    {S : Sheaf H CommRingCat.{u+1}}
    (r : RingedToposMorphism R T) (w : RingedToposMorphism T R')
    (g : RingedToposMorphism R' T') (v : RingedToposMorphism R S)
    (l : RingedToposMorphism S R') (z : RingedToposMorphism S T')
    (c : RingedToposMorphism.Iso (r.comp w) (v.comp l))
    (j : RingedToposMorphism.Iso (l.comp g) z) :
    ∃ a : RingedToposMorphism.Iso (r.comp (w.comp g)) (v.comp z), ∀ X,
      a.toGeometricIso.alpha.hom.app X =
        g.geometric.L.map (c.toGeometricIso.alpha.hom.app X) ≫
          j.toGeometricIso.alpha.hom.app (v.geometric.L.obj X) := by
  refine ⟨(ringedToposIsoSymm (RingedToposMorphism.associator r w g)).trans
    ((ringedToposCompWhiskerFirstIso c g).trans
    ((RingedToposMorphism.associator v l g).trans
    (ringedToposCompWhiskerSecondIso v j))), ?_⟩
  intro X
  simp only [RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha,
    ringedToposAssociator_alpha, ringedToposCompWhiskerFirstIso_alpha,
    ringedToposCompWhiskerSecondIso_alpha, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  erw [Category.id_comp, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
@[blueprint "HodgeAtoms.Stack.markedSlicePaste"]
theorem markedSlicePaste
    {C' D' : Type (u+1)} [SmallCategory C'] [SmallCategory D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {U : C} {V : D} {U' : C'} {V' : D'}
    {R : Sheaf J CommRingCat.{u+1}} {T : Sheaf K CommRingCat.{u+1}}
    {R' : Sheaf J' CommRingCat.{u+1}} {T' : Sheaf K' CommRingCat.{u+1}}
    (v : RingedToposMorphism R T) (v' : RingedToposMorphism R' T')
    (f : RingedToposMorphism R R') (φ : RingedToposMorphism T T')
    (s : RingedToposMorphism.Iso (f.comp v') (v.comp φ))
    (r : RingedToposMorphism R (R.over U)) (r' : RingedToposMorphism R' (R'.over U'))
    (l : RingedToposMorphism T (T.over V)) (l' : RingedToposMorphism T' (T'.over V'))
    (w : RingedToposMorphism (R.over U) (T.over V))
    (w' : RingedToposMorphism (R'.over U') (T'.over V'))
    (h : RingedToposMorphism (R.over U) (R'.over U'))
    (g : RingedToposMorphism (T.over V) (T'.over V'))
    (c : RingedToposMorphism.Iso (r.comp w) (v.comp l))
    (c' : RingedToposMorphism.Iso (r'.comp w') (v'.comp l'))
    (i : RingedToposMorphism.Iso (f.comp r') (r.comp h))
    (j : RingedToposMorphism.Iso (φ.comp l') (l.comp g))
    : ∃ a : RingedToposMorphism.Iso (r.comp (w.comp g)) (r.comp (h.comp w')),
    ∀ X, a.toGeometricIso.alpha.hom.app X ≫
      w'.geometric.L.map (i.toGeometricIso.alpha.inv.app X) ≫
      c'.toGeometricIso.alpha.hom.app (f.geometric.L.obj X) =
      g.geometric.L.map (c.toGeometricIso.alpha.hom.app X) ≫
      j.toGeometricIso.alpha.inv.app (v.geometric.L.obj X) ≫
      l'.geometric.L.map (s.toGeometricIso.alpha.inv.app X) := by
  obtain ⟨left,hl⟩ := markedSlicePastePath r w g v l (φ.comp l') c (ringedToposIsoSymm j)
  obtain ⟨mid,hm⟩ := markedSlicePastePath v φ l' f v' (v'.comp l')
    (ringedToposIsoSymm s) (RingedToposMorphism.Iso.refl _)
  obtain ⟨right,hr⟩ := markedSlicePastePath r h w' f r' (v'.comp l') (ringedToposIsoSymm i) c'
  refine ⟨(left.trans mid).trans (ringedToposIsoSymm right), ?_⟩
  intro X
  rw [ringedToposIsoSymm_alpha, Iso.symm_hom] at hl hm hr
  erw [← hr X, RingedToposMorphism.Iso.trans_alpha, ringedToposIsoSymm_alpha,
    Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc,
    right.toGeometricIso.alpha.inv_hom_id_app, Category.comp_id,
    RingedToposMorphism.Iso.trans_alpha, Iso.trans_hom, NatTrans.comp_app,
    hl, hm, show (RingedToposMorphism.Iso.refl (v'.comp l')).toGeometricIso.alpha.hom.app
      (f.geometric.L.obj X) = 𝟙 _ from rfl,
    Category.comp_id, Category.assoc]
end HodgeAtoms.Stack
