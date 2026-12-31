module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_ringed_iso
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
public section
open CategoryTheory
namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Evaluate the transposed structure map of a composite one chart at
a time, retaining the comparison for all sheaves of sets. -/
theorem markedChartDirectComp
    {C D B : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory B]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S T)
    {E : Type*} [Category* E] (p : E ⥤ C) (q : E ⥤ D) (r : E ⥤ B)
    (d : f.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (e : g.geometric.R ⋙ sheafToPresheaf K (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj q.op ≅
      sheafToPresheaf H (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj r.op) :
    let U := sheafCompose J (forget CommRingCat.{w})
    let V := sheafCompose K (forget CommRingCat.{w})
    let W := sheafCompose H (forget CommRingCat.{w})
    let a := f.geometric.adj.homEquiv (U.obj R) (V.obj S) (V.map f.structureMap)
    let b := g.geometric.adj.homEquiv (V.obj S) (W.obj T) (W.map g.structureMap)
    let c := (f.comp g).geometric.adj.homEquiv (U.obj R) (W.obj T) (W.map (f.comp g).structureMap)
    ∃ l : (f.comp g).geometric.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf H (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj r.op,
      (∀ M, l.hom.app M = d.hom.app (g.geometric.R.obj M) ≫ e.hom.app M) ∧
      ∀ x z, (l.hom.app (W.obj T)).app x (c.hom.app (p.op.obj x) z) =
        (e.hom.app (W.obj T)).app x (b.hom.app (q.op.obj x)
          ((d.hom.app (V.obj S)).app x (a.hom.app (p.op.obj x) z))) := by
  intro U V W a b c
  have hc : c = a ≫ f.geometric.R.map b := by
    change (f.geometric.adj.comp g.geometric.adj).homEquiv _ _ _ = _
    erw [ringedComposite_underlyingStructureMap, Adjunction.comp_homEquiv, Equiv.trans_apply,
      g.geometric.adj.homEquiv_naturality_left, f.geometric.adj.homEquiv_naturality_right]
  refine ⟨Functor.isoWhiskerLeft g.geometric.R d ≪≫ e, fun _ => rfl, ?_⟩
  intro x z
  rw [hc]
  exact congrArg ((e.hom.app (W.obj T)).app x)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (d.hom.naturality b) x)
      (a.hom.app (p.op.obj x) z))

end HodgeAtoms.Stack
