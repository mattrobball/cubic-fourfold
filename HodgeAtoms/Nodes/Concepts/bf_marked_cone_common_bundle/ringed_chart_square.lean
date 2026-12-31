module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_ringed_iso
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

public section
open CategoryTheory
namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- A ringed square can be constructed on a cover-dense family of charts.
The resulting direct-image map intertwines the prescribed chart comparisons. -/
theorem markedRingedChartSquare
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (f g : Sheaf.RingedToposMorphism R S)
    {E : Type*} [Category* E] (p : E ⥤ C) [p.IsCoverDense J] [p.Full]
    (q : E ⥤ D)
    (d : f.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙
        (CategoryTheory.Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (CategoryTheory.Functor.whiskeringLeft _ _ _).obj q.op)
    (e : g.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙
        (CategoryTheory.Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (CategoryTheory.Functor.whiskeringLeft _ _ _).obj q.op) :
    let U := sheafCompose J (forget CommRingCat.{w})
    let V := sheafCompose K (forget CommRingCat.{w})
    let a := f.geometric.adj.homEquiv (U.obj R) (V.obj S) (V.map f.structureMap)
    let b := g.geometric.adj.homEquiv (U.obj R) (V.obj S) (V.map g.structureMap)
    (∀ (x : Eᵒᵖ) (z : (U.obj R).obj.obj (p.op.obj x)),
      (d.hom.app (V.obj S)).app x (a.hom.app (p.op.obj x) z) =
        (e.hom.app (V.obj S)).app x (b.hom.app (p.op.obj x) z)) →
    ∃ s : Sheaf.RingedToposMorphism.Iso f g,
      ∀ M, CategoryTheory.Functor.whiskerLeft p.op (s.toGeometricIso.beta.hom.app M).hom ≫
        e.hom.app M = d.hom.app M := by
  intro U V a b h
  let P := sheafToPresheaf J (Type w) ⋙
    (CategoryTheory.Functor.whiskeringLeft _ _ _).obj p.op
  have : P.Full := by
    constructor
    intro M N t
    exact ⟨⟨CategoryTheory.Functor.IsCoverDense.sheafHom (G := p) (ℱ' := N) t⟩,
      CategoryTheory.Functor.IsCoverDense.sheafHom_restrict_eq _⟩
  have : P.Faithful := by
    constructor
    intro M N m n hmn
    apply Sheaf.hom_ext
    apply (CategoryTheory.Functor.IsCoverDense.restrictHomEquivHom (G := p)
      (ℱ := M.obj) (ℱ' := N)).symm.injective
    exact hmn
  have ht : P.map a ≫ d.hom.app (V.obj S) = P.map b ≫ e.hom.app (V.obj S) := by
    ext x z
    exact h x z
  obtain ⟨s,hs⟩ := markedChartRingedIso f g P (d ≪≫ e.symm) (by
    erw [Iso.trans_hom, NatTrans.comp_app, ← Category.assoc, ht, Category.assoc,
      Iso.symm_hom, e.hom_inv_id_app, Category.comp_id])
  refine ⟨s,fun M => ?_⟩
  change P.map (s.toGeometricIso.beta.hom.app M) ≫ _ = _
  erw [hs, Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc,
    e.inv_hom_id_app, Category.comp_id]

end HodgeAtoms.Stack
