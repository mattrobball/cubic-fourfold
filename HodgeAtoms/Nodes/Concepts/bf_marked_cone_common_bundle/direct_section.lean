module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_ringed_iso
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.direct_whisker
public section
open CategoryTheory
namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of direct-image evaluations to reindexed charts,
including the images of sections under any given sheaf map. -/
theorem markedDirectSection
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K)
    {E : Type*} [Category* E] (p : E ⥤ C) (q : E ⥤ D)
    (d : f.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    {B : Type*} [Category* B] (L : B ⥤ E)
    {p' : B ⥤ C} {q' : B ⥤ D} (hp : L ⋙ p = p') (hq : L ⋙ q = q') :
    ∃ e : f.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p'.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q'.op,
      ∀ M N (a : M ⟶ f.R.obj N) x z z', HEq z z' →
        HEq ((e.hom.app N).app x (a.hom.app (p'.op.obj x) z))
          ((d.hom.app N).app (L.op.obj x) (a.hom.app (p.op.obj (L.op.obj x)) z')) := by
  obtain ⟨l,hl⟩ := markedDirectWhisker f p q d L
  obtain ⟨e,he⟩ := markedDirectChange f _ _ l hp hq
  refine ⟨e,fun M N a x z z' h => ?_⟩
  rw [← hl N x]
  apply he
  subst p'
  exact heq_of_eq (congrArg (a.hom.app (p.op.obj (L.op.obj x))) (eq_of_heq h))

end HodgeAtoms.Stack
