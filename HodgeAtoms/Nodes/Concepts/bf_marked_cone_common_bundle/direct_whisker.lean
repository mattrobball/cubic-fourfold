module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_ringed_iso
public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

public section
open CategoryTheory
namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- Restriction along a functor of chart categories preserves the direct-image comparison and its evaluation. -/
theorem markedDirectWhisker
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K)
    {E : Type*} [Category* E] (p : E ⥤ C) (q : E ⥤ D)
    (d : f.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    {B : Type*} [Category* B] (L : B ⥤ E) :
    ∃ e : f.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj (L ⋙ p).op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj (L ⋙ q).op,
      ∀ M x, (e.hom.app M).app x = (d.hom.app M).app (L.op.obj x) := by
  exact ⟨Functor.isoWhiskerRight d ((Functor.whiskeringLeft _ _ _).obj L.op),
    fun _ _ => rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- Equal chart functors give direct-image comparisons with equal values up to transport of sections. -/
theorem markedDirectChange
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K)
    {E : Type*} [Category* E] (p : E ⥤ C) (q : E ⥤ D)
    (d : f.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    {p' : E ⥤ C} {q' : E ⥤ D} (hp : p = p') (hq : q = q') :
    ∃ e : f.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p'.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q'.op,
      ∀ M x z z', HEq z z' →
        HEq ((e.hom.app M).app x z) ((d.hom.app M).app x z') := by
  subst p' q'
  refine ⟨d,fun M x z z' h => ?_⟩
  rw [eq_of_heq h]

set_option backward.isDefEq.respectTransparency false in
/-- Changing the input chart functor by an isomorphism precomposes direct-image evaluation with restriction along its components. -/
theorem markedDirectIso
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K)
    {E : Type*} [Category* E] (p : E ⥤ C) (q : E ⥤ D)
    (d : f.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    {p' : E ⥤ C} (i : p ≅ p') :
    ∃ e : f.R ⋙ sheafToPresheaf J (Type w) ⋙
        (Functor.whiskeringLeft _ _ _).obj p'.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op,
      ∀ M x z, (e.hom.app M).app x z = (d.hom.app M).app x
        ((f.R.obj M).obj.map (i.hom.app x.unop).op z) := by
  let k := (Functor.whiskeringLeft _ _ (Type w)).mapIso (NatIso.op i)
  exact ⟨Functor.isoWhiskerLeft (f.R ⋙ sheafToPresheaf J (Type w)) k ≪≫ d,fun _ _ _ => rfl⟩

end HodgeAtoms.Stack
