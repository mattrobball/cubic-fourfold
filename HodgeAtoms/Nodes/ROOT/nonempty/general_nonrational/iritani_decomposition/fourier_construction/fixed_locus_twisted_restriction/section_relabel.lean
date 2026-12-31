module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

-- The section subtype uses the projection of a CoGrothendieck.map object as its base,
-- which must unfold to the original scheme for composition rewrites.
set_option backward.isDefEq.respectTransparency false in
/-- Change the family coordinates of a section stack along a specified isomorphism. -/
theorem bigJFixed_section_relabel {Q U : StackInGroupoids.{0}}
    {K L : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{0}}
    {b : ∀ z, K.obj z ⟶ z.base} {c : ∀ z, L.obj z ⟶ z.base}
    {h : ∀ {z w} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base}
    (h' : ∀ {z w} (f : z ⟶ w), IsPullback (L.map f) (c z) (c w) f.base)
    {p : StackInGroupoids.Hom U Q} (A : SectionStack K b h p)
    (e : K ≅ L) (he : ∀ z, e.hom.app z ≫ c z = b z) :
    ∃ B : SectionStack L c h' p, ∀ w, (B.point w).1 =
      (A.point w).1 ≫ e.hom.app ((CoGrothendieck.map p).obj w) := by
  refine exists_sectionStack_of_points L c h' p
    (fun w => (A.point w).1 ≫ e.hom.app ((CoGrothendieck.map p).obj w)) ?_ ?_ ?_ ?_
  · intro w
    rw [Category.assoc, he]
    exact (A.point w).2
  · intro w w' f
    rw [Category.assoc, ← e.hom.naturality, ← Category.assoc, A.point_comp, Category.assoc]
  · intro T u v θ hθ
    apply A.exists_vertical θ
    apply (cancel_mono (e.hom.app ((CoGrothendieck.map p).obj ⟨T,v⟩))).mp
    rw [Category.assoc, ← e.hom.naturality, ← Category.assoc] at hθ
    exact hθ
  · intro T m s hs
    let z := CoGrothendieck.mk T m
    have hb : (s ≫ e.inv.app z) ≫ b z = 𝟙 T := by
      rw [← he, Category.assoc, Iso.inv_hom_id_app_assoc]
      exact hs
    obtain ⟨u,θ,hθ⟩ := A.exists_point T m ⟨_,hb⟩
    refine ⟨u, θ, ?_⟩
    let t := (CoGrothendieck.ι Q.toSchPseudofunctor T).map θ.hom
    have ht := sectionPresheaf_map_comp K b h t (A.point ⟨T,u⟩)
    unfold t at ht
    erw [hθ, CoGrothendieck.ι_map_base, Category.id_comp] at ht
    change (s ≫ e.inv.app z) ≫ K.map t = _ at ht
    refine Eq.trans ?_ (congrArg (fun f => f ≫ e.hom.app _) ht)
    rw [Category.assoc, e.hom.naturality, Category.assoc s, Iso.inv_hom_id_app_assoc]
end HodgeAtoms.Stack
