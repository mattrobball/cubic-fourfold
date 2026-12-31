module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_square
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "at(" T "," z ")" => CoGrothendieck.mk T z

-- Composition and vertical inclusions use different presentations of the same
-- fibre object in CoGrothendieck.map, blocking the Functor.comp_map rewrites.
set_option backward.isDefEq.respectTransparency false in
/-- Recognize the base change of a section stack by its points. -/
theorem bigJFixed_section_cartesian {M V Q U : StackInGroupoids.{0}}
    (x : StackInGroupoids.Hom Q M) (p : StackInGroupoids.Hom U Q)
    (q : StackInGroupoids.Hom V M) (l : StackInGroupoids.Hom U V)
    (o : @Iso _ Pseudofunctor.StrongTrans.homCategory (l.vcomp q) (p.vcomp x))
    (K : CoGrothendieck M.toSchPseudofunctor ⥤ Scheme.{0})
    (d : ∀ z, K.obj z ⟶ z.base) (h : ∀ {z w} (f : z ⟶ w), IsPullback (K.map f) (d z) (d w) f.base)
    (A : SectionStack (CoGrothendieck.map x ⋙ K) (fun z => d ((CoGrothendieck.map x).obj z))
      (fun f => h ((CoGrothendieck.map x).map f)) (U := U.toSchPseudofunctor) p)
    (b : ∀ (S : Scheme.{0}) (y : V.toSchPseudofunctor.obj ⟨op S⟩),
      yoneda.obj S ⟶ yoneda.obj (K.obj at(S,fib[q,⟨op S⟩].obj y)))
    (bd : ∀ S y, b S y ≫ yoneda.map (d at(S,fib[q,⟨op S⟩].obj y)) = 𝟙 _)
    (hb : ∀ S y y' (g : fib[q,⟨op S⟩].obj y ⟶ fib[q,⟨op S⟩].obj y'),
      b S y ≫ yoneda.map (K.map ((CoGrothendieck.ι _ S).map g)) = b S y' →
      ∃! f : y ⟶ y', fib[q,⟨op S⟩].map f = g)
    (nb : ∀ S {y y'} (f : y ⟶ y'),
      b S y ≫ yoneda.map (K.map ((CoGrothendieck.ι _ S).map (fib[q,⟨op S⟩].map f))) = b S y')
    (he : ∀ S u, b S (fib[l,⟨op S⟩].obj u) ≫ yoneda.map (K.map ((CoGrothendieck.ι _ S).map
      ((o.hom.as.app ⟨op S⟩).toNatTrans.app u))) = yoneda.map (A.point at(S,u)).1) :
    IsTwoCartesianWithCell q x l p o := by
  have := M.isGroupoid
  have key (S : Scheme.{0}) :
      let t := LocallyDiscrete.mk (op S)
      (∀ u u' (f g : u ⟶ u'), fib[l,t].map f = fib[l,t].map g → fib[p,t].map f = fib[p,t].map g → f = g) ∧
      (∀ u u' (i : fib[l,t].obj u ⟶ fib[l,t].obj u') (j : fib[p,t].obj u ⟶ fib[p,t].obj u'),
        fib[q,t].map i ≫ (o.hom.as.app t).toNatTrans.app u' =
          (o.hom.as.app t).toNatTrans.app u ≫ fib[x,t].map j →
        ∃ f : u ⟶ u', fib[l,t].map f = i ∧ fib[p,t].map f = j) ∧
      (∀ v z (θ : fib[q,t].obj v ⟶ fib[x,t].obj z),
        ∃ (u : U.toSchPseudofunctor.obj t) (f : fib[l,t].obj u ⟶ v) (g : fib[p,t].obj u ⟶ z),
          fib[q,t].map f ≫ θ = (o.hom.as.app t).toNatTrans.app u ≫ fib[x,t].map g) := by
    intro t
    let e : fib[l,t] ⋙ fib[q,t] ≅ fib[p,t] ⋙ fib[x,t] := NatIso.ofComponents
      (fun u => ⟨(o.hom.as.app t).toNatTrans.app u, (o.inv.as.app t).toNatTrans.app u,
        congrArg (fun f => (f.as.app t).toNatTrans.app u) o.hom_inv_id,
        congrArg (fun f => (f.as.app t).toNatTrans.app u) o.inv_hom_id⟩)
      (fun f => (o.hom.as.app t).toNatTrans.naturality f)
    refine bigJFixed_point_square fib[l,t] fib[p,t] fib[q,t] fib[x,t] e
      (CoGrothendieck.ι M.toSchPseudofunctor S ⋙ K ⋙ yoneda) (yoneda.obj S)
      (fun u => yoneda.map (A.point at(S,u)).1) (b S) ?_ (hb S) ?_ (nb S) (he S) ?_
    · intro u u' g hg
      apply A.exists_vertical g
      apply yoneda.map_injective
      erw [yoneda.map_comp, Functor.comp_map, coGrothendieck_map_ι_map]
      exact hg
    · intro u u' f
      have hh := A.point_vertical f
      erw [Functor.comp_map, coGrothendieck_map_ι_map] at hh
      exact (yoneda.map_comp _ _).symm.trans (congrArg yoneda.map hh)
    · intro v z θ
      let j := (CoGrothendieck.ι M.toSchPseudofunctor S).map θ
      let r := yoneda.preimage (b S v) ≫ K.map j
      have hr : r ≫ d at(S,fib[x,t].obj z) = 𝟙 S := by
        unfold r
        erw [Category.assoc, (h j).w]
        change _ ≫ _ ≫ 𝟙 S = _
        erw [Category.comp_id]
        apply yoneda.map_injective
        erw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_id, bd]
      obtain ⟨u,g,hg⟩ := A.exists_point S z ⟨r,hr⟩
      refine ⟨u,g.inv,?_⟩
      have hm := sectionPresheaf_map_comp (CoGrothendieck.map x ⋙ K) (fun z => d ((CoGrothendieck.map x).obj z)) (fun f => h ((CoGrothendieck.map x).map f))
        ((CoGrothendieck.ι Q.toSchPseudofunctor S).map g.hom) (A.point at(S,u))
      erw [hg, CoGrothendieck.ι_map_base, Category.id_comp] at hm
      erw [Functor.comp_map, coGrothendieck_map_ι_map] at hm
      let R := fib[x,t] ⋙ CoGrothendieck.ι M.toSchPseudofunctor S ⋙ K
      have hg' : (A.point at(S,u)).1 ≫ R.map g.inv = r := by
        change r ≫ R.map g.hom = _ at hm
        erw [← hm, Category.assoc, ← R.map_comp, g.hom_inv_id, R.map_id, Category.comp_id]
      exact (yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map hg').trans
        ((yoneda.map_comp _ _).trans (by rw [yoneda.map_preimage]; rfl)))
  apply isTwoCartesianWithCell_iff_points.mpr
  exact ⟨fun ⟨⟨S⟩⟩ => (key S).1, fun ⟨⟨S⟩⟩ => (key S).2.1, fun ⟨⟨S⟩⟩ => (key S).2.2⟩
end HodgeAtoms.Stack
