module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.matching_open
import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
set_option quotPrecheck false
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x

/-- **A natural section is determined by its values at the ends of arrows.** Let `ν` be a map to a stack of sections
over `g`. If a section over the object `o` is the section of `ν`, then so is its restriction along an arrow to `o`. -/
theorem SectionStack.point_eq_of_arrow {Q M U : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} {g : Q ⟶ M}
    {π : U ⟶ M} {ν : Q ⟶ U} (c : g ≅ ν ≫ π) {K : CoGrothendieck M ⥤ Scheme.{u}} {b : ∀ z, K.obj z ⟶ z.base}
    {h : ∀ {z w} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base} (A : SectionStack K b h π)
    {T W : Scheme.{u}} {z : Q.obj ⟨op T⟩} {o : Q.obj ⟨op W⟩} (a : at(T,z) ⟶ at(W,o))
    (s : T ⟶ K.obj at(T,val(g,T,z))) (t : W ⟶ K.obj at(W,val(g,W,o))) (hs : s ≫ b at(T,val(g,T,z)) = 𝟙 T)
    (hst : s ≫ K.map ((CoGrothendieck.map g).map a) = a.base ≫ t)
    (ht : t ≫ K.map ((CoGrothendieck.ι M W).map cell(c.hom,W,o)) = (A.point at(W,val(ν,W,o))).1) :
    s ≫ K.map ((CoGrothendieck.ι M T).map cell(c.hom,T,z)) = (A.point at(T,val(ν,T,z))).1 := by
  let f := (CoGrothendieck.map ν).map a
  let f' := (CoGrothendieck.map π).map f
  have n : (CoGrothendieck.map g).map a ≫ (CoGrothendieck.ι M W).map cell(c.hom,W,o) =
      (CoGrothendieck.ι M T).map cell(c.hom,T,z) ≫ f' := by
    have n := (coGrothendieckMapIso c).hom.naturality a
    rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieck_map_comp_map] at n
    exact n
  refine (h f').hom_ext ?_ ?_
  · have p := sectionPresheaf_map_comp K b h f' (A.point at(W,val(ν,W,o)))
    have e := congrArg Subtype.val (A.natural f)
    refine Eq.trans ?_ ((congrArg (· ≫ K.map f') e.symm).trans p).symm
    rw [Category.assoc, ← K.map_comp, ← n, K.map_comp, ← Category.assoc, hst, Category.assoc, ht]
    rfl
  · have w := (h ((CoGrothendieck.ι M T).map cell(c.hom,T,z))).w
    refine (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) w).trans ?_)
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hs)).trans ?_
    exact (Category.id_comp _).trans (A.point at(T,val(ν,T,z))).2.symm

end HodgeAtoms.Stack
