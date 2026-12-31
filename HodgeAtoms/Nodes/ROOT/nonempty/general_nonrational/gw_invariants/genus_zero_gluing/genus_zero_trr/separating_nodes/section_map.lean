module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_maps

/-! # The map to a stack of sections given by a natural section -/

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x

/-- **The map of a natural section.** Let `g` be a map to the base of a stack of sections, with a section at every object
of its source that is compatible with all arrows. Then `g` lifts to the stack of sections, by a map whose section at
every object is the given one. -/
theorem SectionStack.exists_map_of_sections {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {K : CoGrothendieck Q ⥤ Scheme.{u}} {b : ∀ z, K.obj z ⟶ z.base}
    {h : ∀ {z w : CoGrothendieck Q} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base}
    {U F : StackInGroupoids.{u}} {π : U.toSchPseudofunctor ⟶ Q} (A : SectionStack K b h π)
    (g : F.toSchPseudofunctor ⟶ Q)
    (s : ∀ z : CoGrothendieck F.toSchPseudofunctor, z.base ⟶ K.obj ((CoGrothendieck.map g).obj z))
    (hs : ∀ z, s z ≫ b ((CoGrothendieck.map g).obj z) = 𝟙 _)
    (nat : ∀ {z w : CoGrothendieck F.toSchPseudofunctor} (f : z ⟶ w),
      s z ≫ K.map ((CoGrothendieck.map g).map f) = f.base ≫ s w) :
    ∃ (ν : F.toSchPseudofunctor ⟶ U.toSchPseudofunctor) (c : g ≅ ν ≫ π),
      ∀ (T : Scheme.{u}) (z : F.toSchPseudofunctor.obj ⟨op T⟩),
        s at(T,z) ≫ K.map ((CoGrothendieck.ι Q T).map cell(c.hom,T,z)) = (A.point at(T,val(ν,T,z))).1 := by
  obtain ⟨ν, η, h'⟩ := A.exists_map g (fun z => ⟨s z, hs z⟩) (fun f => sectionPresheaf_map_eq _ _ _ _ _ _ (nat f))
  refine ⟨ν, η.symm, fun T z => ?_⟩
  let I := CoGrothendieck.ι Q T
  have a : (A.point at(T,val(ν,T,z))).1 ≫ K.map (I.map cell(η.hom,T,z)) = s at(T,z) :=
    (congrArg (· ≫ K.map (I.map cell(η.hom,T,z))) (congrArg Subtype.val (h' T z)).symm).trans
      ((sectionPresheaf_map_comp _ _ _ (I.map cell(η.hom,T,z)) _).trans (Category.id_comp _))
  have b₁ : cell(η.hom,T,z) ≫ cell(η.inv,T,z) = 𝟙 _ := congrArg (fun m => cell(m,T,z)) η.hom_inv_id
  have b₂ : K.map (I.map cell(η.hom,T,z)) ≫ K.map (I.map cell(η.inv,T,z)) = 𝟙 _ :=
    (K.map_comp _ _).symm.trans ((congrArg K.map ((I.map_comp _ _).symm.trans
      ((congrArg I.map b₁).trans (I.map_id _)))).trans (K.map_id _))
  exact (congrArg (· ≫ _) a.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) b₂).trans (Category.comp_id _)))

end HodgeAtoms.Stack
