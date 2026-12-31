module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.section_square

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The object `x` over the scheme `T`, in the total category. -/
local notation "at(" T "," x ")" => CoGrothendieck.mk T x

/-- In a stack of sections, two objects with the same section are isomorphic. -/
theorem SectionStack.nonempty_iso_of_point_eq {Q U : StackInGroupoids.{u}}
    {K : CoGrothendieck Q.toSchPseudofunctor ⥤ Scheme.{u}} {b : ∀ z, K.obj z ⟶ z.base}
    {h : ∀ {z w} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base}
    {π : U.toSchPseudofunctor ⟶ Q.toSchPseudofunctor} (A : SectionStack K b h π) (T : Scheme.{u})
    (m : Q.toSchPseudofunctor.obj ⟨op T⟩) (s : T ⟶ K.obj at(T,m)) (u z : U.toSchPseudofunctor.obj ⟨op T⟩)
    (α : m ≅ (π.app ⟨op T⟩).toFunctor.obj u)
    (hα : s ≫ K.map ((CoGrothendieck.ι _ T).map α.hom) = (A.point at(T,u)).1)
    (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj z)
    (hθ : s ≫ K.map ((CoGrothendieck.ι _ T).map θ.hom) = (A.point at(T,z)).1) : Nonempty (z ≅ u) := by
  have comp {x y w : Q.toSchPseudofunctor.obj ⟨op T⟩} (f : x ⟶ y) (g : y ⟶ w) :
      K.map ((CoGrothendieck.ι _ T).map (f ≫ g)) =
        K.map ((CoGrothendieck.ι _ T).map f) ≫ K.map ((CoGrothendieck.ι _ T).map g) := by
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  have := U.isGroupoid T
  obtain ⟨e, -, -⟩ := A.lift T z u (θ.inv ≫ α.hom) (by
    refine sectionPresheaf_map_eq K b h _ _ _ ?_
    refine Eq.trans ?_ (Category.id_comp _).symm
    refine (congrArg (· ≫ _) hθ.symm).trans (((Category.assoc _ _ _).trans
      (congrArg (s ≫ ·) ((comp _ _).symm.trans ?_))).trans hα)
    rw [Iso.hom_inv_id_assoc])
  exact ⟨asIso e⟩

end HodgeAtoms.Stack
