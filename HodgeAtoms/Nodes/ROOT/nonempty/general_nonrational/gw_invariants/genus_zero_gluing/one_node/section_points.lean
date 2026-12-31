module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_sections

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

variable {Q : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (K : CoGrothendieck Q ⥤ Scheme.{u})
  (b : ∀ z, K.obj z ⟶ z.base)
  (h : ∀ {z w : CoGrothendieck Q} (f : z ⟶ w), IsPullback (K.map f) (b z) (b w) f.base)

/-- The stack `U` over `Q` is the stack of sections of the family of schemes `K` over `Q`: an object
of `U` over an object `q` of `Q` is a section of the member of `K` at `q`. It is given by a section
for each object of `U`, natural for all arrows, such that arrows of `U` over an arrow of `Q` are the
ones that match the sections, and every section comes from an object of `U`. -/
structure SectionStack {U : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (π : U ⟶ Q) where
  /-- The section attached to an object of `U`. -/
  point : ∀ w : CoGrothendieck U, (sectionPresheaf K b h).obj (op ((CoGrothendieck.map π).obj w))
  natural : ∀ {w w' : CoGrothendieck U} (f : w ⟶ w'),
    (sectionPresheaf K b h).map ((CoGrothendieck.map π).map f).op (point w') = point w
  lift : ∀ (T : Scheme.{u}) (u u' : U.obj ⟨op T⟩)
    (θ : (π.app ⟨op T⟩).toFunctor.obj u ⟶ (π.app ⟨op T⟩).toFunctor.obj u'),
    (sectionPresheaf K b h).map ((CoGrothendieck.ι Q T).map θ).op (point (CoGrothendieck.mk T u')) =
      point (CoGrothendieck.mk T u) → ∃! e : u ⟶ u', (π.app ⟨op T⟩).toFunctor.map e = θ
  exists_point : ∀ (T : Scheme.{u}) (m : Q.obj ⟨op T⟩)
    (σ : (sectionPresheaf K b h).obj (op (CoGrothendieck.mk T m))),
    ∃ (u : U.obj ⟨op T⟩) (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj u),
      (sectionPresheaf K b h).map ((CoGrothendieck.ι Q T).map θ.hom).op
        (point (CoGrothendieck.mk T u)) = σ

/-- A family of points of the members of a family of schemes, natural for all arrows, with
unique lifting of arrows and existence of points, makes a stack the stack of sections. -/
theorem exists_sectionStack_of_points {U : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (π : U ⟶ Q)
    (a : ∀ w : CoGrothendieck U, w.base ⟶ K.obj ((CoGrothendieck.map π).obj w))
    (h₁ : ∀ w, a w ≫ b ((CoGrothendieck.map π).obj w) = 𝟙 _)
    (h₂ : ∀ {w w' : CoGrothendieck U} (f : w ⟶ w'),
      a w ≫ K.map ((CoGrothendieck.map π).map f) = f.base ≫ a w')
    (h₃ : ∀ (T : Scheme.{u}) (u u' : U.obj ⟨op T⟩)
      (θ : (π.app ⟨op T⟩).toFunctor.obj u ⟶ (π.app ⟨op T⟩).toFunctor.obj u'),
      a (CoGrothendieck.mk T u) ≫ K.map ((CoGrothendieck.ι Q T).map θ) = a (CoGrothendieck.mk T u') →
      ∃! e : u ⟶ u', (π.app ⟨op T⟩).toFunctor.map e = θ)
    (h₄ : ∀ (T : Scheme.{u}) (m : Q.obj ⟨op T⟩) (s : T ⟶ K.obj (CoGrothendieck.mk T m)),
      s ≫ b (CoGrothendieck.mk T m) = 𝟙 T →
      ∃ (u : U.obj ⟨op T⟩) (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj u),
        s ≫ K.map ((CoGrothendieck.ι Q T).map θ.hom) = a (CoGrothendieck.mk T u)) :
    ∃ A : SectionStack K b h π, ∀ w, (A.point w).1 = a w := by
  refine ⟨⟨fun w => ⟨a w, h₁ w⟩, fun f => sectionPresheaf_map_eq K b h _ _ _ (h₂ f),
    fun T u u' θ e => h₃ T u u' θ ?_, fun T m σ => ?_⟩, fun w => rfl⟩
  · have e' := sectionPresheaf_map_comp K b h ((CoGrothendieck.ι Q T).map θ)
      ⟨a (CoGrothendieck.mk T u'), h₁ (CoGrothendieck.mk T u')⟩
    exact ((congrArg (fun t => t.1 ≫ K.map ((CoGrothendieck.ι Q T).map θ)) e).symm.trans
      e').trans (Category.id_comp _)
  · obtain ⟨u, θ, e⟩ := h₄ T m σ.1 σ.2
    exact ⟨u, θ, sectionPresheaf_map_eq K b h _ _ _ (e.trans (Category.id_comp _).symm)⟩

end HodgeAtoms.Stack
