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
set_option quotPrecheck false in
/-- The value of a map of stacks at an object over `T`. -/
local notation "val(" f "," T "," x ")" =>
  (Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op T⟩)).obj x
set_option quotPrecheck false in
/-- The value of an arrow between maps of stacks at an object over `T`. -/
local notation "cell(" c "," T "," x ")" =>
  (Cat.Hom₂.toNatTrans (Pseudofunctor.StrongTrans.Modification.app (Pseudofunctor.StrongTrans.Hom.as c) ⟨op T⟩)).app x

/-- The map of total categories of a map of stacks keeps the test scheme. -/
theorem coGrothendieckMap_obj_base {M₁ M₂ : StackInGroupoids.{u}}
    (g : M₁.toSchPseudofunctor ⟶ M₂.toSchPseudofunctor) (z : CoGrothendieck M₁.toSchPseudofunctor) :
    ((CoGrothendieck.map g).obj z).base = z.base := rfl

/-- **The Cartesian square of curves for a family of isomorphisms of curves.** Isomorphisms between the curves over the
objects of `M₁` and the curves over their images, natural and compatible with bases and marks, give a Cartesian square of
the stacks of points of the curves, which keeps points and marks. -/
theorem exists_cartesian_of_curve_maps {M₁ M₂ U₁ U₂ : StackInGroupoids.{u}} {ι : Type*}
    (g : M₁.toSchPseudofunctor ⟶ M₂.toSchPseudofunctor) (π₁ : U₁.toSchPseudofunctor ⟶ M₁.toSchPseudofunctor)
    (π₂ : U₂.toSchPseudofunctor ⟶ M₂.toSchPseudofunctor)
    (K₁ : CoGrothendieck M₁.toSchPseudofunctor ⥤ Scheme.{u}) (b₁ : ∀ z, K₁.obj z ⟶ z.base)
    (h₁ : ∀ {z w} (f : z ⟶ w), IsPullback (K₁.map f) (b₁ z) (b₁ w) f.base)
    (K₂ : CoGrothendieck M₂.toSchPseudofunctor ⥤ Scheme.{u}) (b₂ : ∀ z, K₂.obj z ⟶ z.base)
    (h₂ : ∀ {z w} (f : z ⟶ w), IsPullback (K₂.map f) (b₂ z) (b₂ w) f.base)
    (A₁ : SectionStack K₁ b₁ h₁ π₁) (A₂ : SectionStack K₂ b₂ h₂ π₂)
    (l : ∀ z, K₁.obj z ⟶ K₂.obj ((CoGrothendieck.map g).obj z)) (iso : ∀ z, IsIso (l z))
    (nat : ∀ z w (f : z ⟶ w), K₁.map f ≫ l w = l z ≫ K₂.map ((CoGrothendieck.map g).map f))
    (hl : ∀ z, l z ≫ b₂ ((CoGrothendieck.map g).obj z) = b₁ z ≫ eqToHom (coGrothendieckMap_obj_base g z).symm)
    (σ₁ : ι → (M₁.toSchPseudofunctor ⟶ U₁.toSchPseudofunctor)) (σ₂ : ι → (M₂.toSchPseudofunctor ⟶ U₂.toSchPseudofunctor))
    (r₁ : ∀ i, Nonempty (σ₁ i ≫ π₁ ≅ 𝟙 _)) (r₂ : ∀ i, Nonempty (σ₂ i ≫ π₂ ≅ 𝟙 _))
    (k₁ : ι → ∀ z, z.base ⟶ K₁.obj z) (k₂ : ι → ∀ z, z.base ⟶ K₂.obj z)
    (e₁ : ∀ i (T : Scheme.{u}) (m : M₁.toSchPseudofunctor.obj ⟨op T⟩) (θ : m ≅ val(π₁,T,val((σ₁ i),T,m))),
      k₁ i at(T,m) ≫ K₁.map ((CoGrothendieck.ι _ T).map θ.hom) = (A₁.point at(T,val((σ₁ i),T,m))).1)
    (e₂ : ∀ i (T : Scheme.{u}) (m : M₂.toSchPseudofunctor.obj ⟨op T⟩) (θ : m ≅ val(π₂,T,val((σ₂ i),T,m))),
      k₂ i at(T,m) ≫ K₂.map ((CoGrothendieck.ι _ T).map θ.hom) = (A₂.point at(T,val((σ₂ i),T,m))).1)
    (hk : ∀ i z, k₁ i z ≫ l z =
      eqToHom (coGrothendieckMap_obj_base g z).symm ≫ k₂ i ((CoGrothendieck.map g).obj z)) :
    ∃ (b : U₁.toSchPseudofunctor ⟶ U₂.toSchPseudofunctor) (c : b ≫ π₂ ≅ π₁ ≫ g),
      IsTwoCartesian b π₁ π₂ g ∧
      (∀ (T : Scheme.{u}) (x : U₁.toSchPseudofunctor.obj ⟨op T⟩),
        (A₁.point at(T,x)).1 ≫ l at(T,val(π₁,T,x)) ≫
          K₂.map ((CoGrothendieck.ι M₂.toSchPseudofunctor T).map cell(c.inv,T,x)) = (A₂.point at(T,val(b,T,x))).1) ∧
      ∀ i, Nonempty (σ₁ i ≫ b ≅ g ≫ σ₂ i) := by
  let Λ : K₁ ⟶ CoGrothendieck.map g ⋙ K₂ := { app := l, naturality := fun z w f => nat z w f }
  obtain ⟨b, c, cart, hp⟩ := exists_cartesian_of_section_stacks g π₁ π₂ K₁ b₁ h₁ K₂ b₂ h₂ A₁ A₂ Λ iso
    (fun z => (hl z).trans (Category.comp_id _))
  exact ⟨b, c, cart, hp, fun i => (r₁ i).elim fun s₁ => (r₂ i).elim fun s₂ =>
    nonempty_iso_of_section_marks g π₁ π₂ K₁ b₁ h₁ K₂ b₂ h₂ A₁ A₂ Λ b c hp (σ₁ i) (σ₂ i) s₁ s₂ (k₁ i) (k₂ i) (e₁ i) (e₂ i)
      (fun T m => (hk i at(T,m)).trans (Category.id_comp _))⟩

/-- A property of the values of a composite functor, written with the values of the two functors. -/
theorem of_functor_comp_values {C D E : Type*} [Category C] [Category D] [Category E] (F : C ⥤ D) (G : D ⥤ E)
    (Q : ∀ R : C → E, (∀ z w, (z ⟶ w) → (R z ⟶ R w)) → Prop)
    (h : Q (fun z => (F ⋙ G).obj z) (fun _ _ f => (F ⋙ G).map f)) :
    Q (fun z => G.obj (F.obj z)) (fun _ _ f => G.map (F.map f)) := h

end HodgeAtoms.Stack
