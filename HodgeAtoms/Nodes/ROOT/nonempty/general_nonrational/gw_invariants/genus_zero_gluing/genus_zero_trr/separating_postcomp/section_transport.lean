module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_postcomp.section_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso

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

/-- Natural maps of curves carry a point of the curve at an object, transported along an isomorphism, to the transported
image of the point. -/
theorem transport_point_of_curve_maps {M₁ M₂ : StackInGroupoids.{u}}
    (g : M₁.toSchPseudofunctor ⟶ M₂.toSchPseudofunctor)
    (K₁ : CoGrothendieck M₁.toSchPseudofunctor ⥤ Scheme.{u}) (K₂ : CoGrothendieck M₂.toSchPseudofunctor ⥤ Scheme.{u})
    (l : ∀ z, K₁.obj z ⟶ K₂.obj ((CoGrothendieck.map g).obj z))
    (nat : ∀ z w (f : z ⟶ w), K₁.map f ≫ l w = l z ≫ K₂.map ((CoGrothendieck.map g).map f)) (T : Scheme.{u})
    {m n : M₁.toSchPseudofunctor.obj ⟨op T⟩} {k : M₂.toSchPseudofunctor.obj ⟨op T⟩} (θ : m ≅ n) (c : val(g,T,n) ≅ k)
    (s : T ⟶ K₁.obj at(T,m)) (p : T ⟶ K₁.obj at(T,n)) (q : T ⟶ K₂.obj at(T,k))
    (hs : s ≫ K₁.map ((CoGrothendieck.ι _ T).map θ.hom) = p)
    (hp : p ≫ l at(T,n) ≫ K₂.map ((CoGrothendieck.ι _ T).map c.hom) = q) :
    s ≫ (show K₁.obj at(T,m) ⟶ K₂.obj at(T,val(g,T,m)) from l at(T,m)) ≫
      K₂.map ((CoGrothendieck.ι _ T).map ((g.app ⟨op T⟩).toFunctor.mapIso θ ≪≫ c).hom) = q := by
  have hn := nat _ _ ((CoGrothendieck.ι _ T).map θ.hom)
  rw [coGrothendieck_map_ι_map] at hn
  have e : K₂.map ((CoGrothendieck.ι _ T).map ((g.app ⟨op T⟩).toFunctor.mapIso θ ≪≫ c).hom) =
      K₂.map ((CoGrothendieck.ι _ T).map ((g.app ⟨op T⟩).toFunctor.map θ.hom)) ≫
        K₂.map ((CoGrothendieck.ι _ T).map c.hom) := by
    rw [Iso.trans_hom, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
    rfl
  have chain {t a a' b b' d : Scheme.{u}} (s : t ⟶ a) (k₁ : a ⟶ a') (l' : a' ⟶ b') (l₀ : a ⟶ b)
      (k₂ : b ⟶ b') (r : b' ⟶ d) (h : k₁ ≫ l' = l₀ ≫ k₂) : s ≫ l₀ ≫ k₂ ≫ r = (s ≫ k₁) ≫ l' ≫ r := by
    rw [Category.assoc, reassoc_of% h]
  exact (congrArg (fun t => s ≫ l at(T,m) ≫ t) e).trans ((chain _ _ _ _ _ _ hn).trans
    ((congrArg (· ≫ l at(T,n) ≫ _) hs).trans hp))

/-- A map of stacks over a map `g` of stacks over a base scheme is a map over this base scheme. -/
theorem exists_stackOver_hom_of_cell {S : Scheme.{u}} {M N : StackOver S} {U₁ U₂ : StackInGroupoids.{u}}
    (g : StackOver.Hom M N) (π₁ : StackInGroupoids.Hom U₁ M.X) (π₂ : StackInGroupoids.Hom U₂ N.X)
    (b : U₁.toSchPseudofunctor ⟶ U₂.toSchPseudofunctor)
    (c : b ≫ (show U₂.toSchPseudofunctor ⟶ N.X.toSchPseudofunctor from π₂) ≅
      (show U₁.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor from π₁) ≫ g.left) :
    ∃ b' : StackOver.Hom (⟨U₁, π₁.vcomp M.toBase⟩ : StackOver S) (⟨U₂, π₂.vcomp N.toBase⟩ : StackOver S), b'.left = b := by
  let t₁ : M.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor := M.toBase
  let t₂ : N.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor := N.toBase
  let p₁ : U₁.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := π₁
  let p₂ : U₂.toSchPseudofunctor ⟶ N.X.toSchPseudofunctor := π₂
  let gl : M.X.toSchPseudofunctor ⟶ N.X.toSchPseudofunctor := g.left
  have hw : gl ≫ t₂ = t₁ := Over.w g
  let i : b ≫ (p₂ ≫ t₂) ≅ p₁ ≫ t₁ := (α_ b p₂ t₂).symm ≪≫ whiskerRightIso c t₂ ≪≫ α_ p₁ gl t₂ ≪≫
    whiskerLeftIso p₁ (eqToIso hw)
  have h : b ≫ (p₂ ≫ t₂) = p₁ ≫ t₁ := hom_schemeStack_eq_of_iso i
  exact ⟨Over.homMk b h, rfl⟩

end HodgeAtoms.Stack
