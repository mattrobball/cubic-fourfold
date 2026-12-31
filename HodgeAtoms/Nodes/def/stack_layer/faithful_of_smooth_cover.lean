module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import TauCeti.CategoryTheory.Sites.Descent.LocallyEssSurj
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.«def».stack_layer.faithful_of_local_cover

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)

/-- Two points of a scheme stack over `V` with the same morphism to the scheme are isomorphic. -/
theorem nonempty_schemeStack_iso_of_down_as_eq {Q : Scheme.{0}} (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (a b : (schemeStack Q).toSchPseudofunctor.obj V) (h : a.down.as = b.down.as) :
    Nonempty (a ≅ b) :=
  ⟨eqToIso (ULift.ext (Discrete.ext h))⟩

/-- Let `N` be a stack with a map `f` to a scheme `Q` and let `g : U ⟶ Q` be smooth and surjective.
Every point of `N` lifts to `N ×_Q U` locally for the fppf topology. -/
theorem fst_schemeStackMap_isLocallyEssSurj {N : StackInGroupoids.{0}} {U Q : Scheme.{0}}
    (g : U ⟶ Q) [Smooth g] [Surjective g] (f : StackInGroupoids.Hom N (schemeStack Q)) :
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f (schemeStackMap g)).IsLocallyEssSurj
      Scheme.fppfTopology where
  exists_covering_lift {T} x := by
    let t : T ⟶ Q := (fib[f,⟨op T⟩].obj x).down.as
    refine ⟨Sieve.generate (Presieve.singleton (pullback.fst t g)),
      Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage _), ?_⟩
    rintro V _ ⟨W, l, _, ⟨⟩, rfl⟩
    let u : (schemeStack U).toSchPseudofunctor.obj ⟨op V⟩ := ⟨⟨l ≫ pullback.snd t g⟩⟩
    have hu : (fib[schemeStackMap g,⟨op V⟩].obj u).down.as = (l ≫ pullback.snd t g) ≫ g :=
      schemeStackMap_point_down_as g ⟨op V⟩ u
    obtain ⟨e⟩ := nonempty_schemeStack_iso_of_down_as_eq ⟨op V⟩
      (((schemeStack Q).toSchPseudofunctor.map (l ≫ pullback.fst t g).op.toLoc).toFunctor.obj
        (fib[f,⟨op T⟩].obj x)) (fib[schemeStackMap g,⟨op V⟩].obj u) (by
        rw [hu, Category.assoc, ← pullback.condition, ← Category.assoc]
        rfl)
    exact ⟨{ fst := (N.toSchPseudofunctor.map (l ≫ pullback.fst t g).op.toLoc).toFunctor.obj x
             snd := u
             iso := (Cat.Hom.toNatIso (f.naturality (l ≫ pullback.fst t g).op.toLoc)).app x ≪≫ e },
      ⟨Iso.refl _⟩⟩

/-- Every endomorphism of the image in `N` of a point of `N ×_Q U` comes from an endomorphism of the
point. -/
theorem fst_schemeStackMap_exists_map_eq {N : StackInGroupoids.{0}} {U Q : Scheme.{0}}
    (g : U ⟶ Q) (f : StackInGroupoids.Hom N (schemeStack Q)) (T : Scheme.{0})
    (c : (TauCeti.Stack.twoFiberProduct.{1, 0} f (schemeStackMap g)).obj ⟨op T⟩)
    (α : fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} f (schemeStackMap g)),⟨op T⟩].obj c ⟶
      fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} f (schemeStackMap g)),⟨op T⟩].obj c) :
    ∃ β : c ⟶ c,
      fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} f (schemeStackMap g)),⟨op T⟩].map β = α := by
  have sub : ∀ (a b : (schemeStack Q).toSchPseudofunctor.obj ⟨op T⟩) (u v : a ⟶ b), u = v :=
    fun a b u v => Discrete.hom_eq (X := a.down) (Y := b.down)
  exact ⟨{ fst := α, snd := 𝟙 c.snd, w := sub _ _ _ _ }, rfl⟩

/-- Let `N` be a stack with a map `f` to a scheme `Q` and let `g : U ⟶ Q` be smooth and surjective. A
map `Φ` out of `N` is faithful on fibres if its composite with the projection
`N ×_Q U ⟶ N` is. -/
theorem faithful_of_smooth_cover {N : StackInGroupoids.{0}} {U Q : Scheme.{0}} (g : U ⟶ Q) [Smooth g]
    [Surjective g] (f : StackInGroupoids.Hom N (schemeStack Q)) {E : SchPseudofunctor.{0}}
    (Φ : N.toSchPseudofunctor ⟶ E)
    (h : ∀ T : Scheme.{0}, (fib[(TauCeti.Stack.twoFiberProduct.fst.{1, 0} f (schemeStackMap g)),⟨op T⟩] ⋙
      fib[Φ,⟨op T⟩]).Faithful) (T : Scheme.{0}) : fib[Φ,⟨op T⟩].Faithful := by
  have := fst_schemeStackMap_isLocallyEssSurj g f
  exact faithful_of_locallyEssSurj Scheme.fppfTopology N.isGroupoid
    (TauCeti.Stack.twoFiberProduct.fst.{1, 0} f (schemeStackMap g)) Φ
    (fst_schemeStackMap_exists_map_eq g f) h T

end HodgeAtoms.Stack
