module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import StacksFrontier.AlgebraicGeometry.Stacks.SchemeStack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api

/-!
# The restriction of a scheme stack is the scheme fibred category of the site

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic` (Stacks Project,
Criteria for Algebraic Stacks, Theorem Tag 06DC (bootstrap)): the category fibred in groupoids
over a big fppf site attached to the stack of a scheme `G` over `S` is equivalent over the site
to the library's scheme fibred category of the site object of `G`, hence (by the library) is
representable by an algebraic space.
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The restriction to a big fppf site `B` of the stack of a scheme `G` over `S` (in the project
sense, `schemeOverStack G`) is equivalent over `BigFppfOver B S hS` to the library scheme fibred
category of the corresponding object of the site. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_scheme_source_equivalence"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_schemeSourceEquivalence
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {G : Over S} (hG : B.Contains G.left) :
    Nonempty (Stacks.StacksRepresentableCFG.EquivalenceOver
      (StacksBridge.toCatFiberedInGroupoids B S hS (schemeOverStack G)).val.p
      (Stacks.AlgebraicGeometry.Stack.schemeFibredCategory B S hS
        (Stacks.AlgebraicGeometry.siteObject B S hS hG G.hom)).val.p) := by
  classical
  -- The structure map of a fibre object of the scheme stack is postcomposition with `G ⟶ S`.
  have hstr : ∀ (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
      (x : ((Stacks.CategoryTheory.Pseudofunctor.restrict (schemeOverStack G).X.toSchPseudofunctor)
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)).obj (.mk (op U))),
      (schemeOverStack G).str x = x.down.as ≫ G.hom := by
    intro U x
    show (StackOver.ofAlgSpace (Over.mk
      (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.map G.hom))).str x =
      x.down.as ≫ G.hom
    rw [StackOver.ofAlgSpace_str]
    simp [pt, Pseudofunctor.ofPresheaf.objEquiv]
  have hpt_obj : ∀ (a : StacksBridge.ToBigFppfObj B S hS (schemeOverStack G)),
      a.fiber.down.as ≫ G.hom = a.base.hom.hom :=
    fun a => (hstr a.base a.fiber).symm.trans a.str_eq
  -- A morphism in the total category identifies the points of its endpoints: the fibre
  -- morphisms lie in a discrete category.
  have hpt_map : ∀ {a b : StacksBridge.ToBigFppfObj B S hS (schemeOverStack G)}
      (φ : a ⟶ b), a.fiber.down.as = φ.base.left.hom ≫ b.fiber.down.as :=
    fun φ => Discrete.eq_of_hom φ.fiber
  -- The comparison functor to the slice over the site object of `G`.
  let K : StacksBridge.ToBigFppfObj B S hS (schemeOverStack G) ⥤
      Over (Stacks.AlgebraicGeometry.siteObject B S hS hG G.hom) :=
    { obj := fun a => Over.mk (Over.homMk (ObjectProperty.homMk a.fiber.down.as)
        (congrArg ObjectProperty.homMk (hpt_obj a)))
      map := fun {a b} φ => Over.homMk φ.base (by
        apply Over.OverMorphism.ext
        exact congrArg ObjectProperty.homMk (hpt_map φ).symm)
      map_id := fun a => Over.OverMorphism.ext rfl
      map_comp := fun {a b c} φ ψ => Over.OverMorphism.ext rfl }
  have hKproj : K ⋙ Over.forget (Stacks.AlgebraicGeometry.siteObject B S hS hG G.hom) =
      StacksBridge.toBigFppfProj B S hS (schemeOverStack G) := by
    rw [StacksBridge.toBigFppfProj_def]
    exact rfl
  have hFaithful : K.Faithful := ⟨fun {a b} φ ψ h => by
    have hbase : φ.base = ψ.base := congrArg (fun θ => θ.left) h
    refine StacksBridge.ToBigFppfHom.ext hbase ?_
    have : CategoryTheory.IsDiscrete ↑(((Stacks.CategoryTheory.Pseudofunctor.restrict (schemeOverStack G).X.toSchPseudofunctor)
        (Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS)).obj (.mk (op a.base))) :=
      inferInstanceAs (CategoryTheory.IsDiscrete ↑((Pseudofunctor.ofPresheaf
        (yoneda.obj G.left)).obj (.mk (op ((Stacks.AlgebraicGeometry.BigFppfOver.toScheme B S hS).obj a.base)))))
    exact Subsingleton.elim _ _⟩
  have hFull : K.Full := ⟨fun {a b} ψ => by
    have hpt : a.fiber.down.as = ψ.left.left.hom ≫ b.fiber.down.as :=
      (congrArg (fun θ => θ.left.hom) ψ.w).symm
    refine ⟨⟨ψ.left, eqToHom (ULift.ext (Discrete.ext hpt))⟩, ?_⟩
    exact Over.OverMorphism.ext rfl⟩
  have hEssSurj : K.EssSurj := ⟨fun Y => by
    have htri : Y.hom.left.hom ≫ G.hom = Y.left.hom.hom :=
      congrArg (fun θ => θ.hom) (Over.w Y.hom)
    let aY : StacksBridge.ToBigFppfObj B S hS (schemeOverStack G) :=
      ⟨⟨Y.left, ⟨⟨Y.hom.left.hom⟩⟩⟩, (hstr Y.left ⟨⟨Y.hom.left.hom⟩⟩).trans htri⟩
    refine ⟨aY, ⟨eqToIso ?_⟩⟩
    exact congrArg Over.mk (Over.OverMorphism.ext rfl)⟩
  rw [StacksBridge.toCatFiberedInGroupoids_val]
  refine Stacks.StacksRepresentableCFG.nonempty_equivalenceOver_of_isEquivalence ?_ ?_ K ?_
    ⟨hFaithful, hFull, hEssSurj⟩
  · exact StacksBridge.toBigFppfProj_isFiberedInGroupoids B S hS _
  · exact Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.over_forget _
  · exact hKproj

end HodgeAtoms.Stack
