module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The composite `W ⟶ W0 ⟶ X` is stabilizer-preserving: `ι` is fully faithful on fibres,
so it induces a bijection on automorphisms, and the locus property applies to the image of
every object of `W`, whose lifts to `U0` all factor through `o`. -/
@[blueprint "finite_inertia_slice_open_stabilizer"]
theorem finiteInertia_sliceOpenStabilizer (X W0 : StackInGroupoids.{u})
    (f0 : StackInGroupoids.Hom W0 X)
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (U : Scheme.{u}) (o : U ⟶ U0)
    (hlocus : ∀ (T : Scheme.{u}) (y : W0.toSchPseudofunctor.obj ⟨op T⟩),
      (∀ (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
        Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
            ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
        ∃ w : S ⟶ U, w ≫ o = u) →
      Function.Bijective
        (fun (α : y ⟶ y) => (f0.app ⟨op T⟩).toFunctor.map α))
    (W : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W W0)
    (hfac : ∀ (T : Scheme.{u}) (y : W.toSchPseudofunctor.obj ⟨op T⟩)
      (S : Scheme.{u}) (g : S ⟶ T) (u : S ⟶ U0),
      Nonempty (((W0.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          ((ι.app ⟨op T⟩).toFunctor.obj y)) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
          ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S)))) →
      ∃ w : S ⟶ U, w ≫ o = u)
    (hff : ∀ T : Scheme.{u}, Nonempty (((ι.app ⟨op T⟩).toFunctor).FullyFaithful)) :
    IsStabilizerPreserving (ι.vcomp f0) := by
  rw [isStabilizerPreserving_iff]
  intro T y
  obtain ⟨hffT⟩ := hff T
  have hιbij : Function.Bijective
      (fun (α : y ⟶ y) => (ι.app ⟨op T⟩).toFunctor.map α) :=
    hffT.map_bijective y y
  exact (hlocus T ((ι.app ⟨op T⟩).toFunctor.obj y) (hfac T y)).comp hιbij

end HodgeAtoms.Stack
