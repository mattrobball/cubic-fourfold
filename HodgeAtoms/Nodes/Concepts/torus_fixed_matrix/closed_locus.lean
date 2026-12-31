module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.has_loop_matrices
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import Mathlib.CategoryTheory.EssentialImage
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.closed_of_descent
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.descend_restrict
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.fixed_restrict

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj Obj

universe u

namespace HodgeAtoms

/-- The locus where an object with loop matrices is a homotopy fixed object is a closed
subscheme of the affine base. -/
theorem torusFixed_closedLocus {K : Type u} [Field K]
    {T : Grp (Over (Spec (CommRingCat.of K)))} {X : FppfSliceStack (Spec (CommRingCat.of K))}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (D : TorusFixedDiagram X A) (i : TorusReparametrizations T)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    {A₀ : Type u} [CommRing A₀] (b : Spec (CommRingCat.of A₀) ⟶ Spec (CommRingCat.of K))
    (x : X.val.obj ⟨op (Over.mk b)⟩) (hx : HasLoopMatrices X A b x) :
    ∃ I : Ideal A₀, ∀ (V : Scheme.{u}) (a : V ⟶ Spec (CommRingCat.of A₀)),
      (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk (a ≫ b))).essImage
          ((X.val.map (Over.homMk a : Over.mk (a ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj x) ↔
        ∃ w : V ⟶ Spec (CommRingCat.of (A₀ ⧸ I)),
          w ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = a := by
  exact exists_closedLocus_of_descent
    (fun V a => (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk (a ≫ b))).essImage
      ((X.val.map (Over.homMk a : Over.mk (a ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj x))
    (fun r a h => torusFixed_essImage_precomp D i b r a x h)
    (fun h _ B _ f hf hE => torusFixed_descend_restrict D i hDM hSep b x hx h B f hf hE)

end HodgeAtoms
