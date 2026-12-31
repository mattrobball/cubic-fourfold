module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.has_loop_matrices
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import Mathlib.CategoryTheory.EssentialImage
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.fixed_descend
import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.fixed_restrict

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj Obj

universe u

namespace HodgeAtoms

/-- For an object with loop matrices over an affine scheme, being a homotopy fixed object over an
affine scheme over it can be tested on a jointly injective family of algebras. -/
theorem torusFixed_descend_restrict {K : Type u} [Field K]
    {T : Grp (Over (Spec (CommRingCat.of K)))} {X : FppfSliceStack (Spec (CommRingCat.of K))}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val}
    (D : TorusFixedDiagram X A) (i : TorusReparametrizations T)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hSep : Stack.dmFiniteTypeProperStacks.IsSeparatedStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    {A₀ : Type u} [CommRing A₀] (b : Spec (CommRingCat.of A₀) ⟶ Spec (CommRingCat.of K))
    (x : X.val.obj ⟨op (Over.mk b)⟩) (hx : HasLoopMatrices X A b x)
    {R : Type u} [CommRing R] (h : A₀ →+* R) {κ : Type u} (B : κ → Type u) [∀ k, CommRing (B k)]
    (f : ∀ k, R →+* B k) (hf : ∀ a, (∀ k, f k a = 0) → a = 0)
    (hE : ∀ k, (HomotopyFixedFiber.evaluateToFiber i.overTarget A
        (Over.mk (Spec.map (CommRingCat.ofHom ((f k).comp h)) ≫ b))).essImage
      ((X.val.map (Over.homMk (Spec.map (CommRingCat.ofHom ((f k).comp h))) :
        Over.mk (Spec.map (CommRingCat.ofHom ((f k).comp h)) ≫ b) ⟶
          Over.mk b).op.toLoc).toFunctor.obj x)) :
    (HomotopyFixedFiber.evaluateToFiber i.overTarget A
        (Over.mk (Spec.map (CommRingCat.ofHom h) ≫ b))).essImage
      ((X.val.map (Over.homMk (Spec.map (CommRingCat.ofHom h)) :
        Over.mk (Spec.map (CommRingCat.ofHom h) ≫ b) ⟶ Over.mk b).op.toLoc).toFunctor.obj x) := by
  have hs (k : κ) : Spec.map (CommRingCat.ofHom (f k)) ≫ Spec.map (CommRingCat.ofHom h) =
      Spec.map (CommRingCat.ofHom ((f k).comp h)) := (Spec.map_comp _ _).symm
  have hstep (k : κ) := torusFixed_essImage_steps D i b (Spec.map (CommRingCat.ofHom (f k)))
    (Spec.map (CommRingCat.ofHom h)) _ (hs k) x (hE k)
  exact torusFixed_descend X A hDM hSep i (Spec.map (CommRingCat.ofHom h) ≫ b) _
    (hasLoopMatrices_iff.mp hx R h) B f hf hstep

end HodgeAtoms
