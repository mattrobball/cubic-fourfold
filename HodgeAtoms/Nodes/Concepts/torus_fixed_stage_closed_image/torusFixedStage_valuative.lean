module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.RingTheory.Localization.FractionRing
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_forgetful_maps
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_exists.cocone.legs.evaluate
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.EssentialImage
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.torusFixedStage_isomDictionary
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.extend_multiplicative_section
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.isom_geometry
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import Mathlib.Algebra.Category.Ring.Instances
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- For a split torus acting on a quasi-separated locally finite type Deligne–Mumford fppf slice stack with separated diagonal, fix a reparametrization. If an object over a valuation domain lies on the generic fibre in the essential image of evaluation from this homotopy fixed stage, the object over the domain also lies in that essential image. -/
theorem torusFixedStage_valuative
    {S : Scheme.{u}} [IsLocallyNoetherian S] {T : Grp (Over S)}
    (hT : IsSplitTorusOver T) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (hDM : IsDeligneMumford (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hQS : Stack.dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2).X)
    (hLft : Stack.dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (Stack.StackOver.ofSlice X.val X.property.1 X.property.2))
    (hSep :
      let X₀ := Stack.StackOver.ofSlice X.val X.property.1 X.property.2
      ∀ (U : Scheme.{u}) (a b : StackInGroupoids.Hom (Stack.schemeStack U) X₀.X),
        Pseudofunctor.StrongTrans.vcomp a X₀.toBase =
          Pseudofunctor.StrongTrans.vcomp b X₀.toBase →
        ∀ P : Stack.SpaceRep a b, Stack.IsSeparatedHom P.isomToBase)
    (i : TorusReparametrizations T) :
    ∀ (R : Type u) [CommRing R] [IsDomain R] [ValuationRing R]
        (b : Spec (.of R) ⟶ S) (x : X.val.obj ⟨op (Over.mk b)⟩),
      let j := Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R)))
      let q : Over.mk (j ≫ b) ⟶ Over.mk b := Over.homMk j
      (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk (j ≫ b))).essImage
        ((X.val.map q.op.toLoc).toFunctor.obj x) →
      (HomotopyFixedFiber.evaluateToFiber i.overTarget A (Over.mk b)).essImage x := by
  intro R _ _ _ b x j u hx
  obtain ⟨H, hcomm, haff, hsm, hconn, p, t, hpt, e, he, eps, heps, multiply,
    hnat, generic, finish⟩ := torusFixedStage_isomDictionary hT X A i b x
  obtain ⟨P, -⟩ := ((Stack.isRepresentableWith_iff p).1
    (hDM.isAlgebraicStack.diagonal _ p)).2.2 _ t
  obtain ⟨hI, hsep, π, hun, hlft⟩ :=
    Stack.isomPointwise_geometry_of_dm hDM p t P (hSep _ p t hpt P)
  have : Epi (CommRingCat.ofHom (algebraMap R (FractionRing R))) :=
    IsLocalization.epi (nonZeroDivisors R) (FractionRing R)
  have : Mono j := by
    change Mono (Scheme.Spec.map (CommRingCat.ofHom (algebraMap R (FractionRing R))).op)
    infer_instance
  obtain ⟨s, hs, hunit, hprod⟩ := generic j hx
  obtain ⟨l, hl, _, hm⟩ := extend_multiplicative_section (K := FractionRing R) H hI _ hsep
    π hun hlft e he eps heps s hs hunit multiply hnat hprod
  exact finish l hl hm

end HodgeAtoms
