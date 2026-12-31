module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».algebraic_vector_bundle_total_space_zero_section

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Flat projection, cone, and zero-section compatibility for a refinement square. -/
@[blueprint "HodgeAtoms.Stack.ConePresentationRefinementData"]
structure ConePresentationRefinementData {Y V V' W : StackInGroupoids.{u}}
    (hY : IsDeligneMumford Y)
    (pW : StackInGroupoids.Hom W V) (qW : StackInGroupoids.Hom W V')
    (p : StackInGroupoids.Hom V Y) (q : StackInGroupoids.Hom V' Y)
    (zeroP : StackInGroupoids.Hom Y V) (zeroQ : StackInGroupoids.Hom Y V')
    (CG : ClosedSubstack V) (CH : ClosedSubstack V') where
  pDim : ℕ
  qDim : ℕ
  hpFlat : IsFlatMorphismDMStacks pW
  hqFlat : IsFlatMorphismDMStacks qW
  hpDim : IsPureRelativeDimensionDMStacks pW pDim
  hqDim : IsPureRelativeDimensionDMStacks qW qDim
  hBase :
    (show W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from pW.vcomp p) ≅ qW.vcomp q
  C : ClosedSubstack W
  hCleft : C.objects.prop = (inverseImage pW CG.objects).prop
  hCright : C.objects.prop = (inverseImage qW CH.objects).prop
  zero : StackInGroupoids.Hom Y W
  hZerop :
    (show Y.toSchPseudofunctor ⟶ V.toSchPseudofunctor from zero.vcomp pW) ≅ zeroP
  hZeroq :
    (show Y.toSchPseudofunctor ⟶ V'.toSchPseudofunctor from zero.vcomp qW) ≅ zeroQ
  hSectionP :
    (show Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from zeroP.vcomp p) ≅
      Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor
  hSectionQ :
    (show Y.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from zeroQ.vcomp q) ≅
      Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor
  rW : ℕ
  MW : StackFiniteLocallyFreeModule Y
  bW : HodgeAtoms.AlgebraicVectorBundleTotalSpaceZeroSection Y hY rW MW
  eW : StackInGroupoids.Hom bW.total W
  heW : eW.IsFiberwiseEquiv
  hWproj :
    (show bW.total.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from
      (eW.vcomp pW).vcomp p) ≅ bW.proj

end HodgeAtoms.Stack
