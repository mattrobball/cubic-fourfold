module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Properties
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.RelativeDimension
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleChartSmallerBase
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.FieldFibreRelativeDimensionOneVanishing
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.whole_fiber_restriction_is_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.whole_fiber_of_restriction_representable

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.StacksBridge

namespace HodgeAtoms.Stack

universe u

/-- A proper algebraic space over the spectrum of a field, with an étale atlas by a
dimension-one scheme and whose restriction to a big fppf site has relative
dimension at most one, is represented by a scheme over the field. This is the
dimension-one case of Stacks Project Tag 0ADD. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.space_scheme.representable_exists"]
theorem normalizationGenericFibre_space_scheme_representable_exists
    (L : CommRingCat.{u}) (hL : IsField L)
    (P : SchemePresheaf.{u}) (hP : IsAlgebraicSpace P)
    (q : P ⟶ yoneda.obj (Spec L)) (hq : IsProperHom q)
    (U : Scheme.{u})
    (p : yoneda.obj U ⟶ P) (hp : Spaces.EtaleAtlas p)
    (hUdim : topologicalKrullDim U = 1)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec L))
    (hU : B.Contains U)
    (hrel : Stacks.AlgebraicGeometry.Space.HasRelativeDimensionLE 1 B (Spec L) hS
      (Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec L) hS
        (spaceRestriction B (Spec L) hS P q).toFunctor)) :
    ∃ (F : Scheme.{u}) (r : F ⟶ Spec L) (e : yoneda.obj F ≅ P),
      e.hom ≫ q = yoneda.map r := by
  classical
  letI : Field ↥L := hL.toField
  let π : EtalePresentation P := ⟨U, p, hp⟩
  have hG := StacksBridge.isAlgebraicSpace_spaceRestriction B (Spec L) hS P hP q π hU
  have hproper' := wholeFiberRestriction_isProper ↥L P hP q hq B hS π hU hG
  have hrep := Stacks.AlgebraicGeometry.Space.isRepresentable_of_hasRelativeDimensionLE_one_of_subsingleton
    (B := B) (S := Spec L) (hS := hS)
    (hU := inferInstanceAs (Subsingleton ↥(Spec (CommRingCat.of ↥L))))
    (hAff := inferInstanceAs (IsAffine (Spec L)))
    (hNoeth := inferInstanceAs (IsLocallyNoetherian (Spec L)))
    (U := Over.mk (𝟙 (B.obj hS))) (X := ⟨_, hG⟩)
    (f := ObjectProperty.homMk (Stacks.AlgebraicGeometry.Space.toYonedaId B (Spec L) hS _))
    hproper' hrel
  exact wholeFiber_exists_of_isRepresentable_restriction ↥L P hP q B hS π hU hrep

end HodgeAtoms.Stack
