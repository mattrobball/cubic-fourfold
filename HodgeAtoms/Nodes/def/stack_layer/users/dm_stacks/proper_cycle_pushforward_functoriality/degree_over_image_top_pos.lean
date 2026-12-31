module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardCyclesInDimension
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.PrincipalDivisorRationalEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.ProperPushforwardClosedImmersionSquare
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.EqualDeltaDimension
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.JacobsonDeltaDimension
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormulaComponentDivisor
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedFactorThroughClosedSubspace
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.VanishingLocusTopCycle

/-!
# Positivity of the degree over the image from the top subspace

Degree step of
`def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.space_coarse_core_data`:
over a Jacobson dimension situation whose dimension function vanishes at closed points, a
morphism between good algebraic spaces whose source is integral and whose map on points is a
closed embedding has positive degree (Stacks 0AD6) of the top integral closed subspace of the
source over its integral closed image. Factor through the reduced closure image; the lift is
a homeomorphism on points, hence dominant; the two δ-dimensions agree (both are the Krull
dimension of the point space), so by Stacks 0AD5 the residue field extension at the generic
point is finite, and its rank, which is the degree, is positive. The inclusion of the image
has degree one.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

attribute [local instance] Stacks.AlgebraicGeometry.Space.pointTopology

namespace HodgeAtoms.Stack

universe u

/-- The degree of the top integral closed subspace of an integral source over its image is
positive when the map on points is a closed embedding: see the file docstring. -/
@[blueprint "degree_over_image_top_pos"]
theorem degreeOverImage_top_pos (D : Stacks.AlgebraicGeometry.Space.BaseSpaceDimensionSituation.{u})
    (hJac : Stacks.AlgebraicGeometry.Space.HasEtaleLocalProperty D.site D.base D.base_mem D.space
      (fun T : Scheme.{u} => JacobsonSpace T))
    (hδ0 : ∀ b : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space,
      IsClosed ({b} : Set (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem D.space)) →
        D.delta b = 0)
    {X Y : (Stacks.AlgebraicGeometry.BigFppfOver D.site D.base D.base_mem)ᵒᵖ ⥤ Type u}
    (sX : X ⟶ D.space) (sY : Y ⟶ D.space)
    (hX : D.IsGood sX) (hY : D.IsGood sY)
    (f : X ⟶ Y) (hfB : f ≫ sY = sX)
    (hIntX : Stacks.AlgebraicGeometry.Space.IsIntegralSpace D.site D.base D.base_mem X)
    (hEmb : Topology.IsClosedEmbedding
      (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X f)) :
    0 < Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sX sY hX hY f
      (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.top D.site D.base D.base_mem hX.1 hIntX) := by
  classical
  let W : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem X :=
    Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.top D.site D.base D.base_mem hX.1 hIntX
  let hXdec : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem X :=
    Stacks.AlgebraicGeometry.Space.isDecentSpace_of_isGood D sX hX
  let hYdec : Stacks.AlgebraicGeometry.Space.IsDecentSpace D.site D.base D.base_mem Y :=
    Stacks.AlgebraicGeometry.Space.isDecentSpace_of_isGood D sY hY
  let Z : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace D.site D.base D.base_mem Y :=
    Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.closureImage D.site D.base D.base_mem
      hY.1 hYdec f W
  have hZpts : Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem Y
        Z.subspace =
      closure (Set.range (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X f)) := by
    show Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem Y
        (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.closureImage D.site D.base D.base_mem
          hY.1 hYdec f W).subspace = _
    rw [Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.subspacePointSet_closureImage
      D.site D.base D.base_mem hY.1 hYdec f W, show W.subspace = ⊤ from rfl,
      Stacks.AlgebraicGeometry.Space.subspacePointSet_top, Set.image_univ]
  have hrange_eq : Set.range (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem
        Z.subspace.toFunctor Z.subspace.ι) =
      Set.range (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X f) :=
    hZpts.trans hEmb.isClosed_range.closure_eq
  have hrange : Set.range (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X f) ⊆
      Set.range (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem
        Z.subspace.toFunctor Z.subspace.ι) := hrange_eq.ge
  obtain ⟨ℓ, hℓ⟩ :=
    (Stacks.AlgebraicGeometry.Space.exists_lift_closedSubspace_iff_pointsMap_range_subset
      D.site D.base D.base_mem hY.1 hX.1 Z.subspace Z.isClosedSubspace
      hIntX.hasEtaleLocalProperty_isReduced f).2 hrange
  have hpointsf : ∀ x : Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem X,
      Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X f x =
        Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem Z.subspace.toFunctor
          Z.subspace.ι (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X ℓ x) := by
    intro x
    rw [← hℓ, Stacks.AlgebraicGeometry.Space.pointsMap_comp]
    rfl
  have hℓsurj : Function.Surjective
      (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X ℓ) := by
    intro t
    have ht : Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem
        Z.subspace.toFunctor Z.subspace.ι t ∈
        Set.range (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X f) :=
      hrange_eq ▸ ⟨t, rfl⟩
    obtain ⟨x, hx⟩ := ht
    refine ⟨x, Stacks.AlgebraicGeometry.Space.pointsMap_ι_injective D hY.1 Z.subspace
      Z.isClosedSubspace ?_⟩
    rw [← hpointsf x]
    exact hx
  have hℓinj : Function.Injective
      (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X ℓ) := by
    intro a b hab
    apply hEmb.injective
    rw [hpointsf a, hpointsf b, hab]
  have hℓhomeo : IsHomeomorph
      (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X ℓ) := by
    have hembι : Topology.IsEmbedding (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base
        D.base_mem Z.subspace.toFunctor Z.subspace.ι) :=
      Stacks.AlgebraicGeometry.Space.isEmbedding_pointsMap_of_isImmersion D.site D.base D.base_mem
        hY.1 Z.subspace.ι
        (Stacks.AlgebraicGeometry.Space.isImmersion_of_isClosedImmersion D.site D.base D.base_mem
          Z.isClosedSubspace.2)
    have hcompEmb : Topology.IsEmbedding (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base
        D.base_mem X (ℓ ≫ Z.subspace.ι)) := hℓ.symm ▸ hEmb.isEmbedding
    rw [Stacks.AlgebraicGeometry.Space.pointsMap_comp] at hcompEmb
    have hℓemb : Topology.IsEmbedding
        (Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X ℓ) :=
      (Topology.IsEmbedding.of_comp_iff hembι).1 hcompEmb
    exact ⟨Stacks.AlgebraicGeometry.Space.continuous_pointsMap D.site D.base D.base_mem ℓ,
      (hℓemb.isOpenEmbedding_of_surjective hℓsurj).isOpenMap, ⟨hℓinj, hℓsurj⟩⟩
  have hℓdom : Stacks.AlgebraicGeometry.Space.IsDominant D.site D.base D.base_mem ℓ :=
    hℓsurj.denseRange
  have hgenW : IsGenericPoint
      (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hIntX)
      (Stacks.AlgebraicGeometry.Space.subspacePointSet D.site D.base D.base_mem X W.subspace) := by
    rw [show W.subspace = ⊤ from rfl, Stacks.AlgebraicGeometry.Space.subspacePointSet_top]
    exact Stacks.AlgebraicGeometry.Space.isGenericPoint_genericPoint D.site D.base D.base_mem hX.1 hIntX
  have hdim : Stacks.AlgebraicGeometry.Space.deltaDimensionClosed D sX hX Set.univ isClosed_univ =
      Stacks.AlgebraicGeometry.Space.deltaDimensionClosed D (Z.subspace.ι ≫ sY)
        (Stacks.AlgebraicGeometry.Space.isGood_integralClosedSubspace D sY hY Z)
        Set.univ isClosed_univ := by
    have hd1 := Stacks.AlgebraicGeometry.Space.topologicalKrullDim_points_eq_deltaDimension D sX hX
      hJac hδ0 W
    have hd2 := Stacks.AlgebraicGeometry.Space.topologicalKrullDim_points_eq_deltaDimension D sY hY
      hJac hδ0 Z
    have hkrullXW : topologicalKrullDim
          (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem W.subspace.toFunctor) =
        topologicalKrullDim (Stacks.AlgebraicGeometry.Space.points D.site D.base D.base_mem X) :=
      IsHomeomorph.topologicalKrullDim_eq _
        (Stacks.AlgebraicGeometry.Space.pointsHomeomorphOfIso D.site D.base D.base_mem
          (asIso (⊤ : Subfunctor X).ι)).isHomeomorph
    have hkr : (((Stacks.AlgebraicGeometry.Space.deltaDimension D sX W).toNat : ℕ∞) :
          WithBot ℕ∞) =
        (((Stacks.AlgebraicGeometry.Space.deltaDimension D sY Z).toNat : ℕ∞) : WithBot ℕ∞) := by
      rw [← hd1.2, ← hd2.2, hkrullXW]
      exact IsHomeomorph.topologicalKrullDim_eq _ hℓhomeo
    have htoNat : (Stacks.AlgebraicGeometry.Space.deltaDimension D sX W).toNat =
        (Stacks.AlgebraicGeometry.Space.deltaDimension D sY Z).toNat := by
      exact_mod_cast hkr
    have hIntEq : Stacks.AlgebraicGeometry.Space.deltaDimension D sX W =
        Stacks.AlgebraicGeometry.Space.deltaDimension D sY Z := by
      omega
    have hdeltaW : Stacks.AlgebraicGeometry.Space.deltaDimension D sX W =
        Stacks.AlgebraicGeometry.Space.inducedDimensionValue D.site D.base D.base_mem D.delta sX
          (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hIntX) :=
      Stacks.AlgebraicGeometry.Space.deltaDimension_eq_of_isGenericPoint D sX hX.1 W _ hgenW
    have hclosedX : Stacks.AlgebraicGeometry.Space.deltaDimensionClosed D sX hX Set.univ
          isClosed_univ =
        ((Stacks.AlgebraicGeometry.Space.deltaDimension D sX W : ℤ) : EInt) := by
      rw [Stacks.AlgebraicGeometry.Space.deltaDimensionClosed_univ_eq_inducedDimensionValue_genericPoint
        D sX hX hIntX, ← hdeltaW]
    rw [hclosedX, Stacks.AlgebraicGeometry.Space.deltaDimensionClosed_univ_integralClosedSubspace
      D sY hY Z, hIntEq]
  have hgen : Stacks.AlgebraicGeometry.Space.pointsMap D.site D.base D.base_mem X ℓ
        (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hIntX) =
      Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem Z.isClosedSubspace.1
        Z.isIntegralSpace :=
    Stacks.AlgebraicGeometry.Space.pointsMap_genericPoint_of_isDominant D.site D.base D.base_mem
      hX.1 Z.isClosedSubspace.1 hIntX Z.isIntegralSpace ℓ hℓdom
  have hℓbase : ℓ ≫ (Z.subspace.ι ≫ sY) = sX := by
    rw [← CategoryTheory.Category.assoc, hℓ]
    exact hfB
  have htr : Stacks.AlgebraicGeometry.Space.HasTranscendenceDegreeAt D.site D.base D.base_mem ℓ
        (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hIntX) 0 :=
    Stacks.AlgebraicGeometry.Space.hasTranscendenceDegreeAt_genericPoint_eq_zero D sX
      (Z.subspace.ι ≫ sY) hX (Stacks.AlgebraicGeometry.Space.isGood_integralClosedSubspace D sY hY Z)
      hIntX Z.isIntegralSpace ℓ hℓbase hgen hdim
  have hℓLT : Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType D.site D.base D.base_mem ℓ := by
    have hfLT : Stacks.AlgebraicGeometry.Space.IsLocallyOfFiniteType D.site D.base D.base_mem f :=
      Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_of_comp D.site D.base D.base_mem hX.1 hY.1
        D.isAlgebraicSpace f sY (by rw [hfB]; exact hX.2.2)
    exact Stacks.AlgebraicGeometry.Space.isLocallyOfFiniteType_of_comp D.site D.base D.base_mem hX.1
      Z.isClosedSubspace.1 hY.1 ℓ Z.subspace.ι (hℓ.symm ▸ hfLT)
  have hfin := Stacks.AlgebraicGeometry.Space.finite_residueFieldHom_genericPoint_of_hasTranscendenceDegreeAt_zero
    D.site D.base D.base_mem hX.1 Z.isClosedSubspace.1 hIntX Z.isIntegralSpace ℓ hℓLT hℓdom htr
  have hposℓ : 0 < Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sX
      (Z.subspace.ι ≫ sY) hX (Stacks.AlgebraicGeometry.Space.isGood_integralClosedSubspace D sY hY Z)
      ℓ W := by
    have hξ : W.ambientGenericPoint D.site D.base D.base_mem =
        Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hIntX :=
      (Stacks.AlgebraicGeometry.Space.eq_pointsMap_genericPoint_of_isGenericPoint D.site D.base
        D.base_mem hX.1 W _ hgenW).symm
    rw [Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage_eq_functionFieldDegree
      D sX (Z.subspace.ι ≫ sY) hX (Stacks.AlgebraicGeometry.Space.isGood_integralClosedSubspace D sY hY Z)
      ℓ W,
      Stacks.AlgebraicGeometry.Space.functionFieldDegree_eq_finrank_of_ambientGenericPoint_eq
        D sX hX (Z.subspace.ι ≫ sY) (Stacks.AlgebraicGeometry.Space.isGood_integralClosedSubspace D sY hY Z)
        ℓ W hξ]
    letI := (Stacks.AlgebraicGeometry.Space.residueFieldHom D.site D.base D.base_mem X
      Z.subspace.toFunctor Z.isClosedSubspace.1 hIntX.2.1 Z.isIntegralSpace.2.1 ℓ
      (Stacks.AlgebraicGeometry.Space.genericPoint D.site D.base D.base_mem hX.1 hIntX)).toAlgebra
    haveI := hfin
    exact Module.finrank_pos
  have hcomp := Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverClosureImage_comp
    D.site D.base D.base_mem hX.1 Z.isClosedSubspace.1 hY.1 hXdec Z.isIntegralSpace.2.1 hYdec
    ℓ Z.subspace.ι W
  have hιdeg : Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverClosureImage
      D.site D.base D.base_mem hY.1 Z.isIntegralSpace.2.1 hYdec Z.subspace.ι
      (Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.closureImage D.site D.base D.base_mem
        Z.isClosedSubspace.1 Z.isIntegralSpace.2.1 ℓ W) = 1 :=
    Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverClosureImage_eq_one_of_isClosedImmersion
      D.site D.base D.base_mem hY.1 hYdec Z.isIntegralSpace.2.1 Z.isClosedSubspace.2 _
  show 0 < Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverImage D sX sY hX hY f W
  rw [← hℓ]
  show 0 < Stacks.AlgebraicGeometry.Space.IntegralClosedSubspace.degreeOverClosureImage
    D.site D.base D.base_mem hY.1 hXdec hYdec (ℓ ≫ Z.subspace.ι) W
  rw [hcomp, hιdeg, one_mul]
  exact hposℓ

end HodgeAtoms.Stack
