module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_virtual_normal
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.stack_connected_component_inclusion.api

/-!
# The moving virtual normal complex of a fixed component and its Euler cap

The choices are those of `EquivariantFixedComponentData`: a split-torus action over a field, an
equivariant perfect obstruction theory with its two linearized bundles, a stabilizing isogeny and a
connected component of the reparametrized fixed stack. The bundles are restricted to the component
with the linearization given by the fixing isomorphisms.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "GTor" k:max r:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The moving virtual normal complex of a fixed component: the dual moving complex of the
restricted obstruction theory, together with its Euler cap automorphism, for fixed restricted
linearization and fixed finite presentations of the two moving terms. Both fields are pinned
to their constructions from that same data, so no unrelated complex-automorphism pair occurs. -/
structure MovingVirtualNormal {k : Type} [Field k] {r : ℕ}
    (D : EquivariantFixedComponentData k r)
    (L : D.RestrictedLinearization)
    (N₀ : MovingWeightBundlePresentation r D.inclusion.stack D.inclusion.isDM.1
      (L.presentation.complex.X 0) (L.presentation.quasicoherent 0) (L.presentation.lin 0))
    (N₁ : MovingWeightBundlePresentation r D.inclusion.stack D.inclusion.isDM.1
      (L.presentation.complex.X (-1)) (L.presentation.quasicoherent (-1))
      (L.presentation.lin (-1)))
    {projectionDesc : _}
    (hProjection : IsTorsorQuotientCoconeEvaluation (𝟙 (GTor k r)) D.inclusion.stack D.inclusion.stack
      (trivialCoherentAction (yonedaGrp.obj (GTor k r)) D.inclusion.stack.val) (𝟙 _) projectionDesc) where
  /-- The complex `[N⁰ → N¹]` in degrees `0` and `1`: the duals of the moving summands of
  the restricted terms in degrees `0` and `-1`, with the dual differential. -/
  complex : CochainComplex
    (DifferentialStackModules
      (StackOver.ofSlice D.inclusion.stack.val D.inclusion.stack.property.1
        D.inclusion.stack.property.2).X) ℤ
  complex_eq : complex = movingVirtualNormalComplex D.inclusion.isDM L.presentation
  /-- Cap by the Euler class of the moving virtual normal complex: cap by the top Chern
  class of the degree-`0` moving bundle composed with the inverse top Chern cap of the
  degree-`-1` moving bundle, at their respective constant ranks. -/
  eulerCap : (Module.End (Localization (equivariantChowDenominators.{0} r))
    (LocalizedEquivariantChow
      (trivialEquivariantDMStack D.inclusion.stack D.inclusion.isDM r)))ˣ
  eulerCap_eq : eulerCap =
    movingVirtualEulerCap D.inclusion.isDM L.presentation N₀ N₁ hProjection

variable {k : Type} [Field k] {r : ℕ} (D : EquivariantFixedComponentData k r)

/-- If a morphism exhibits `F` as the open-and-closed component `c` of `X`, the space of stack
points of `F` is connected. -/
theorem fixedComponent_connectedSpace {F X : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (c : ConnectedComponents (StackPoints X))
    (h : IsStackConnectedComponentInclusion i c) : ConnectedSpace (StackPoints F) := by
  have hclosed := isStackConnectedComponentInclusion_isClosedImmersion h
  have hrange := isStackConnectedComponentInclusion_range_eq h
  obtain ⟨x0, hx0⟩ : ∃ x : StackPoints X, ConnectedComponents.mk x = c := by
    have hmem : c ∈ Set.range (ConnectedComponents.mk) := by
      rw [ConnectedComponents.range_coe]
      exact Set.mem_univ c
    exact hmem
  have hconn : IsConnected {x : StackPoints X | ConnectedComponents.mk x = c} := by
    rw [← hx0]
    have hset : {x : StackPoints X | ConnectedComponents.mk x = ConnectedComponents.mk x0} =
        connectedComponent x0 := by
      ext x
      exact ConnectedComponents.coe_eq_coe'
    rw [hset]
    exact isConnected_connectedComponent
  let f : StackPoints F → StackPoints X := stackPointsMap i
  have hembed : Topology.IsEmbedding f :=
    stackPointsMap_isEmbedding_of_isClosedImmersion i hclosed
  have hrangef : Set.range f =
      {x : StackPoints X | ConnectedComponents.mk x = c} := hrange
  have hpre : IsPreconnected (Set.univ : Set (StackPoints F)) :=
    hembed.isInducing.isPreconnected_image.mp (by
      rw [Set.image_univ, hrangef]
      exact hconn.isPreconnected)
  have hne : Nonempty (StackPoints F) := by
    have hx0mem : x0 ∈ Set.range (stackPointsMap i) := by
      rw [hrange]
      exact hx0
    obtain ⟨y, _hy⟩ := hx0mem
    exact ⟨y⟩
  exact connectedSpace_iff_univ.mpr ⟨⟨hne.some, Set.mem_univ _⟩, hpre⟩

/-- The moving virtual normal complex of a fixed component, formed from the restricted linearized
bundles of the obstruction theory, and cap by its Euler class: the top Chern cap of `N⁰` composed
with the inverse top Chern cap of `N¹`. -/
@[blueprint "Concepts.7dcdcaef37fa559be7817076"]
def movingVirtualNormal
    (L : D.RestrictedLinearization)
    (N₀ : MovingWeightBundlePresentation r D.inclusion.stack D.inclusion.isDM.1
      (L.presentation.complex.X 0) (L.presentation.quasicoherent 0) (L.presentation.lin 0))
    (N₁ : MovingWeightBundlePresentation r D.inclusion.stack D.inclusion.isDM.1
      (L.presentation.complex.X (-1)) (L.presentation.quasicoherent (-1))
      (L.presentation.lin (-1)))
    {projectionDesc : _}
    (hProjection : IsTorsorQuotientCoconeEvaluation (𝟙 (GTor k r)) D.inclusion.stack D.inclusion.stack
      (trivialCoherentAction (yonedaGrp.obj (GTor k r)) D.inclusion.stack.val) (𝟙 _) projectionDesc) :
    MovingVirtualNormal D L N₀ N₁ hProjection :=
  { complex := movingVirtualNormalComplex D.inclusion.isDM L.presentation
    complex_eq := rfl
    eulerCap := movingVirtualEulerCap D.inclusion.isDM L.presentation N₀ N₁ hProjection
    eulerCap_eq := rfl }

end HodgeAtoms
