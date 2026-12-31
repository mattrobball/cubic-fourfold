module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.Topology.Constructible
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.spectral_constructible_isCompact

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Every open and constructible set of a scheme is retrocompact. -/
@[blueprint "open_constructible_retrocompact"]
theorem open_constructible_retrocompact {T : Scheme.{u}} {s : Set T} (_hs : IsOpen s)
    (hsc : IsConstructible s) : IsRetrocompact s := by
  intro U hUc hUo
  -- a compact open of `T` is a finite union of affine opens
  let 𝔘 : T.Opens := ⟨U, hUo⟩
  obtain ⟨Us, hsub, hfin, heq⟩ := T.isBasis_affineOpens.exists_finite_of_isCompact (U := 𝔘) hUc
  have hUeq : U = ⋃ V ∈ Us, (V : Set T) := by
    have h2 := congrArg (fun W : T.Opens ↦ (W : Set T)) heq
    rwa [Opens.coe_sSup] at h2
  rw [hUeq, Set.inter_iUnion₂]
  refine hfin.isCompact_biUnion fun V hV => ?_
  have hVaff : IsAffineOpen V := hsub hV
  have : IsAffine (Scheme.Opens.toScheme V) := hVaff
  -- the induced open immersion `j : V → T`
  have hemb : IsOpenEmbedding (Scheme.Opens.ι V) := (Scheme.Opens.ι V).isOpenEmbedding
  -- `V`, an affine open, is compact, quasi-separated and prespectral as a subspace of `T`
  have : CompactSpace ↥(V : Set T) := inferInstanceAs (CompactSpace (Scheme.Opens.toScheme V))
  have : QuasiSeparatedSpace ↥(V : Set T) :=
    inferInstanceAs (QuasiSeparatedSpace (Scheme.Opens.toScheme V))
  have : PrespectralSpace ↥(V : Set T) :=
    inferInstanceAs (PrespectralSpace (Scheme.Opens.toScheme V))
  -- `s` cuts out a constructible set of the affine scheme `V`
  have hsc' : IsConstructible ((Scheme.Opens.ι V) ⁻¹' s) := hsc.preimage_of_isOpenEmbedding hemb
  have hcomp_sub : IsCompact ((Scheme.Opens.ι V) ⁻¹' s) := spectral_constructible_isCompact hsc'
  have himage : (Scheme.Opens.ι V) '' ((Scheme.Opens.ι V) ⁻¹' s) = s ∩ (V : Set T) := by
    rw [Set.image_preimage_eq_inter_range, Scheme.Opens.range_ι]
  rw [← himage]
  exact hcomp_sub.image hemb.continuous

end HodgeAtoms.Stack.IntegralSubstack
