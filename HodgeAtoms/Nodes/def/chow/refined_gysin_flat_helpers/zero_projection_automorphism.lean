module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.cone_automorphism
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.normal_cone_clopen
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.chart_data
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Automorphisms over the zero fibre of a deformation space

The zero fibre of a deformation space is the normal cone of its centre. An automorphism of the map
from the zero fibre to a separated Deligne–Mumford stack through the centre comes from an
automorphism of the map from the centre.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- An automorphism of the composite of the projection of the zero fibre to the centre with a map
`f` to a separated Deligne–Mumford stack is the pullback of an automorphism of `f`. -/
theorem StackDeformationSpace.exists_automorphism_zeroProjection {B : Scheme.{u}}
    [CompactSpace B] [QuasiSeparatedSpace B]
    {W Z Q : StackOver B} {w : StackOver.Hom W Z} (D : StackDeformationSpace w)
    (hZ : IsDeligneMumford Z.X) (hZf : dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (hQ : IsDeligneMumford Q.X)
    (hQs : dmFiniteTypeProperStacks.IsSeparatedStack Q)
    {k : (D.zero.toStackOver D.total).X.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor}
    (hk : k = D.zeroProjection.left) {f : W.X.toSchPseudofunctor ⟶ Q.X.toSchPseudofunctor}
    {f₀ : StackOver.Hom W Q} (hf : f = f₀.left) (τ : k ≫ f ⟶ k ≫ f) :
    ∃ τ₀ : f ≅ f, ∀ V x, cellAt τ V x = cellAt τ₀.hom V ((k.app V).toFunctor.obj x) := by
  subst hk hf
  obtain ⟨T₀, t₀, hT₀, -, ht, hs⟩ := exists_affine_etale_atlas Z hZ hZf
  obtain ⟨T, t, ht, hs, hTa⟩ : ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) t ∧
        IsRepresentableWith (HoldsViaSome @Surjective) t ∧ IsAffine T :=
    ⟨T₀.left, t₀.left, ht, hs, hT₀⟩
  obtain ⟨U, i, j, hi, hT⟩ := exists_scheme_closed_chart w.left D.centreClosed t
  obtain ⟨a, ha, hat⟩ := hT.exists_terminal_arrow
  have hcl : AlgebraicGeometry.IsClosedImmersion (show U ⟶ T from a.base) := ha ▸ hi
  obtain ⟨s, dB, cB, -, -, -, -, hcB, -⟩ := D.exists_chart_data t ht j a hat
  have hj : IsRepresentableWith (HoldsViaSome @Etale) j := isRepresentableWith_fst_of_isTwoCartesian hT ht
  let A : SmoothAtlas W.X.toSchPseudofunctor :=
    { U := U
      map := j
      isSmooth := ⟨hj.1, hj.2.1, fun T' s => by
        obtain ⟨R, π, hπ⟩ := hj.2.2 T' s
        exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
      isSurjective := isRepresentableWith_fst_of_isTwoCartesian hT hs }
  obtain ⟨s', hs'⟩ := exists_section_normalConeToBase (show U ⟶ T from a.base)
  obtain ⟨τ₀, hτ₀⟩ := exists_automorphism_of_cone hQ hQs D.zeroProjection.left f₀ A cB
    (Scheme.Hom.normalConeToBase (show U ⟶ T from a.base)) hcB s' hs'
    (fun O hO h => eq_top_of_isClosed_of_range_subset _ s' hs' O hO h) τ.as
  exact ⟨τ₀, fun V x => hτ₀ V.as.unop x⟩

end HodgeAtoms.Stack
