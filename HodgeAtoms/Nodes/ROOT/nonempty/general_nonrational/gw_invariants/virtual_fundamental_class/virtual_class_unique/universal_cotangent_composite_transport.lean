module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_naturality
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option backward.isDefEq.respectTransparency false

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

/-- The universal cotangent morphism composite is natural under simultaneous isomorphisms of
the source coefficient, shifted line and target cotangent object, when the target presentation
is unchanged; the two composites agree up to the tensor product of the source isomorphisms on
the source and the identity on the target. -/
@[blueprint "HodgeAtoms.Stack.universalCotangentMorphismComposite_transport"]
theorem universalCotangentMorphismComposite_transport
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (A A' H H' Lᵤ Lᵤ' : D[U]) (Lₘ : D[M])
    (α : A ≅ A') (b : H ≅ H') (l : Lᵤ ≅ Lᵤ')
    (d : A ⟶ Lᵤ) (d' : A' ⟶ Lᵤ')
    (c : (dmStackDerivedPullback π hM hU).obj Lₘ ⟶ Lᵤ)
    (c' : (dmStackDerivedPullback π hM hU).obj Lₘ ⟶ Lᵤ')
    [IsIso c] [IsIso c']
    (trace : (unboundedTotalDirectImage
      (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶ 𝟙_ D[M])
    (trace' : (unboundedTotalDirectImage
      (inducedEtaleRingedToposMorphism π hM hU)).obj H' ⟶ 𝟙_ D[M])
    [hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H Lₘ)]
    [hγm : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H' Lₘ)]
    (hd : d' = α.inv ≫ d ≫ l.hom)
    (hc : c' = c ≫ l.hom)
    (ht : (unboundedTotalDirectImage
      (inducedEtaleRingedToposMorphism π hM hU)).map b.hom ≫ trace' = trace) :
    (unboundedTotalDirectImage
      (inducedEtaleRingedToposMorphism π hM hU)).map (tensorHom α.hom b.hom) ≫
        universalCotangentMorphismComposite π hU hM A' H' Lᵤ' Lₘ d' c' trace' =
      universalCotangentMorphismComposite π hU hM A H Lᵤ Lₘ d c trace := by
  have hc' : (dmStackDerivedPullback π hM hU).map (Iso.refl Lₘ).hom ≫ c' =
      c ≫ l.hom := by
    simpa using hc
  have h := universalCotangentMorphismComposite_naturality π hU hM
    A A' H H' Lᵤ Lᵤ' Lₘ Lₘ
    α b l (Iso.refl Lₘ) d d' c c' trace trace' hd hc' ht
  simpa using h

end HodgeAtoms.Stack
