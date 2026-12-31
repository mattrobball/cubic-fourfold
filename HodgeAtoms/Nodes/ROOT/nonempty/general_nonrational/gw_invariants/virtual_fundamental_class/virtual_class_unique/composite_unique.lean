module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.universal_cotangent_composite_transport

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonoidalCategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

/-- Two universal cotangent morphism composites on one comparison morphism are compared by
an isomorphism of their source obstruction complexes whenever the source coefficient, trace
object, cotangent objects and cotangent comparisons are compatible. -/
@[blueprint "HodgeAtoms.Stack.universalCotangentMorphismComposite_iso"]
theorem universalCotangentMorphismComposite_iso
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (A A' H H' Lᵤ Lᵤ' : D[U]) (Lₘ Lₘ' : D[M])
    (α : A ≅ A') (b : H ≅ H') (l : Lᵤ ≅ Lᵤ') (m : Lₘ ≅ Lₘ')
    (d : A ⟶ Lᵤ) (d' : A' ⟶ Lᵤ')
    (c : (dmStackDerivedPullback π hM hU).obj Lₘ ⟶ Lᵤ)
    (c' : (dmStackDerivedPullback π hM hU).obj Lₘ' ⟶ Lᵤ')
    [IsIso c] [IsIso c']
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶
      𝟙_ D[M])
    (trace' : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H' ⟶
      𝟙_ D[M])
    [hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H Lₘ)]
    [hγm : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H' Lₘ)]
    [hγ' : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H' Lₘ')]
    (hd : d' = α.inv ≫ d ≫ l.hom)
    (hc : (dmStackDerivedPullback π hM hU).map m.hom ≫ c' = c ≫ l.hom)
    (ht : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).map b.hom ≫
      trace' = trace) :
    ∃ eps : (unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism π hM hU)).obj (A ⊗ H) ≅
      (unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism π hM hU)).obj (A' ⊗ H'),
      eps.hom ≫
          universalCotangentMorphismComposite π hU hM A' H' Lᵤ' Lₘ'
            d' c' trace' =
        universalCotangentMorphismComposite π hU hM A H Lᵤ Lₘ d c trace ≫ m.hom := by
  refine ⟨(unboundedTotalDirectImage
    (inducedEtaleRingedToposMorphism π hM hU)).mapIso (α ⊗ᵢ b), ?_⟩
  exact universalCotangentMorphismComposite_naturality π hU hM
    A A' H H' Lᵤ Lᵤ' Lₘ Lₘ' α b l m d d' c c' trace trace' hd hc ht

end HodgeAtoms.Stack

