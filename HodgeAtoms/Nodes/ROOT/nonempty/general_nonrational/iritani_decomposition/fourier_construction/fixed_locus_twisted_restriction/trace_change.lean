module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_map

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u
attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

/-- In the comparison of trace composites, changing just the trace object
acts by the direct image of its left whiskering by the coefficient. -/
theorem bigJFixed_trace_change
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (A H H' Lᵤ Lᵤ' : D[U]) (Lₘ Lₘ' : D[M])
    (b : H ≅ H') (l : Lᵤ ⟶ Lᵤ') (m : Lₘ ⟶ Lₘ')
    (d : A ⟶ Lᵤ) (d' : A ⟶ Lᵤ')
    (c : (dmStackDerivedPullback π hM hU).obj Lₘ ⟶ Lᵤ)
    (c' : (dmStackDerivedPullback π hM hU).obj Lₘ' ⟶ Lᵤ')
    [IsIso c] [IsIso c']
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶ 𝟙_ D[M])
    (trace' : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H' ⟶ 𝟙_ D[M])
    [hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H Lₘ)]
    [hγ' : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H' Lₘ')]
    (hd : d' = d ≫ l)
    (hc : (dmStackDerivedPullback π hM hU).map m ≫ c' = c ≫ l)
    (ht : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).map b.hom ≫
      trace' = trace) :
    (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).map (A ◁ b.hom) ≫
      universalCotangentMorphismComposite π hU hM A H' Lᵤ' Lₘ' d' c' trace' =
        universalCotangentMorphismComposite π hU hM A H Lᵤ Lₘ d c trace ≫ m := by
  let P : CotangentProjectionData
      (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU))
      (dmStackDerivedPullback π hM hU) :=
    { γ := (canonicalProjectionMorphism (Ret[M]) (Ret[U])
        (inducedEtaleRingedToposMorphism π hM hU)).1
      nat_E := fun f K => (canonicalProjectionMorphism (Ret[M]) (Ret[U])
        (inducedEtaleRingedToposMorphism π hM hU)).2.2.1 f K
      nat_K := fun E {K K'} g => (canonicalProjectionMorphism (Ret[M]) (Ret[U])
        (inducedEtaleRingedToposMorphism π hM hU)).2.2.2 (K0 := K) (K0' := K') E g }
  have : IsIso (P.γ H Lₘ) := hγ
  have : IsIso (P.γ H' Lₘ') := hγ'
  rw [universalCotangentMorphismComposite_def, universalCotangentMorphismComposite_def,
    ← id_tensorHom]
  exact cotangentComposite_naturality_map
    (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU))
    (dmStackDerivedPullback π hM hU) P (Iso.refl A) b l m d d' c c' trace trace'
    (hd.trans (Category.id_comp _).symm) hc ht

end HodgeAtoms.Stack
