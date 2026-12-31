module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor.derived_monoidal_structure
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.ringed_site_derived_flat_tensor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions_public.exists
import StacksFrontier.Homology.TensorComplex.Monoidal

public section

open CategoryTheory MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u w

set_option backward.isDefEq.respectTransparency false

attribute [local instance] derived_monoidal_structure

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})
  [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]

/-- The upper bounds of two complexes add under derived tensor product. -/
theorem derivedSheafTensor_isLE
    (X Y : DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) (a b : ℤ)
    (hx : X.IsLE a) (hy : Y.IsLE b) : (X ⊗ Y).IsLE (a + b) := by
  let A := SheafOfModules.{u} (ringCatSheaf R)
  letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive R
  obtain ⟨L, eL, hL⟩ := hx
  obtain ⟨M, eM, hM⟩ := hy
  obtain ⟨P, hp⟩ := (FlatKResolution.exists R).2 L a
    ((CochainComplex.isStrictlyLE_iff L a).mp hL)
  obtain ⟨Q, hq⟩ := (FlatKResolution.exists R).2 M b
    ((CochainComplex.isStrictlyLE_iff M b).mp hM)
  have hp' : P.P.IsStrictlyLE a := (CochainComplex.isStrictlyLE_iff _ _).mpr hp
  have hq' : Q.P.IsStrictlyLE b := (CochainComplex.isStrictlyLE_iff _ _).mpr hq
  have hi : IsIso (DerivedCategory.Q.map P.toK) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A _).mpr P.quasi_iso
  have hj : IsIso (DerivedCategory.Q.map Q.toK) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso A _).mpr Q.quasi_iso
  let eP := eL ≪≫ (asIso (DerivedCategory.Q.map P.toK)).symm
  let eQ := eM ≪≫ (asIso (DerivedCategory.Q.map Q.toK)).symm
  let e := (eP ⊗ᵢ eQ) ≪≫ ringedSiteDerivedFlatTensorIso R P.P Q.P
    ⟨P.kFlat, P.flat_terms⟩ ⟨Q.kFlat, Q.flat_terms⟩
  exact ⟨_, e, Stacks.TotalTensorComplex.tensor_isStrictlyLE P.P Q.P a b⟩

end HodgeAtoms.Stack
