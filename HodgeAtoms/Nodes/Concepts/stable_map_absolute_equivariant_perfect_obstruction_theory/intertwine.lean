module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_naturality

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

/-- On a common base changed curve, a linearization of the source differential
compatible with the relative cotangent comparison intertwines the two
base changes of the obstruction morphism. -/
theorem universalCotangentMorphismComposite_intertwine
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (A A' H Lᵤ Lᵤ' : D[U]) (Lₘ Lₘ' : D[M])
    (α : A ≅ A') (l : Lᵤ ≅ Lᵤ') (m : Lₘ ≅ Lₘ')
    (d : A ⟶ Lᵤ) (d' : A' ⟶ Lᵤ')
    (c : (dmStackDerivedPullback π hM hU).obj Lₘ ⟶ Lᵤ)
    (c' : (dmStackDerivedPullback π hM hU).obj Lₘ' ⟶ Lᵤ')
    [IsIso c] [IsIso c']
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶ 𝟙_ D[M])
    [hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H Lₘ)]
    [hγ' : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H Lₘ')]
    (hd : α.hom ≫ d' = d ≫ l.hom)
    (hc : (dmStackDerivedPullback π hM hU).map m.hom ≫ c' = c ≫ l.hom) :
    let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
    ∀ {E E' : D[M]} (b : E ⟶ R.obj (A ⊗ H)) (b' : E' ⟶ R.obj (A' ⊗ H))
      (φ : E ⟶ Lₘ) (φ' : E' ⟶ Lₘ') (z : E ⟶ E'),
      φ = b ≫ universalCotangentMorphismComposite π hU hM A H Lᵤ Lₘ d c trace →
      φ' = b' ≫ universalCotangentMorphismComposite π hU hM A' H Lᵤ' Lₘ' d' c' trace →
      z ≫ b' = b ≫ R.map (α.hom ▷ H) →
      φ ≫ m.hom = z ≫ φ' := by
  intro R E E' b b' φ φ' z hb hb' hz
  have h := universalCotangentMorphismComposite_naturality π hU hM A A' H H Lᵤ Lᵤ' Lₘ Lₘ'
    α (Iso.refl H) l m d d' c c' trace trace
    (by rw [← hd, Iso.inv_hom_id_assoc]) hc (by simp)
  rw [Iso.refl_hom, tensorHom_id] at h
  rw [hb, hb', Category.assoc, ← h, ← Category.assoc z, hz, Category.assoc]

end HodgeAtoms.Stack
