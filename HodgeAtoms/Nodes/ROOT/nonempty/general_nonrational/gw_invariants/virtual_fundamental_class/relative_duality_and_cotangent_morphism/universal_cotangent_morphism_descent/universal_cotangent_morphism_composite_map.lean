module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_naturality

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

/-- Let `L` be a functor with projection morphisms `γ` to `R`, natural in both variables. The composite of
`d` with the inverse of `c`, the inverse projection morphism and the trace is natural for all morphisms of the
two cotangent objects, not only for isomorphisms. -/
theorem cotangentComposite_naturality_map {CU CM : Type u}
    [Category CU] [MonoidalCategory CU] [SymmetricCategory CU] [Category CM] [MonoidalCategory CM]
    [SymmetricCategory CM]
    (R : CU ⥤ CM) (L : CM ⥤ CU) (P : CotangentProjectionData R L)
    {A A' H H' X X' : CU} {K K' : CM} (α : A ≅ A') (b : H ≅ H') (l : X ⟶ X') (m : K ⟶ K')
    (d : A ⟶ X) (d' : A' ⟶ X') (c : L.obj K ⟶ X) (c' : L.obj K' ⟶ X') [IsIso c] [IsIso c']
    (τ : R.obj H ⟶ 𝟙_ CM) (τ' : R.obj H' ⟶ 𝟙_ CM) [IsIso (P.γ H K)] [IsIso (P.γ H' K')]
    (hd : d' = α.inv ≫ d ≫ l) (hc : L.map m ≫ c' = c ≫ l) (ht : R.map b.hom ≫ τ' = τ) :
    R.map (α.hom ⊗ₘ b.hom) ≫ R.map ((β_ A' H').hom ≫ (H' ◁ (d' ≫ inv c'))) ≫
        inv (P.γ H' K') ≫ (τ' ▷ K') ≫ (λ_ K').hom =
      (R.map ((β_ A H).hom ≫ (H ◁ (d ≫ inv c))) ≫ inv (P.γ H K) ≫ (τ ▷ K) ≫ (λ_ K).hom) ≫ m := by
  have hi : l ≫ inv c' = inv c ≫ L.map m := by
    rw [IsIso.comp_inv_eq, Category.assoc, hc, IsIso.inv_hom_id_assoc]
  have hk : (α.hom ⊗ₘ b.hom) ≫ (β_ A' H').hom ≫ (H' ◁ (d' ≫ inv c')) =
      ((β_ A H).hom ≫ (H ◁ (d ≫ inv c))) ≫ (b.hom ⊗ₘ L.map m) := by
    rw [← Category.assoc, BraidedCategory.braiding_naturality, Category.assoc, Category.assoc]
    congr 1
    rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, hd]
    congr 1
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [hi]
  have hg : R.map (b.hom ⊗ₘ L.map m) ≫ inv (P.γ H' K') = inv (P.γ H K) ≫ (R.map b.hom ⊗ₘ m) := by
    rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, cotangentTensorFactor b.hom (L.map m),
      R.map_comp, ← Category.assoc, P.nat_E, Category.assoc, P.nat_K, ← Category.assoc,
      ← cotangentTensorFactor]
  rw [← Category.assoc, ← R.map_comp, hk, R.map_comp, Category.assoc, ← Category.assoc (R.map (b.hom ⊗ₘ _)),
    hg, Category.assoc, cotangentTraceUnitor (R.map b.hom) m τ τ' ht]
  simp only [Category.assoc]

set_option backward.isDefEq.respectTransparency false

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)

/-- Two universal cotangent morphism composites are compared along any morphisms `l` and `m` of the cotangent
objects which are compatible with the differentials and the cotangent comparisons. -/
@[blueprint "HodgeAtoms.Stack.universalCotangentMorphismComposite_map"]
theorem universalCotangentMorphismComposite_map
    {U M : StackInGroupoids.{u}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (A A' H H' Lᵤ Lᵤ' : D[U]) (Lₘ Lₘ' : D[M])
    (α : A ≅ A') (b : H ≅ H') (l : Lᵤ ⟶ Lᵤ') (m : Lₘ ⟶ Lₘ')
    (d : A ⟶ Lᵤ) (d' : A' ⟶ Lᵤ')
    (c : (dmStackDerivedPullback π hM hU).obj Lₘ ⟶ Lᵤ)
    (c' : (dmStackDerivedPullback π hM hU).obj Lₘ' ⟶ Lᵤ')
    [IsIso c] [IsIso c']
    (trace : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H ⟶ 𝟙_ D[M])
    (trace' : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).obj H' ⟶ 𝟙_ D[M])
    [hγ : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H Lₘ)]
    [hγ' : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H' Lₘ')]
    (hd : d' = α.inv ≫ d ≫ l)
    (hc : (dmStackDerivedPullback π hM hU).map m ≫ c' = c ≫ l)
    (ht : (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).map b.hom ≫
      trace' = trace) :
    ∃ eps : (unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism π hM hU)).obj (A ⊗ H) ≅
      (unboundedTotalDirectImage
        (inducedEtaleRingedToposMorphism π hM hU)).obj (A' ⊗ H'),
      eps.hom ≫ universalCotangentMorphismComposite π hU hM A' H' Lᵤ' Lₘ' d' c' trace' =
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
  refine ⟨(unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)).mapIso (α ⊗ᵢ b), ?_⟩
  rw [universalCotangentMorphismComposite_def, universalCotangentMorphismComposite_def]
  exact cotangentComposite_naturality_map
    (unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU))
    (dmStackDerivedPullback π hM hU) P α b l m d d' c c' trace trace' hd hc ht

end HodgeAtoms.Stack
