module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

/-- Two commuting triangles over a commuting square of isomorphisms. -/
private theorem square_of_sides {A : Type*} [Category* A] {N P A₁ A₂ W₁ W₂ Z₁ Z₂ : A}
    (c₁ : P ≅ A₁) (c₂ : N ≅ A₂) (t : N ≅ P) {r₁ : A₁ ⟶ Z₁} {r₂ : A₂ ⟶ Z₂} {s₁ : P ⟶ W₁}
    {s₂ : N ⟶ W₂} (k₁ : W₁ ≅ Z₁) (k₂ : W₂ ⟶ Z₂) (τ : W₂ ≅ W₁) (h₁ : c₁.hom ≫ r₁ = s₁ ≫ k₁.hom)
    (h₂ : c₂.hom ≫ r₂ = s₂ ≫ k₂) (ht : t.hom ≫ s₁ = s₂ ≫ τ.hom) :
    (c₁.inv ≫ t.inv ≫ c₂.hom) ≫ r₂ = r₁ ≫ k₁.inv ≫ τ.inv ≫ k₂ := by
  have e₁ : c₁.inv ≫ s₁ = r₁ ≫ k₁.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, h₁, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have e₂ : t.inv ≫ s₂ = s₁ ≫ τ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ht, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Category.assoc, Category.assoc, h₂, reassoc_of% e₂, reassoc_of% e₁]

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

/-- On a complex of modules, the comparison of the derived pullbacks along the two sides of a
commuting square of ringed topoi is the comparison of the termwise pullbacks, up to the maps from
the derived to the termwise pullbacks. -/
theorem ringedToposDerivedPullbackSquareIso_cochain
    (X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    letI : (modulePullback R S f).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : (modulePullback R' S' f').Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R' S' f').choose
    letI : (modulePullback R R' h).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R R' h).choose
    letI : (modulePullback S S' g).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso S S' g).choose
    letI : (modulePullback R S' (f.comp g)).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S' (f.comp g)).choose
    letI : (modulePullback R S' (h.comp f')).Additive :=
      (modulePullback_preserves_kflat_and_quasi_iso R S' (h.comp f')).choose
    (ringedToposDerivedPullbackSquareIso f f' h g e).hom.app (DerivedCategory.Q.obj X) ≫
        (ringedToposTotalLeftPullback S S' g).map ((ringedToposPullbackCochainComparison R S f).app X) ≫
        (ringedToposPullbackCochainComparison S S' g).app
          (((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj X) =
      ((ringedToposTotalLeftPullback R' S' f').map
          ((ringedToposPullbackCochainComparison R R' h).app X) ≫
        (ringedToposPullbackCochainComparison R' S' f').app
          (((modulePullback R R' h).mapHomologicalComplex (ComplexShape.up ℤ)).obj X)) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (modulePullbackCompIso h f')
          (ComplexShape.up ℤ)).inv.app X) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (modulePullbackTwoIso.{w} (R := R) (S := S')
          (f := f.comp g) (f' := h.comp f') e)
          (ComplexShape.up ℤ)).inv.app X) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (modulePullbackCompIso f g)
          (ComplexShape.up ℤ)).hom.app X) := by
  let _ : (modulePullback R S f).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  let _ : (modulePullback R' S' f').Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R' S' f').choose
  let _ : (modulePullback R R' h).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R R' h).choose
  let _ : (modulePullback S S' g).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso S S' g).choose
  let _ : (modulePullback R S' (f.comp g)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S' (f.comp g)).choose
  let _ : (modulePullback R S' (h.comp f')).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S' (h.comp f')).choose
  let _ : ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  let _ : ((modulePullback R' S' f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R' S' f').choose_spec.2
  let _ : ((modulePullback R R' h).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R R' h).choose_spec.2
  let _ : ((modulePullback S S' g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso S S' g).choose_spec.2
  let _ : ((modulePullback R S' (f.comp g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S' (f.comp g)).choose_spec.2
  let _ : ((modulePullback R S' (h.comp f')).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).HasLeftDerivedFunctor (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso R S' (h.comp f')).choose_spec.2
  exact square_of_sides ((totalPullbackCompositionComparison h f').app _)
    ((totalPullbackCompositionComparison f g).app _)
    ((totalPullbackTwoMorphismComparison e).app _)
    (DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex (modulePullbackCompIso h f')
      (ComplexShape.up ℤ)).app X)) _
    (DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex (modulePullbackTwoIso.{w} (R := R) (S := S')
          (f := f.comp g) (f' := h.comp f') e)
      (ComplexShape.up ℤ)).app X))
    (ringedToposCochainComparison_comp h f' X) (ringedToposCochainComparison_comp f g X)
    (ringedToposCochainComparison_twoIso e X)

end HodgeAtoms.Stack
