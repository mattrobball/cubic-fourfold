module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Double
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.map_complex_iso_double_of_support

public section

open CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u w w'

/-- The derived pullback of a transported two-term finite locally free complex is the
two-term complex of any map isomorphic to the pulled-back differential. -/
@[blueprint "total_pullback_double_of_support"]
theorem nonempty_totalLeftPullback_iso_double_of_support
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    (v : Sheaf.RingedToposMorphism R T)
    {A : Type w} [Category.{w'} A] [HasZeroMorphisms A]
    (G : A ⥤ SheafOfModules.{u} (ringCatSheaf R)) [G.PreservesZeroMorphisms]
    (Kc : CochainComplex A ℤ) (hz : ∀ i : ℤ, i ≠ 0 → i ≠ 1 → IsZero (Kc.X i))
    (hflf : ∀ i : ℤ, 0 ≤ i → i ≤ 1 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (G.obj (Kc.X i)))
    {A₀ A₁ : A} (φ : A₀ ⟶ A₁) (e₀ : A₀ ≅ Kc.X 0) (e₁ : A₁ ≅ Kc.X 1)
    (hd : φ = e₀.hom ≫ Kc.d 0 1 ≫ e₁.inv)
    {Y₀ Y₁ : SheafOfModules.{u} (ringCatSheaf T)} (g : Y₀ ⟶ Y₁)
    (a₀ : (Sheaf.modulePullback R T v).obj (G.obj A₀) ≅ Y₀)
    (a₁ : (Sheaf.modulePullback R T v).obj (G.obj A₁) ≅ Y₁)
    (hn : (Sheaf.modulePullback R T v).map (G.map φ) ≫ a₁.hom = a₀.hom ≫ g) :
    Nonempty ((Sheaf.ringedToposTotalLeftPullback R T v).obj
        (DerivedCategory.Q.obj ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kc)) ≅
      DerivedCategory.Q.obj
        (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) g (by decide))) := by
  haveI : (Sheaf.modulePullback R T v).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R T v).choose
  have h := boundedFiniteLocallyFreeCochainComparisonIso R T v
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kc) 0 1
    (fun i hi => G.map_isZero (hz i (by omega) (by omega))) (fun i h0 h1 => hflf i h0 h1)
  have h1 := @asIso _ _ _ _ ((Sheaf.ringedToposPullbackCochainComparison R T v).app
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj Kc)) h
  have h2 := nonempty_mapComplex_iso_double_of_support (G ⋙ Sheaf.modulePullback R T v) Kc hz
    φ e₀ e₁ hd g a₀ a₁ hn
  exact ⟨h1 ≪≫ DerivedCategory.Q.mapIso h2.some⟩

end HodgeAtoms
