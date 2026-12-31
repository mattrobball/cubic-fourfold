module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_restriction.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.chart_triangle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility

public section
open CategoryTheory CategoryTheory.Sheaf Limits DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "D[" F "]" => Functor.mapDerivedCategory F
local notation "QF[" F "]" => Functor.mapDerivedCategoryFactors F
local notation "C[" F "]" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)

variable {C D B : Type w} [SmallCategory C] [SmallCategory D] [SmallCategory B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
  (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
  (l k : RingedToposMorphism R T)
  (a : RingedToposMorphism.Iso k l) (b : RingedToposMorphism.Iso k (f.comp g))
  (G : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (γ : (modulePullback.{w} R S f) ≅ G) (Δ : (ringedToposTotalLeftPullback.{w} R S f) ≅ D[G])

/-- Compatibility of a pair of ringed two-cells and composition with
the comparison for an exact model of the first pullback. -/
theorem markedChartCompositeCochain :
    letI : ((modulePullback.{w} R S f)).Additive := (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
    letI : ((modulePullback.{w} S T g)).Additive := (modulePullback_preserves_kflat_and_quasi_iso S T g).choose
    letI : ((modulePullback.{w} R T l)).Additive := (modulePullback_preserves_kflat_and_quasi_iso R T l).choose
    letI : ((modulePullback.{w} R T k)).Additive := (modulePullback_preserves_kflat_and_quasi_iso R T k).choose
    letI : ((modulePullback.{w} R T (f.comp g))).Additive := (modulePullback_preserves_kflat_and_quasi_iso R T (f.comp g)).choose
    letI : (((modulePullback.{w} R S f)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
    letI : (((modulePullback.{w} S T g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso S T g).choose_spec.2
    letI : (((modulePullback.{w} R T l)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R T l).choose_spec.2
    letI : (((modulePullback.{w} R T k)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R T k).choose_spec.2
    letI : (((modulePullback.{w} R T (f.comp g))).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R T (f.comp g)).choose_spec.2
    (∀ X, Δ.hom.app (Q.obj X) = ((ringedToposPullbackCochainComparison.{w} R S f)).app X ≫ Q.map ((NatTrans.mapHomologicalComplex γ.hom (ComplexShape.up ℤ)).app X) ≫
      (QF[G]).inv.app X) →
    ∀ X : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ,
      (totalPullbackTwoMorphismComparison.{w} (R := R) (S := T) (f := k) (f' := l) a).inv.app (Q.obj X) ≫
      (totalPullbackTwoMorphismComparison.{w} (R := R) (S := T) (f := k) (f' := f.comp g) b).hom.app (Q.obj X) ≫
      (totalPullbackCompositionComparison.{w} f g).hom.app (Q.obj X) ≫
      ((ringedToposTotalLeftPullback.{w} S T g)).map (Δ.hom.app (Q.obj X)) ≫ ((ringedToposTotalLeftPullback.{w} S T g)).map ((QF[G]).hom.app X) ≫
      ((ringedToposPullbackCochainComparison.{w} S T g)).app ((C[G]).obj X) =
      ((ringedToposPullbackCochainComparison.{w} R T l)).app X ≫ Q.map ((NatTrans.mapHomologicalComplex ((modulePullbackTwoIso.{w} (R := R) (S := T) (f := k) (f' := l) a).inv ≫
        (modulePullbackTwoIso.{w} (R := R) (S := T) (f := k) (f' := f.comp g) b).hom ≫ (modulePullbackCompIso f g).hom ≫
        Functor.whiskerRight γ.hom ((modulePullback.{w} S T g))) (ComplexShape.up ℤ)).app X) := by
  let : ((modulePullback.{w} R S f)).Additive := (modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  let : ((modulePullback.{w} S T g)).Additive := (modulePullback_preserves_kflat_and_quasi_iso S T g).choose
  let : ((modulePullback.{w} R T l)).Additive := (modulePullback_preserves_kflat_and_quasi_iso R T l).choose
  let : ((modulePullback.{w} R T k)).Additive := (modulePullback_preserves_kflat_and_quasi_iso R T k).choose
  let : ((modulePullback.{w} R T (f.comp g))).Additive := (modulePullback_preserves_kflat_and_quasi_iso R T (f.comp g)).choose
  let : (((modulePullback.{w} R S f)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  let : (((modulePullback.{w} S T g)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso S T g).choose_spec.2
  let : (((modulePullback.{w} R T l)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R T l).choose_spec.2
  let : (((modulePullback.{w} R T k)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R T k).choose_spec.2
  let : (((modulePullback.{w} R T (f.comp g))).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh).HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
      (modulePullback_preserves_kflat_and_quasi_iso R T (f.comp g)).choose_spec.2
  intro hΔ X
  have hn := ((ringedToposPullbackCochainComparison.{w} S T g)).naturality ((NatTrans.mapHomologicalComplex γ.hom (ComplexShape.up ℤ)).app X)
  simp only [Functor.comp_map] at hn
  have h₁ := ringedToposCochainComparison_twoIso a X
  have h₂ := ringedToposCochainComparison_twoIso b X
  have h₃ := ringedToposCochainComparison_comp f g X
  let A := totalPullbackTwoMorphismComparison.{w} (R := R) (S := T) (f := k) (f' := l) a
  let B := Q.mapIso ((NatIso.mapHomologicalComplex (modulePullbackTwoIso.{w} (R := R) (S := T) (f := k) (f' := l) a)
    (ComplexShape.up ℤ)).app X)
  have ha : A.inv.app (Q.obj X) ≫ ((ringedToposPullbackCochainComparison.{w} R T k)).app X = ((ringedToposPullbackCochainComparison.{w} R T l)).app X ≫ B.inv := by
    rw [← cancel_epi (A.hom.app _), A.hom_inv_id_app_assoc, ← Category.assoc]
    exact (B.comp_inv_eq.mpr h₁).symm
  have he := hΔ X
  rw [← Category.assoc] at he
  have he' := ((QF[G]).app X).eq_comp_inv.mp he
  simp only [Iso.app_hom] at he'
  rw [← Functor.map_comp_assoc, he', Functor.map_comp, Category.assoc, hn, reassoc_of% h₃,
    reassoc_of% h₂, reassoc_of% ha]
  dsimp only [B, Functor.mapIso_inv, Iso.app_inv]
  simp only [← Q.map_comp]
  congr 2

end HodgeAtoms.Stack
