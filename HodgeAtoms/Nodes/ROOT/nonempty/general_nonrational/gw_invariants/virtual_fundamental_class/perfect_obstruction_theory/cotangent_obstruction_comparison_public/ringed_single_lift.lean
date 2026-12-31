module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.ringedToposUnitSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.ringed_cochain_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.degreewise_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.single_derived

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf CategoryTheory.Functor
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w w₁ w₂

/-- Lift an abelian comparison through total pullback and identify
its single-complex components in every degree. -/
@[blueprint "HodgeAtoms.Stack.ringedToposComparison_on_singles"]
theorem ringedToposComparison_on_singles
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory.{w₁} A] [HasDerivedCategory.{w₂} B]
    (U : SheafOfModules.{w} (ringCatSheaf R) ⥤ A)
    [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    (V : SheafOfModules.{w} (ringCatSheaf S) ⥤ B)
    [V.Additive] [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (b : U ⋙ G ⟶ modulePullback R S φ ⋙ V) :
    ∃ θ : U.mapDerivedCategory ⋙ G.mapDerivedCategory ⟶
        ringedToposTotalLeftPullback R S φ ⋙ V.mapDerivedCategory,
      ∀ (n : ℤ) (M : SheafOfModules.{w} (ringCatSheaf R)),
        θ.app ((DerivedCategory.singleFunctor _ n).obj M) ≫
          V.mapDerivedCategory.map (ringedToposSinglePullbackComparison φ n M) ≫
          (V.mapDerivedCategorySingleFunctor n).hom.app ((modulePullback R S φ).obj M) =
        G.mapDerivedCategory.map ((U.mapDerivedCategorySingleFunctor n).hom.app M) ≫
          (G.mapDerivedCategorySingleFunctor n).hom.app (U.obj M) ≫
          (DerivedCategory.singleFunctor B n).map (b.app M) := by
  let F := modulePullback R S φ
  let : F.Additive := (modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  obtain ⟨β, hβ⟩ := degreewiseComparison_to_derived U V G F b
  obtain ⟨θ, hθ⟩ := ringedToposCochainLift R S φ V.mapDerivedCategory
    (U.mapDerivedCategory ⋙ G.mapDerivedCategory) β
  refine ⟨θ, fun n M => ?_⟩
  let X := (CochainComplex.singleFunctor _ n).obj M
  have h := (hθ X).trans (hβ X)
  rw [ringedToposSinglePullbackComparison_eq_comp R S φ, map_comp, Category.assoc,
    ← Category.assoc (θ.app _)]
  erw [h]
  simp only [Category.assoc]
  exact degreewiseComparison_to_derived_single U V G F b n M

end HodgeAtoms.Stack
