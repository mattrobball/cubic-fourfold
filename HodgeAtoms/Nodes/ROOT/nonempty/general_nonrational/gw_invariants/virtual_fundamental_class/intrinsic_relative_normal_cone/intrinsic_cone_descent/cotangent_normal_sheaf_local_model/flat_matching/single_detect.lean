module
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models.singlePullbackComparison_homology_isIso
public section
open CategoryTheory DerivedCategory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  (φ : Sheaf.RingedToposMorphism R S)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- An augmentation inducing an isomorphism on top cohomology retains
that property after derived pullback and comparison to ordinary pullback. -/
theorem chartSingle_detect (n : ℤ)
    {X : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))}
    {M : SheafOfModules.{w} (ringCatSheaf R)}
    (a : X ⟶ (singleFunctor _ n).obj M) (hX : DerivedCategory.IsLE X n)
    (ha : IsIso ((homologyFunctor _ n).map a)) :
    IsIso ((homologyFunctor _ n).map
      ((Sheaf.ringedToposTotalLeftPullback R S φ).map a ≫
        ringedToposSinglePullbackComparison φ n M)) := by
  let P : ObjectProperty (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) :=
    fun T => DerivedCategory.IsLE T n
  let X' : P.FullSubcategory := ⟨X, hX⟩
  let Y' : P.FullSubcategory := ⟨(singleFunctor _ n).obj M, by
    change DerivedCategory.IsLE _ _
    infer_instance⟩
  let m : X' ⟶ Y' := ObjectProperty.homMk a
  obtain ⟨e⟩ := homologyFunctor_ringedToposTotalLeftPullback_natural R S φ n
  have hn := e.hom.naturality m
  dsimp only [Functor.comp_map, ObjectProperty.ι_map] at hn
  have h : IsIso ((homologyFunctor _ n).map
      ((Sheaf.ringedToposTotalLeftPullback R S φ).map a) ≫ e.hom.app Y') := by
    rw [show (homologyFunctor _ n).map ((Sheaf.ringedToposTotalLeftPullback R S φ).map a) ≫
      e.hom.app Y' = e.hom.app X' ≫ (Sheaf.modulePullback R S φ).map
        ((homologyFunctor _ n).map a) from hn]
    infer_instance
  rw [Functor.map_comp]
  exact IsIso.comp_isIso' (IsIso.of_isIso_comp_right _ (e.hom.app Y'))
    (singlePullbackComparison_homology_isIso φ n M)
end HodgeAtoms.Stack
