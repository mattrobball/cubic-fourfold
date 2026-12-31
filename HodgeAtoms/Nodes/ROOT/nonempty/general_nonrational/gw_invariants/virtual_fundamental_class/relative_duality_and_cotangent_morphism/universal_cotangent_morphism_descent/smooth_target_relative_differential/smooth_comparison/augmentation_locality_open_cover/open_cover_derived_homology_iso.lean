module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor

public section

namespace CategoryTheory.Sheaf

open CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- For an exact module pullback along a morphism of ringed topoi, the total left derived
pullback coincides on cohomology sheaves with the ordinary module pullback of the cohomology
sheaves, at the level of morphisms: a morphism `f` in the derived category induces an
isomorphism on the `n`-th cohomology sheaf of its total left derived pullback if and only if
the ordinary module pullback of the `n`-th cohomology sheaf of `f` is an isomorphism. -/
@[blueprint "smooth_etale_cotangent_comparison.augmentation_is_iso.locality.open_cover_derived_homology_iso"]
theorem ringedToposTotalLeftPullback_isIso_iff_homology
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(modulePullback R S φ).Additive]
    [PreservesFiniteLimits (modulePullback R S φ)]
    [PreservesFiniteColimits (modulePullback R S φ)]
    {A B : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))}
    (f : A ⟶ B) (n : ℤ) :
    IsIso ((DerivedCategory.homologyFunctor _ n).map
        ((ringedToposTotalLeftPullback R S φ).map f)) ↔
      IsIso ((modulePullback R S φ).map
        ((DerivedCategory.homologyFunctor _ n).map f)) := by
  have hStr := ringedToposTotalLeftPullback_structures R S φ
  obtain ⟨hIso, -⟩ := hStr.2.2
  let eLift : (modulePullback R S φ).mapDerivedCategory ≅ ringedToposTotalLeftPullback R S φ :=
    @asIso _ _ _ _ _ hIso
  let e : ringedToposTotalLeftPullback R S φ ⋙ DerivedCategory.homologyFunctor _ n ≅
      DerivedCategory.homologyFunctor _ n ⋙ modulePullback R S φ :=
    Functor.isoWhiskerRight eLift.symm _ ≪≫
      (Functor.mapDerivedCategoryCompHomologyFunctorIso (modulePullback R S φ)) n
  have hnat : (DerivedCategory.homologyFunctor _ n).map ((ringedToposTotalLeftPullback R S φ).map f) =
      e.hom.app A ≫ (modulePullback R S φ).map ((DerivedCategory.homologyFunctor _ n).map f) ≫
        e.inv.app B := by
    have h := e.hom.naturality f
    change (DerivedCategory.homologyFunctor _ n).map ((ringedToposTotalLeftPullback R S φ).map f) ≫
        e.hom.app B =
      e.hom.app A ≫ (modulePullback R S φ).map ((DerivedCategory.homologyFunctor _ n).map f) at h
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  rw [hnat]
  constructor
  · intro h
    have h1 : IsIso ((modulePullback R S φ).map ((DerivedCategory.homologyFunctor _ n).map f) ≫
        e.inv.app B) := by
      have : (modulePullback R S φ).map ((DerivedCategory.homologyFunctor _ n).map f) ≫ e.inv.app B =
          e.inv.app A ≫ e.hom.app A ≫
            (modulePullback R S φ).map ((DerivedCategory.homologyFunctor _ n).map f) ≫
            e.inv.app B := by
        simp
      rw [this]
      infer_instance
    have : (modulePullback R S φ).map ((DerivedCategory.homologyFunctor _ n).map f) =
        ((modulePullback R S φ).map ((DerivedCategory.homologyFunctor _ n).map f) ≫ e.inv.app B) ≫
          e.hom.app B := by simp
    rw [this]
    infer_instance
  · intro _
    infer_instance

end CategoryTheory.Sheaf
