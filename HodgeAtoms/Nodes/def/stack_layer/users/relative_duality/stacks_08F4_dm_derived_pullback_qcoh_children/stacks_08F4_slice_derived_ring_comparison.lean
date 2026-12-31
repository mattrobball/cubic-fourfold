module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.homology_commute
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.map_derived_category_right_unitor_transport
import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_derived_pullback_iso

public section
namespace HodgeAtoms.Stack

open CategoryTheory Opposite Limits

universe u w v

/-- The identity functor of the slice module category, derived from the arbitrary localization
into the site localization. The two `HasDerivedCategory` arguments are the source and target
choices; exactness of the identity is supplied inside the definition. -/
noncomputable def stacks08F4SliceDerivedIdentity
    {C : Type u} [Category.{u, u} C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{u}) (U : C)
    [HasSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hW : HasDerivedCategory.{w} (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U)))
    (hU : HasDerivedCategory.{u} (SheafOfModules.{u}
      (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))) :
    DerivedCategory.{w} (SheafOfModules.{u}
        ((TauCeti.SheafOfModules.ringCatSheaf R).over U)) ⥤
      DerivedCategory.{u} (SheafOfModules.{u}
        (TauCeti.SheafOfModules.ringCatSheaf (R.over U))) :=
  @Functor.mapDerivedCategory
    (SheafOfModules.{u} ((TauCeti.SheafOfModules.ringCatSheaf R).over U)) _ _ hW
    (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf (R.over U))) _ _ hU
    (𝟭 (SheafOfModules.{u} ((TauCeti.SheafOfModules.ringCatSheaf R).over U)))
    (inferInstanceAs ((𝟭 (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U))).Additive))
    (inferInstanceAs (PreservesFiniteLimits (𝟭 (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U)))))
    (inferInstanceAs (PreservesFiniteColimits (𝟭 (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U)))))

/-- Equivalence of the two definitionally equal slice derived categories, together with the
identification of its functor with `stacks08F4SliceDerivedIdentity` and the homology and
quasi-coherence comparisons. -/
structure Stacks08F4SliceDerivedRingComparisonData
    {C : Type u} [Category.{u, u} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u}) (U : C)
    [HasSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : Over U, HasSheafify ((J.over U).over X) AddCommGrpCat.{u}]
    [∀ X : Over U, ((J.over U).over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (hW : HasDerivedCategory.{w} (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U)))
    (hU : HasDerivedCategory.{u} (SheafOfModules.{u}
      (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))) where
  tau : DerivedCategory.{w} (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U)) ≌
    DerivedCategory.{u} (SheafOfModules.{u}
      (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))
  witness : tau.functor ≅ stacks08F4SliceDerivedIdentity R U hW hU
  homology : ∀ j : ℤ, Nonempty (tau.functor ⋙
    DerivedCategory.homologyFunctor (SheafOfModules.{u}
      (TauCeti.SheafOfModules.ringCatSheaf (R.over U))) j ≅
    DerivedCategory.homologyFunctor (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U)) j ⋙
    𝟭 (SheafOfModules.{u} ((TauCeti.SheafOfModules.ringCatSheaf R).over U)))
  qc : ∀ (E : DerivedCategory.{w} (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U))) (j : ℤ),
    SheafOfModules.isQuasicoherent ((TauCeti.SheafOfModules.ringCatSheaf R).over U)
        ((DerivedCategory.homologyFunctor (SheafOfModules.{u}
          ((TauCeti.SheafOfModules.ringCatSheaf R).over U)) j).obj E) ↔
      SheafOfModules.isQuasicoherent
        (TauCeti.SheafOfModules.ringCatSheaf (R.over U))
        ((DerivedCategory.homologyFunctor (SheafOfModules.{u}
          (TauCeti.SheafOfModules.ringCatSheaf (R.over U))) j).obj
          (tau.functor.obj E))

/-- The data of `Stacks08F4SliceDerivedRingComparisonData`, built from the identity equivalence
of the two slice module categories. -/
noncomputable def stacks08F4SliceDerivedRingComparisonPack
    {C : Type u} [Category.{u, u} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u}) (U : C)
    [HasSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : Over U, HasSheafify ((J.over U).over X) AddCommGrpCat.{u}]
    [∀ X : Over U, ((J.over U).over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [hW : HasDerivedCategory.{w} (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U))]
    [hU : HasDerivedCategory.{u} (SheafOfModules.{u}
      (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))] :
    Stacks08F4SliceDerivedRingComparisonData R U hW hU := by
  let e : SheafOfModules.{u} ((TauCeti.SheafOfModules.ringCatSheaf R).over U) ≌
      SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf (R.over U)) :=
    CategoryTheory.Equivalence.refl
  letI : e.functor.Additive := inferInstanceAs
    ((𝟭 (SheafOfModules.{u} ((TauCeti.SheafOfModules.ringCatSheaf R).over U))).Additive)
  letI : PreservesFiniteLimits e.functor := inferInstanceAs
    (PreservesFiniteLimits (𝟭 (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U))))
  letI : PreservesFiniteColimits e.functor := inferInstanceAs
    (PreservesFiniteColimits (𝟭 (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U))))
  refine ⟨e.mapDerivedCategory, ?_, ?_, ?_⟩
  · rw [Equivalence.mapDerivedCategory_functor]
    exact Iso.refl _
  · intro j
    obtain ⟨isoH, -⟩ := homology_mapDerivedCategory e.functor j
    rw [Equivalence.mapDerivedCategory_functor]
    exact ⟨isoH⟩
  · intro E j
    obtain ⟨isoH, -⟩ := homology_mapDerivedCategory e.functor j
    rw [Equivalence.mapDerivedCategory_functor]
    have isoE := isoH.app E
    constructor
    · intro h
      exact (SheafOfModules.isQuasicoherent _).prop_of_iso isoE.symm h
    · intro h
      exact (SheafOfModules.isQuasicoherent _).prop_of_iso isoE h

/-- The two forms of the restricted ring sheaf on a slice site give equivalent
derived module categories, in independent derived-category universes: for a sheaf
`R` of commutative rings in universe `u` on a small site `(C, J)` and `U : C`, the
sheaf of rings `(ringCatSheaf R).over U` is definitionally the sheaf
`ringCatSheaf (R.over U)`, so the identity equivalence of the two module
categories induces, by termwise derived action, an equivalence between the
derived category in an arbitrary universe `w` for the first form and the derived
category in universe `u` for the second. The induced equivalence commutes with
homology by the homology comparison for the exact identity functor, and therefore
preserves and reflects quasi-coherence of homology in every degree. -/
@[blueprint "stacks_08F4_slice_derived_ring_comparison"]
theorem stacks08F4SliceDerivedRingComparison {C : Type u} [Category.{u, u} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u}) (U : C)
    [HasSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : Over U, HasSheafify ((J.over U).over X) AddCommGrpCat.{u}]
    [∀ X : Over U, ((J.over U).over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{w} (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U))]
    [HasDerivedCategory.{u} (SheafOfModules.{u}
      (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))] :
    ∃ tau : DerivedCategory.{w} (SheafOfModules.{u}
        ((TauCeti.SheafOfModules.ringCatSheaf R).over U)) ≌
      DerivedCategory.{u} (SheafOfModules.{u}
        (TauCeti.SheafOfModules.ringCatSheaf (R.over U))),
      (∀ (j : ℤ), Nonempty (tau.functor ⋙
          DerivedCategory.homologyFunctor (SheafOfModules.{u}
            (TauCeti.SheafOfModules.ringCatSheaf (R.over U))) j ≅
          DerivedCategory.homologyFunctor (SheafOfModules.{u}
            ((TauCeti.SheafOfModules.ringCatSheaf R).over U)) j ⋙
          𝟭 (SheafOfModules.{u} ((TauCeti.SheafOfModules.ringCatSheaf R).over U)))) ∧
      ∀ (E : DerivedCategory.{w} (SheafOfModules.{u}
          ((TauCeti.SheafOfModules.ringCatSheaf R).over U))) (j : ℤ),
        SheafOfModules.isQuasicoherent ((TauCeti.SheafOfModules.ringCatSheaf R).over U)
            ((DerivedCategory.homologyFunctor (SheafOfModules.{u}
              ((TauCeti.SheafOfModules.ringCatSheaf R).over U)) j).obj E) ↔
          SheafOfModules.isQuasicoherent
            (TauCeti.SheafOfModules.ringCatSheaf (R.over U))
            ((DerivedCategory.homologyFunctor (SheafOfModules.{u}
              (TauCeti.SheafOfModules.ringCatSheaf (R.over U))) j).obj
              (tau.functor.obj E)) := by
  let p := stacks08F4SliceDerivedRingComparisonPack (R := R) (U := U)
  exact ⟨p.tau, p.homology, p.qc⟩

attribute [-instance] SheafOfModules.instPreadditive in
/-- Restriction of modules along `overFunctor (ringCatSheaf R) U`, derived into an arbitrary
localization of the slice and then transported by the derived identity, agrees with restriction
derived directly into the site localization. Additivity of restriction is the binary-product
criterion for the abelian structure. -/
@[blueprint "stacks_08F4_slice_derived_ring_comparison_transport"]
noncomputable def stacks08F4SliceDerivedRingComparisonTransport
    {C : Type u} [Category.{u, u} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u}) (U : C)
    [HasSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [hW : HasDerivedCategory.{w} (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U))]
    [hU : HasDerivedCategory.{u} (SheafOfModules.{u}
      (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))]
    [hAb : Abelian (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))]
    [hBase : HasDerivedCategory.{v} (SheafOfModules.{u}
      (TauCeti.SheafOfModules.ringCatSheaf R))]
    [hFLim : PreservesFiniteLimits (SheafOfModules.overFunctor.{u}
      (TauCeti.SheafOfModules.ringCatSheaf R) U)]
    [hFCol : PreservesFiniteColimits (SheafOfModules.overFunctor.{u}
      (TauCeti.SheafOfModules.ringCatSheaf R) U)] :=
  letI : (SheafOfModules.overFunctor.{u}
      (TauCeti.SheafOfModules.ringCatSheaf R) U).Additive :=
    Functor.additive_of_preserves_binary_products _
  mapDerivedCategoryRightUnitorTransport hW hU
    (SheafOfModules.overFunctor.{u} (TauCeti.SheafOfModules.ringCatSheaf R) U)

/-- For one slice projection `r` whose module pullback is identified with restriction `F` of
modules to the slice, deriving `F` into an arbitrary localization of the slice and then
applying the ring-comparison equivalence of `stacks08F4SliceDerivedRingComparisonPack` is
naturally isomorphic to the total left derived pullback along `r`. -/
@[blueprint "stacks_08F4_slice_derived_projection_comparison"]
theorem stacks08F4SliceDerivedProjectionComparison
    {C : Type u} [Category.{u, u} C] [HasPullbacks C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (U : C)
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify (J.over U) AddCommGrpCat.{u}]
    [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ X : Over U, HasSheafify ((J.over U).over X) AddCommGrpCat.{u}]
    [∀ X : Over U, ((J.over U).over X).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{u}
      ((TauCeti.SheafOfModules.ringCatSheaf R).over U))]
    [HasDerivedCategory.{u} (SheafOfModules.{u}
      (TauCeti.SheafOfModules.ringCatSheaf (R.over U)))]
    [(SheafOfModules.overFunctor.{u} (TauCeti.SheafOfModules.ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{u}
      (TauCeti.SheafOfModules.ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{u}
      (TauCeti.SheafOfModules.ringCatSheaf R) U)]
    (r : Sheaf.RingedToposMorphism R (R.over U))
    (hr : Sheaf.modulePullback R (R.over U) r ≅
      SheafOfModules.overFunctor.{u} (TauCeti.SheafOfModules.ringCatSheaf R) U) :
    Nonempty ((SheafOfModules.overFunctor.{u}
        (TauCeti.SheafOfModules.ringCatSheaf R) U).mapDerivedCategory ⋙
        (stacks08F4SliceDerivedRingComparisonPack.{u, w} R U).tau.functor ≅
      Sheaf.ringedToposTotalLeftPullback R (R.over U) r) := by
  obtain ⟨b⟩ := stacks08F4SliceDerivedPullbackIso R U r hr
  exact ⟨Functor.isoWhiskerLeft _ (stacks08F4SliceDerivedRingComparisonPack.{u, w} R U).witness ≪≫
    stacks08F4SliceDerivedRingComparisonTransport.{u, w, u} R U ≪≫ b.symm⟩

end HodgeAtoms.Stack
