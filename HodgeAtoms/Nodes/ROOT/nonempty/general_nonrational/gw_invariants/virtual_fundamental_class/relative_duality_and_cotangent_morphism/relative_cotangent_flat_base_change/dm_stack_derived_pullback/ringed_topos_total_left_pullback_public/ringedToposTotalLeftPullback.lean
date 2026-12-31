module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]


/-- For categories with Grothendieck topologies satisfying the sheaf hypotheses above,
this is the unbounded total left derived functor of the native degreewise module
pullback along a ringed-topos morphism, constructed from the flat-term K-flat
restriction and localization. The resolution comparison, roof functoriality,
composition and unit coherences, triangulated structure, t-structure behavior,
and exact-pullback homology comparison are recorded by the companion declarations.
No boundedness, quasi-coherence, stack, perfectness, or finiteness condition is
imposed on complexes or modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback"]
noncomputable def ringedToposTotalLeftPullback
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    :
    DerivedCategory (SheafOfModules.{w} (ringCatSheaf R)) ⥤
    DerivedCategory (SheafOfModules.{w} (ringCatSheaf S)) :=
  let α := (sheafCompose K (forget₂ CommRingCat RingCat.{w})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} K).inv.app (ringCatSheaf S)
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) α.hom)
  letI : (SheafOfModules.pushforward α).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) α).isRightAdjoint
  let hAdd := Classical.choose (modulePullback_preserves_kflat_and_quasi_iso R S φ)
  let h := Classical.choose_spec (modulePullback_preserves_kflat_and_quasi_iso R S φ)
  letI : (modulePullback R S φ).Additive := hAdd
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
        (ComplexShape.up ℤ)) := h.2
  Functor.totalLeftDerived
    ((modulePullback R S φ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh)
    (DerivedCategory.Qh)
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R))
      (ComplexShape.up ℤ))

end CategoryTheory.Sheaf
