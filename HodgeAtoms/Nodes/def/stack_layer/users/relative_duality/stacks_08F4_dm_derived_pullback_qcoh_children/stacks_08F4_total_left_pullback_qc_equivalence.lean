module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_slice_scheme_transports_qc_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import StacksFrontier.Algebra.Homology.DerivedCategory.LeftDerivedOfExactFunctor
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence

public section
namespace HodgeAtoms.Stack

open CategoryTheory Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

set_option backward.isDefEq.respectTransparency false in
/-- If the ordinary module pullback along a ringed-topos morphism is isomorphic to an
exact functor `G`, the total left derived pullback is the derived functor `G` induces. -/
theorem stacks08F4TotalLeftPullbackIsoMapDerivedCategory
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (f : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (G : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (e : Sheaf.modulePullback R S f ≅ G) :
    Nonempty (Sheaf.ringedToposTotalLeftPullback R S f ≅ G.mapDerivedCategory) := by
  let P := Sheaf.modulePullback R S f
  let : P.Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S f).choose
  let A := SheafOfModules.{w} (ringCatSheaf R)
  let B := SheafOfModules.{w} (ringCatSheaf S)
  let c := ComplexShape.up ℤ
  let H := P.mapHomotopyCategory c ⋙ DerivedCategory.Qh (C := B)
  let Qh := DerivedCategory.Qh (C := A)
  let W := HomotopyCategory.quasiIso A c
  let : H.HasLeftDerivedFunctor W :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S f).choose_spec.2
  let LF := Sheaf.ringedToposTotalLeftPullback R S f
  let α : Qh ⋙ LF ⟶ H := H.totalLeftDerivedCounit Qh W
  have hRK : LF.IsRightKanExtension α :=
    (H.totalLeftDerived Qh W).isLeftDerivedFunctor_iff_isRightKanExtension α W |>.mp inferInstance
  have : LF.IsLeftDerivedFunctor α W :=
    (LF.isLeftDerivedFunctor_iff_isRightKanExtension α W).mpr hRK
  exact ⟨Stacks.Homology.leftDerivedIsoMapDerivedCategoryOfIso P G LF α e⟩

/-- The total left pullback along a ringed-topos morphism, whose module pullback is the
equivalence `E` induced in both directions by the module pushforwards of a ringed-site
equivalence, is that equivalence's derived functor and preserves and reflects
quasi-coherence of homology. -/
@[blueprint "stacks_08F4_total_left_pullback_qc_equivalence"]
theorem stacks08F4TotalLeftPullbackQcEquivalence
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{w}]
    [∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{w}]
    [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [HasPullbacks C] [HasPullbacks D]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (e : C ≌ D)
    [e.functor.IsContinuous J K] [e.inverse.IsContinuous K J]
    [e.functor.IsCocontinuous J K] [e.inverse.IsCocontinuous K J]
    [e.functor.IsLeftAdjoint] [e.inverse.IsLeftAdjoint]
    [∀ X : C, (Over.post (X := X) e.functor).IsContinuous (J.over X) (K.over _)]
    [∀ X : D, (Over.post (X := X) e.inverse).IsContinuous (K.over X) (J.over _)]
    (φ : ringCatSheaf S ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{w} K J).obj
      (ringCatSheaf R))
    [IsIso φ]
    (ψ : ringCatSheaf R ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} J K).obj
      (ringCatSheaf S))
    [IsIso ψ]
    (ηφ : (SheafOfModules.pushforward.{w} φ).obj (SheafOfModules.unit (ringCatSheaf R)) ≅
      SheafOfModules.unit (ringCatSheaf S))
    (ηψ : (SheafOfModules.pushforward.{w} ψ).obj (SheafOfModules.unit (ringCatSheaf S)) ≅
      SheafOfModules.unit (ringCatSheaf R))
    (E : SheafOfModules.{w} (ringCatSheaf R) ≌ SheafOfModules.{w} (ringCatSheaf S))
    [E.functor.Additive] [E.functor.IsEquivalence]
    (hEfun : E.functor ≅ SheafOfModules.pushforward.{w} φ)
    (hEinv : E.inverse ≅ SheafOfModules.pushforward.{w} ψ)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (f : Sheaf.RingedToposMorphism R S)
    (hPull : Sheaf.modulePullback R S f ≅ E.functor) :
    ∃ Θ : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)) ≌
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S)),
      Nonempty (Θ.functor ≅ Sheaf.ringedToposTotalLeftPullback R S f) ∧
      Nonempty (Θ.functor ≅ E.functor.mapDerivedCategory) ∧
      ∀ (M : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))) (j : ℤ),
        SheafOfModules.isQuasicoherent (ringCatSheaf R)
            ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf R)) j).obj M) ↔
          SheafOfModules.isQuasicoherent (ringCatSheaf S)
            ((DerivedCategory.homologyFunctor (SheafOfModules.{w} (ringCatSheaf S)) j).obj
              (Θ.functor.obj M)) := by
  obtain ⟨iso⟩ :=
    stacks08F4TotalLeftPullbackIsoMapDerivedCategory R S f E.functor hPull
  have : E.functor.mapDerivedCategory.IsEquivalence :=
    Stacks.Injectives.mapDerivedCategory_isEquivalence E.functor
  refine ⟨E.functor.mapDerivedCategory.asEquivalence, ⟨iso.symm⟩, ⟨Iso.refl _⟩, ?_⟩
  intro M j
  exact stacks08F4SliceSchemeTransportsMapDerivedQcIff e φ ψ ηφ ηψ E hEfun hEinv M j

end HodgeAtoms.Stack
