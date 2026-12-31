module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.homology_commute
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryEquivalence
import StacksFrontier.CategoryTheory.Sites.Cohomology.LowerShriek.ULiftDerivedLowerShriekComparison

public section
namespace HodgeAtoms.Stack

open CategoryTheory Opposite Limits

universe u u' v v' w t

/-- Quasi-coherence of homology is preserved and reflected by the derived functor
`E.functor.mapDerivedCategory`. -/
theorem stacks08F4SliceSchemeTransportsMapDerivedQcIff
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{w}]
    [∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{w}]
    [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasPullbacks C] [HasPullbacks D]
    (e : C ≌ D)
    [e.functor.IsContinuous J K] [e.inverse.IsContinuous K J]
    [e.functor.IsCocontinuous J K] [e.inverse.IsCocontinuous K J]
    [e.functor.IsLeftAdjoint] [e.inverse.IsLeftAdjoint]
    [∀ X : C, (Over.post (X := X) e.functor).IsContinuous (J.over X) (K.over _)]
    [∀ X : D, (Over.post (X := X) e.inverse).IsContinuous (K.over X) (J.over _)]
    (φ : S ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{w} K J).obj R)
    [IsIso φ]
    (ψ : R ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} J K).obj S)
    [IsIso ψ]
    (ηφ : (SheafOfModules.pushforward.{w} φ).obj (SheafOfModules.unit R) ≅
      SheafOfModules.unit S)
    (ηψ : (SheafOfModules.pushforward.{w} ψ).obj (SheafOfModules.unit S) ≅
      SheafOfModules.unit R)
    (E : SheafOfModules.{w} R ≌ SheafOfModules.{w} S)
    [E.functor.Additive]
    [E.functor.IsEquivalence]
    (hEfun : E.functor ≅ SheafOfModules.pushforward.{w} φ)
    (hEinv : E.inverse ≅ SheafOfModules.pushforward.{w} ψ)
    [HasDerivedCategory.{t} (SheafOfModules.{w} R)]
    [HasDerivedCategory.{t} (SheafOfModules.{w} S)] :
    ∀ (M : DerivedCategory.{t} (SheafOfModules.{w} R)) (j : ℤ),
      SheafOfModules.isQuasicoherent R
          ((DerivedCategory.homologyFunctor (SheafOfModules.{w} R) j).obj M) ↔
        SheafOfModules.isQuasicoherent S
          ((DerivedCategory.homologyFunctor (SheafOfModules.{w} S) j).obj
            (E.functor.mapDerivedCategory.obj M)) := by
  have hQCφ : ∀ M : SheafOfModules.{w} R, SheafOfModules.isQuasicoherent R M →
      SheafOfModules.isQuasicoherent S
        ((SheafOfModules.pushforward.{w} φ).obj M) := by
    intro M hM
    have : M.IsQuasicoherent := hM
    exact SheafOfModules.isQuasicoherent_pushforward_of_isLeftAdjoint e.inverse φ ηφ
  have hQCψ : ∀ N : SheafOfModules.{w} S, SheafOfModules.isQuasicoherent S N →
      SheafOfModules.isQuasicoherent R
        ((SheafOfModules.pushforward.{w} ψ).obj N) := by
    intro N hN
    have : N.IsQuasicoherent := hN
    exact SheafOfModules.isQuasicoherent_pushforward_of_isLeftAdjoint e.functor ψ ηψ
  intro M j
  obtain ⟨isoH⟩ := (Stacks.CategoryTheory.Functor.nonempty_homology_mapDerivedCategory_obj_iso E.functor) M j
  constructor
  · intro h
    have h1 : SheafOfModules.isQuasicoherent S
        (E.functor.obj ((DerivedCategory.homologyFunctor
          (SheafOfModules.{w} R) j).obj M)) :=
      (SheafOfModules.isQuasicoherent S).prop_of_iso
        (hEfun.app _).symm (hQCφ _ h)
    exact (SheafOfModules.isQuasicoherent S).prop_of_iso isoH.symm h1
  · intro h
    have h1 : SheafOfModules.isQuasicoherent S
        (E.functor.obj ((DerivedCategory.homologyFunctor
          (SheafOfModules.{w} R) j).obj M)) :=
      (SheafOfModules.isQuasicoherent S).prop_of_iso isoH h
    have h2 : SheafOfModules.isQuasicoherent R
        (E.inverse.obj (E.functor.obj ((DerivedCategory.homologyFunctor
          (SheafOfModules.{w} R) j).obj M))) :=
      (SheafOfModules.isQuasicoherent R).prop_of_iso
        (hEinv.app _).symm (hQCψ _ h1)
    exact (SheafOfModules.isQuasicoherent R).prop_of_iso
      (E.unitIso.app _).symm h2

/-- For an equivalence of ringed sites whose module equivalence is induced by the two
module pushforwards along the site equivalence, the induced equivalence of derived
categories preserves and reflects quasi-coherence of homology in every degree. -/
@[blueprint "stacks_08F4_slice_scheme_transports_qc_equivalence"]
theorem stacks08F4SliceSchemeTransportsQcEquivalence
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}
    [∀ X : C, HasSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, HasWeakSheafify (J.over X) AddCommGrpCat.{w}]
    [∀ X : C, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ X : D, HasSheafify (K.over X) AddCommGrpCat.{w}]
    [∀ X : D, HasWeakSheafify (K.over X) AddCommGrpCat.{w}]
    [∀ X : D, (K.over X).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasPullbacks C] [HasPullbacks D]
    (e : C ≌ D)
    [e.functor.IsContinuous J K] [e.inverse.IsContinuous K J]
    [e.functor.IsCocontinuous J K] [e.inverse.IsCocontinuous K J]
    [e.functor.IsLeftAdjoint] [e.inverse.IsLeftAdjoint]
    [∀ X : C, (Over.post (X := X) e.functor).IsContinuous (J.over X) (K.over _)]
    [∀ X : D, (Over.post (X := X) e.inverse).IsContinuous (K.over X) (J.over _)]
    (φ : S ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{w} K J).obj R)
    [IsIso φ]
    (ψ : R ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} J K).obj S)
    [IsIso ψ]
    (ηφ : (SheafOfModules.pushforward.{w} φ).obj (SheafOfModules.unit R) ≅
      SheafOfModules.unit S)
    (ηψ : (SheafOfModules.pushforward.{w} ψ).obj (SheafOfModules.unit S) ≅
      SheafOfModules.unit R)
    (E : SheafOfModules.{w} R ≌ SheafOfModules.{w} S)
    [E.functor.Additive]
    (hEfun : E.functor ≅ SheafOfModules.pushforward.{w} φ)
    (hEinv : E.inverse ≅ SheafOfModules.pushforward.{w} ψ)
    [HasDerivedCategory.{t} (SheafOfModules.{w} R)]
    [HasDerivedCategory.{t} (SheafOfModules.{w} S)] :
    ∃ Θ : DerivedCategory.{t} (SheafOfModules.{w} R) ≌
        DerivedCategory.{t} (SheafOfModules.{w} S),
      Nonempty (Θ.functor ≅ E.functor.mapDerivedCategory) ∧
      ∀ (M : DerivedCategory.{t} (SheafOfModules.{w} R)) (j : ℤ),
        SheafOfModules.isQuasicoherent R
            ((DerivedCategory.homologyFunctor (SheafOfModules.{w} R) j).obj M) ↔
          SheafOfModules.isQuasicoherent S
            ((DerivedCategory.homologyFunctor (SheafOfModules.{w} S) j).obj
              (Θ.functor.obj M)) := by
  have : E.functor.IsEquivalence := E.isEquivalence_functor
  have : E.functor.mapDerivedCategory.IsEquivalence :=
    Stacks.Injectives.mapDerivedCategory_isEquivalence E.functor
  exact ⟨E.functor.mapDerivedCategory.asEquivalence, ⟨Iso.refl _⟩,
    stacks08F4SliceSchemeTransportsMapDerivedQcIff e φ ψ ηφ ηψ E hEfun hEinv⟩

end HodgeAtoms.Stack
