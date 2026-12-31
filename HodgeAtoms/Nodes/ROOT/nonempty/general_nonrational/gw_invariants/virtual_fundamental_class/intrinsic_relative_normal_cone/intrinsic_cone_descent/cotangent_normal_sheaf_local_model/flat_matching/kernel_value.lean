module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option hygiene false in
set_option quotPrecheck false in
/-- The ring map `φ` as a map to the direct image along the identity. -/
local notation "RingMap" J:max φ:max B:max =>
  ((sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf B))

/-- The inverse normalized conormal identification gives the class of the
chosen polynomial cycle in the quotient by boundaries and splits the derived projection. -/
theorem exists_normalizedKernelProjection
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation φ e) :
    let ι := kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) (RingMap J φ B))
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B).hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B)).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    let η := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
        (RingMap J φ B)).unit.app (cotangentKernelInSourceRing φ)
    let L := cotangentCochainComplexOfSheafMap φ
    ∃ k : cotangentKernelInQuotientRing φ ≅ L.homology (-1),
      k.hom ≫ (DerivedCategory.homologyFunctorFactors _ (-1)).inv.app L ≫
        (DerivedCategory.homologyFunctor _ (-1)).map
          ((DerivedCategory.TStructure.t.truncGEπ (-1)).app (DerivedCategory.Q.obj L) ≫
            e.hom ≫ (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).app
              (cotangentKernelInQuotientRing φ)).hom) ≫
          (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).hom.app
            (cotangentKernelInQuotientRing φ) = 𝟙 _ ∧
      ∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
        φ.hom.app (op V) (ι.val.app (op V) s) = 0 ∧
        (L.pOpcycles (-1)).val.app (op V)
          (cotangentConormalCycleValue φ V (ι.val.app (op V) s)) =
        (L.homologyι (-1)).val.app (op V) (k.hom.val.app (op V) (η.val.app (op V) s)) := by
  intro ι
  let : (PresheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let : (SheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B)).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  intro η L
  let E := SheafOfModules.{w} (ringCatSheaf B)
  let H := DerivedCategory.homologyFunctor E (-1)
  let a := H.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
      (DerivedCategory.Q.obj L) ≫ e.hom ≫
        (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).app
          (cotangentKernelInQuotientRing φ)).hom) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).hom.app
          (cotangentKernelInQuotientRing φ)
  have ha : IsIso a := by
    have : IsIso (H.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (DerivedCategory.Q.obj L))) :=
      DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app _ le_rfl
    dsimp only [a]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  let i := (DerivedCategory.homologyFunctorFactors E (-1)).symm.app L ≪≫ asIso a
  refine ⟨i.symm, i.inv_hom_id, ?_⟩
  intro V s
  refine ⟨?_, ?_⟩
  · exact congrArg (fun f => f.val.app (op V) s) (kernel.condition
      (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) (RingMap J φ B)))
  obtain ⟨z, hz, hv⟩ := he.exists_homology_value φ V s
  have hv' : (L.homologyπ (-1) ≫ i.hom).val.app (op V) z = η.val.app (op V) s := hv
  rw [← hv', ← hz]
  have eq : L.iCycles (-1) ≫ L.pOpcycles (-1) =
      (L.homologyπ (-1) ≫ i.hom) ≫ i.inv ≫ L.homologyι (-1) := by simp
  exact congrArg (fun t => t.val.app (op V) z) eq

/-- The inverse normalized conormal identification gives the class of the
chosen polynomial cycle in the quotient by boundaries. -/
theorem exists_normalizedKernelHomology
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation φ e) :
    let ι := kernel.ι (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) (RingMap J φ B))
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B).hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B)).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    let η := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
        (RingMap J φ B)).unit.app (cotangentKernelInSourceRing φ)
    let L := cotangentCochainComplexOfSheafMap φ
    ∃ k : cotangentKernelInQuotientRing φ ≅ L.homology (-1),
      ∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
        φ.hom.app (op V) (ι.val.app (op V) s) = 0 ∧
        (L.pOpcycles (-1)).val.app (op V)
          (cotangentConormalCycleValue φ V (ι.val.app (op V) s)) =
        (L.homologyι (-1)).val.app (op V) (k.hom.val.app (op V) (η.val.app (op V) s)) := by
  intro ι
  let : (PresheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let : (SheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B)).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  intro η L
  obtain ⟨k, _, hk⟩ := exists_normalizedKernelProjection φ he
  exact ⟨k, hk⟩

/-- Maps out of any identified conormal module agree if they agree
on the images of all sections of the ideal. -/
theorem conormalKernelGenerators_ext
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    {M G : SheafOfModules.{w} (ringCatSheaf B)}
    (i : cotangentKernelInQuotientRing φ ≅ M) (b c : M ⟶ G) :
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B).hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B)).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    let η := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
        (RingMap J φ B)).unit.app (cotangentKernelInSourceRing φ)
    (∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
        b.val.app (op V) (i.hom.val.app (op V) (η.val.app (op V) s)) =
        c.val.app (op V) (i.hom.val.app (op V) (η.val.app (op V) s))) → b = c := by
  let : (PresheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B).hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let : (SheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B)).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  intro η h
  apply (cancel_epi i.hom).mp
  apply ((SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
    (RingMap J φ B)).homEquiv
    (cotangentKernelInSourceRing φ) G).injective
  refine (Adjunction.homEquiv_unit _ _ _ _).trans
    (Eq.trans ?_ (Adjunction.homEquiv_unit _ _ _ _).symm)
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro X
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  exact h X.unop s
end HodgeAtoms.Stack
