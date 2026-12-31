module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
import TauCeti.Algebra.Homology.DerivedCategory.TStructure

/-!
# Uniqueness of the conormal truncation map

Two identifications of the degree `≥ -1` truncation of the cotangent complex of a map of sheaves
of commutative rings with `I / I²[1]` that both satisfy the conormal-class normalization yield the
same morphism from the cotangent complex to `I / I²` placed in degree `-1`.
-/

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

/-- Two identifications of the degree `≥ -1` truncation of the cotangent complex of `φ` with
`(I/I²)[1]` that both respect conormal classes induce the same conormal truncation map. -/
theorem conormalTruncationMap_unique
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    {e e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation φ e)
    (he' : isCotangentConormalTruncation φ e') :
    conormalTruncationMap e = conormalTruncationMap e' := by
  have hK : (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)).IsLE (-1) :=
    isLE_of_conormalTruncation e
  apply (homologyToSingleAddEquiv _ (-1) hK _).injective
  let a := homologyToSingleAddEquiv _ (-1) hK _ (conormalTruncationMap e)
  let b := homologyToSingleAddEquiv _ (-1) hK _ (conormalTruncationMap e')
  have ha_eq : a = (DerivedCategory.homologyFunctor _ (-1)).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≫ e.hom ≫
        (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).app
          (cotangentKernelInQuotientRing φ)).hom) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).hom.app
        (cotangentKernelInQuotientRing φ) := by
    dsimp only [a]
    rw [homologyToSingleAddEquiv_apply, conormalTruncationMap_def]
  have hb_eq : b = (DerivedCategory.homologyFunctor _ (-1)).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≫ e'.hom ≫
        (((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).app
          (cotangentKernelInQuotientRing φ)).hom) ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-1)).hom.app
        (cotangentKernelInQuotientRing φ) := by
    dsimp only [b]
    rw [homologyToSingleAddEquiv_apply, conormalTruncationMap_def]
  have ha : IsIso a := by
    rw [ha_eq, Functor.map_comp, Functor.map_comp]
    have : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)))) :=
      DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app _ le_rfl
    infer_instance
  have hinv : inv a ≫ b = 𝟙 (cotangentKernelInQuotientRing φ) := by
    have : (PresheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B).hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    have : (SheafOfModules.pushforward.{w} (F := 𝟭 C) (RingMap J φ B)).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    let η := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
      (RingMap J φ B)).unit.app (cotangentKernelInSourceRing φ)
    have h_ext : ∀ (k k' : cotangentKernelInQuotientRing φ ⟶ cotangentKernelInQuotientRing φ),
        (∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
          (k.val.app (op V)).hom ((η.val.app (op V)).hom s) =
            (k'.val.app (op V)).hom ((η.val.app (op V)).hom s)) → k = k' := by
      intro k k' h
      apply ((SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C)
        (RingMap J φ B)).homEquiv
        (cotangentKernelInSourceRing φ) (cotangentKernelInQuotientRing φ)).injective
      refine (Adjunction.homEquiv_unit _ _ _ _).trans
        (Eq.trans ?_ (Adjunction.homEquiv_unit _ _ _ _).symm)
      apply SheafOfModules.hom_ext
      apply PresheafOfModules.hom_ext
      intro X
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro s
      exact h X.unop s
    have hcomp : ∀ {W X Y Z : SheafOfModules.{w} (ringCatSheaf B)}
        (p₁ : W ⟶ X) (p₂ : X ⟶ Y) (f g : Y ⟶ Z) [IsIso f],
        (p₁ ≫ p₂ ≫ f) ≫ inv f ≫ g = p₁ ≫ p₂ ≫ g := by
      intro W X Y Z p₁ p₂ f g _
      simp only [Category.assoc, IsIso.hom_inv_id_assoc]
    refine h_ext (inv a ≫ b) (𝟙 (cotangentKernelInQuotientRing φ)) fun V s => ?_
    obtain ⟨z₁, hz₁, hval₁⟩ := he.exists_homology_value φ V s
    obtain ⟨z₂, hz₂, hval₂⟩ := he'.exists_homology_value φ V s
    have hiCycles : Function.Injective
        (((cotangentCochainComplexOfSheafMap φ).iCycles (-1)).val.app (op V)) :=
      (ModuleCat.mono_iff_injective
        ((SheafOfModules.evaluation.{w} (ringCatSheaf B) (op V)).map
          ((cotangentCochainComplexOfSheafMap φ).iCycles (-1)))).mp inferInstance
    have hz : z₁ = z₂ := hiCycles (hz₁.trans hz₂.symm)
    subst hz
    rw [← ha_eq] at hval₁
    rw [← hb_eq] at hval₂
    exact (congrArg ((inv a ≫ b).val.app (op V)).hom hval₁.symm).trans
      ((congrArg (fun m => (m.val.app (op V)).hom z₁) (hcomp _ _ a b)).trans hval₂)
  show a = b
  rw [← Category.comp_id a, ← hinv, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

end HodgeAtoms.Stack
