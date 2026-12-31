module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

section General

universe v w

variable {E : Type v} [Category.{w} E] [Abelian E] [HasDerivedCategory.{w} E]
  {L : DerivedCategory E} {M : E}

theorem isIso_conormalTruncationClass
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj L ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧)
    (hK : L.IsLE (-1)) :
    IsIso (homologyToSingleAddEquiv _ (-1) hK _ (conormalTruncationMap e)) := by
  rw [homologyToSingleAddEquiv_apply]
  have h₁ : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map
      ((DerivedCategory.TStructure.t.truncGEπ (-1)).app L)) :=
    DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app _ le_rfl
  have h₂ : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map (conormalTruncationMap e)) := by
    rw [conormalTruncationMap_def]
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  infer_instance

end General

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')

variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]

theorem exists_conormalKernelIso_of_cotangentMap
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ')) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ'))⟦(1 : ℤ)⟧}
    [IsIso (ringedToposCotangentMap φ φ' g a comm)]
    (he : isCotangentConormalTruncation φ e) (he' : isCotangentConormalTruncation φ' e') :
    ∃ c : (modulePullback B B' g).obj (cotangentKernelInQuotientRing φ) ≅
        cotangentKernelInQuotientRing φ',
      (∀ (V : C) (U : D) (p : (g.geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
        (s : (cotangentKernelInSourceRing φ).val.obj (op V))
        (s' : (cotangentKernelInSourceRing φ').val.obj (op U)),
        cotangentKernelSectionValue φ' s' =
            cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s) →
          (c.hom.val.app (op U)).hom (modulePullbackPointValue g _ p (cotangentKernelSectionClass φ s)) =
            cotangentKernelSectionClass φ' s') ∧
      ringedToposCotangentMap φ φ' g a comm ≫ conormalTruncationMap e' =
      (ringedToposTotalLeftPullback B B' g).map (conormalTruncationMap e) ≫
        ringedToposSinglePullbackComparison g (-1) _ ≫
        (DerivedCategory.singleFunctor _ (-1)).map c.hom := by

  obtain ⟨c, hc, eq⟩ := exists_conormalTruncationMap_baseChange φ φ' g a comm he he'
  have hK := isLE_of_conormalTruncation e
  have hK' := isLE_of_conormalTruncation e'
  have hF := (derivedPullbackTopHomology_isIso g _ (-1) hK).choose
  have hi := isIso_conormalTruncationClass e hK
  have h := congrArg (homologyToSingleAddEquiv _ (-1) hF _) eq
  rw [homologyToSingleAddEquiv_comp hK' hF,
      ← Category.assoc ((ringedToposTotalLeftPullback B B' g).map _),
      homologyToSingleAddEquiv_comp_single, homologyToSingleAddEquiv_pullback g (-1) hK hF] at h
  have : IsIso c := by
    have aux {X Y Z : SheafOfModules.{u + 1} (ringCatSheaf B')}
        (f : X ⟶ Y) (l : X ⟶ Z) (k : Y ⟶ Z) (w : l = f ≫ k)
        [IsIso f] [IsIso l] : IsIso k := by
      rw [← IsIso.inv_hom_id_assoc f k, ← w]
      infer_instance
    refine @aux _ _ _ _ _ c h ?_ ?_
    · exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _) (@Functor.map_isIso _ _ _ _ _ _ _ _ hi)
    · exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Functor.map_isIso _ _) (isIso_conormalTruncationClass e' hK')
  exact ⟨asIso c, hc, eq⟩

end HodgeAtoms.Stack
