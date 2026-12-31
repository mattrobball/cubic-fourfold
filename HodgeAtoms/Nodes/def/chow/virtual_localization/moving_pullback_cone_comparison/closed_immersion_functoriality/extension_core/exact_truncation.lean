module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

open HodgeAtoms.Stack CategoryTheory.Pretriangulated
namespace HodgeAtoms
universe u
variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {B : Sheaf J CommRingCat.{u + 1}} {B' : Sheaf K CommRingCat.{u + 1}}
  (g : RingedToposMorphism B B')
variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]


/-- A distinguished triangle gives the exact conormal sequence in degree
minus one, with the first term pulled back underived. -/
theorem coneSpecialization_exactTruncation
    {L : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B))}
    {M : SheafOfModules.{u + 1} (ringCatSheaf B)}
    (e : (DerivedCategory.TStructure.t.truncGE (-1)).obj L ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    {D E : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf B'))}
    {J K N : SheafOfModules.{u + 1} (ringCatSheaf B')}
    (d : (DerivedCategory.TStructure.t.truncGE (-1)).obj D ≅
      ((DerivedCategory.singleFunctor _ 0).obj J)⟦(1 : ℤ)⟧)
    (c : (DerivedCategory.TStructure.t.truncGE (-1)).obj E ≅
      ((DerivedCategory.singleFunctor _ 0).obj N)⟦(1 : ℤ)⟧)
    (a : (ringedToposTotalLeftPullback B B' g).obj L ⟶ D) (b : D ⟶ E)
    (δ : E ⟶ ((ringedToposTotalLeftPullback B B' g).obj L)⟦(1 : ℤ)⟧)
    (ht : Triangle.mk a b δ ∈ distTriang _)
    (i : (modulePullback B B' g).obj M ⟶ J) (q : J ⟶ K) (μ : K ⟶ N) [IsIso μ]
    (ha : a ≫ conormalTruncationMap d =
      (ringedToposTotalLeftPullback B B' g).map (conormalTruncationMap e) ≫
      ringedToposSinglePullbackComparison g (-1) M ≫ (DerivedCategory.singleFunctor _ (-1)).map i)
    (hb : b ≫ conormalTruncationMap c =
      conormalTruncationMap d ≫ (DerivedCategory.singleFunctor _ (-1)).map (q ≫ μ)) :
    ∃ w : i ≫ q = 0, (ShortComplex.mk i q w).Exact := by
  let H := DerivedCategory.homologyFunctor (SheafOfModules.{u + 1} (ringCatSheaf B')) (-1)
  let S := DerivedCategory.singleFunctorCompHomologyFunctorIso
    (SheafOfModules.{u + 1} (ringCatSheaf B')) (-1)
  have tr {A : Type (u+2)} [Category.{u+1} A] [Abelian A] [HasDerivedCategory.{u+1} A]
      {Y : DerivedCategory A} {Z : A}
      (y : (DerivedCategory.TStructure.t.truncGE (-1)).obj Y ≅
        ((DerivedCategory.singleFunctor A 0).obj Z)⟦(1 : ℤ)⟧) :
      IsIso ((DerivedCategory.homologyFunctor A (-1)).map (conormalTruncationMap y)) := by
    rw [conormalTruncationMap_def, Functor.map_comp, Functor.map_comp]
    have := DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app Y (le_refl (-1 : ℤ))
    infer_instance
  let t := (ringedToposTotalLeftPullback B B' g).map (conormalTruncationMap e) ≫
    ringedToposSinglePullbackComparison g (-1) M
  have hL := isLE_of_conormalTruncation e
  have hF := (derivedPullbackTopHomology_isIso g L (-1) hL).choose
  have hi : IsIso (homologyToSingleAddEquiv L (-1) hL M (conormalTruncationMap e)) := by
    rw [homologyToSingleAddEquiv_apply]
    have := tr e
    infer_instance
  have hx : IsIso (H.map t ≫ S.hom.app _) := by
    rw [← homologyToSingleAddEquiv_apply _ _ hF]
    unfold t
    rw [homologyToSingleAddEquiv_pullback g (-1) hL hF]
    infer_instance
  have hd := tr d
  have hc := tr c
  let x := asIso (H.map t ≫ S.hom.app _)
  let y := asIso (H.map (conormalTruncationMap d)) ≪≫ S.app J
  let z := asIso (H.map (conormalTruncationMap c)) ≪≫ S.app N ≪≫ (asIso μ).symm
  have l : x.hom ≫ i = H.map a ≫ y.hom := by
    change (H.map t ≫ S.hom.app _) ≫ i = H.map a ≫ H.map _ ≫ S.hom.app _
    have nat := S.hom.naturality i
    simp only [Functor.id_map, Functor.comp_map] at nat
    rw [Category.assoc, ← nat, ← Category.assoc (H.map a), ← H.map_comp, ha, H.map_comp, H.map_comp]
    simp only [H.map_comp, Category.assoc]
    rfl
  have r : y.hom ≫ q = H.map b ≫ z.hom := by
    apply (cancel_mono μ).mp
    rw [Category.assoc]
    change (H.map (conormalTruncationMap d) ≫ S.hom.app J) ≫ (q ≫ μ) = _
    simp only [z, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id]
    have nat := S.hom.naturality (q ≫ μ)
    simp only [Functor.id_map, Functor.comp_map] at nat
    rw [← nat, ← Category.assoc (H.map b), ← H.map_comp, hb, H.map_comp, Category.assoc]
    rfl
  have w : i ≫ q = 0 := by
    apply (cancel_epi x.hom).mp
    rw [← Category.assoc, l, Category.assoc, r, ← Category.assoc, ← H.map_comp,
      show a ≫ b = 0 from comp_distTriang_mor_zero₁₂ _ ht, H.map_zero, zero_comp, comp_zero]
  refine ⟨w, ?_⟩
  have exactH := DerivedCategory.HomologySequence.exact₂ _ ht (-1)
  exact ShortComplex.exact_of_iso (ShortComplex.isoMk x y z l r) exactH

end HodgeAtoms
