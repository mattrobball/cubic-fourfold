module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.boundary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison.natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.frame.exists_pre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.transpose

/-!
# Boundaries on a chart, read on frames
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u

section Sections

variable {D : Type (u + 1)} [SmallCategory D] {K : GrothendieckTopology D} {T : Sheaf K CommRingCat.{u + 1}}

/-- An isomorphism of modules is bijective on sections. -/
theorem module_app_bijective {X Y : SheafOfModules.{u + 1} (ringCatSheaf T)} (f : X ⟶ Y) (hf : IsIso f)
    (W : D) : Function.Bijective (fun a : X.val.obj (op W) => f.val.app (op W) a) := by
  have h₁ : ∀ a : X.val.obj (op W), (inv f).val.app (op W) (f.val.app (op W) a) = a := fun a =>
    congrArg (fun k : X ⟶ X => k.val.app (op W) a) (IsIso.hom_inv_id f)
  have h₂ : ∀ b : Y.val.obj (op W), f.val.app (op W) ((inv f).val.app (op W) b) = b := fun b =>
    congrArg (fun k : Y ⟶ Y => k.val.app (op W) b) (IsIso.inv_hom_id f)
  exact ⟨fun a a' h => (h₁ a).symm.trans ((congrArg (fun b => (inv f).val.app (op W) b) h).trans (h₁ a')),
    fun b => ⟨_, h₂ b⟩⟩

/-- If `u` is an isomorphism, `S` is injective on sections and `d = u ≫ g ≫ S`, then `S t` is in the image of `d`
exactly when `t` is in the image of `g`. -/
theorem exists_app_eq_iff {X Y Z Z' : SheafOfModules.{u + 1} (ringCatSheaf T)} (r : X ⟶ Y) (hr : IsIso r)
    (g : Y ⟶ Z) (S : Z ⟶ Z') (hS : IsIso S) (d : X ⟶ Z') (hd : d = r ≫ g ≫ S) (W : D)
    (t : Z.val.obj (op W)) :
    (∃ a : X.val.obj (op W), d.val.app (op W) a = S.val.app (op W) t) ↔
      ∃ a' : Y.val.obj (op W), g.val.app (op W) a' = t := by
  subst hd
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨r.val.app (op W) a, (module_app_bijective S hS W).1 ha⟩
  · rintro ⟨a', ha'⟩
    obtain ⟨a, ha⟩ := (module_app_bijective r hr W).2 a'
    refine ⟨a, ?_⟩
    exact congrArg (fun b => S.val.app (op W) b) ((congrArg (fun b => g.val.app (op W) b) ha).trans ha')

/-- In a commuting square whose vertical maps are isomorphisms, `t` is in the image of the upper map exactly when
its image is in the image of the lower map. -/
private theorem exists_app_eq_iff_of_square {X Y X' Y' : SheafOfModules.{u + 1} (ringCatSheaf T)} (g : X ⟶ Y)
    (k₀ : X ⟶ X') (h₀ : IsIso k₀) (k₁ : Y ⟶ Y') (h₁ : IsIso k₁) (r : X' ⟶ Y') (h : g ≫ k₁ = k₀ ≫ r) (W : D)
    (t : Y.val.obj (op W)) :
    (∃ a : X.val.obj (op W), g.val.app (op W) a = t) ↔
      ∃ b : X'.val.obj (op W), r.val.app (op W) b = k₁.val.app (op W) t := by
  have hs : ∀ a : X.val.obj (op W), k₁.val.app (op W) (g.val.app (op W) a) =
      r.val.app (op W) (k₀.val.app (op W) a) := fun a =>
    congrArg (fun k : X ⟶ Y' => k.val.app (op W) a) h
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨k₀.val.app (op W) a, (hs a).symm⟩
  · rintro ⟨b, hb⟩
    obtain ⟨a, rfl⟩ := (module_app_bijective k₀ h₀ W).2 b
    exact ⟨a, (module_app_bijective k₁ h₁ W).1 ((hs a).trans hb)⟩

/-- Evaluation takes a difference with minus a dual section to a sum. -/
private theorem evaluate_sub_of_neg [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    {M : SheafOfModules.{u + 1} (ringCatSheaf T)} {W : D} (s : M.val.obj (op W))
    (x y : (SheafOfModules.dual M).val.obj (op W)) {e : (ringCatSheaf T).obj.obj (op W)}
    (h : evaluateSheafDualSection T M W s y = -e) :
    evaluateSheafDualSection T M W s (x - y) = evaluateSheafDualSection T M W s x + e := by
  have h' := evaluateSheafDualSection_add (R := T) (M := M) (W := W) s (x - y) y
  rw [sub_add_cancel, h] at h'
  rw [h', neg_add_cancel_right]

end Sections

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (U : C) (V : D)
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify (J.over U) AddCommGrpCat.{u + 1}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify (K.over V) AddCommGrpCat.{u + 1}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  (R : Sheaf J CommRingCat.{u + 1}) (T : Sheaf K CommRingCat.{u + 1})
  (v : RingedToposMorphism R T) (rEt : RingedToposMorphism R (R.over U))
  (rFl : RingedToposMorphism T (T.over V)) (vSlice : RingedToposMorphism (R.over U) (T.over V))
  (square : RingedToposMorphism.Iso (rEt.comp vSlice) (v.comp rFl))
  (restrictionEt : modulePullback R (R.over U) rEt ≅ SheafOfModules.overFunctor (ringCatSheaf R) U)
  (restrictionFl : modulePullback T (T.over V) rFl ≅ SheafOfModules.overFunctor (ringCatSheaf T) V)

set_option backward.isDefEq.respectTransparency false in
/-- Let `P` be a complex of modules whose restriction to the chart has frames in degrees minus one and zero, `g` a map
from the restriction of its term in degree minus one to the direct image of a module `M` on the slice, and `β₁` a map
from the dual of `M` which, followed by the comparison of duals, is minus the dual of the map adjoint to `g`. The
difference of a section `z` of the pullback of the dual of the term of `P` in degree minus one and of `β₁ m` is a
boundary exactly when there are functions `c j` such that, for each section `s i` of the frame in degree minus one, the
value of `z` at `s i` plus the value of `m` at `g (s i)` is the sum of the products of `c j` with the coefficients of the
differential of `s i`. -/
theorem exists_boundary_iff_frame [(modulePullback R T v).Additive]
    [(modulePullback (R.over U) (T.over V) vSlice).Additive]
    (P : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf R)) ℤ)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (T.over V))}
    (g : (show SheafOfModules.{u + 1} (ringCatSheaf (R.over U)) from
        (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U).obj (P.X (-1))) ⟶ (moduleDirectImage vSlice).obj M)
    (β₁ : (MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (T.over V))))).obj (op M) ⟶
      (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf T) V).obj ((modulePullback R T v).obj
        ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))).obj (op (P.X (-1))))))
    (hβ₁ : β₁ ≫ chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl (P.X (-1)) =
      -(MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (T.over V))))).map
        ((modulePullback (R.over U) (T.over V) vSlice).map g ≫
          (modulePullbackDirectImageCounit (R.over U) (T.over V) vSlice).app M).op)
    (h₁ : IsIso (chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl (P.X (-1))))
    (h₀ : IsIso (chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl (P.X 0)))
    {I I' : Type*} [Fintype I] [Fintype I']
    (ι : I → (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))) ⟶
      (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U).obj (P.X (-1))))
    (π : I → ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U).obj (P.X (-1)) ⟶
      𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))))) (h : ∑ i, π i ≫ ι i = 𝟙 _)
    (ι' : I' → (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))) ⟶
      (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U).obj (P.X 0)))
    (π' : I' → ((SheafOfModules.overFunctor.{u + 1} (ringCatSheaf R) U).obj (P.X 0) ⟶
      𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf (R.over U))))) (h' : ∑ j, π' j ≫ ι' j = 𝟙 _)
    {B : Over U} {W : Over V}
    (q : (vSlice.geometric.L.obj ((presheafToSheaf (J.over U) (Type (u + 1))).obj (yoneda.obj B))).obj.obj (op W))
    (z : ((modulePullback R T v).obj ((MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))).obj (op (P.X (-1))))).val.obj (op W.left))
    (m : (SheafOfModules.dual M).val.obj (op W)) :
    (∃ a : ((((modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R).obj (op P))).X 0).val.obj (op W.left),
        ((((modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R).obj (op P))).d 0 1).val.app (op W.left) a =
        ((modulePullback R T v).map (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1 :
          ((sheafCochainDual R).obj (op P)).X 1 ≅ (MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))).obj (op (P.X (-1)))).inv).val.app (op W.left)
          (z - (show ((modulePullback R T v).obj ((MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))).obj (op (P.X (-1))))).val.obj (op W.left) from
            β₁.val.app (op W) m))) ↔
    ∃ c : I' → (ringCatSheaf (T.over V)).obj.obj (op W), ∀ i,
      evaluateSheafDualSection (T.over V) ((modulePullback (R.over U) (T.over V) vSlice).obj
          ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj (P.X (-1)))) W
          (modulePullbackPointValue vSlice ((SheafOfModules.overFunctor (ringCatSheaf R) U).obj (P.X (-1))) q
            ((ι i).val.app (op B) (1 : (ringCatSheaf (R.over U)).obj.obj (op B))))
          ((chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl (P.X (-1))).val.app
            (op W) z) +
        evaluateSheafDualSection (T.over V) M W (evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf (T.over V)) ⋙
            sheafCompose (K.over V) (forget AddCommGrpCat.{u + 1})).obj M)
          vSlice.geometric q ((g.val.app (op B)).hom
            ((ι i).val.app (op B) (1 : (ringCatSheaf (R.over U)).obj.obj (op B))))) m =
      ∑ j, c j * (show (ringCatSheaf (T.over V)).obj.obj (op W) from
          cotangentPulledBackRingSections vSlice.geometric vSlice.structureMap q ((π' j).val.app (op B)
            (((SheafOfModules.overFunctor (ringCatSheaf R) U).map (P.d (-1) 0)).val.app (op B)
              ((ι i).val.app (op B) (1 : (ringCatSheaf (R.over U)).obj.obj (op B)))))) := by
  obtain ⟨r, hr, hd⟩ := exists_pulledDual_d_zero_one R T v P
  let κ₁ : (show SheafOfModules.{u + 1} (ringCatSheaf (T.over V)) from
      (SheafOfModules.overFunctor (ringCatSheaf T) V).obj _) ⟶ _ :=
    chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl (P.X (-1))
  refine (exists_app_eq_iff r hr _ _ inferInstance _ hd W.left _).trans ?_
  let O : SheafOfModules.{u + 1} (ringCatSheaf T) ⥤ SheafOfModules.{u + 1} (ringCatSheaf (T.over V)) :=
    SheafOfModules.overFunctor (ringCatSheaf T) V
  let κ₀ : O.obj _ ⟶ _ :=
    chartDualComparison U V R T v rEt rFl vSlice square restrictionEt restrictionFl (P.X 0)
  refine (exists_app_eq_iff_of_square (T := T.over V) (O.map ((modulePullback R T v).map ((pre (P.d (-1) 0)).app
    (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))))) κ₀ h₀ κ₁ h₁ _
      (chartDualComparison_naturality U V R T v rEt rFl vSlice square restrictionEt restrictionFl (P.d (-1) 0)) W
        _).trans ?_
  refine (exists_pre_eq_iff_frame vSlice ((SheafOfModules.overFunctor (ringCatSheaf R) U).map (P.d (-1) 0)) ι π h ι'
    π' h' q _).trans ?_
  refine exists_congr fun c => forall_congr' fun i => ?_
  refine Eq.congr ?_ rfl
  have hsub : κ₁.val.app (op W) (z - (show ((modulePullback R T v).obj ((MonoidalClosed.internalHom.flip.obj
            (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))).obj (op (P.X (-1))))).val.obj (op W.left) from
        β₁.val.app (op W) m)) = κ₁.val.app (op W) z - (β₁ ≫ κ₁).val.app (op W) m :=
    map_sub (κ₁.val.app (op W)).hom z _
  refine (congrArg (evaluateSheafDualSection (T.over V) _ W _) hsub).trans ?_
  refine evaluate_sub_of_neg _ _ _ ?_
  refine (congrArg (fun k => evaluateSheafDualSection (T.over V) _ W _ (k.val.app (op W) m)) hβ₁).trans ?_
  exact evaluateSheafDualSection_neg_transpose vSlice g q _ m

end HodgeAtoms.Stack
