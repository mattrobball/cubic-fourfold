module

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FiniteTypeExtension
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardDenseSubsiteFullyFaithful
import StacksFrontier.CategoryTheory.Sites.LocallyConstant.FiniteTypeLocality
import StacksFrontier.CategoryTheory.Sites.SliceTopos.IteratedSliceSheafification
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization_derivation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etaleZariskiChartDescentLocallyFreeDense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etaleZariskiChartDescentLocallyFreeAux

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.Stack

theorem relativeChartGeneratorComparisonIsIso
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (M : DifferentialStackModules X)
    (Q : InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace V.V).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace V.V).toSchPseudofunctor => A.object))
    {I : Type (u + 1)}
    (s : I → (((relativeChartRestriction V).obj M).over Q).sections)
    (hs : IsIso ((((relativeChartRestriction V).obj M).over Q).freeHomEquiv.symm s)) :
    IsIso ((M.over ((relativeChartSiteFunctor V).obj Q)).freeHomEquiv.symm
      (fun j => Stacks.SheafOfModules.mkOver (M := M)
        (V := (relativeChartSiteFunctor V).obj Q)
        (Stacks.SheafOfModules.evalOver
          (M := (relativeChartRestriction V).obj M) (V := Q) (s j)))) := by
  classical
  let J := etaleTopology X.toSchPseudofunctor
  letI (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (T : Over U) :
      HasWeakSheafify ((J.over U).over T) AddCommGrpCat.{u + 1} :=
    _root_.Stacks.ConstantSheaf.hasWeakSheafify_over_over J U T
  letI (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (T : Over U) :
      ((J.over U).over T).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    _root_.Stacks.CategoryTheory.wEqualsLocallyBijective_over_over J AddCommGrpCat.{u + 1} T
  let F := relativeChartSiteFunctor V
  let W := F.obj Q
  let Jc := schemeObjectSite (ofAlgSpace V.V).toSchPseudofunctor
  let H := Over.post (X := Q) F
  have hH : H.IsDenseSubsite (Jc.over Q) (J.over W) := by
    exact relativeChartPostDense hX V Q
  letI : H.IsDenseSubsite (Jc.over Q) (J.over W) := hH
  let R := TauCeti.SheafOfModules.ringCatSheaf
    (structureSheafCommRing X.toSchPseudofunctor)
  let S : Sheaf Jc RingCat := ⟨_, chartRealizationStructureRingPresheaf_isSheaf V.V⟩
  let η := toSheafify J (structurePresheaf X.toSchPseudofunctor)
  letI : IsIso η := isIso_toSheafify_structurePresheaf X
  let L := (Over.forget Q ⋙ F).op
  let e := Functor.isoWhiskerLeft L
    (Functor.isoWhiskerRight (asIso η) (forget₂ CommRingCat RingCat))
  let φ : S.over Q ≅
      (H.sheafPushforwardContinuous RingCat (Jc.over Q) (J.over W)).obj (R.over W) :=
    { hom := ⟨e.hom⟩
      inv := ⟨e.inv⟩
      hom_inv_id := Sheaf.hom_ext e.hom_inv_id
      inv_hom_id := Sheaf.hom_ext e.inv_hom_id }
  let P := SheafOfModules.pushforward.{u + 1} (F := H) φ.hom
  letI : P.Full := Stacks.SheafOfModules.full_pushforward_of_iso H φ
  letI : P.Faithful := Stacks.SheafOfModules.faithful_pushforward_of_iso H φ
  let ρ (N : SheafOfModules.{u + 1} (R.over W)) (t : N.sections) : (P.obj N).sections :=
    PresheafOfModules.sectionsMk (fun B => t.val (H.op.obj B))
      (fun _ _ g => t.property (H.op.map g))
  have hρ (N N' : SheafOfModules.{u + 1} (R.over W)) (a : N ⟶ N') (t : N.sections) :
      ρ N' (SheafOfModules.sectionsMap a t) =
        SheafOfModules.sectionsMap (P.map a) (ρ N t) := by
    apply PresheafOfModules.sections_ext
    intro B
    rfl
  have hρinj (N : SheafOfModules.{u + 1} (R.over W)) : Function.Injective (ρ N) := by
    intro t t' ht
    let T := H.obj (Over.mk (𝟙 Q))
    have hT : t.val (op T) = t'.val (op T) :=
      congrArg (fun z => z.val (op (Over.mk (𝟙 Q)))) ht
    apply PresheafOfModules.sections_ext
    rintro ⟨B⟩
    let g : B ⟶ T := Over.homMk B.hom (by
      change B.hom ≫ F.map (𝟙 Q) = B.hom
      rw [F.map_id, Category.comp_id])
    rw [← t.property g.op, ← t'.property g.op, hT]
  let σ : I → (M.over W).sections := fun j =>
    Stacks.SheafOfModules.mkOver (M := M) (V := W)
      (Stacks.SheafOfModules.evalOver
        (M := (relativeChartRestriction V).obj M) (V := Q) (s j))
  have hσ (j : I) : ρ (M.over W) (σ j) = s j := by
    apply PresheafOfModules.sections_ext
    rintro ⟨B⟩
    exact congrArg (fun z => z.val (op B))
      (Stacks.SheafOfModules.mkOver_evalOver (s j))
  exact isIso_freeHomEquiv_symm_of_sectionFaithful P ρ hρ hρinj
    (M.over W) σ s hσ hs

end HodgeAtoms.Stack
