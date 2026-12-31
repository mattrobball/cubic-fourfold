module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.normal_cone_bundle_virtual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.general
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.rank_locus_conormal_compare
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.is_restriction.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.base_change_transfer
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.bundle_map
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.deformation_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.specialization_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.virtual_pullback_flat_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.fullyFaithfulOnFibres
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.bundle_pullback_map_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.inducedPullbackCompat_helpers.chart_cover_and_section
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.rank_locus_equiv_fibrewise
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.rank_locus_section_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding.is_induced_by.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Lift the outer 2-cell compatibility across the closed immersion `fF` to a unique 2-isomorphism
`α : ψ ≫ (p₁ ≫ j₁) ≅ p₀ ≫ j₀`, together with its pointwise coherence identity in the total
category of `X₀`. -/
theorem rankLocus_exists_lifted_cell
    {W₁ W₀ Z L₁ L₀ F₀ X₀ : StackInGroupoids.{u}}
    {w₁ : StackInGroupoids.Hom W₁ Z} {w₀ : StackInGroupoids.Hom W₀ Z}
    {p₁ : StackInGroupoids.Hom W₁ L₁} {p₀ : StackInGroupoids.Hom W₀ L₀}
    {j₁ : StackInGroupoids.Hom L₁ F₀} {j₀ : StackInGroupoids.Hom L₀ F₀}
    {f₁ : StackInGroupoids.Hom L₁ X₀} {f₀ : StackInGroupoids.Hom L₀ X₀}
    {fF : StackInGroupoids.Hom F₀ X₀} {pZ : StackInGroupoids.Hom Z X₀}
    (hfF : IsClosedImmersion fF)
    (ψ : StackInGroupoids.Hom W₀ W₁)
    (hψw : @Iso (W₀.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (ψ.vcomp w₁) w₀)
    (cell₁ : (show W₁.toSchPseudofunctor ⟶ L₁.toSchPseudofunctor from p₁) ≫
        (show L₁.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f₁) ≅
      (show W₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from w₁) ≫
        (show Z.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
    (cell₀ : (show W₀.toSchPseudofunctor ⟶ L₀.toSchPseudofunctor from p₀) ≫
        (show L₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f₀) ≅
      (show W₀.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from w₀) ≫
        (show Z.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
    (cellL₁ : (j₁ ≫ fF : L₁.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor) ≅ f₁)
    (cellL₀ : (j₀ ≫ fF : L₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor) ≅ f₀) :
    ∃ α : @Iso (W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from ψ.vcomp (p₁.vcomp j₁))
        (show W₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor from p₀.vcomp j₀),
      ∀ x : W₀.toSchPseudofunctor.CoGrothendieck,
        (map fF).map ((iterPullbackMapIso p₁ j₁ p₀ j₀ ψ α).inv.app x) ≫
            conormalCellComponent cellL₁ ((map p₁).obj ((map ψ).obj x)) ≫
            squareCellComponent p₁ f₁ w₁ pZ cell₁ ((map ψ).obj x) ≫
            (map pZ).map ((coGrothendieckMapIso hψw).hom.app x) =
          conormalCellComponent cellL₀ ((map p₀).obj x) ≫
            squareCellComponent p₀ f₀ w₀ pZ cell₀ x := by
  let ψL : W₀.toSchPseudofunctor ⟶ W₁.toSchPseudofunctor := ψ
  let p₁L : W₁.toSchPseudofunctor ⟶ L₁.toSchPseudofunctor := p₁
  let p₀L : W₀.toSchPseudofunctor ⟶ L₀.toSchPseudofunctor := p₀
  let j₁L : L₁.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor := j₁
  let j₀L : L₀.toSchPseudofunctor ⟶ F₀.toSchPseudofunctor := j₀
  let f₁L : L₁.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor := f₁
  let f₀L : L₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor := f₀
  let fFL : F₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor := fF
  let w₁L : W₁.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := w₁
  let w₀L : W₀.toSchPseudofunctor ⟶ Z.toSchPseudofunctor := w₀
  let pZL : Z.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor := pZ
  let Ω : (ψL ≫ (p₁L ≫ j₁L)) ≫ fFL ≅ (p₀L ≫ j₀L) ≫ fFL :=
    α_ ψL (p₁L ≫ j₁L) fFL ≪≫
      Bicategory.whiskerLeftIso ψL (α_ p₁L j₁L fFL) ≪≫
      Bicategory.whiskerLeftIso ψL (Bicategory.whiskerLeftIso p₁L cellL₁) ≪≫
      Bicategory.whiskerLeftIso ψL cell₁ ≪≫
      (α_ ψL w₁L pZL).symm ≪≫
      Bicategory.whiskerRightIso hψw pZL ≪≫
      cell₀.symm ≪≫
      Bicategory.whiskerLeftIso p₀L cellL₀.symm ≪≫
      (α_ p₀L j₀L fFL).symm
  have hff := isFibrewiseFullyFaithful_of_isClosedImmersion fF hfF
  obtain ⟨α, hα, -⟩ := iso_of_whiskerRight_iso hff Ω
  refine ⟨α, fun x => ?_⟩
  rcases x with ⟨T, x₀⟩
  have hpt :
      (fFL.app ⟨op T⟩).toFunctor.map ((α.hom.as.app ⟨op T⟩).toNatTrans.app x₀) ≫
          (cellL₀.hom.as.app ⟨op T⟩).toNatTrans.app ((p₀L.app ⟨op T⟩).toFunctor.obj x₀) ≫
          (cell₀.hom.as.app ⟨op T⟩).toNatTrans.app x₀ =
        (cellL₁.hom.as.app ⟨op T⟩).toNatTrans.app
            ((p₁L.app ⟨op T⟩).toFunctor.obj ((ψL.app ⟨op T⟩).toFunctor.obj x₀)) ≫
          (cell₁.hom.as.app ⟨op T⟩).toNatTrans.app ((ψL.app ⟨op T⟩).toFunctor.obj x₀) ≫
          (pZL.app ⟨op T⟩).toFunctor.map ((hψw.hom.as.app ⟨op T⟩).toNatTrans.app x₀) := by
    have h1 := congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app x₀) hα
    change (fFL.app ⟨op T⟩).toFunctor.map ((α.hom.as.app ⟨op T⟩).toNatTrans.app x₀) =
      𝟙 _ ≫ 𝟙 _ ≫
        (cellL₁.hom.as.app ⟨op T⟩).toNatTrans.app
          ((p₁L.app ⟨op T⟩).toFunctor.obj ((ψL.app ⟨op T⟩).toFunctor.obj x₀)) ≫
        (cell₁.hom.as.app ⟨op T⟩).toNatTrans.app ((ψL.app ⟨op T⟩).toFunctor.obj x₀) ≫
        𝟙 _ ≫
        (pZL.app ⟨op T⟩).toFunctor.map ((hψw.hom.as.app ⟨op T⟩).toNatTrans.app x₀) ≫
        (cell₀.inv.as.app ⟨op T⟩).toNatTrans.app x₀ ≫
        (cellL₀.inv.as.app ⟨op T⟩).toNatTrans.app ((p₀L.app ⟨op T⟩).toFunctor.obj x₀) ≫
        𝟙 _ at h1
    simp only [Category.id_comp, Category.comp_id] at h1
    rw [h1]
    have hL₀_inv :
        (cellL₀.inv.as.app ⟨op T⟩).toNatTrans.app ((p₀L.app ⟨op T⟩).toFunctor.obj x₀) ≫
          (cellL₀.hom.as.app ⟨op T⟩).toNatTrans.app ((p₀L.app ⟨op T⟩).toFunctor.obj x₀) = 𝟙 _ :=
      congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app ((p₀L.app ⟨op T⟩).toFunctor.obj x₀))
        cellL₀.inv_hom_id
    have hc₀_inv :
        (cell₀.inv.as.app ⟨op T⟩).toNatTrans.app x₀ ≫
          (cell₀.hom.as.app ⟨op T⟩).toNatTrans.app x₀ = 𝟙 _ :=
      congrArg (fun m => (m.as.app ⟨op T⟩).toNatTrans.app x₀) cell₀.inv_hom_id
    simp only [Category.assoc, ← Category.assoc ((cellL₀.inv.as.app ⟨op T⟩).toNatTrans.app _),
      hL₀_inv, Category.id_comp, hc₀_inv]
    erw [Category.comp_id]
  -- Map hpt into X₀.CoGrothendieck via ι X₀ T
  have hι := congrArg (ι X₀.toSchPseudofunctor T).map hpt
  simp only [Functor.map_comp] at hι
  have hconormal : ∀ {L' : StackInGroupoids.{u}} {j' : StackInGroupoids.Hom L' F₀}
      {f' : StackInGroupoids.Hom L' X₀}
      (cL : (j' ≫ fF : L'.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor) ≅ f')
      (z : L'.toSchPseudofunctor.CoGrothendieck),
      conormalCellComponent cL z =
        (ι X₀.toSchPseudofunctor z.base).map ((cL.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber) := by
    intro L' j' f' cL z
    rw [conormalCellComponent_eq]
    have hL : (Pseudofunctor.CoGrothendieck.mapCompIso j' fF).inv.app z = 𝟙 _ := rfl
    rw [hL]
    erw [Category.id_comp]
    rw [totalModificationComponent, Functor.mapIso_hom, Iso.app_hom, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom]
  have hsquare : ∀ {W' L' : StackInGroupoids.{u}} {p' : StackInGroupoids.Hom W' L'}
      {f' : StackInGroupoids.Hom L' X₀} {w' : StackInGroupoids.Hom W' Z}
      (csq : (show W'.toSchPseudofunctor ⟶ L'.toSchPseudofunctor from p') ≫
          (show L'.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f') ≅
        (show W'.toSchPseudofunctor ⟶ Z.toSchPseudofunctor from w') ≫
          (show Z.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
      (z : W'.toSchPseudofunctor.CoGrothendieck),
      squareCellComponent p' f' w' pZ csq z =
        (ι X₀.toSchPseudofunctor z.base).map ((csq.hom.as.app ⟨op z.base⟩).toNatTrans.app z.fiber) := by
    intro W' L' p' f' w' csq z
    dsimp only [squareCellComponent, totalModificationComponent]
    have hL : (Pseudofunctor.CoGrothendieck.mapCompIso p' f').inv.app z = 𝟙 _ := rfl
    have hR : (Pseudofunctor.CoGrothendieck.mapCompIso w' pZ).hom.app z = 𝟙 _ := rfl
    rw [hL, hR]
    erw [Category.id_comp, Category.comp_id]
    rw [Functor.mapIso_hom, Iso.app_hom, Cat.Hom.toNatIso_hom,
      Pseudofunctor.StrongTrans.isoApp_hom]
  have htot :
      (map fF).map ((iterPullbackMapIso p₁ j₁ p₀ j₀ ψ α).hom.app ⟨T, x₀⟩) ≫
          conormalCellComponent cellL₀ ((map p₀).obj ⟨T, x₀⟩) ≫
          squareCellComponent p₀ f₀ w₀ pZ cell₀ ⟨T, x₀⟩ =
        conormalCellComponent cellL₁ ((map p₁).obj ((map ψ).obj ⟨T, x₀⟩)) ≫
          squareCellComponent p₁ f₁ w₁ pZ cell₁ ((map ψ).obj ⟨T, x₀⟩) ≫
          (map pZ).map ((coGrothendieckMapIso hψw).hom.app ⟨T, x₀⟩) := by
    rw [iterPullbackMapIso_hom_app_map, coGrothendieckMapIso_hom_app,
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      hconormal cellL₀ _, hsquare cell₀ _, hconormal cellL₁ _, hsquare cell₁ _]
    exact hι
  have hcancel := congrArg
    ((map fF).map ((iterPullbackMapIso p₁ j₁ p₀ j₀ ψ α).inv.app ⟨T, x₀⟩) ≫ ·) htot
  rw [← Category.assoc ((map fF).map ((iterPullbackMapIso p₁ j₁ p₀ j₀ ψ α).inv.app ⟨T, x₀⟩)),
    ← Functor.map_comp, (iterPullbackMapIso p₁ j₁ p₀ j₀ ψ α).inv_hom_id_app ⟨T, x₀⟩,
    CategoryTheory.Functor.map_id, Category.id_comp] at hcancel
  exact hcancel.symm

/-- Given two normal cone embeddings `G₁` (over `w₁ : W₁ ⟶ Z`, induced by `q₁`) and `G₀`
(over `w₀ : W₀ ⟶ Z`, induced by `q₀`), where `q₁` and `q₀` restrict a common conormal surjection
`q` on `fF`, and a fibrewise equivalence `ψ : W₀ ⟶ W₁` over `Z`, virtual pullback along `G₁`
equals pushforward along `ψ` of virtual pullback along `G₀`. -/
theorem rankLocus_virtualPullback_eq_of_isInducedBy
    {K : Type u} [Field K]
    {W₁ W₀ Z : StackOver (Spec (CommRingCat.of K))}
    {w₁ : StackOver.Hom W₁ Z} {w₀ : StackOver.Hom W₀ Z}
    {hW₁ : IsSeparatedDMFiniteType W₁} {hW₀ : IsSeparatedDMFiniteType W₀}
    (hZ : IsSeparatedDMFiniteType Z)
    {s : ℕ} {L₁ L₀ F₀ X₀ : StackInGroupoids.{u}}
    {p₁ : StackInGroupoids.Hom W₁.X L₁} {p₀ : StackInGroupoids.Hom W₀.X L₀}
    {j₁ : StackInGroupoids.Hom L₁ F₀} {j₀ : StackInGroupoids.Hom L₀ F₀}
    {f₁ : StackInGroupoids.Hom L₁ X₀} {f₀ : StackInGroupoids.Hom L₀ X₀}
    {fF : StackInGroupoids.Hom F₀ X₀} {pZ : StackInGroupoids.Hom Z.X X₀}
    {N : StackFiniteLocallyFreeModule F₀}
    (q : StackConormalSurjection fF N)
    (q₁ : StackConormalSurjection f₁ (stackFiniteLocallyFree_pullback j₁ N))
    (q₀ : StackConormalSurjection f₀ (stackFiniteLocallyFree_pullback j₀ N))
    (hq₁ : q₁.IsRestriction j₁ q) (hq₀ : q₀.IsRestriction j₀ q)
    (cell₁ : (show W₁.X.toSchPseudofunctor ⟶ L₁.toSchPseudofunctor from p₁) ≫
        (show L₁.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f₁) ≅
      (show W₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₁.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
    (hsq₁ : IsTwoCartesian p₁ w₁.left f₁ pZ)
    (cell₀ : (show W₀.X.toSchPseudofunctor ⟶ L₀.toSchPseudofunctor from p₀) ≫
        (show L₀.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from f₀) ≅
      (show W₀.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₀.left) ≫
        (show Z.X.toSchPseudofunctor ⟶ X₀.toSchPseudofunctor from pZ))
    (hsq₀ : IsTwoCartesian p₀ w₀.left f₀ pZ)
    (hpZ : IsRepresentableWith (HoldsViaSome @Smooth) pZ)
    (G₁ : NormalConeEmbeddingInBundle w₁ hW₁ s
      (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N)))
    (hG₁ : G₁.IsInducedBy pZ cell₁ q₁)
    (G₀ : NormalConeEmbeddingInBundle w₀ hW₀ s
      (stackFiniteLocallyFree_pullback p₀ (stackFiniteLocallyFree_pullback j₀ N)))
    (hG₀ : G₀.IsInducedBy pZ cell₀ q₀)
    (ψ : StackOver.Hom W₀ W₁) (hψEquiv : ψ.left.IsFiberwiseEquiv)
    (hψProp : IsProperMorphismDMStacks hW₀ hW₁ ψ)
    (hψw : @Iso (W₀.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (ψ.left.vcomp w₁.left) w₀.left)
    (d : ℤ) (z : rationalChowGroup Z.X d) :
    normalConeBundleVirtualPullback G₁ hZ d z =
      chowProperPushforward K (d - (s : ℤ)) hW₀ hW₁ ψ hψProp
        (normalConeBundleVirtualPullback G₀ hZ d z) := by
  -- Step 1: 2-Cartesian square (ψ, id_Z), deformation base change (m, c), specialization hspec
  let idZ : StackOver.Hom Z Z := 𝟙 (StackOver.toOver Z)
  let sq : (show W₀.X.toSchPseudofunctor ⟶ W₁.X.toSchPseudofunctor from ψ.left) ≫
      (show W₁.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₁.left) ≅
    (show W₀.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from w₀.left) ≫
      (show Z.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from idZ.left) :=
    hψw ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) w₀.left).symm
  have hsq_cell : IsTwoCartesianWithCell (F := W₁.X) (X := Z.X) (F' := W₀.X) (X' := Z.X)
      w₁.left idZ.left ψ.left w₀.left sq :=
    HodgeAtoms.isTwoCartesianWithCell_of_isFiberwiseEquiv hψEquiv
      (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X)
  have hsqW : IsTwoCartesian ψ.left w₀.left w₁.left idZ.left :=
    isTwoCartesian_of_withCell hsq_cell
  obtain ⟨-, hψFlat, hψDim⟩ := equiv_isProper_flat_pureDimensionZero hW₀ hW₁ ψ hψEquiv
  obtain ⟨-, hIdFlat, hIdDim⟩ := equiv_isProper_flat_pureDimensionZero hZ hZ idZ
    (StackInGroupoids.Hom.isFiberwiseEquiv_id Z.X)
  obtain ⟨m, hmpar, hmsq, hm, hmn⟩ :=
    exists_deformation_baseChange_flat idZ ψ hsqW G₁.deformation G₀.deformation hZ hZ
      G₁.deformationFinite G₀.deformationFinite hIdFlat hIdDim
  obtain ⟨c, hc⟩ := exists_zero_fibre_map G₁.deformation G₀.deformation m hmpar
  obtain ⟨hcflat, hcn⟩ :=
    isFlat_and_pure_of_isTwoCartesian_left (isTwoCartesian_swap hc) hm hmn
  have hspec : ∀ (k₀ : ℤ) (x : rationalChowGroup Z.X k₀),
      rationalChowFlatPullback G₀.coneFinite G₁.coneFinite c hcflat 0 hcn k₀
          (stackDeformationSpecialization G₁.deformation hZ G₁.deformationFinite G₁.parameterFlat
            G₁.openFlat G₁.openDim k₀ x) =
        stackDeformationSpecialization G₀.deformation hZ G₀.deformationFinite G₀.parameterFlat
          G₀.openFlat G₀.openDim (k₀ + (0 : ℕ))
          (rationalChowFlatPullback hZ hZ idZ hIdFlat 0 hIdDim k₀ x) :=
    fun k₀ x => stackDeformationSpecialization_flatPullback_of_isTwoCartesian idZ G₁.deformation
      G₀.deformation hZ hZ G₁.deformationFinite G₀.deformationFinite G₁.parameterFlat
      G₀.parameterFlat G₁.openFlat G₁.openDim G₀.openFlat G₀.openDim hIdFlat 0 hIdDim
      G₁.coneFinite G₀.coneFinite m hmpar hmsq hm hmn c hc hcflat hcn k₀ x
  -- Step 2: unpack IsRestriction, lift α along fF, build bundle map u₀ and zero-fibre cell κ
  obtain ⟨-, hfF, -, cellL₁, hq₁_eq⟩ := (q₁.isRestriction_iff j₁ q).1 hq₁
  obtain ⟨-, -, -, cellL₀, hq₀_eq⟩ := (q₀.isRestriction_iff j₀ q).1 hq₀
  obtain ⟨α, hα_pt⟩ := rankLocus_exists_lifted_cell hfF ψ.left hψw cell₁ cell₀ cellL₁ cellL₀
  obtain ⟨χ₁, hcomm₁, hG₁_chart⟩ := (G₁.isInducedBy_iff pZ cell₁ q₁).1 hG₁
  obtain ⟨χ₀, hcomm₀, hG₀_chart⟩ := (G₀.isInducedBy_iff pZ cell₀ q₀).1 hG₀
  obtain ⟨μ, hμ⟩ := exists_twoCartesianCell hmsq
  obtain ⟨η, hη⟩ := exists_twoCartesianCell hc
  obtain ⟨κ, hκ_cart, hκ_eq⟩ := exists_zeroProjection_cell_isTwoCartesian
    G₁.deformation.centreClosed hsq_cell hcomm₁ hcomm₀ hμ hη
  let τ := stackFiniteLocallyFree_iterPullback_presheafIso p₁ j₁ p₀ j₀ ψ.left α N
  obtain ⟨u₀, hu₀_proj, hu₀_cart, hsec_u₀⟩ :=
    exists_bundleTotal_map_universal_withCell hW₁.1 hW₀.1
      (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N))
      (stackFiniteLocallyFree_pullback p₀ (stackFiniteLocallyFree_pullback j₀ N))
      G₁.bundle G₀.bundle ψ.left τ
  have hu_base : u₀.vcomp (bundleTotalSpace hW₁.1 G₁.bundle).toBase =
      (bundleTotalSpace hW₀.1 G₀.bundle).toBase := by
    have h1 : (u₀.vcomp G₁.bundle.proj).vcomp W₁.toBase =
        (G₀.bundle.proj.vcomp ψ.left).vcomp W₁.toBase :=
      congrArg (fun k' => k'.vcomp W₁.toBase) hu₀_proj
    exact (congrArg (fun k' => u₀.vcomp k') (Over.w (bundleProj hW₁.1 G₁.bundle)).symm).trans
      ((vcomp_assoc_schemeStack u₀ G₁.bundle.proj W₁.toBase).trans (h1.trans
        ((vcomp_assoc_schemeStack G₀.bundle.proj ψ.left W₁.toBase).symm.trans
          ((congrArg (fun k' => G₀.bundle.proj.vcomp k') (Over.w ψ)).trans
            (Over.w (bundleProj hW₀.1 G₀.bundle))))))
  let u : StackOver.Hom (bundleTotalSpace hW₀.1 G₀.bundle) (bundleTotalSpace hW₁.1 G₁.bundle) :=
    Over.homMk u₀ hu_base
  -- Step 3: construct Θ : (c ≫ G₁.embed) ≫ V₁.proj ≅ (G₀.embed ≫ u₀) ≫ V₁.proj
  let C₀X := (G₀.deformation.zero.toStackOver G₀.deformation.total).X
  let C₁X := (G₁.deformation.zero.toStackOver G₁.deformation.total).X
  let Θ : @Iso (C₀X.toSchPseudofunctor ⟶ W₁.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((c.left.vcomp G₁.embed.left).vcomp G₁.bundle.proj)
      ((G₀.embed.left.vcomp u₀).vcomp G₁.bundle.proj) :=
    (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (strongTrans_vcomp_assoc c.left G₁.embed.left G₁.bundle.proj)) ≪≫
      (@Bicategory.whiskerLeftIso SchPseudofunctor _ C₀X.toSchPseudofunctor C₁X.toSchPseudofunctor
        W₁.X.toSchPseudofunctor c.left _ _ χ₁) ≪≫
      κ ≪≫
      (@Bicategory.whiskerRightIso SchPseudofunctor _ C₀X.toSchPseudofunctor W₀.X.toSchPseudofunctor
        W₁.X.toSchPseudofunctor _ _ χ₀.symm ψ.left) ≪≫
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (strongTrans_vcomp_assoc G₀.embed.left G₀.bundle.proj ψ.left)) ≪≫
      (@Bicategory.whiskerLeftIso SchPseudofunctor _ C₀X.toSchPseudofunctor
        G₀.bundle.total.toSchPseudofunctor W₁.X.toSchPseudofunctor G₀.embed.left _ _
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hu₀_proj.symm)) ≪≫
      (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (strongTrans_vcomp_assoc G₀.embed.left u₀ G₁.bundle.proj).symm)
  have hΘ_app : ∀ (y : C₀X.toSchPseudofunctor.CoGrothendieck)
      (h : (map G₁.bundle.proj).obj ((map u₀).obj ((map G₀.embed.left).obj y)) =
        (map ψ.left).obj ((map G₀.bundle.proj).obj ((map G₀.embed.left).obj y))),
      (coGrothendieckMapIso Θ).hom.app y ≫ eqToHom h =
        (coGrothendieckMapIso χ₁).hom.app ((map c.left).obj y) ≫
          (coGrothendieckMapIso κ).hom.app y ≫
          (map ψ.left).map ((coGrothendieckMapIso χ₀).inv.app y) := by
    intro y h
    have hMapIso_trans : ∀ {A' B' : StackInGroupoids.{u}}
        {f1 f2 f3 : StackInGroupoids.Hom A' B'}
        (e1 : @Iso (A'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory f1 f2)
        (e2 : @Iso (A'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor)
          Pseudofunctor.StrongTrans.homCategory f2 f3)
        (x : A'.toSchPseudofunctor.CoGrothendieck),
        (coGrothendieckMapIso (e1 ≪≫ e2)).hom.app x =
          (coGrothendieckMapIso e1).hom.app x ≫ (coGrothendieckMapIso e2).hom.app x := by
      intro A' B' f1 f2 f3 e1 e2 x
      rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
        Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
        CategoryTheory.Cat.Hom.toNatTrans_comp]
      simp only [CategoryTheory.NatTrans.comp_app]
      rw [Functor.map_comp]
    have hMapIso_eqToIso : ∀ {F' G' : SchPseudofunctor.{u}}
        {f1 f2 : Pseudofunctor.StrongTrans F' G'} (he : f1 = f2) (x : Pseudofunctor.CoGrothendieck F'),
        (coGrothendieckMapIso
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory f1 f2 he)).hom.app x =
          eqToHom (congrArg (fun k' => (map k').obj x) he) := by
      intro F' G' f1 f2 he x; subst he
      rw [eqToIso_refl, eqToHom_refl, coGrothendieckMapIso_hom_app]
      simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
        CategoryTheory.Cat.Hom₂.id_app]
      exact (Pseudofunctor.CoGrothendieck.ι G' x.base).map_id _
    dsimp only [Θ]
    simp only [hMapIso_trans, Category.assoc]
    have ht1 : (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
          (strongTrans_vcomp_assoc c.left G₁.embed.left G₁.bundle.proj))).hom.app y = 𝟙 _ := by
      rw [hMapIso_eqToIso]; exact eqToHom_refl _ _
    have ht2 : (coGrothendieckMapIso
        (@Bicategory.whiskerLeftIso SchPseudofunctor _ C₀X.toSchPseudofunctor C₁X.toSchPseudofunctor
          W₁.X.toSchPseudofunctor c.left _ _ χ₁)).hom.app y =
        (coGrothendieckMapIso χ₁).hom.app ((map c.left).obj y) := by
      rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
        Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
        CategoryTheory.Cat.whiskerLeft_app]; rfl
    have ht3 : (coGrothendieckMapIso
        (@Bicategory.whiskerRightIso SchPseudofunctor _ C₀X.toSchPseudofunctor W₀.X.toSchPseudofunctor
          W₁.X.toSchPseudofunctor _ _ χ₀.symm ψ.left)).hom.app y =
        (map ψ.left).map ((coGrothendieckMapIso χ₀).inv.app y) := by
      have hinv : (coGrothendieckMapIso χ₀.symm).hom.app y =
          (coGrothendieckMapIso χ₀).inv.app y := by
        have hc' : (coGrothendieckMapIso χ₀).hom.app y ≫
            (coGrothendieckMapIso χ₀.symm).hom.app y = 𝟙 _ := by
          rw [← hMapIso_trans χ₀ χ₀.symm y]
          have he : χ₀ ≪≫ χ₀.symm = @Iso.refl (C₀X.toSchPseudofunctor ⟶ W₀.X.toSchPseudofunctor)
              Pseudofunctor.StrongTrans.homCategory _ := by
            apply @CategoryTheory.Iso.ext (C₀X.toSchPseudofunctor ⟶ W₀.X.toSchPseudofunctor)
              Pseudofunctor.StrongTrans.homCategory _ _ _ _; simp
          rw [he, coGrothendieckMapIso_hom_app]
          simp only [Iso.refl_hom, Pseudofunctor.StrongTrans.homCategory_id_as_app,
            CategoryTheory.Cat.Hom₂.id_app]
          exact (Pseudofunctor.CoGrothendieck.ι W₀.X.toSchPseudofunctor y.base).map_id _
        simpa using CategoryTheory.IsIso.eq_inv_of_hom_inv_id hc'
      rw [← hinv, coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
        Bicategory.whiskerRightIso_hom, Pseudofunctor.StrongTrans.whiskerRight_as_app,
        CategoryTheory.Cat.whiskerRight_app]
      rfl
    have ht4 : (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
          (strongTrans_vcomp_assoc G₀.embed.left G₀.bundle.proj ψ.left))).hom.app y = 𝟙 _ := by
      rw [hMapIso_eqToIso]; exact eqToHom_refl _ _
    have ht5 : (coGrothendieckMapIso
        (@Bicategory.whiskerLeftIso SchPseudofunctor _ C₀X.toSchPseudofunctor
          G₀.bundle.total.toSchPseudofunctor W₁.X.toSchPseudofunctor G₀.embed.left _ _
          (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hu₀_proj.symm))).hom.app y =
        eqToHom h.symm := by
      have hL : (coGrothendieckMapIso
          (@Bicategory.whiskerLeftIso SchPseudofunctor _ C₀X.toSchPseudofunctor
            G₀.bundle.total.toSchPseudofunctor W₁.X.toSchPseudofunctor G₀.embed.left _ _
            (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hu₀_proj.symm))).hom.app y =
          (coGrothendieckMapIso
            (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hu₀_proj.symm)).hom.app
            ((map G₀.embed.left).obj y) := by
        rw [coGrothendieckMapIso_hom_app, coGrothendieckMapIso_hom_app,
          Bicategory.whiskerLeftIso_hom, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
          CategoryTheory.Cat.whiskerLeft_app]; rfl
      rw [hL, hMapIso_eqToIso]
    have ht6 : (coGrothendieckMapIso
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
          (strongTrans_vcomp_assoc G₀.embed.left u₀ G₁.bundle.proj).symm)).hom.app y = 𝟙 _ := by
      rw [hMapIso_eqToIso]; exact eqToHom_refl _ _
    rw [ht1, ht2, ht3, ht4, ht5, ht6]
    repeat erw [Category.id_comp]
    rw [eqToHom_trans, eqToHom_refl]
    erw [Category.comp_id]
  have hΘ_cell : ∀ (T : Scheme.{u}) (x : C₀X.toSchPseudofunctor.obj ⟨op T⟩),
      cellAt Θ.hom ⟨op T⟩ x =
        cellAt χ₁.hom ⟨op T⟩ ((c.left.app ⟨op T⟩).toFunctor.obj x) ≫
          cellAt κ.hom ⟨op T⟩ x ≫
          (ψ.left.app ⟨op T⟩).toFunctor.map (cellAt χ₀.inv ⟨op T⟩ x) ≫
          cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
            (G₀.bundle.proj.vcomp ψ.left) (u₀.vcomp G₁.bundle.proj) hu₀_proj.symm).hom ⟨op T⟩
            ((G₀.embed.left.app ⟨op T⟩).toFunctor.obj x) := by
    intro T x
    have hcell_trans : ∀ {A' B' : StackInGroupoids.{u}} {f1 f2 f3 : StackInGroupoids.Hom A' B'}
        (e1 : @Iso _ Pseudofunctor.StrongTrans.homCategory f1 f2)
        (e2 : @Iso _ Pseudofunctor.StrongTrans.homCategory f2 f3)
        (z : A'.toSchPseudofunctor.obj ⟨op T⟩),
        cellAt (e1 ≪≫ e2).hom ⟨op T⟩ z = cellAt e1.hom ⟨op T⟩ z ≫ cellAt e2.hom ⟨op T⟩ z :=
      fun _ _ _ => rfl
    have hcell_eq : ∀ {F' G' : SchPseudofunctor.{u}} {f1 f2 : Pseudofunctor.StrongTrans F' G'}
        (he : f1 = f2) (z : F'.obj ⟨op T⟩),
        cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory f1 f2 he).hom ⟨op T⟩ z =
          eqToHom (congrArg (fun k' => (k'.app ⟨op T⟩).toFunctor.obj z) he) := by
      intro F' G' f1 f2 he z; subst he; simp [cellAt]
    dsimp only [Θ]
    simp only [hcell_trans]
    have ht1c : cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (strongTrans_vcomp_assoc c.left G₁.embed.left G₁.bundle.proj)).hom ⟨op T⟩ x = 𝟙 _ := by
      rw [hcell_eq]; exact eqToHom_refl _ _
    have ht4c : cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (strongTrans_vcomp_assoc G₀.embed.left G₀.bundle.proj ψ.left)).hom ⟨op T⟩ x = 𝟙 _ := by
      rw [hcell_eq]; exact eqToHom_refl _ _
    have ht6c : cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
        (strongTrans_vcomp_assoc G₀.embed.left u₀ G₁.bundle.proj).symm).hom ⟨op T⟩ x = 𝟙 _ := by
      rw [hcell_eq]; exact eqToHom_refl _ _
    rw [ht1c, ht4c, ht6c]
    erw [Category.id_comp, Category.id_comp, Category.comp_id]
    rfl
  -- Step 4: matched charts, conormal comparison, universal section at atlas, descent
  obtain ⟨B₀, hB₀, jB₀, hjB₀, hjB₀_et, hjB₀_surj, B₁, hB₁, jB₁, hjB₁, gW, gZ, hgZ_flat, hg_comm,
      sqB, A₁, hA₁, a₁, b₁, hab₁, sq₁, A₀, hA₀, a₀, b₀, hab₀, sq₀, A_F, hA_F, β₁, β₀,
      hβ_base, hβ_arrow⟩ :=
    exists_rankLocus_matched_charts hZ G₁.deformation.centreClosed G₀.deformation.centreClosed
      cell₁ hsq₁ cell₀ hsq₀ hfF hpZ ψ hψEquiv hψw
  obtain ⟨chartComp₁, sG₁, dB₁, cB₁, hsG₁, hsg₁, -, hdB₁_par, -, m_G₁, hm_G₁, hmap_G₁, hcompat_G₁⟩ :=
    hG₁_chart B₁ hB₁ jB₁ hjB₁ A₁ hA₁ a₁ b₁ hab₁ sq₁
  obtain ⟨chartComp₀, sG₀, dB₀, cB₀, hsG₀, hsg₀, -, hdB₀_par, hcB₀_cart, m_G₀, hm_G₀, hmap_G₀,
      hcompat_G₀⟩ :=
    hG₀_chart B₀ hB₀ jB₀ hjB₀ A₀ hA₀ a₀ b₀ hab₀ sq₀
  have : Flat (show B₀.T ⟶ B₁.T from gZ.base) := hgZ_flat
  let g_N : (map j₀).obj ((map p₀).obj B₀.u) ⟶ (map j₁).obj ((map p₁).obj B₁.u) :=
    (iterPullbackMapIso p₁ j₁ p₀ j₀ ψ.left α).inv.app B₀.u ≫
      (map j₁).map ((map p₁).map gW)
  have hg_N_base : g_N.base = gW.base := by
    change ((iterPullbackMapIso p₁ j₁ p₀ j₀ ψ.left α).inv.app B₀.u).base ≫ gW.base = gW.base
    rw [iterPullbackMapIso_inv_app_base]
    exact Category.id_comp _
  have sqB' : IsPullback B₀.immersion g_N.base (show B₀.T ⟶ B₁.T from gZ.base) B₁.immersion :=
    hg_N_base.symm ▸ sqB
  have hg_N_comm :
      (map fF).map g_N ≫
          conormalCellComponent cellL₁ ((map p₁).obj B₁.u) ≫
          squareCellComponent p₁ f₁ w₁.left pZ cell₁ B₁.u ≫
          (map pZ).map B₁.arrow ≫ b₁ ≫ β₁ =
        conormalCellComponent cellL₀ ((map p₀).obj B₀.u) ≫
          squareCellComponent p₀ f₀ w₀.left pZ cell₀ B₀.u ≫
          (map pZ).map B₀.arrow ≫ b₀ ≫ β₀ := by
    dsimp only [g_N]
    rw [Functor.map_comp, Category.assoc,
      ← Category.assoc ((map fF).map ((map j₁).map ((map p₁).map gW))),
      conormalCellComponent_naturality cellL₁ ((map p₁).map gW), Category.assoc,
      ← Category.assoc ((map f₁).map ((map p₁).map gW)),
      squareCellComponent_naturality p₁ f₁ w₁.left pZ cell₁ gW, Category.assoc,
      ← Category.assoc ((map pZ).map ((map w₁.left).map gW)),
      ← Functor.map_comp, hβ_arrow]
    have hα_B₀ := congrArg (· ≫ (map pZ).map B₀.arrow ≫ b₀ ≫ β₀) (hα_pt B₀.u)
    simpa only [Category.assoc] using hα_B₀
  have hqB_eq := conormal_restriction_pullback_eq q q₁ q₀ cell₁ cell₀ cellL₁ hq₁_eq cellL₀ hq₀_eq
    B₁ B₀ A₁ hA₁ a₁ b₁ hab₁ sq₁ A₀ hA₀ a₀ b₀ hab₀ sq₀ A_F hA_F β₁ β₀ gZ.base hβ_base g_N sqB'
    hg_N_comm
  have hsec_at_y₀ := rankLocus_universal_section_eq_at_chart hZ G₁ idZ ψ α G₀ χ₁ hcomm₁ χ₀ hcomm₀
    m hmpar μ c η κ hκ_eq u₀ hsec_u₀ B₁ jB₁ hjB₁ B₀ jB₀ hjB₀ gW gZ hg_comm sqB _ _
    hqB_eq chartComp₁ sG₁ dB₁ cB₁ hsG₁ hsg₁ hdB₁_par m_G₁ hm_G₁ hmap_G₁ hcompat_G₁
    chartComp₀ sG₀ dB₀ cB₀ hsG₀ hsg₀ hdB₀_par m_G₀ hm_G₀ hmap_G₀ hcompat_G₀ Θ hΘ_app
  have hcB₀_et : IsRepresentableWith (HoldsViaSome @Etale) cB₀ :=
    isRepresentableWith_fst_of_isTwoCartesian hcB₀_cart hjB₀_et
  have hcB₀_surj : IsRepresentableWith (HoldsViaSome @Surjective) cB₀ :=
    isRepresentableWith_fst_of_isTwoCartesian hcB₀_cart hjB₀_surj
  have hsec_all : ∀ y : C₀X.toSchPseudofunctor.CoGrothendieck,
      G₁.bundle.universal.1 (op ((map (c.left.vcomp G₁.embed.left)).obj y)) =
        ((stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N)).carrier.val.presheaf ⋙
            CategoryTheory.forget AddCommGrpCat).map
          ((coGrothendieckMapIso Θ).hom.app y).op
          (G₁.bundle.universal.1 (op ((map (G₀.embed.left.vcomp u₀)).obj y))) :=
    universal_section_eq_of_atlas hW₁.1
      (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N)) G₁.bundle
      cB₀ hcB₀_et hcB₀_surj (c.left.vcomp G₁.embed.left) (G₀.embed.left.vcomp u₀) Θ hsec_at_y₀
  -- Step 5: lift Θ to γ : c ≫ G₁.embed ≅ G₀.embed ≫ u₀, cancel Cartesian squares, apply virtual pullback
  obtain ⟨γ, hγ⟩ := exists_iso_of_bundleTotal_universal_eq_withCell hW₁.1
    (stackFiniteLocallyFree_pullback p₁ (stackFiniteLocallyFree_pullback j₁ N)) G₁.bundle
    (c.left.vcomp G₁.embed.left) (G₀.embed.left.vcomp u₀) Θ hsec_all
  have hue_cell : IsTwoCartesianWithCell (F := C₁X) (X := G₁.bundle.total) (F' := C₀X)
      (X' := G₀.bundle.total) G₁.embed.left u₀ c.left G₀.embed.left γ := by
    refine withCell_cancel hu₀_cart hκ_cart χ₁.hom χ₀.hom γ fun ⟨⟨T⟩⟩ x => ?_
    rw [hγ T x, hΘ_cell T x]
    have hcancel_u : cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
          (G₀.bundle.proj.vcomp ψ.left) (u₀.vcomp G₁.bundle.proj) hu₀_proj.symm).hom ⟨op T⟩
          ((G₀.embed.left.app ⟨op T⟩).toFunctor.obj x) ≫
        cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
          (u₀.vcomp G₁.bundle.proj) (G₀.bundle.proj.vcomp ψ.left) hu₀_proj).hom ⟨op T⟩
          ((G₀.embed.left.app ⟨op T⟩).toFunctor.obj x) = 𝟙 _ := by
      have h : (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
          (G₀.bundle.proj.vcomp ψ.left) (u₀.vcomp G₁.bundle.proj) hu₀_proj.symm).hom ≫
        (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
          (u₀.vcomp G₁.bundle.proj) (G₀.bundle.proj.vcomp ψ.left) hu₀_proj).hom = 𝟙 _ := by
        rw [← Iso.trans_hom, eqToIso_trans, eqToIso_refl, Iso.refl_hom]
      exact congrArg (fun m' => cellAt m' ⟨op T⟩ ((G₀.embed.left.app ⟨op T⟩).toFunctor.obj x)) h
    have hcancel_χ₀ : (ψ.left.app ⟨op T⟩).toFunctor.map (cellAt χ₀.inv ⟨op T⟩ x) ≫
        (ψ.left.app ⟨op T⟩).toFunctor.map (cellAt χ₀.hom ⟨op T⟩ x) = 𝟙 _ := by
      rw [← Functor.map_comp]
      have h : cellAt χ₀.inv ⟨op T⟩ x ≫ cellAt χ₀.hom ⟨op T⟩ x = 𝟙 _ :=
        congrArg (fun m' => cellAt m' ⟨op T⟩ x) χ₀.inv_hom_id
      rw [h, CategoryTheory.Functor.map_id]
    simp only [Category.assoc]
    rw [← Category.assoc (cellAt (@eqToIso _ Pseudofunctor.StrongTrans.homCategory
          (G₀.bundle.proj.vcomp ψ.left) (u₀.vcomp G₁.bundle.proj) hu₀_proj.symm).hom ⟨op T⟩ _),
      hcancel_u, Category.id_comp, hcancel_χ₀]
    erw [Category.comp_id]
  have hue : IsTwoCartesian c.left G₀.embed.left G₁.embed.left u.left :=
    isTwoCartesian_of_withCell hue_cell
  have hu : IsTwoCartesian u.left (bundleProj hW₀.1 G₀.bundle).left
      (bundleProj hW₁.1 G₁.bundle).left ψ.left := isTwoCartesian_of_withCell hu₀_cart
  have hflat_eq := LinearMap.congr_fun
    (normalConeBundleVirtualPullback_flatPullback_of_isTwoCartesian
      (hW := hW₁) (hW₁ := hW₀) (hZ := hZ) (hZ₁ := hZ) s G₁ G₀ idZ hIdFlat 0 hIdDim
      ψ hψFlat hψDim hsqW c hcflat hcn hspec u hu hue d) z
  -- Simplify idZ flat pullback and apply ψ_* (using chowProperPushforward_flatPullback_of_equiv)
  have hid_pull : rationalChowFlatPullback hZ hZ idZ hIdFlat 0 hIdDim d z =
      rationalChowReindex (Int.add_zero d).symm z :=
    rationalChowFlatPullback_id_eq_reindex hZ hIdFlat hIdDim d z
  have hgys_cast : ∀ {k₁ k₂ : ℤ} (h : k₁ = k₂) (x : rationalChowGroup Z.X k₁),
      normalConeBundleVirtualPullback G₀ hZ k₂ (rationalChowReindex h x) =
        rationalChowReindex (show k₁ - (s : ℤ) = k₂ - (s : ℤ) by rw [h])
          (normalConeBundleVirtualPullback G₀ hZ k₁ x) := by
    intro k₁ k₂ h x; subst h
    simp [rationalChowReindex_rfl]
  have hstep : rationalChowReindex (Int.add_zero (d - (s : ℤ)))
        (rationalChowFlatPullback hW₀ hW₁ ψ hψFlat 0 hψDim (d - (s : ℤ))
          (normalConeBundleVirtualPullback G₁ hZ d z)) =
      normalConeBundleVirtualPullback G₀ hZ d z := by
    have h1 := congrArg (rationalChowReindex (show d + (0 : ℕ) - (s : ℤ) = d - (s : ℤ) by omega))
      hflat_eq.symm
    simp only [LinearMap.comp_apply] at h1
    have h0 : d = d + ((0 : ℕ) : ℤ) := (Int.add_zero d).symm
    have hid_pull' : rationalChowFlatPullback hZ hZ idZ hIdFlat 0 hIdDim d z =
        rationalChowReindex h0 z := hid_pull
    rw [hid_pull', hgys_cast h0 z] at h1
    simp only [rationalChowReindex_trans, rationalChowReindex_rfl] at h1
    exact h1
  have hpush := congrArg (chowProperPushforward K (d - (s : ℤ)) hW₀ hW₁ ψ hψProp) hstep
  rw [chowProperPushforward_flatPullback_of_equiv hW₀ hW₁ ψ hψEquiv hψProp hψFlat hψDim
    (d - (s : ℤ)) (normalConeBundleVirtualPullback G₁ hZ d z)] at hpush
  exact hpush

end HodgeAtoms.Stack
