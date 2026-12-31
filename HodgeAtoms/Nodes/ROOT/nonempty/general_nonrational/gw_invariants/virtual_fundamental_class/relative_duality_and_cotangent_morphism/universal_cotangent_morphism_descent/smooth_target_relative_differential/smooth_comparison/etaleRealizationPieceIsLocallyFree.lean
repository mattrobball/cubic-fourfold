module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PresentationOfSections
import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility.dmEtaleChartMap_comp_schemeChartToBase
import Mathlib.CategoryTheory.Sites.Over
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_space_hom_of_stack_maps
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import Oka.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fibre_products
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Given a free trivialization of the pullback of `N` along `A.hom`, the inverse
trivialization sends the free basis sections to global sections over `A`, and those
sections restrict along every `f : B ⟶ A` over `Z` to the free basis sections over
`B` under the pulled-back trivialization. -/
private theorem bigSectionsRestrict_freeFrame {Z : Scheme.{u}} (N : Z.Modules)
    (A : Over Z) {I : Type u}
    (e : (Scheme.Modules.pullback A.hom).obj N ≅ SheafOfModules.free I) :
    ∃ s : I → Γ((Scheme.Modules.pullback A.hom).obj N, ⊤),
      (∀ i, s i = e.inv.app ⊤ (Scheme.Modules.Hom.app
        (SheafOfModules.ιFree (R := A.left.ringCatSheaf) i) ⊤ (1 : Γ(A.left, ⊤)))) ∧
      ∀ (B : Over Z) (f : B ⟶ A),
        ∃ eB : (Scheme.Modules.pullback B.hom).obj N ≅ SheafOfModules.free I, ∀ i,
          eB.hom.app ⊤ (Scheme.Modules.bigSectionsRestrict N f (s i)) =
            Scheme.Modules.Hom.app (SheafOfModules.ιFree (R := B.left.ringCatSheaf) i) ⊤
              (1 : Γ(B.left, ⊤)) := by
  refine ⟨fun i ↦ e.inv.app ⊤ (Scheme.Modules.Hom.app
    (SheafOfModules.ιFree (R := A.left.ringCatSheaf) i) ⊤ (1 : Γ(A.left, ⊤))), fun _ ↦ rfl,
    fun B f ↦ ⟨?_, fun i ↦ ?_⟩⟩
  · exact (Scheme.Modules.pullbackCongr (Over.w f)).symm.app N ≪≫
      (Scheme.Modules.pullbackComp f.left A.hom).symm.app N ≪≫
      (Scheme.Modules.pullback f.left).mapIso e ≪≫
      SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I
  · have h1 : f.left.pullbackSections ((Scheme.Modules.pullback A.hom).obj N) ⊤
        (e.inv.app ⊤ (Scheme.Modules.Hom.app
          (SheafOfModules.ιFree (R := A.left.ringCatSheaf) i) ⊤ (1 : Γ(A.left, ⊤)))) =
      ((Scheme.Modules.pullback f.left).map e.inv).app ⊤
        (f.left.pullbackSections (SheafOfModules.free I) ⊤
          (Scheme.Modules.Hom.app (SheafOfModules.ιFree (R := A.left.ringCatSheaf) i) ⊤
            (1 : Γ(A.left, ⊤)))) :=
      (Scheme.Hom.pullbackSections_naturality f.left (SheafOfModules.free I) ⊤ e.inv _).symm
    have h2 : f.left.pullbackSections (SheafOfModules.free I) ⊤
        (Scheme.Modules.Hom.app (SheafOfModules.ιFree (R := A.left.ringCatSheaf) i) ⊤
          (1 : Γ(A.left, ⊤))) =
      ((Scheme.Modules.pullback f.left).map
        (SheafOfModules.ιFree (R := A.left.ringCatSheaf) i)).app ⊤
        ((Scheme.Modules.pullbackObjUnitIso f.left).inv.app ⊤ (1 : Γ(B.left, ⊤))) := by
      rw [Scheme.Hom.pullbackObjUnitIso_inv_app_one]
      exact (Scheme.Hom.pullbackSections_naturality f.left _ ⊤
        (SheafOfModules.ιFree (R := A.left.ringCatSheaf) i) (1 : Γ(A.left, ⊤))).symm
    have hc1 : ∀ t, ((Scheme.Modules.pullbackCongr (Over.w f)).inv.app N).app ⊤
        (((Scheme.Modules.pullbackCongr (Over.w f)).hom.app N).app ⊤ t) = t := by
      intro t
      simp only [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app, Scheme.Modules.Hom.id_app,
        ConcreteCategory.id_apply]
    have hc2 : ∀ t, ((Scheme.Modules.pullbackComp f.left A.hom).inv.app N).app ⊤
        (((Scheme.Modules.pullbackComp f.left A.hom).hom.app N).app ⊤ t) = t := by
      intro t
      simp only [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
        ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app, Scheme.Modules.Hom.id_app,
        ConcreteCategory.id_apply]
    have hfree : (Scheme.Modules.pullback f.left).map
          (SheafOfModules.ιFree (R := A.left.ringCatSheaf) i) ≫
        (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom =
      (Scheme.Modules.pullbackObjUnitIso f.left).hom ≫
        (SheafOfModules.ιFree (R := B.left.ringCatSheaf) i) := by
      rw [Scheme.Modules.pullbackObjUnitIso_hom]
      exact SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom _ i
    have heBapp : ∀ t : Γ((Scheme.Modules.pullback B.hom).obj N, ⊤),
        (((Scheme.Modules.pullbackCongr (Over.w f)).symm.app N ≪≫
            (Scheme.Modules.pullbackComp f.left A.hom).symm.app N ≪≫
            (Scheme.Modules.pullback f.left).mapIso e ≪≫
            SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom).app ⊤ t =
          Scheme.Modules.Hom.app
              (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom ⊤
            (((Scheme.Modules.pullback f.left).map e.hom).app ⊤
              (((Scheme.Modules.pullbackComp f.left A.hom).inv.app N).app ⊤
                (((Scheme.Modules.pullbackCongr (Over.w f)).inv.app N).app ⊤ t))) := by
      intro t
      rfl
    rw [Scheme.Modules.bigSectionsRestrict_apply, h1, h2]
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [heBapp]
    rw [hc1, hc2]
    have hcancel : ∀ t : Γ((Scheme.Modules.pullback f.left).obj
          (SheafOfModules.free I), ⊤),
        ((Scheme.Modules.pullback f.left).map e.hom).app ⊤
          (((Scheme.Modules.pullback f.left).map e.inv).app ⊤ t) = t := by
      intro t
      have hm : (Scheme.Modules.pullback f.left).map e.inv ≫
            (Scheme.Modules.pullback f.left).map e.hom = 𝟙 _ := by
        calc (Scheme.Modules.pullback f.left).map e.inv ≫
              (Scheme.Modules.pullback f.left).map e.hom
            = (Scheme.Modules.pullback f.left).map (e.inv ≫ e.hom) :=
              ((Scheme.Modules.pullback f.left).map_comp e.inv e.hom).symm
          _ = (Scheme.Modules.pullback f.left).map (𝟙 _) :=
              congrArg (Scheme.Modules.pullback f.left).map (Iso.inv_hom_id e)
          _ = 𝟙 _ := (Scheme.Modules.pullback f.left).map_id _
      exact congrArg (fun φ ↦ Scheme.Modules.Hom.app φ ⊤ t) hm
    have hfreeapp : ∀ t : Γ((Scheme.Modules.pullback f.left).obj
          (SheafOfModules.unit A.left.ringCatSheaf), ⊤),
        Scheme.Modules.Hom.app
            (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom ⊤
          (((Scheme.Modules.pullback f.left).map
            (SheafOfModules.ιFree (R := A.left.ringCatSheaf) i)).app ⊤ t) =
        Scheme.Modules.Hom.app (SheafOfModules.ιFree (R := B.left.ringCatSheaf) i) ⊤
          (((Scheme.Modules.pullbackObjUnitIso f.left).hom).app ⊤ t) := by
      intro t
      exact congrArg (fun φ ↦ Scheme.Modules.Hom.app φ ⊤ t) hfree
    have hunit : ∀ t : Γ(B.left, ⊤),
        ((Scheme.Modules.pullbackObjUnitIso f.left).hom).app ⊤
          (((Scheme.Modules.pullbackObjUnitIso f.left).inv).app ⊤ t) = t := by
      intro t
      exact congrArg (fun φ : CategoryTheory.MonoidalCategoryStruct.tensorUnit
            B.left.Modules ⟶ CategoryTheory.MonoidalCategoryStruct.tensorUnit
            B.left.Modules ↦ Scheme.Modules.Hom.app φ ⊤ t)
        (Iso.inv_hom_id (Scheme.Modules.pullbackObjUnitIso f.left))
    rw [hcancel, hfreeapp, hunit]

/-- Kernel vanishing for the presentation morphism `π1`: a free-sheaf section over
the slice site mapping to zero is already zero, proved by writing it locally as a
finite combination of basis sections and reading coordinates in the frame
trivialization over each chart. -/
private theorem etaleRealizationPiece_pi1_kernel
    (X : AlgSpace.{u}) (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (𝒰 : V.U.OpenCover.{u}) (I : 𝒰.I₀ → Type u) (i : 𝒰.I₀) (Y : Over V)

    (mT : ∀ (T : Over Y.left), I i → Γ((Scheme.Modules.pullback
        (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤))
    (heT : ∀ (T : Over Y.left),
      ∃ eT : (Scheme.Modules.pullback
          (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N ≅
        SheafOfModules.free (R := T.left.U.ringCatSheaf) (I i),
      ∀ j, eT.hom.app ⊤ (mT T j) =
        Scheme.Modules.Hom.app
          (SheafOfModules.ιFree (R := T.left.U.ringCatSheaf) j) ⊤
          (1 : Γ(T.left.U, ⊤)))
    (π1 : SheafOfModules.free (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)) (ULift.{u + 1, u} (I i)) ⟶
      ((etaleModuleRealization X Z g N hN).over Y.left))
    (βEquivOf : ∀ (T : Over Y.left),
      ((((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj (Opposite.op T)) ≃+* Γ(T.left.U, ⊤)))
    (hπcombo : ∀ (B : Over Y.left) (l : ULift.{u + 1, u} (I i))
      (r : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj (Opposite.op B))),
      π1.val.app (Opposite.op B)
          (r • ((SheafOfModules.ιFree (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)) l).val.app
            (Opposite.op B)
            (1 : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj (Opposite.op B))))) =
        r • cast (α := ↑((etaleModuleRealization X Z g N hN).val.obj
              (Opposite.op B.left)))
            (β := ↑(((etaleModuleRealization X Z g N hN).over Y.left).val.obj
              (Opposite.op B))) rfl (ULift.up (mT B l.down)))
    (htermdown : ∀ (B : Over Y.left)
      (r : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj (Opposite.op B)))
      (x : Γ((Scheme.Modules.pullback
        (schemeChartToBase B.left (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤)),
      (r • cast (α := ↑((etaleModuleRealization X Z g N hN).val.obj
              (Opposite.op B.left)))
            (β := ↑(((etaleModuleRealization X Z g N hN).over Y.left).val.obj
              (Opposite.op B))) rfl (ULift.up x)).down =
        βEquivOf B r • x) :
    ∀ (T : Over Y.left)
      (y : (SheafOfModules.free (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left))
        (ULift.{u + 1, u} (I i))).val.obj (Opposite.op T)),
      π1.val.app (Opposite.op T) y = 0 → y = 0 := by
  classical
  intro T y hy
  obtain ⟨S0, hS0, hrep⟩ :=
    Stacks.SheafOfModules.FreeSheafification.exists_finsupp_free
      ((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)) (ULift.{u + 1, u} (I i)) y
  have hF : Presheaf.IsSheaf
      ((schemeObjectSite (ofAlgSpace X).toSchPseudofunctor).over Y.left)
      ((SheafOfModules.free (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left))
        (ULift.{u + 1, u} (I i))).val.presheaf ⋙ forget AddCommGrpCat) :=
    (CategoryTheory.Presheaf.isSheaf_iff_isSheaf_forget _ _ _).mp
      (SheafOfModules.free (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left))
        (ULift.{u + 1, u} (I i))).isSheaf
  have hsep := ((CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).mp hF S0 hS0).isSeparatedFor
  apply hsep.ext
  intro B gg hg
  obtain ⟨c, hc⟩ := hrep gg hg
  have hnat : π1.val.app (Opposite.op B)
      ((SheafOfModules.free (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left))
        (ULift.{u + 1, u} (I i))).val.map gg.op y) = 0 := by
    rw [PresheafOfModules.naturality_apply, hy]
    exact map_zero _
  rw [hc, map_finsuppSum] at hnat
  simp only [hπcombo] at hnat
  have hdown0 : (c.sum (fun l r => r • cast
      (α := ↑((etaleModuleRealization X Z g N hN).val.obj (Opposite.op B.left)))
      (β := ↑(((etaleModuleRealization X Z g N hN).over Y.left).val.obj
        (Opposite.op B))) rfl (ULift.up (mT B l.down)))).down = 0 := by
    rw [hnat]; rfl
  have hdownsum : ∀ {ι : Type (u + 1)} (s : Finset ι)
      (f : ι → ((etaleModuleRealization X Z g N hN).over Y.left).val.obj
        (Opposite.op B)),
      (∑ i ∈ s, f i).down = ∑ i ∈ s, (f i).down := by
    intro ι s f
    induction s using Finset.induction with
    | empty => rfl
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      show (f a).down + (∑ x ∈ s, f x).down = (f a).down + ∑ x ∈ s, (f x).down
      rw [ih]
  have hsumdown : (∑ l ∈ c.support,
        ((c l • cast
          (α := ↑((etaleModuleRealization X Z g N hN).val.obj
            (Opposite.op B.left)))
          (β := ↑(((etaleModuleRealization X Z g N hN).over Y.left).val.obj
            (Opposite.op B))) rfl (ULift.up (mT B l.down))).down)) =
      ∑ l ∈ c.support, βEquivOf B (c l) • mT B l.down :=
    Finset.sum_congr rfl fun l _ => htermdown B (c l) (mT B l.down)
  have hsum0 : (∑ l ∈ c.support, βEquivOf B (c l) • mT B l.down) = 0 := by
    have h := hdown0
    rw [show c.sum (fun l r => r • cast
        (α := ↑((etaleModuleRealization X Z g N hN).val.obj (Opposite.op B.left)))
        (β := ↑(((etaleModuleRealization X Z g N hN).over Y.left).val.obj
          (Opposite.op B))) rfl (ULift.up (mT B l.down))) =
      ∑ l ∈ c.support, (c l • cast
        (α := ↑((etaleModuleRealization X Z g N hN).val.obj (Opposite.op B.left)))
        (β := ↑(((etaleModuleRealization X Z g N hN).over Y.left).val.obj
          (Opposite.op B))) rfl (ULift.up (mT B l.down))) from rfl,
      hdownsum, hsumdown] at h
    exact h
  obtain ⟨eB, heB⟩ := heT B
  have h3 := congrArg (fun z => eB.hom.app ⊤ z) hsum0
  rw [map_sum] at h3
  have hcoord : ∀ k : I i, βEquivOf B (c (ULift.up k)) = 0 := by
    intro k
    let pr : SheafOfModules.free (R := B.left.U.ringCatSheaf) (I i) ⟶
        SheafOfModules.unit B.left.U.ringCatSheaf :=
      CategoryTheory.Limits.Cofan.IsColimit.desc
        (SheafOfModules.isColimitFreeCofan (I i))
        (fun j => if j = k then 𝟙 _ else 0)
    have hpr : ∀ j, (SheafOfModules.ιFree (R := B.left.U.ringCatSheaf) j) ≫ pr =
        if j = k then 𝟙 _ else 0 :=
      fun j => CategoryTheory.Limits.Cofan.IsColimit.fac _ _ j
    have hprbasis : ∀ j, Scheme.Modules.Hom.app pr ⊤
        (Scheme.Modules.Hom.app
          (SheafOfModules.ιFree (R := B.left.U.ringCatSheaf) j) ⊤
          (1 : Γ(B.left.U, ⊤))) =
        if j = k then (1 : Γ(B.left.U, ⊤)) else 0 := by
      intro j
      have hstep : Scheme.Modules.Hom.app pr ⊤
            (Scheme.Modules.Hom.app
              (SheafOfModules.ιFree (R := B.left.U.ringCatSheaf) j) ⊤
              (1 : Γ(B.left.U, ⊤))) =
          Scheme.Modules.Hom.app
            ((SheafOfModules.ιFree (R := B.left.U.ringCatSheaf) j) ≫ pr) ⊤
            (1 : Γ(B.left.U, ⊤)) := rfl
      rw [hstep]
      have h2 := congrArg (fun φ : SheafOfModules.unit B.left.U.ringCatSheaf ⟶
          SheafOfModules.unit B.left.U.ringCatSheaf =>
        Scheme.Modules.Hom.app φ ⊤ (1 : Γ(B.left.U, ⊤))) (hpr j)
      refine h2.trans ?_
      by_cases hjk : j = k
      · subst hjk
        simp only [ite_true]
        rfl
      · simp only [hjk, ite_false]
        show (0 : Γ(SheafOfModules.unit B.left.U.ringCatSheaf, ⊤) ⟶
          Γ(SheafOfModules.unit B.left.U.ringCatSheaf, ⊤)) (1 : Γ(B.left.U, ⊤)) = 0
        rfl
    have h4 : (∑ l ∈ c.support, βEquivOf B (c l) •
        (if l.down = k then (1 : Γ(B.left.U, ⊤)) else 0)) = 0 := by
      have step : (∑ l ∈ c.support, βEquivOf B (c l) •
            (if l.down = k then (1 : Γ(B.left.U, ⊤)) else 0)) =
          Scheme.Modules.Hom.app pr ⊤ (Scheme.Modules.Hom.app eB.hom ⊤
            (∑ l ∈ c.support, βEquivOf B (c l) • mT B l.down)) := by
        rw [map_sum, map_sum]
        apply Finset.sum_congr rfl
        intro l _
        have h1 := congrArg (fun z : Γ(B.left.U, ⊤) =>
          βEquivOf B (c l) • z) (hprbasis l.down).symm
        refine h1.trans ?_
        have h2 := (Scheme.Modules.Hom.app_smul pr (βEquivOf B (c l))
          (Scheme.Modules.Hom.app
            (SheafOfModules.ιFree (R := B.left.U.ringCatSheaf) l.down) ⊤
            (1 : Γ(B.left.U, ⊤)))).symm
        refine h2.trans ?_
        congr 1
        exact ((Scheme.Modules.Hom.app_smul eB.hom _ _).trans
          (congrArg _ (heB l.down))).symm
      rw [step, hsum0]
      simp only [map_zero]
      exact rfl
    have hterm0 : ∀ l ∈ c.support, l ≠ ULift.up k →
        βEquivOf B (c l) • (if l.down = k then (1 : Γ(B.left.U, ⊤)) else 0) = 0 := by
      intro l _ hlne
      have hne : l.down ≠ k := by
        intro hkd
        apply hlne
        exact ULift.ext_iff.mpr (by rw [hkd])
      simp [hne]
    have hterm1 : ULift.up.{u + 1, u} k ∉ c.support →
        βEquivOf B (c (ULift.up.{u + 1, u} k)) •
          (if (ULift.up.{u + 1, u} k).down = k then (1 : Γ(B.left.U, ⊤)) else 0) = 0 := by
      intro hnot
      simp [Finsupp.notMem_support_iff.mp hnot]
    rw [Finset.sum_eq_single _ hterm0 hterm1] at h4
    simpa using h4
  have hc0 : c = 0 := by
    ext l
    have hβ0 := hcoord l.down
    rw [ULift.up_down] at hβ0
    have hcl : c l = 0 := by
      apply EquivLike.injective (βEquivOf B)
      simp [hβ0]
    simp [hcl]
  show (SheafOfModules.free (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left))
      (ULift.{u + 1, u} (I i))).val.map gg.op y =
    (SheafOfModules.free (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left))
      (ULift.{u + 1, u} (I i))).val.map gg.op 0
  rw [map_zero, hc, hc0]
  exact Finsupp.sum_zero_index

/-- Geometric cover step (from the h342 draft): the charts over the opens in a Zariski
covering sieve of the top open of `T.left.U` cover `T` over `Y0` in the scheme-object site. -/
private theorem etaleRealizationPiece_open_cover
    (X : AlgSpace.{u})
    (Y0 : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (T : Over Y0)
    (Sz : Sieve (⊤ : T.left.U.Opens))
    (hSz : Sz ∈ Opens.grothendieckTopology T.left.U ⊤) :
    ∃ (Bchart : ∀ _W : T.left.U.Opens, InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
      (hBchart : ∀ W : T.left.U.Opens, Bchart W ⟶ T.left)
      (hU : ∀ W : T.left.U.Opens, (Bchart W).U = W.toScheme),
      (∀ W : T.left.U.Opens,
        AlgSpace.ofScheme.preimage
          ((Bchart W).chart.inv ≫ (hBchart W).hom.φ ≫ T.left.chart.hom) =
        (hU W) ▸ W.ι) ∧
      Sieve.ofArrows
        (fun i : {W : T.left.U.Opens // Sz.arrows (homOfLE le_top : W ⟶ ⊤)} =>
          Over.mk (hBchart i.1 ≫ T.hom))
        (fun i : {W : T.left.U.Opens // Sz.arrows (homOfLE le_top : W ⟶ ⊤)} =>
          Over.homMk (hBchart i.1) rfl) ∈
        ((schemeObjectSite (ofAlgSpace X).toSchPseudofunctor).over Y0) T := by
  classical
  have hisoEt : IsEtaleSpaceHom T.left.chart.inv := by
    refine isEtaleSpaceHom_of_isPullback T.left.chart.inv (fun S t => ?_)
    refine ⟨yoneda.obj S, IsAlgebraicSpace.yoneda_obj S,
      t ≫ T.left.chart.hom.hom, yoneda.map (𝟙 S), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 S)).2
        (inferInstance : Etale (𝟙 S))
  let φe : ∀ W : T.left.U.Opens,
      AlgSpace.ofScheme.obj W.toScheme ⟶ T.left.object.V :=
    fun W => AlgSpace.ofScheme.map W.ι ≫ T.left.chart.inv
  let Bobj : ∀ W : T.left.U.Opens,
      AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor :=
    fun W => by
      let vW := (HodgeAtoms.Stack.ofPresheafHom (φe W).hom).vcomp T.left.object.v
      have hvW : IsRepresentableWith (HoldsViaSome @Etale) vW :=
        compositionRepresentableEtale _ _
          ((isEtaleSpaceHom_iff (φe W)).1
            (isEtaleSpaceHom_comp _ _
              ((schemeYoneda_morphism_isEtale_iff T.left.U W.toScheme W.ι).1
                (by infer_instance))
              hisoEt))
          T.left.object.isEtale
      exact ⟨AlgSpace.ofScheme.obj W.toScheme, vW, hvW⟩
  let Bchart : ∀ W : T.left.U.Opens, InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor =>
        A.object) :=
    fun W => ⟨Bobj W, W.toScheme, Iso.refl _⟩
  let hBchart : ∀ W : T.left.U.Opens, Bchart W ⟶ T.left :=
    fun W => InducedCategory.homMk ⟨φe W, by exact Iso.refl _⟩
  have hpre : ∀ W : T.left.U.Opens,
      AlgSpace.ofScheme.preimage
        ((Bchart W).chart.inv ≫ (hBchart W).hom.φ ≫ T.left.chart.hom) = W.ι := by
    intro W
    apply AlgSpace.ofScheme.map_injective
    rw [AlgSpace.ofScheme.map_preimage]
    show (Bchart W).chart.inv ≫ φe W ≫ T.left.chart.hom =
      AlgSpace.ofScheme.map W.ι
    show (Bchart W).chart.inv ≫
        (AlgSpace.ofScheme.map W.ι ≫ T.left.chart.inv) ≫ T.left.chart.hom =
      AlgSpace.ofScheme.map W.ι
    show (𝟙 (AlgSpace.ofScheme.obj W.toScheme)) ≫
        (AlgSpace.ofScheme.map W.ι ≫ T.left.chart.inv) ≫ T.left.chart.hom =
      AlgSpace.ofScheme.map W.ι
    simp [Category.assoc]
  have hpack : ∃ (Bchart' : ∀ W : T.left.U.Opens, InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
      (hBchart' : ∀ W : T.left.U.Opens, Bchart' W ⟶ T.left)
      (hV : ∀ W : T.left.U.Opens,
        (Bchart' W).object.V = AlgSpace.ofScheme.obj W.toScheme)
      (hU : ∀ W : T.left.U.Opens, (Bchart' W).U = W.toScheme),
      (∀ W : T.left.U.Opens,
        φe W = eqToHom (hV W).symm ≫ (hBchart' W).hom.φ) ∧
      (∀ W : T.left.U.Opens,
        AlgSpace.ofScheme.preimage
          ((Bchart' W).chart.inv ≫ (hBchart' W).hom.φ ≫ T.left.chart.hom) =
        (hU W) ▸ W.ι) :=
    ⟨Bchart, hBchart, fun W => rfl, fun W => rfl,
      fun W => by
        show φe W = (𝟙 (AlgSpace.ofScheme.obj W.toScheme)) ≫ φe W
        simp, hpre⟩
  obtain ⟨Bchart', hBchart', hV, hU, hE1, hpre'⟩ := hpack
  let Bover : ∀ W : T.left.U.Opens, Over Y0 :=
    fun W => Over.mk (hBchart' W ≫ T.hom)
  let ggW : ∀ W : T.left.U.Opens, Bover W ⟶ T :=
    fun W => Over.homMk (hBchart' W) rfl
  refine ⟨Bchart', hBchart', hU, hpre', ?_⟩
  let ιW := {W : T.left.U.Opens // Sz.arrows (homOfLE le_top : W ⟶ ⊤)}
  let S : Sieve T :=
    Sieve.ofArrows (fun i : ιW => Bover i.1) (fun i : ιW => ggW i.1)
  have hScover : S ∈ ((schemeObjectSite (ofAlgSpace X).toSchPseudofunctor).over
      Y0) T := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    show Sieve.ofArrows _ _ ∈ ((etalePrecoverage
        (ofAlgSpace X).toSchPseudofunctor).comap
      (inducedFunctor (fun A : SchemeChartEtaleObjectData
        (ofAlgSpace X).toSchPseudofunctor => A.object))).toGrothendieck T.left
    apply Precoverage.generate_mem_toGrothendieck
    rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows]
    refine ⟨?_, ?_⟩
    · intro Wobj f hf
      cases hf with
      | mk i =>
        exact isEtaleSpaceHom_of_stackMaps_repEtale _ _ _ (ggW i.1).left.hom.iso
          (Bchart' i.1).object.isEtale T.left.object.isEtale
    · intro xpt
      have hpt : ∃ t : T.left.U,
          schemePoint T.left.U t = Points.map T.left.chart.hom.hom xpt := by
        refine Points.ind (motive := fun p : Points (yoneda.obj T.left.U) =>
          ∃ t : T.left.U, schemePoint T.left.U t = p) (fun fp => ?_) _
        obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
        let _ := hK.toField
        let e : fp.S ≅ Spec (CommRingCat.of K) := e
        let s0 : fp.S := e.inv default
        let φ : fp.S ⟶ T.left.U := fp.x
        refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
          ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
        exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
      obtain ⟨t, ht⟩ := hpt
      rw [Opens.mem_grothendieckTopology] at hSz
      obtain ⟨W, gW, hW, htW⟩ := hSz t (by trivial)
      have hW' : Sz.arrows (homOfLE le_top : W ⟶ ⊤) := hW
      have hfW : Presieve.ofArrows
          (fun i : ιW => (inducedFunctor (fun A : SchemeChartEtaleObjectData
            (ofAlgSpace X).toSchPseudofunctor => A.object)).obj (Bover i.1).left)
          (fun i : ιW => (inducedFunctor (fun A : SchemeChartEtaleObjectData
            (ofAlgSpace X).toSchPseudofunctor => A.object)).map (ggW i.1).left)
          ((inducedFunctor (fun A : SchemeChartEtaleObjectData
            (ofAlgSpace X).toSchPseudofunctor => A.object)).map (ggW W).left) :=
        Presieve.ofArrows.mk (⟨W, hW'⟩ : ιW)
      refine ⟨_, _, hfW,
        Points.map (eqToHom (hV W).symm).hom
          (schemePoint (AlgebraicGeometry.Scheme.Opens.toScheme W) ⟨t, htW⟩), ?_⟩
      have hφ : EtaleSiteHom.φ ((inducedFunctor (fun A : SchemeChartEtaleObjectData
          (ofAlgSpace X).toSchPseudofunctor => A.object)).map (ggW W).left) =
          (hBchart' W).hom.φ := rfl
      have hhom : (eqToHom (hV W).symm).hom ≫ ((hBchart' W).hom.φ).hom =
          (φe W).hom :=
        congrArg (fun ψ : AlgSpace.ofScheme.obj
            (AlgebraicGeometry.Scheme.Opens.toScheme W) ⟶ T.left.object.V =>
          ψ.hom) (hE1 W).symm
      rw [hφ]
      refine Eq.trans (pointsMap_comp _ _ _).symm ?_
      rw [hhom]
      show Points.map (φe W).hom
        (schemePoint (AlgebraicGeometry.Scheme.Opens.toScheme W) ⟨t, htW⟩) = xpt
      show Points.map (yoneda.map (AlgebraicGeometry.Scheme.Opens.ι W) ≫
        T.left.chart.inv.hom)
        (schemePoint (AlgebraicGeometry.Scheme.Opens.toScheme W) ⟨t, htW⟩) = xpt
      erw [pointsMap_comp, schemePoint_map]
      show Points.map T.left.chart.inv.hom (schemePoint T.left.U t) = xpt
      rw [ht, ← pointsMap_comp,
        show T.left.chart.hom.hom ≫ T.left.chart.inv.hom = 𝟙 _ from
          congrArg (fun φ => φ.hom) (Iso.hom_inv_id T.left.chart)]
      exact pointsMap_id _ _
  exact hScover

/-- Generic free-section transport: if a global section `z` of the free sheaf on `I`
over `T`, restricted to an open `W` of `T`, is the sum of coefficients `c j` in
`Γ(T, W)` times the basis sections over `W`, then pulling `z` back along `f : S ⟶ T`
(with `⊤ ≤ f ⁻¹ᵁ W`) and applying any sheaf morphism `θ` from the pulled-back free
sheaf to the free sheaf over `S` that sends pulled-back basis sections at `⊤` to
basis sections gives the sum of the pulled-back coefficients times the basis
sections over `S`. -/
private theorem pullbackSections_freeTransport {S T : Scheme.{u}} (f : S ⟶ T)
    {I : Type u} (W : T.Opens) (h : (⊤ : S.Opens) ≤ f ⁻¹ᵁ W)
    (z : Γ(SheafOfModules.free (R := T.ringCatSheaf) I, ⊤))
    (c : I →₀ Γ(T, W))
    (hc : (Scheme.Modules.presheaf (SheafOfModules.free (R := T.ringCatSheaf) I)).map
        (homOfLE le_top).op z =
      c.sum fun j r => r • ((SheafOfModules.ιFree (R := T.ringCatSheaf) j).val.app
        (Opposite.op W) (1 : Γ(T, W))))
    (θ : (Scheme.Modules.pullback f).obj
        (SheafOfModules.free (R := T.ringCatSheaf) I) ⟶
      SheafOfModules.free (R := S.ringCatSheaf) I)
    (hbasis : ∀ j, Scheme.Modules.Hom.app θ ⊤
          (f.pullbackSections (SheafOfModules.free (R := T.ringCatSheaf) I) ⊤
            (Scheme.Modules.Hom.app
              (SheafOfModules.ιFree (R := T.ringCatSheaf) j) ⊤
              (1 : Γ(T, ⊤)))) =
        Scheme.Modules.Hom.app
          (SheafOfModules.ιFree (R := S.ringCatSheaf) j) ⊤
          (1 : Γ(S, ⊤))) :
    Scheme.Modules.Hom.app θ ⊤
        (f.pullbackSections (SheafOfModules.free (R := T.ringCatSheaf) I) ⊤ z) =
      c.sum fun j r => ((Scheme.Hom.appLE f W ⊤ h).hom r) •
        ((SheafOfModules.ιFree (R := S.ringCatSheaf) j).val.app
          (Opposite.op ⊤) (1 : Γ(S, ⊤))) := by
  classical
  have hzW : Scheme.Hom.pullbackSectionsLE f
        (SheafOfModules.free (R := T.ringCatSheaf) I) W ⊤ h
        ((Scheme.Modules.presheaf (SheafOfModules.free (R := T.ringCatSheaf) I)).map
          (homOfLE le_top).op z) =
      f.pullbackSections (SheafOfModules.free (R := T.ringCatSheaf) I) ⊤ z := by
    exact (Scheme.Hom.pullbackSectionsLE_map f
      (SheafOfModules.free (R := T.ringCatSheaf) I) ⊤ ⊤ le_top (homOfLE le_top) h _).trans
      (Scheme.Hom.pullbackSectionsLE_top f _ _)
  have hbasisW2 : ∀ j, Scheme.Hom.pullbackSectionsLE f
        (SheafOfModules.free (R := T.ringCatSheaf) I) W ⊤ h
        ((Scheme.Modules.presheaf (SheafOfModules.free (R := T.ringCatSheaf) I)).map
          (homOfLE le_top).op
          (Scheme.Modules.Hom.app
            (SheafOfModules.ιFree (R := T.ringCatSheaf) j) ⊤
            (1 : Γ(T, ⊤)))) =
      f.pullbackSections (SheafOfModules.free (R := T.ringCatSheaf) I) ⊤
        (Scheme.Modules.Hom.app
          (SheafOfModules.ιFree (R := T.ringCatSheaf) j) ⊤
          (1 : Γ(T, ⊤))) := by
    intro j
    exact (Scheme.Hom.pullbackSectionsLE_map f
      (SheafOfModules.free (R := T.ringCatSheaf) I) ⊤ ⊤ le_top (homOfLE le_top) h _).trans
      (Scheme.Hom.pullbackSectionsLE_top f _ _)
  have hbasisWval : ∀ j,
      ((SheafOfModules.ιFree (R := T.ringCatSheaf) j).val.app (Opposite.op W)
          (1 : Γ(T, W))) =
        (Scheme.Modules.presheaf (SheafOfModules.free (R := T.ringCatSheaf) I)).map
          (homOfLE le_top).op
          (Scheme.Modules.Hom.app
            (SheafOfModules.ιFree (R := T.ringCatSheaf) j) ⊤
            (1 : Γ(T, ⊤))) := by
    intro j
    have h1 : ((SheafOfModules.ιFree (R := T.ringCatSheaf) j).val.app (Opposite.op W)
          (1 : Γ(T, W))) =
        Scheme.Modules.Hom.app
          (SheafOfModules.ιFree (R := T.ringCatSheaf) j) W
          (T.presheaf.map (homOfLE le_top).op (1 : Γ(T, ⊤))) := by
      have hone : (1 : Γ(T, W)) =
          T.presheaf.map (homOfLE le_top).op (1 : Γ(T, ⊤)) := by
        simp only [map_one]
      rw [hone]
      exact (Scheme.Modules.Hom.app_apply _ _ _).symm
    exact h1.trans (Stacks.AlgebraicGeometry.Scheme.Modules.Hom.app_presheaf_map _ _ _)
  calc Scheme.Modules.Hom.app θ ⊤
        (f.pullbackSections (SheafOfModules.free (R := T.ringCatSheaf) I) ⊤ z)
      = Scheme.Modules.Hom.app θ ⊤
          (Scheme.Hom.pullbackSectionsLE f
            (SheafOfModules.free (R := T.ringCatSheaf) I) W ⊤ h
            ((Scheme.Modules.presheaf (SheafOfModules.free (R := T.ringCatSheaf) I)).map
              (homOfLE le_top).op z)) := by rw [hzW]
    _ = Scheme.Modules.Hom.app θ ⊤
          (Scheme.Hom.pullbackSectionsLE f
            (SheafOfModules.free (R := T.ringCatSheaf) I) W ⊤ h
            (c.sum fun j r => r •
              ((SheafOfModules.ιFree (R := T.ringCatSheaf) j).val.app
                (Opposite.op W) (1 : Γ(T, W))))) :=
        congrArg (fun t => Scheme.Modules.Hom.app θ ⊤
          (Scheme.Hom.pullbackSectionsLE f
            (SheafOfModules.free (R := T.ringCatSheaf) I) W ⊤ h t)) hc
    _ = (c.sum fun j r => ((Scheme.Hom.appLE f W ⊤ h).hom r) •
          ((SheafOfModules.ιFree (R := S.ringCatSheaf) j).val.app
            (Opposite.op ⊤) (1 : Γ(S, ⊤))) :
          Γ(SheafOfModules.free (R := S.ringCatSheaf) I, ⊤)) := by
        have hpull : Scheme.Hom.pullbackSectionsLE f
              (SheafOfModules.free (R := T.ringCatSheaf) I) W ⊤ h
              (c.sum fun j r => r •
                ((SheafOfModules.ιFree (R := T.ringCatSheaf) j).val.app
                  (Opposite.op W) (1 : Γ(T, W)))) =
            c.sum fun j r => ((Scheme.Hom.appLE f W ⊤ h).hom r) •
              (Scheme.Hom.pullbackSectionsLE f
                (SheafOfModules.free (R := T.ringCatSheaf) I) W ⊤ h
                ((SheafOfModules.ιFree (R := T.ringCatSheaf) j).val.app
                  (Opposite.op W) (1 : Γ(T, W)))) := by
          exact (map_finsuppSum _ _ _).trans
            (Finsupp.sum_congr fun j _ => map_smulₛₗ _ _ _)
        rw [hpull, map_finsuppSum]
        apply Finsupp.sum_congr
        intro j _
        have hθbasis : Scheme.Modules.Hom.app θ ⊤
              (Scheme.Hom.pullbackSectionsLE f
                (SheafOfModules.free (R := T.ringCatSheaf) I) W ⊤ h
                ((SheafOfModules.ιFree (R := T.ringCatSheaf) j).val.app
                  (Opposite.op W) (1 : Γ(T, W)))) =
            Scheme.Modules.Hom.app
              (SheafOfModules.ιFree (R := S.ringCatSheaf) j) ⊤
              (1 : Γ(S, ⊤)) :=
          (congrArg (fun t => Scheme.Modules.Hom.app θ ⊤ t)
            ((congrArg (Scheme.Hom.pullbackSectionsLE f
              (SheafOfModules.free (R := T.ringCatSheaf) I) W ⊤ h)
              (hbasisWval j)).trans (hbasisW2 j))).trans (hbasis j)
        exact (Scheme.Modules.Hom.app_smul θ _ _).trans
          (congrArg _ hθbasis)

/-- Finite frame coordinates restrict along `f`: if a global section `x` of the
pullback of `N` to `T`, read in a free frame `eT` on `T`, has finite coordinates
`c` over an open `W` of `T` containing the image of `B`, then the restriction of
`x` along `f : B ⟶ T` over `Z` is the finite sum of the coefficients pulled back
along `f.left` by `appLE` times the restricted frame vectors. -/
private theorem bigSectionsRestrict_frameCoordinates {Z : Scheme.{u}} (N : Z.Modules)
    (B T : Over Z) (f : B ⟶ T) {I : Type u}
    (eT : (Scheme.Modules.pullback T.hom).obj N ≅
      SheafOfModules.free (R := T.left.ringCatSheaf) I)
    (W : T.left.Opens) (h : (⊤ : B.left.Opens) ≤ f.left ⁻¹ᵁ W)
    (x : Γ((Scheme.Modules.pullback T.hom).obj N, ⊤))
    (c : I →₀ Γ(T.left, W))
    (hc : (Scheme.Modules.presheaf (SheafOfModules.free (R := T.left.ringCatSheaf) I)).map
        (homOfLE le_top).op (eT.hom.app ⊤ x) =
      c.sum fun j r => r • ((SheafOfModules.ιFree (R := T.left.ringCatSheaf) j).val.app
        (Opposite.op W) (1 : Γ(T.left, W)))) :
    Scheme.Modules.bigSectionsRestrict N f x =
      c.sum fun j r => ((Scheme.Hom.appLE f.left W ⊤ h).hom r) •
        Scheme.Modules.bigSectionsRestrict N f
          (eT.inv.app ⊤ (Scheme.Modules.Hom.app
            (SheafOfModules.ιFree (R := T.left.ringCatSheaf) j) ⊤
            (1 : Γ(T.left, ⊤)))) := by
  classical
  obtain ⟨eB, heBapp⟩ : ∃ eB : (Scheme.Modules.pullback B.hom).obj N ≅
        SheafOfModules.free (R := B.left.ringCatSheaf) I,
      ∀ t : Γ((Scheme.Modules.pullback B.hom).obj N, ⊤),
        eB.hom.app ⊤ t =
          Scheme.Modules.Hom.app
              (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom ⊤
            (((Scheme.Modules.pullback f.left).map eT.hom).app ⊤
              (((Scheme.Modules.pullbackComp f.left T.hom).inv.app N).app ⊤
                (((Scheme.Modules.pullbackCongr (Over.w f)).inv.app N).app ⊤ t))) :=
    ⟨(Scheme.Modules.pullbackCongr (Over.w f)).symm.app N ≪≫
        (Scheme.Modules.pullbackComp f.left T.hom).symm.app N ≪≫
        (Scheme.Modules.pullback f.left).mapIso eT ≪≫
        SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I,
      fun t => rfl⟩
  have hc1 : ∀ t, ((Scheme.Modules.pullbackCongr (Over.w f)).inv.app N).app ⊤
      (((Scheme.Modules.pullbackCongr (Over.w f)).hom.app N).app ⊤ t) = t := by
    intro t
    simp only [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app, Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply]
  have hc2 : ∀ t, ((Scheme.Modules.pullbackComp f.left T.hom).inv.app N).app ⊤
      (((Scheme.Modules.pullbackComp f.left T.hom).hom.app N).app ⊤ t) = t := by
    intro t
    simp only [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app,
      ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app, Scheme.Modules.Hom.id_app,
      ConcreteCategory.id_apply]
  have hkey : ∀ y : Γ((Scheme.Modules.pullback T.hom).obj N, ⊤),
      eB.hom.app ⊤ (Scheme.Modules.bigSectionsRestrict N f y) =
        Scheme.Modules.Hom.app
            (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom ⊤
          (f.left.pullbackSections
            (SheafOfModules.free (R := T.left.ringCatSheaf) I) ⊤
            (eT.hom.app ⊤ y)) := by
    intro y
    have hinner : ∀ s : Γ(((Scheme.Modules.pullback T.hom ⋙
          Scheme.Modules.pullback f.left).obj N), ⊤),
        ((Scheme.Modules.pullbackCongr (Over.w f)).inv.app N).app ⊤
          (((Scheme.Modules.pullbackComp f.left T.hom).hom.app N ≫
            (Scheme.Modules.pullbackCongr (Over.w f)).hom.app N).app ⊤ s) =
        (((Scheme.Modules.pullbackComp f.left T.hom).hom.app N).app ⊤ s) :=
      fun s => hc1 _
    calc eB.hom.app ⊤ (Scheme.Modules.bigSectionsRestrict N f y)
        = Scheme.Modules.Hom.app
            (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom ⊤
            (((Scheme.Modules.pullback f.left).map eT.hom).app ⊤
              (((Scheme.Modules.pullbackComp f.left T.hom).inv.app N).app ⊤
                (((Scheme.Modules.pullbackCongr (Over.w f)).inv.app N).app ⊤
                  (((Scheme.Modules.pullbackComp f.left T.hom).hom.app N ≫
                    (Scheme.Modules.pullbackCongr (Over.w f)).hom.app N).app ⊤
                    (f.left.pullbackSections
                      ((Scheme.Modules.pullback T.hom).obj N) ⊤ y))))) := by
          rw [Scheme.Modules.bigSectionsRestrict_apply]
          exact heBapp _
      _ = Scheme.Modules.Hom.app
            (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom ⊤
            (((Scheme.Modules.pullback f.left).map eT.hom).app ⊤
              (f.left.pullbackSections
                ((Scheme.Modules.pullback T.hom).obj N) ⊤ y)) :=
        (congrArg (fun u => Scheme.Modules.Hom.app
            (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom ⊤
            (((Scheme.Modules.pullback f.left).map eT.hom).app ⊤
              (((Scheme.Modules.pullbackComp f.left T.hom).inv.app N).app ⊤ u)))
          (hinner _)).trans
        (congrArg (fun u => Scheme.Modules.Hom.app
            (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom ⊤
            (((Scheme.Modules.pullback f.left).map eT.hom).app ⊤ u)) (hc2 _))
      _ = Scheme.Modules.Hom.app
            (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom ⊤
          (f.left.pullbackSections
            (SheafOfModules.free (R := T.left.ringCatSheaf) I) ⊤
            (eT.hom.app ⊤ y)) :=
        congrArg (fun t => Scheme.Modules.Hom.app
            (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom ⊤ t)
          (Scheme.Hom.pullbackSections_naturality f.left _ ⊤ eT.hom y)
  have hfreeWm : ∀ j, (Scheme.Modules.pullback f.left).map
        (SheafOfModules.ιFree (R := T.left.ringCatSheaf) j) ≫
      (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom =
      (Scheme.Modules.pullbackObjUnitIso f.left).hom ≫
        (SheafOfModules.ιFree (R := B.left.ringCatSheaf) j) := by
    intro j
    rw [Scheme.Modules.pullbackObjUnitIso_hom]
    exact SheafOfModules.pullback_map_ιFree_comp_pullbackObjFreeIso_hom _ j
  have hθbasis : ∀ j, Scheme.Modules.Hom.app
        (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom ⊤
        (f.left.pullbackSections (SheafOfModules.free (R := T.left.ringCatSheaf) I) ⊤
          (Scheme.Modules.Hom.app
            (SheafOfModules.ιFree (R := T.left.ringCatSheaf) j) ⊤
            (1 : Γ(T.left, ⊤)))) =
      Scheme.Modules.Hom.app
        (SheafOfModules.ιFree (R := B.left.ringCatSheaf) j) ⊤
        (1 : Γ(B.left, ⊤)) := by
    intro j
    have h2W : f.left.pullbackSections (SheafOfModules.free (R := T.left.ringCatSheaf) I) ⊤
          (Scheme.Modules.Hom.app
            (SheafOfModules.ιFree (R := T.left.ringCatSheaf) j) ⊤
            (1 : Γ(T.left, ⊤))) =
        ((Scheme.Modules.pullback f.left).map
          (SheafOfModules.ιFree (R := T.left.ringCatSheaf) j)).app ⊤
          (((Scheme.Modules.pullbackObjUnitIso f.left).inv).app ⊤
            (1 : Γ(B.left, ⊤))) := by
      rw [Scheme.Hom.pullbackObjUnitIso_inv_app_one]
      exact (Scheme.Hom.pullbackSections_naturality f.left _ ⊤
        (SheafOfModules.ιFree (R := T.left.ringCatSheaf) j)
        (1 : Γ(T.left, ⊤))).symm
    have hunit : ∀ t : Γ(B.left, ⊤),
        ((Scheme.Modules.pullbackObjUnitIso f.left).hom).app ⊤
          (((Scheme.Modules.pullbackObjUnitIso f.left).inv).app ⊤ t) = t := by
      intro t
      exact congrArg (fun φ : CategoryTheory.MonoidalCategoryStruct.tensorUnit
            B.left.Modules ⟶ CategoryTheory.MonoidalCategoryStruct.tensorUnit
            B.left.Modules ↦ Scheme.Modules.Hom.app φ ⊤ t)
        (Iso.inv_hom_id (Scheme.Modules.pullbackObjUnitIso f.left))
    calc Scheme.Modules.Hom.app
          (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom ⊤
          (f.left.pullbackSections (SheafOfModules.free (R := T.left.ringCatSheaf) I) ⊤
            (Scheme.Modules.Hom.app
              (SheafOfModules.ιFree (R := T.left.ringCatSheaf) j) ⊤
              (1 : Γ(T.left, ⊤))))
        = Scheme.Modules.Hom.app
            (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom ⊤
            (((Scheme.Modules.pullback f.left).map
              (SheafOfModules.ιFree (R := T.left.ringCatSheaf) j)).app ⊤
              (((Scheme.Modules.pullbackObjUnitIso f.left).inv).app ⊤
                (1 : Γ(B.left, ⊤)))) := by rw [h2W]
      _ = Scheme.Modules.Hom.app
            (SheafOfModules.ιFree (R := B.left.ringCatSheaf) j) ⊤
            (1 : Γ(B.left, ⊤)) := by
          show (((Scheme.Modules.pullback f.left).map
                (SheafOfModules.ιFree (R := T.left.ringCatSheaf) j)) ≫
              (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom).app ⊤
              (((Scheme.Modules.pullbackObjUnitIso f.left).inv).app ⊤
                (1 : Γ(B.left, ⊤))) =
            Scheme.Modules.Hom.app
              (SheafOfModules.ιFree (R := B.left.ringCatSheaf) j) ⊤
              (1 : Γ(B.left, ⊤))
          rw [hfreeWm j]
          show Scheme.Modules.Hom.app
              (SheafOfModules.ιFree (R := B.left.ringCatSheaf) j) ⊤
              (((Scheme.Modules.pullbackObjUnitIso f.left).hom).app ⊤
                (((Scheme.Modules.pullbackObjUnitIso f.left).inv).app ⊤
                  (1 : Γ(B.left, ⊤)))) =
            Scheme.Modules.Hom.app
              (SheafOfModules.ιFree (R := B.left.ringCatSheaf) j) ⊤
              (1 : Γ(B.left, ⊤))
          rw [hunit]
  have hbasisB : ∀ j, eB.hom.app ⊤
        (Scheme.Modules.bigSectionsRestrict N f
          (eT.inv.app ⊤ (Scheme.Modules.Hom.app
            (SheafOfModules.ιFree (R := T.left.ringCatSheaf) j) ⊤
            (1 : Γ(T.left, ⊤))))) =
      Scheme.Modules.Hom.app
        (SheafOfModules.ιFree (R := B.left.ringCatSheaf) j) ⊤
        (1 : Γ(B.left, ⊤)) := by
    intro j
    have hcancelT : ∀ t : Γ(SheafOfModules.free (R := T.left.ringCatSheaf) I, ⊤),
        eT.hom.app ⊤ (eT.inv.app ⊤ t) = t := by
      intro t
      exact congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤ t) (Iso.inv_hom_id eT)
    rw [hkey, hcancelT]
    exact hθbasis j
  have htrans := pullbackSections_freeTransport f.left W h (eT.hom.app ⊤ x) c hc
    (SheafOfModules.pullbackObjFreeIso f.left.toRingCatSheafHom I).hom hθbasis
  have hinj : Function.Injective (eB.hom.app ⊤) := by
    intro a b hab
    have hcancel : ∀ t : Γ((Scheme.Modules.pullback B.hom).obj N, ⊤),
        eB.inv.app ⊤ (eB.hom.app ⊤ t) = t := by
      intro t
      have hm : eB.hom ≫ eB.inv = 𝟙 _ := Iso.hom_inv_id eB
      exact congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤ t) hm
    have hh := congrArg (fun t => eB.inv.app ⊤ t) hab
    rw [hcancel, hcancel] at hh
    exact hh
  apply hinj
  refine (hkey x).trans (htrans.trans ?_)
  rw [map_finsuppSum]
  apply Finsupp.sum_congr
  intro j _
  exact ((Scheme.Modules.Hom.app_smul eB.hom _ _).trans
    (congrArg _ (hbasisB j))).symm

/-- Local lift at a single chart over an open of `T.left.U` for the presentation
morphism `π1`: a section over `T` whose frame coordinates over the open are the
finite combination `c` lifts over the chart over that open to the corresponding
finite combination of free basis sections, with coefficients lifted through
`βEquivOf`. -/
private theorem etaleRealizationPiece_local_lift
    (X : AlgSpace.{u}) (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (𝒰 : V.U.OpenCover.{u}) (I : 𝒰.I₀ → Type u) (i : 𝒰.I₀) (Y : Over V)
    (W : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (hU : ∀ i, (W i).U = 𝒰.X i)
    (s : I i → Γ((Scheme.Modules.pullback
        ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
          schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤))
    (hYW : Y.left.U ⟶ (W i).U)
    (mT : ∀ (T : Over Y.left), I i → Γ((Scheme.Modules.pullback
        (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤))
    (hTAbase : ∀ (T : Over Y.left),
      (AlgSpace.ofScheme.preimage
          (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom) ≫ hYW) ≫
        ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
          schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom)) =
        schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom))
    (mTdef : ∀ (T : Over Y.left) (j : I i), mT T j =
      Scheme.Modules.bigSectionsRestrict N
        (Over.homMk (U := Over.mk (schemeChartToBase T.left
            (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (V := Over.mk ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
            schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (AlgSpace.ofScheme.preimage
              (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom) ≫ hYW) (hTAbase T))
        (s j))
    (heT : ∀ (T : Over Y.left),
      ∃ eT : (Scheme.Modules.pullback
          (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N ≅
        SheafOfModules.free (R := T.left.U.ringCatSheaf) (I i),
      ∀ j, eT.hom.app ⊤ (mT T j) =
        Scheme.Modules.Hom.app
          (SheafOfModules.ιFree (R := T.left.U.ringCatSheaf) j) ⊤
          (1 : Γ(T.left.U, ⊤)))
    (π1 : SheafOfModules.free (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)) (ULift.{u + 1, u} (I i)) ⟶
      ((etaleModuleRealization X Z g N hN).over Y.left))
    (βEquivOf : ∀ (T : Over Y.left),
      ((((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj (Opposite.op T)) ≃+* Γ(T.left.U, ⊤)))
    (hπcombo : ∀ (B : Over Y.left) (l : ULift.{u + 1, u} (I i))
      (r : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj (Opposite.op B))),
      π1.val.app (Opposite.op B)
          (r • ((SheafOfModules.ιFree (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)) l).val.app
            (Opposite.op B)
            (1 : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj (Opposite.op B))))) =
        r • cast (α := ↑((etaleModuleRealization X Z g N hN).val.obj
              (Opposite.op B.left)))
            (β := ↑(((etaleModuleRealization X Z g N hN).over Y.left).val.obj
              (Opposite.op B))) rfl (ULift.up (mT B l.down)))
    (htermdown : ∀ (B : Over Y.left)
      (r : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj (Opposite.op B)))
      (x : Γ((Scheme.Modules.pullback
        (schemeChartToBase B.left (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤)),
      (r • cast (α := ↑((etaleModuleRealization X Z g N hN).val.obj
              (Opposite.op B.left)))
            (β := ↑(((etaleModuleRealization X Z g N hN).over Y.left).val.obj
              (Opposite.op B))) rfl (ULift.up x)).down =
        βEquivOf B r • x)
    (T : Over Y.left)
    (x : ((etaleModuleRealization X Z g N hN).over Y.left).val.obj (Opposite.op T))
    (W0 : T.left.U.Opens)
    (Bchart : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (hBchart : Bchart ⟶ T.left)
    (hUB : Bchart.U = W0.toScheme)
    (hpreB : AlgSpace.ofScheme.preimage
      (Bchart.chart.inv ≫ hBchart.hom.φ ≫ T.left.chart.hom) = hUB ▸ W0.ι)
    (eT : (Scheme.Modules.pullback
        (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N ≅
      SheafOfModules.free (R := T.left.U.ringCatSheaf) (I i))
    (heTT : ∀ j, eT.hom.app ⊤ (mT T j) =
      Scheme.Modules.Hom.app
        (SheafOfModules.ιFree (R := T.left.U.ringCatSheaf) j) ⊤
        (1 : Γ(T.left.U, ⊤)))
    (c : I i →₀ Γ(T.left.U, W0))
    (hc : (Scheme.Modules.presheaf (SheafOfModules.free (R := T.left.U.ringCatSheaf) (I i))).map
        (homOfLE le_top).op
        (eT.hom.app ⊤ (x : ((etaleModuleRealization X Z g N hN).over Y.left).val.obj (Opposite.op T)).down) =
      c.sum fun j r => r • ((SheafOfModules.ιFree (R := T.left.U.ringCatSheaf) j).val.app
        (Opposite.op W0) (1 : Γ(T.left.U, W0)))) :
    ∃ y : (SheafOfModules.free
        (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)) (ULift.{u + 1, u} (I i))).val.obj
        (Opposite.op (Over.mk (hBchart ≫ T.hom))),
      π1.val.app (Opposite.op (Over.mk (hBchart ≫ T.hom))) y =
        ((etaleModuleRealization X Z g N hN).over Y.left).val.map
          (Over.homMk hBchart rfl).op x := by
  classical
  let Bover : Over Y.left := Over.mk (hBchart ≫ T.hom)
  let ggW : Bover ⟶ T := Over.homMk hBchart rfl
  let ιB : (Bchart).U ⟶ T.left.U :=
    AlgSpace.ofScheme.preimage ((Bchart).chart.inv ≫
      (hBchart).hom.φ ≫ T.left.chart.hom)
  have hιB : ιB = (hUB) ▸ W0.ι := hpreB
  have hbaseW : ιB ≫ schemeChartToBase T.left
      (HodgeAtoms.Stack.ofPresheafHom g.hom) =
      schemeChartToBase (Bchart) (HodgeAtoms.Stack.ofPresheafHom g.hom) :=
    chartRealizationRestrictionBaseCompatibility
      (ofAlgSpace X).toSchPseudofunctor Z (Opposite.op T.left)
      (Opposite.op (Bchart)) (hBchart).op
      (HodgeAtoms.Stack.ofPresheafHom g.hom)
  let fW : Over.mk (schemeChartToBase (Bchart)
        (HodgeAtoms.Stack.ofPresheafHom g.hom)) ⟶
      Over.mk (schemeChartToBase T.left
        (HodgeAtoms.Stack.ofPresheafHom g.hom)) :=
    Over.homMk ιB hbaseW
  have hdownB : (((etaleModuleRealization X Z g N hN).over Y.left).val.map
        (ggW).op x).down =
      Scheme.Modules.bigSectionsRestrict N fW (x : ((etaleModuleRealization X Z g N hN).over Y.left).val.obj (Opposite.op T)).down := by
    have h1 := etaleModuleRealization_over_map_down X Z g N hN Y.left
      (ggW) x
    have h2 := chartRealizationRestrictionFormula X Z g N hN
      (Opposite.op T.left) (Opposite.op (Bchart)) (ggW).left.op (x : ((etaleModuleRealization X Z g N hN).over Y.left).val.obj (Opposite.op T)).down
    have hcast : cast (chartRealizationFibreCarrier X Z g N hN
        (Opposite.op T.left)) (x : ((etaleModuleRealization X Z g N hN).over Y.left).val.obj (Opposite.op T)).down = (x : ((etaleModuleRealization X Z g N hN).over Y.left).val.obj (Opposite.op T)).down := rfl
    simp only [hcast] at h2
    rw [h1]
    refine h2.trans ?_
    congr 1
  have hcompmT : ∀ j, mT (Bover) j =
      Scheme.Modules.bigSectionsRestrict N fW (mT T j) := by
    intro j
    rw [mTdef (Bover) j, mTdef T j, ← Scheme.Modules.bigSectionsRestrict_comp]
    apply bigSectionsRestrict_congr_arrow_eq
    ext
    show (AlgSpace.ofScheme.preimage
        ((Bchart).chart.inv ≫ (hBchart ≫ T.hom).hom.φ ≫
          Y.left.chart.hom) ≫ hYW) =
      ιB ≫ (AlgSpace.ofScheme.preimage
        (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom) ≫ hYW)
    apply AlgSpace.ofScheme.map_injective
    have hιBmap : AlgSpace.ofScheme.map ιB =
        (Bchart).chart.inv ≫ (hBchart).hom.φ ≫ T.left.chart.hom :=
      AlgSpace.ofScheme.map_preimage _
    rw [AlgSpace.ofScheme.map_comp, AlgSpace.ofScheme.map_comp,
      AlgSpace.ofScheme.map_preimage, hιBmap, AlgSpace.ofScheme.map_comp,
      AlgSpace.ofScheme.map_preimage]
    show (Bchart).chart.inv ≫ ((hBchart).hom.φ ≫ T.hom.hom.φ) ≫
        Y.left.chart.hom ≫ AlgSpace.ofScheme.map hYW =
      ((Bchart).chart.inv ≫ (hBchart).hom.φ ≫ T.left.chart.hom) ≫
        ((T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom) ≫
          AlgSpace.ofScheme.map hYW)
    simp [Category.assoc]
  have hinvT : ∀ j, eT.inv.app ⊤
        (Scheme.Modules.Hom.app
          (SheafOfModules.ιFree (R := T.left.U.ringCatSheaf) j) ⊤
          (1 : Γ(T.left.U, ⊤))) = mT T j := by
    intro j
    have hcancel : ∀ t, eT.inv.app ⊤ (eT.hom.app ⊤ t) = t := by
      intro t
      have hm : eT.hom ≫ eT.inv = 𝟙 _ := Iso.hom_inv_id eT
      exact congrArg (fun φ => Scheme.Modules.Hom.app φ ⊤ t) hm
    have h := congrArg (fun t => eT.inv.app ⊤ t) (heTT j)
    rw [hcancel] at h
    exact h.symm
  have hVW : (⊤ : (Bchart).U.Opens) ≤ ιB ⁻¹ᵁ W0 := by
    have key : ∀ (S : Scheme.{u}) (hS : S = W0.toScheme) (x : S),
        ((hS ▸ W0.ι) x) ∈ W0.carrier := by
      intro S hS x
      subst hS
      exact x.2
    intro x _
    have hx : (ιB x) ∈ W0.carrier := by
      rw [hιB]
      exact key _ hUB x
    exact hx
  have hcoord : Scheme.Modules.bigSectionsRestrict N fW
        (x : ((etaleModuleRealization X Z g N hN).over Y.left).val.obj (Opposite.op T)).down =
      c.sum fun j r => ((Scheme.Hom.appLE ιB W0 ⊤ hVW).hom r) •
        mT Bover j := by
    refine (bigSectionsRestrict_frameCoordinates N _ _ fW eT W0 hVW _ c hc).trans ?_
    apply Finsupp.sum_congr
    intro j _
    congr 1
    rw [hinvT j]
    exact (hcompmT j).symm
  refine ⟨c.sum (fun j r => ((βEquivOf (Bover)).symm
      ((Scheme.Hom.appLE ιB W0 ⊤ hVW).hom r)) •
      (SheafOfModules.ιFree (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)) (ULift.up j)).val.app
        (Opposite.op (Bover)) (1 : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj
          (Opposite.op (Bover))))), ?_⟩
  have hπdown : ∀ (r : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj (Opposite.op (Bover))))
      (j : I i), (π1.val.app (Opposite.op (Bover))
        (r • (SheafOfModules.ιFree (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left))
          (ULift.up j)).val.app (Opposite.op (Bover))
          (1 : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj
            (Opposite.op (Bover)))))).down =
        βEquivOf (Bover) r • mT (Bover) j := by
    intro r j
    have h := hπcombo (Bover) (ULift.up j) r
    rw [h]
    exact htermdown (Bover) r (mT (Bover) j)
  have hdownsum : ∀ {ι : Type u} (s : Finset ι)
      (f : ι → ((etaleModuleRealization X Z g N hN).over Y.left).val.obj
        (Opposite.op (Bover))),
      (∑ i_1 ∈ s, f i_1).down = ∑ i_1 ∈ s, (f i_1).down := by
    intro ι s f
    induction s using Finset.induction with
    | empty => rfl
    | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has]
      show (f a).down + (∑ x ∈ s, f x).down =
        (f a).down + ∑ x ∈ s, (f x).down
      rw [ih]
  have hsumdown : (∑ j ∈ c.support,
        ((Scheme.Hom.appLE ιB W0 ⊤ hVW).hom (c j)) •
          mT (Bover) j) =
      ((((etaleModuleRealization X Z g N hN).over Y.left).val.map
        (ggW).op x)).down := by
    rw [hdownB]
    exact hcoord.symm
  apply ULift.ext
  show (π1.val.app (Opposite.op (Bover))
      (c.sum (fun j r => ((βEquivOf (Bover)).symm
          ((Scheme.Hom.appLE ιB W0 ⊤ hVW).hom r)) •
          (SheafOfModules.ιFree (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)) (ULift.up j)).val.app
            (Opposite.op (Bover)) (1 : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj
              (Opposite.op (Bover))))))).down =
    ((((etaleModuleRealization X Z g N hN).over Y.left).val.map
      (ggW).op x)).down
  have hπsum : (π1.val.app (Opposite.op (Bover))
      (c.sum (fun j r => ((βEquivOf (Bover)).symm
          ((Scheme.Hom.appLE ιB W0 ⊤ hVW).hom r)) •
          (SheafOfModules.ιFree (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)) (ULift.up j)).val.app
            (Opposite.op (Bover)) (1 : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj
              (Opposite.op (Bover))))))).down =
      ∑ j ∈ c.support, ((Scheme.Hom.appLE ιB W0 ⊤ hVW).hom (c j)) •
        mT (Bover) j := by
    rw [map_finsuppSum]
    show (∑ j ∈ c.support, π1.val.app (Opposite.op (Bover))
        (((βEquivOf (Bover)).symm
          ((Scheme.Hom.appLE ιB W0 ⊤ hVW).hom (c j))) •
          (SheafOfModules.ιFree (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)) (ULift.up j)).val.app
            (Opposite.op (Bover)) (1 : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj
              (Opposite.op (Bover)))))).down = _
    refine (hdownsum c.support _).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    rw [hπdown, RingEquiv.apply_symm_apply]
  exact hπsum.trans hsumdown

/-- Epimorphicity of the presentation morphism `π1` for the étale realization
piece: every section lifts locally to a finite combination of the frame sections,
by writing it in the frame trivialization over a chart-from-open cover and lifting
coefficients through `βEquivOf`. -/
private theorem etaleRealizationPiece_pi1_epi
    (X : AlgSpace.{u}) (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (𝒰 : V.U.OpenCover.{u}) (I : 𝒰.I₀ → Type u) (i : 𝒰.I₀) (Y : Over V)
    (W : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (hU : ∀ i, (W i).U = 𝒰.X i)
    (s : I i → Γ((Scheme.Modules.pullback
        ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
          schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤))
    (hYW : Y.left.U ⟶ (W i).U)
    (mT : ∀ (T : Over Y.left), I i → Γ((Scheme.Modules.pullback
        (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤))
    (hTAbase : ∀ (T : Over Y.left),
      (AlgSpace.ofScheme.preimage
          (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom) ≫ hYW) ≫
        ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
          schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom)) =
        schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom))
    (mTdef : ∀ (T : Over Y.left) (j : I i), mT T j =
      Scheme.Modules.bigSectionsRestrict N
        (Over.homMk (U := Over.mk (schemeChartToBase T.left
            (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (V := Over.mk ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
            schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (AlgSpace.ofScheme.preimage
              (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom) ≫ hYW) (hTAbase T))
        (s j))
    (heT : ∀ (T : Over Y.left),
      ∃ eT : (Scheme.Modules.pullback
          (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N ≅
        SheafOfModules.free (R := T.left.U.ringCatSheaf) (I i),
      ∀ j, eT.hom.app ⊤ (mT T j) =
        Scheme.Modules.Hom.app
          (SheafOfModules.ιFree (R := T.left.U.ringCatSheaf) j) ⊤
          (1 : Γ(T.left.U, ⊤)))
    (π1 : SheafOfModules.free (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)) (ULift.{u + 1, u} (I i)) ⟶
      ((etaleModuleRealization X Z g N hN).over Y.left))
    (βEquivOf : ∀ (T : Over Y.left),
      ((((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj (Opposite.op T)) ≃+* Γ(T.left.U, ⊤)))
    (hπcombo : ∀ (B : Over Y.left) (l : ULift.{u + 1, u} (I i))
      (r : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj (Opposite.op B))),
      π1.val.app (Opposite.op B)
          (r • ((SheafOfModules.ιFree (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)) l).val.app
            (Opposite.op B)
            (1 : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj (Opposite.op B))))) =
        r • cast (α := ↑((etaleModuleRealization X Z g N hN).val.obj
              (Opposite.op B.left)))
            (β := ↑(((etaleModuleRealization X Z g N hN).over Y.left).val.obj
              (Opposite.op B))) rfl (ULift.up (mT B l.down)))
    (htermdown : ∀ (B : Over Y.left)
      (r : (((CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).obj.obj (Opposite.op B)))
      (x : Γ((Scheme.Modules.pullback
        (schemeChartToBase B.left (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤)),
      (r • cast (α := ↑((etaleModuleRealization X Z g N hN).val.obj
              (Opposite.op B.left)))
            (β := ↑(((etaleModuleRealization X Z g N hN).over Y.left).val.obj
              (Opposite.op B))) rfl (ULift.up x)).down =
        βEquivOf B r • x) :
    Epi π1 := by
  classical
  haveI : Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).map π1) := by
    refine ⟨?_⟩
    intro T x
    let x0 : ((etaleModuleRealization X Z g N hN).over Y.left).val.obj (Opposite.op T) := x
    obtain ⟨eT, heTT⟩ := heT T
    obtain ⟨Sz, hSzmem, hSz⟩ :=
      Stacks.SheafOfModules.FreeSheafification.exists_finsupp_free
        T.left.U.ringCatSheaf (I i) (eT.hom.app ⊤ x0.down)
    obtain ⟨Bchart, hBchart, hUB, hpreB, hcov⟩ :=
      etaleRealizationPiece_open_cover X Y.left T Sz hSzmem
    let Bover : ∀ W : T.left.U.Opens, Over Y.left :=
      fun W => Over.mk (hBchart W ≫ T.hom)
    let ggW : ∀ W : T.left.U.Opens, Bover W ⟶ T :=
      fun W => Over.homMk (hBchart W) rfl
    let ιW := {W : T.left.U.Opens // Sz.arrows (homOfLE le_top : W ⟶ ⊤)}
    let S : Sieve T :=
      Sieve.ofArrows (fun i : ιW => Bover i.1) (fun i : ιW => ggW i.1)
    have hScover : S ∈ ((schemeObjectSite (ofAlgSpace X).toSchPseudofunctor).over
        Y.left) T := hcov
    have hlift : ∀ w : ιW, ∃ y : (SheafOfModules.free
          (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)) (ULift.{u + 1, u} (I i))).val.obj
          (Opposite.op (Bover w.1)),
        π1.val.app (Opposite.op (Bover w.1)) y =
          ((etaleModuleRealization X Z g N hN).over Y.left).val.map
            (ggW w.1).op x0 := by
      intro w
      obtain ⟨c, hc⟩ := hSz (homOfLE le_top) w.2
      obtain ⟨y, hy⟩ := etaleRealizationPiece_local_lift X Z g N hN V 𝒰 I i Y W hU s hYW mT
        hTAbase mTdef heT π1 βEquivOf hπcombo htermdown T x0 w.1 (Bchart w.1)
        (hBchart w.1) (hUB w.1) (hpreB w.1) eT heTT c hc
      exact ⟨y, hy⟩
    refine GrothendieckTopology.superset_covering ((schemeObjectSite (ofAlgSpace X).toSchPseudofunctor).over Y.left) ?_ hScover
    intro B ggB hggB
    obtain ⟨w, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ ggB).mp hggB
    obtain ⟨y, hy⟩ := hlift w
    refine ⟨(SheafOfModules.free (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left))
      (ULift.{u + 1, u} (I i))).val.map a.op y, ?_⟩
    show π1.val.app (Opposite.op B) ((SheafOfModules.free (R := (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left))
      (ULift.{u + 1, u} (I i))).val.map a.op y) = ((etaleModuleRealization X Z g N hN).over Y.left).val.map (a ≫ ggW w.1).op x0
    rw [PresheafOfModules.naturality_apply, hy]
    exact (PresheafOfModules.map_comp_apply ((etaleModuleRealization X Z g N hN).over Y.left).val
      (ggW w.1).op a.op x0).symm
  exact (SheafOfModules.toSheaf (CategoryTheory.Sheaf.over (F := (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) RingCat.{u + 1})) Y.left)).epi_of_epi_map inferInstance

/-- The étale realization of `N`, restricted first to a scheme chart `V` and then to an
object `Y` over `V` mapping to the chart over a trivializing piece `𝒰.f i` of the chart
pullback, is locally free: on that piece the chart pullback is free, and the restriction
comparison identifies the restricted realization with the pulled-back free module. -/
@[blueprint "etale_realization_piece_is_locally_free"]
theorem etaleRealizationPiece_isLocallyFree
    (X : AlgSpace.{u}) (Z : Scheme.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (𝒰 : V.U.OpenCover.{u})
    (W : 𝒰.I₀ → InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (a : ∀ i, W i ⟶ V)
    (hU : ∀ i, (W i).U = 𝒰.X i)
    (hpre : ∀ i, AlgSpace.ofScheme.preimage
      ((W i).chart.inv ≫ (a i).hom.φ ≫ V.chart.hom) = (hU i) ▸ (𝒰.f i))
    (hbase : ∀ i, schemeChartToBase (W i) (HodgeAtoms.Stack.ofPresheafHom g.hom) =
      ((hU i) ▸ (𝒰.f i)) ≫ schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))
    (I : 𝒰.I₀ → Type u)
    (e : ∀ i, (Scheme.Modules.pullback ((hU i) ▸ (𝒰.f i))).obj
      ((Scheme.Modules.pullback
        (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N) ≅
      SheafOfModules.free (I i))
    (i : 𝒰.I₀) (Y : Over V) (q : Y ⟶ Over.mk (a i)) :
    SheafOfModules.IsLocallyFree.{u + 1}
      (((etaleModuleRealization X Z g N hN).over V).over Y) := by
  classical
  have hpA : ((hU i) ▸ (𝒰.f i)) ≫
        schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom) =
      schemeChartToBase (W i) (HodgeAtoms.Stack.ofPresheafHom g.hom) :=
    (hbase i).symm
  have eAof : ∀ {S₁ S₂ Sz : Scheme.{u}} (φ : S₁ ⟶ S₂) (ψ : S₂ ⟶ Sz)
      (M : Sz.Modules) {J : Type u},
      ((Scheme.Modules.pullback φ).obj ((Scheme.Modules.pullback ψ).obj M) ≅
        SheafOfModules.free (R := S₁.ringCatSheaf) J) →
      ((Scheme.Modules.pullback (φ ≫ ψ)).obj M ≅
        SheafOfModules.free (R := S₁.ringCatSheaf) J) :=
    fun φ ψ M _ eφ => (Scheme.Modules.pullbackComp φ ψ).symm.app M ≪≫ eφ
  have eA := eAof (S₁ := (W i).U) (S₂ := V.U) (Sz := Z)
    (((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U)
    (schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom)) N (e i)
  obtain ⟨s, _hsdef, hs⟩ := bigSectionsRestrict_freeFrame N
    (Over.mk ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
      schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))) eA
  let hYW : Y.left.U ⟶ (W i).U :=
    AlgSpace.ofScheme.preimage (Y.left.chart.inv ≫ q.left.hom.φ ≫ (W i).chart.hom)
  have hYWbase : hYW ≫ ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
        schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom)) =
      schemeChartToBase Y.left (HodgeAtoms.Stack.ofPresheafHom g.hom) := by
    rw [hpA]
    exact chartRealizationRestrictionBaseCompatibility
      (ofAlgSpace X).toSchPseudofunctor Z (Opposite.op (W i)) (Opposite.op Y.left)
      q.left.op (HodgeAtoms.Stack.ofPresheafHom g.hom)
  let toElem : ∀ (A : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor =>
          A.object))
      (x : Γ((Scheme.Modules.pullback
        (schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤)),
      (etaleModuleRealization X Z g N hN).val.obj (Opposite.op A) :=
    fun A x => ULift.up x
  have hTAbase : ∀ (T : Over Y.left),
      (AlgSpace.ofScheme.preimage
          (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom) ≫ hYW) ≫
        ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
          schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom)) =
        schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom) := by
    intro T
    have h1 : (AlgSpace.ofScheme.preimage
        (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom)) ≫
        schemeChartToBase Y.left (HodgeAtoms.Stack.ofPresheafHom g.hom) =
        schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom) :=
      chartRealizationRestrictionBaseCompatibility
        (ofAlgSpace X).toSchPseudofunctor Z (Opposite.op Y.left)
        (Opposite.op T.left) T.hom.op (HodgeAtoms.Stack.ofPresheafHom g.hom)
    calc (AlgSpace.ofScheme.preimage
          (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom) ≫ hYW) ≫
          ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
            schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))
        = (AlgSpace.ofScheme.preimage
            (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom)) ≫
            (hYW ≫ ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
              schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom))) := by
          rw [Category.assoc]
      _ = schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom) := by
          rw [hYWbase, h1]
  let mT : ∀ (T : Over Y.left) (j : I i),
      Γ((Scheme.Modules.pullback
        (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤) :=
    fun T j => Scheme.Modules.bigSectionsRestrict N
      (Over.homMk (U := Over.mk
          (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom)))
        (V := Over.mk ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
          schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom)))
        (AlgSpace.ofScheme.preimage
          (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom) ≫ hYW) (hTAbase T))
      (s j)
  have heT : ∀ (T : Over Y.left),
      ∃ eT : (Scheme.Modules.pullback
          (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N ≅
        SheafOfModules.free (R := T.left.U.ringCatSheaf) (I i),
        ∀ j, eT.hom.app ⊤ (mT T j) =
          Scheme.Modules.Hom.app
            (SheafOfModules.ιFree (R := T.left.U.ringCatSheaf) j) ⊤
            (1 : Γ(T.left.U, ⊤)) := by
    intro T
    obtain ⟨eT, heT⟩ := hs
      (Over.mk (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom)))
      (Over.homMk (U := Over.mk
          (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom)))
        (V := Over.mk ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
          schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom)))
        (AlgSpace.ofScheme.preimage
          (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom) ≫ hYW) (hTAbase T))
    exact ⟨eT, heT⟩
  have mTdef : ∀ (T : Over Y.left) (j : I i), mT T j =
      Scheme.Modules.bigSectionsRestrict N
        (Over.homMk (U := Over.mk
            (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (V := Over.mk ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
            schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (AlgSpace.ofScheme.preimage
            (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom) ≫ hYW) (hTAbase T))
        (s j) := fun T j => rfl
  have hcompat : ∀ {T' T : Over Y.left} (k : T' ⟶ T) (j : I i),
      ((etaleModuleRealization X Z g N hN).over Y.left).val.map k.op
          (toElem T.left (mT T j)) =
        toElem T'.left (mT T' j) := by
    intro T' T k j
    have hchartcomp : (AlgSpace.ofScheme.preimage
        (T'.left.chart.inv ≫ k.left.hom.φ ≫ T.left.chart.hom)) ≫
        (AlgSpace.ofScheme.preimage
          (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom)) =
        AlgSpace.ofScheme.preimage
          (T'.left.chart.inv ≫ T'.hom.hom.φ ≫ Y.left.chart.hom) := by
      rw [← AlgSpace.ofScheme.preimage_comp]
      congr 1
      have hw : k.left ≫ T.hom = T'.hom := Over.w k
      simp [Category.assoc]
      rw [← hw]
      rfl
    have hdown : (((etaleModuleRealization X Z g N hN).over Y.left).val.map k.op
        (toElem T.left (mT T j))).down =
        Scheme.Modules.bigSectionsRestrict N
          (Over.homMk (U := Over.mk
              (schemeChartToBase T'.left (HodgeAtoms.Stack.ofPresheafHom g.hom)))
            (V := Over.mk
              (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom)))
            (AlgSpace.ofScheme.preimage
              (T'.left.chart.inv ≫ k.left.hom.φ ≫ T.left.chart.hom))
            (chartRealizationRestrictionBaseCompatibility
              (ofAlgSpace X).toSchPseudofunctor Z (Opposite.op T.left)
              (Opposite.op T'.left) k.left.op
              (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (mT T j) := by
      have h1 := etaleModuleRealization_over_map_down X Z g N hN Y.left k
        (toElem T.left (mT T j))
      have h2 := chartRealizationRestrictionFormula X Z g N hN
        (Opposite.op T.left) (Opposite.op T'.left) k.left.op (mT T j)
      rw [h1]
      have hcast : cast (chartRealizationFibreCarrier X Z g N hN
          (Opposite.op T.left)) (mT T j) = mT T j := rfl
      simp only [hcast] at h2
      exact h2
    apply ULift.ext
    show (((etaleModuleRealization X Z g N hN).over Y.left).val.map k.op
        (toElem T.left (mT T j))).down = mT T' j
    rw [hdown, mTdef T j, ← Scheme.Modules.bigSectionsRestrict_comp]
    have hcomp_mk : (Over.homMk (U := Over.mk
          (schemeChartToBase T'.left (HodgeAtoms.Stack.ofPresheafHom g.hom)))
        (V := Over.mk
          (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom)))
        (AlgSpace.ofScheme.preimage
          (T'.left.chart.inv ≫ k.left.hom.φ ≫ T.left.chart.hom))
        (chartRealizationRestrictionBaseCompatibility
          (ofAlgSpace X).toSchPseudofunctor Z (Opposite.op T.left)
          (Opposite.op T'.left) k.left.op
          (HodgeAtoms.Stack.ofPresheafHom g.hom))) ≫
        (Over.homMk (U := Over.mk
            (schemeChartToBase T.left (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (V := Over.mk ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
            schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (AlgSpace.ofScheme.preimage
            (T.left.chart.inv ≫ T.hom.hom.φ ≫ Y.left.chart.hom) ≫ hYW)
          (hTAbase T)) =
        Over.homMk (U := Over.mk
            (schemeChartToBase T'.left (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (V := Over.mk ((((hU i) ▸ (𝒰.f i)) : (W i).U ⟶ V.U) ≫
            schemeChartToBase V (HodgeAtoms.Stack.ofPresheafHom g.hom)))
          (AlgSpace.ofScheme.preimage
            (T'.left.chart.inv ≫ T'.hom.hom.φ ≫ Y.left.chart.hom) ≫ hYW)
          (hTAbase T') := by
      ext
      simp only [Over.homMk_left, CategoryTheory.Over.comp_left]
      rw [← Category.assoc, hchartcomp]
    rw [hcomp_mk, ← mTdef T' j]
  let tsec : ∀ l : ULift.{u + 1, u} (I i),
      ((etaleModuleRealization X Z g N hN).over Y.left).sections :=
    fun l => PresheafOfModules.sectionsMk
      (fun T => toElem T.unop.left (mT T.unop l.down))
      (by intro X' Y' f; exact hcompat f.unop l.down)
  let π1 := ((etaleModuleRealization X Z g N hN).over Y.left).freeHomEquiv.symm tsec
  have hπsec : ∀ l : ULift.{u + 1, u} (I i),
      SheafOfModules.sectionsMap π1 (SheafOfModules.freeSection l) = tsec l :=
    fun l => SheafOfModules.sectionsMap_freeHomEquiv_symm_freeSection tsec l
  have hβbij : ∀ (A : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor =>
          A.object)),
      Function.Bijective
        (((representedGlobalSectionsEvaluation A.U).toRingHom.comp
          (globalFunctionsMap A.chart.inv.hom)) :
          (((chartRealizationStructureRingPresheaf
              (ofAlgSpace X).toSchPseudofunctor) ⋙
            forget₂ CommRingCat RingCat).obj (Opposite.op A)) →+*
          Γ(A.U, ⊤)) := by
    intro A
    refine Function.bijective_iff_has_inverse.mpr ⟨fun y =>
      globalFunctionsMap A.chart.hom.hom
        ((representedGlobalSectionsEvaluation A.U).symm y), ?_, ?_⟩
    · intro r
      have h1 : (representedGlobalSectionsEvaluation A.U).symm
          ((representedGlobalSectionsEvaluation A.U)
            (globalFunctionsMap A.chart.inv.hom r)) =
          globalFunctionsMap A.chart.inv.hom r :=
        (representedGlobalSectionsEvaluation A.U).symm_apply_apply _
      show globalFunctionsMap A.chart.hom.hom
          ((representedGlobalSectionsEvaluation A.U).symm
            ((representedGlobalSectionsEvaluation A.U)
              (globalFunctionsMap A.chart.inv.hom r))) = r
      rw [h1, globalFunctionsMap_comp_apply A.chart.hom.hom A.chart.inv.hom r]
      have hcomp : A.chart.hom.hom ≫ A.chart.inv.hom = 𝟙 _ := by
        have h := congrArg (fun φ => φ.hom) A.chart.hom_inv_id
        simpa [ObjectProperty.FullSubcategory.comp_hom] using h
      rw [hcomp]
      exact globalFunctionsMap_id_apply _
    · intro y
      show (representedGlobalSectionsEvaluation A.U)
          (globalFunctionsMap A.chart.inv.hom
            (globalFunctionsMap A.chart.hom.hom
              ((representedGlobalSectionsEvaluation A.U).symm y))) = y
      rw [globalFunctionsMap_comp_apply A.chart.inv.hom A.chart.hom.hom
        ((representedGlobalSectionsEvaluation A.U).symm y)]
      have hcomp : A.chart.inv.hom ≫ A.chart.hom.hom = 𝟙 _ := by
        have h := congrArg (fun φ => φ.hom) A.chart.inv_hom_id
        simpa [ObjectProperty.FullSubcategory.comp_hom] using h
      rw [hcomp]
      exact (congrArg (representedGlobalSectionsEvaluation A.U)
        (globalFunctionsMap_id_apply
          ((representedGlobalSectionsEvaluation A.U).symm y))).trans
        (RingEquiv.apply_symm_apply _ _)
  let βEquiv : ∀ (A : InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor =>
          A.object)),
      (((chartRealizationStructureRingPresheaf
            (ofAlgSpace X).toSchPseudofunctor) ⋙
          forget₂ CommRingCat RingCat).obj (Opposite.op A)) ≃+* Γ(A.U, ⊤) :=
    fun A => RingEquiv.ofBijective
      (((representedGlobalSectionsEvaluation A.U).toRingHom.comp
        (globalFunctionsMap A.chart.inv.hom)) :
        (((chartRealizationStructureRingPresheaf
            (ofAlgSpace X).toSchPseudofunctor) ⋙
          forget₂ CommRingCat RingCat).obj (Opposite.op A)) →+* Γ(A.U, ⊤))
      (hβbij A)
  let Rsh : Sheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
      RingCat.{u + 1} :=
    ⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩
  let βEquivOf : ∀ (T : Over Y.left),
      (((Rsh.over Y.left).obj.obj (Opposite.op T)) ≃+* Γ(T.left.U, ⊤)) :=
    fun T => βEquiv T.left
  have hπcombo : ∀ (B : Over Y.left) (l : ULift.{u + 1, u} (I i))
      (r : ((Rsh.over Y.left).obj.obj (Opposite.op B))),
      π1.val.app (Opposite.op B)
          (r • ((SheafOfModules.ιFree (R := Rsh.over Y.left) l).val.app
            (Opposite.op B)
            (1 : ((Rsh.over Y.left).obj.obj (Opposite.op B))))) =
        r • cast (α := ↑((etaleModuleRealization X Z g N hN).val.obj
              (Opposite.op B.left)))
            (β := ↑(((etaleModuleRealization X Z g N hN).over Y.left).val.obj
              (Opposite.op B))) rfl (toElem B.left (mT B l.down)) := by
    intro B l r
    rw [map_smul]
    congr 1
    exact congrArg (fun s => s.eval (Opposite.op B)) (hπsec l)
  have htermdown : ∀ (B : Over Y.left)
      (r : ((Rsh.over Y.left).obj.obj (Opposite.op B)))
      (x : Γ((Scheme.Modules.pullback
        (schemeChartToBase B.left (HodgeAtoms.Stack.ofPresheafHom g.hom))).obj N, ⊤)),
      (r • cast (α := ↑((etaleModuleRealization X Z g N hN).val.obj
              (Opposite.op B.left)))
            (β := ↑(((etaleModuleRealization X Z g N hN).over Y.left).val.obj
              (Opposite.op B))) rfl (toElem B.left x)).down =
        βEquivOf B r • x :=
    fun B r x => rfl
  have hπ1kernel := etaleRealizationPiece_pi1_kernel X Z g N hN V 𝒰 I i Y mT heT π1
    βEquivOf hπcombo htermdown
  have hπ1epi : Epi π1 :=
    etaleRealizationPiece_pi1_epi X Z g N hN V 𝒰 I i Y W hU s hYW mT hTAbase mTdef heT
      π1 βEquivOf hπcombo htermdown
  let σ1 : ((etaleModuleRealization X Z g N hN).over Y.left).GeneratingSections :=
    { I := ULift.{u + 1, u} (I i), s := tsec, epi := hπ1epi }
  haveI : Mono π1 := by
    refine ⟨fun {Z'} f g hfg => ?_⟩
    ext T x
    have hy0 : π1.val.app T (f.val.app T x - g.val.app T x) = 0 := by
      rw [map_sub]
      have hh := congrArg (fun φ => φ.val.app T x) hfg
      have hh2 : π1.val.app T (f.val.app T x) = π1.val.app T (g.val.app T x) := hh
      rw [hh2, sub_self]
    have hy := hπ1kernel T.unop _ hy0
    exact sub_eq_zero.mp hy
  haveI : IsIso π1 := isIso_of_mono_of_epi π1
  haveI : IsIso σ1.π := inferInstanceAs (IsIso π1)
  haveI : Limits.HasPullbacks (InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor =>
        A.object)) :=
    schemeObjectSite_hasPullbacks X
  haveI : Limits.HasBinaryProducts (Over Y) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  let ηunit : SheafOfModules.unit ((Rsh.over V).over Y) ≅
      (SheafOfModules.overOverEquivalence (R := Rsh) V Y).functor.obj
        (SheafOfModules.unit (Rsh.over Y.left)) :=
    (SheafOfModules.overOverEquivalenceUnitIso (R := Rsh) V Y).symm
  let σG : (((etaleModuleRealization X Z g N hN).over V).over Y).GeneratingSections :=
    σ1.mapIso (SheafOfModules.overOverEquivalence (R := Rsh) V Y).functor ηunit
      (SheafOfModules.overOverEquivalenceObjIso (R := Rsh)
        (etaleModuleRealization X Z g N hN) V Y)
  haveI : IsIso σG.π := inferInstance
  let q : (((etaleModuleRealization X Z g N hN).over V).over Y).LocalGeneratorsData :=
    { I := Over Y
      X := id
      coversTop := fun _ => GrothendieckTopology.covering_of_eq_top _ (by simp)
      generators := fun T => σG.map (SheafOfModules.pushforward (F := Over.forget T)
        (𝟙 (((Rsh.over V).over Y).over T))) (Iso.refl _) }
  haveI : q.IsLocallyFreeData := by
    constructor
    intro T
    show IsIso (σG.map (SheafOfModules.pushforward (F := (Over.forget T : Over T ⥤ Over Y))
      (𝟙 (((Rsh.over V).over Y).over T))) (Iso.refl _)).π
    have hπeq := SheafOfModules.GeneratingSections.map_π_eq σG
      (SheafOfModules.pushforward (F := (Over.forget T : Over T ⥤ Over Y))
        (𝟙 (((Rsh.over V).over Y).over T))) (Iso.refl _)
    rw [hπeq]
    exact IsIso.comp_isIso' (SheafOfModules.mapFreeIso _ _ _).isIso_hom inferInstance
  exact q.isLocallyFree

end HodgeAtoms.Stack
