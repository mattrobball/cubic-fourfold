module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.good_truncation_arrow
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.IsEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.additive_quotient_pushforward_equivalence_of_kernel_cokernel_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.truncated_picard_pushforward_kernel_cokernel_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices_hasSheafify
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.abelian_sheafification_of_slices_locallyBijective
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

universe u v w

private theorem isIso_kernel_map_functor {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] (F : A ⥤ B) [F.PreservesZeroMorphisms]
    [PreservesFiniteLimits F] {X Y X' Y' : A} (f : X ⟶ Y) (g : X' ⟶ Y') (p : X ⟶ X') (q : Y ⟶ Y')
    (w : f ≫ q = p ≫ g) (w' : F.map f ≫ F.map q = F.map p ≫ F.map g) [HasKernel f] [HasKernel g]
    [HasKernel (F.map f)] [HasKernel (F.map g)] (h : IsIso (kernel.map f g p q w)) :
    IsIso (kernel.map (F.map f) (F.map g) (F.map p) (F.map q) w') := by
  have hc := kernelComparison_comp_kernel_map f F g p q w
  have h₁ : IsIso (kernelComparison f F ≫
      kernel.map (F.map f) (F.map g) (F.map p) (F.map q) w') := by
    rw [hc]; infer_instance
  exact IsIso.of_isIso_comp_left (kernelComparison f F) _

private theorem isIso_cokernel_map_functor {A B : Type*} [Category* A] [Category* B]
    [HasZeroMorphisms A] [HasZeroMorphisms B] (F : A ⥤ B) [F.PreservesZeroMorphisms]
    [PreservesFiniteColimits F] {X Y X' Y' : A} (f : X ⟶ Y) (g : X' ⟶ Y') (p : X ⟶ X')
    (q : Y ⟶ Y') (w : p ≫ g = f ≫ q) (w' : F.map p ≫ F.map g = F.map f ≫ F.map q)
    [HasCokernel f] [HasCokernel g] [HasCokernel (F.map f)] [HasCokernel (F.map g)]
    (h : IsIso (cokernel.map f g p q w)) :
    IsIso (cokernel.map (F.map f) (F.map g) (F.map p) (F.map q) w') := by
  have hc : cokernelComparison f F ≫ F.map (cokernel.map f g p q w) =
      cokernel.map (F.map f) (F.map g) (F.map p) (F.map q) w' ≫ cokernelComparison g F := by
    apply (cancel_epi (cokernel.π (F.map f))).1
    simp only [π_comp_cokernelComparison_assoc, ← F.map_comp, cokernel.π_desc,
      cokernel.π_desc_assoc, Category.assoc, π_comp_cokernelComparison]
  have h₁ : IsIso (cokernel.map (F.map f) (F.map g) (F.map p) (F.map q) w' ≫
      cokernelComparison g F) := by
    rw [← hc]; infer_instance
  exact IsIso.of_isIso_comp_right _ (cokernelComparison g F)

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
  [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
  (O : Sheaf J RingCat.{w}) [hM : Abelian (SheafOfModules.{w} O)]
  [HasDerivedCategory (SheafOfModules.{w} O)]

/-- The additive pushforward along the good truncation of a map of complexes of modules which is
invertible in the derived category is an equivalence. -/
@[blueprint "module_truncation_pushforward_equivalence"]
theorem moduleTruncationPushforward_isEquivalence :
    letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
      @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
    ∀ {K L : CochainComplex (SheafOfModules.{w} O) ℤ} (f : K ⟶ L),
      IsIso ((DerivedCategory.Q (C := SheafOfModules.{w} O)).map f) →
      ∀ (g : (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj
            ((goodTruncationArrow (SheafOfModules.{w} O)).obj K))).Hom
          (PicardStackDiagram.ofArrow J ((SheafOfModules.toSheaf O).mapArrow.obj
            ((goodTruncationArrow (SheafOfModules.{w} O)).obj L)))
          (quotientPicardRestriction J _) (quotientPicardRestriction J _)),
        IsAdditiveQuotientPushforward J ((SheafOfModules.toSheaf O).mapArrow.map
          ((goodTruncationArrow (SheafOfModules.{w} O)).map f)) g →
        PicardStackDiagram.IsEquivalence g := by
  intro K L f hf g hg
  have hs : HasSheafify J AddCommGrpCat.{w} := abelianSheafification_of_slices_hasSheafify J
  have hl : J.WEqualsLocallyBijective AddCommGrpCat.{w} :=
    abelianSheafification_of_slices_locallyBijective J
  letI : HasZeroMorphisms (SheafOfModules.{w} O) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive
  have hq : HomologicalComplex.quasiIso (SheafOfModules.{w} O) (.up ℤ) f :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).1 hf
  obtain ⟨h₁, h₂⟩ := truncatedPicardPushforward_kernel_cokernel_iso
    (goodTruncationArrow (SheafOfModules.{w} O)) _ rfl rfl f hq
  have hz : (SheafOfModules.toSheaf.{w} O).PreservesZeroMorphisms := by
    have h0 : @Functor.PreservesZeroMorphisms _ _ _ _
        (@Preadditive.preadditiveHasZeroMorphisms _ _ inferInstance) _
        (SheafOfModules.toSheaf.{w} O) := inferInstance
    have e : @Preadditive.preadditiveHasZeroMorphisms (SheafOfModules.{w} O) _ inferInstance =
      @Preadditive.preadditiveHasZeroMorphisms _ _ hM.toPreadditive := Subsingleton.elim _ _
    exact cast (congrArg (fun z => @Functor.PreservesZeroMorphisms _ _ _ _ z _
      (SheafOfModules.toSheaf.{w} O)) e) h0
  exact additiveQuotientPushforward_isEquivalence_of_kernel_cokernel_iso J
    ((SheafOfModules.toSheaf O).mapArrow.map ((goodTruncationArrow (SheafOfModules.{w} O)).map f))
    (isIso_kernel_map_functor (SheafOfModules.toSheaf.{w} O) _ _ _ _ _ _ h₁)
    (isIso_cokernel_map_functor (SheafOfModules.toSheaf.{w} O) _ _ _ _ _ _ h₂) g hg

end HodgeAtoms.Stack
