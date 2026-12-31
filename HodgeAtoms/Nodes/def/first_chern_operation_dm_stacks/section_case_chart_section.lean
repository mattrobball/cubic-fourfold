module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_chart_cap.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_arrow_transport
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_direct_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_normalization_arrow
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_zariski_arrow
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_unit_family
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_module_family

public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A section on an étale chart that matches a section arrow after
restriction of scalars cuts out the inverse image of the zero substack. -/
@[blueprint "HodgeAtoms.Stack.section_case_zero_of_chart_section"]
theorem section_case_zero_of_chart_section
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    [TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F]
    (s : 𝟙_ (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⟶ F)
    {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (v : StackInGroupoids.Hom Y X)
    {T : Scheme.{0}} (u' : StackInGroupoids.Hom (schemeStack T) Y)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u')
    (L : InvertibleSheaf T) (σ : Γ(L.obj, ⊤)) :
    let Q := Sheaf.modulePullback.{1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism v hX hY)
    ∀ (M : SheafOfModules.{1} (structureSheaf Y.toSchPseudofunctor))
      (t : SheafOfModules.unit _ ⟶ M)
      (_d : Arrow.mk t ≅ Arrow.mk
        ((SheafOfModules.restrictScalars.{1} (structureSheafComparison Y).inv).map (Q.map s)))
      (e : uliftModulePresheaf.{1} _ L.obj.val ≅
        ((zariskiRestriction Y.toSchPseudofunctor T u' hu).obj M).val),
      e.hom.app (op ⊤) (ULift.up σ) = (M.unitHomEquiv t).val
        (op (zariskiRestrictionObj Y.toSchPseudofunctor T u' hu ⊤)) →
      ∀ (S : Scheme.{0}) (f : S ⟶ T), L.zeroIdealSheaf σ ≤ f.ker ↔
        (locallyFreeSectionZeroSubstack hX F ⟨inferInstance, inferInstance⟩ s).objects.prop ⟨op S⟩
          (((u'.vcomp v).app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩) := by
  intro Q M t d e hh
  obtain ⟨b, eb, rb, mb⟩ := zariskiRestriction_module_family u' hu L.obj M e
  obtain ⟨a', ea, ra, ma⟩ := zariskiRestriction_unit_family u' hu
  refine section_case_zero_of_directImage hX F s hY v u' L σ
    (nativeLift_arrow_iso_restrictScalars hY u' hu (L.obj.unitHomEquivTop.symm σ)
      (Q.map s) t d a' b ?_ ra rb ma mb)
  intro U z
  rw [ea, eb]
  exact (zariskiRestriction_section_arrow T u' hu M t L.obj σ e hh U z).symm

end HodgeAtoms.Stack
