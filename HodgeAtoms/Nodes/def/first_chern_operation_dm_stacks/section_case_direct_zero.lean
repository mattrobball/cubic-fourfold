module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_composite_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_realize_arrow
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_direct_image

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open HodgeAtoms.SchemeEtaleZariski

/-- For line bundles the comparison with the direct image suffices to
recognize the schematic inverse image of the zero substack. -/
@[blueprint "HodgeAtoms.Stack.section_case_zero_of_directImage"]
theorem section_case_zero_of_directImage
    {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    [TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F]
    (s : 𝟙_ (SheafOfModules.{1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⟶ F)
    {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (v : StackInGroupoids.Hom Y X)
    {T : Scheme.{0}} (u' : StackInGroupoids.Hom (schemeStack T) Y)
    (L : InvertibleSheaf T) (σ : Γ(L.obj, ⊤)) :
    let Q := Sheaf.modulePullback.{1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism v hX hY)
    let P := Sheaf.modulePullback.{1} (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism u' hY (schemeStack_isDeligneMumford T))
    Nonempty (Arrow.mk ((nativeZariskiModuleLift T).map (L.obj.unitHomEquivTop.symm σ)) ≅
      Arrow.mk ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism T)).map
        (P.map (Q.map s)))) →
      ∀ (S : Scheme.{0}) (f : S ⟶ T), L.zeroIdealSheaf σ ≤ f.ker ↔
        (locallyFreeSectionZeroSubstack hX F ⟨inferInstance, inferInstance⟩ s).objects.prop ⟨op S⟩
          (((u'.vcomp v).app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩) := by
  intro Q P he
  obtain ⟨e⟩ := he
  have hT := schemeStack_isDeligneMumford T
  have hqc := nativeZariskiModuleLift_isQuasicoherent L.obj ⟨inferInstance, inferInstance⟩
  refine section_case_zero_of_composite_arrow hX F ⟨inferInstance, inferInstance⟩ s hY v u'
    L σ hqc (etaleRealization_arrow_of_directImage _ (P.map (Q.map s)) ?_ ?_ e)
  · exact modulePullback_isQuasicoherent u' hY hT _
      (modulePullback_isQuasicoherent v hX hY (SheafOfModules.unit _) inferInstance)
  · exact modulePullback_isQuasicoherent u' hY hT _
      (modulePullback_isQuasicoherent v hX hY F inferInstance)

end HodgeAtoms.Stack
