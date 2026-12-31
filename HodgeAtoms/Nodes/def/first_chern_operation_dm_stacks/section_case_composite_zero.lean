module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_etale_zero.api
public import Mathlib.CategoryTheory.Comma.Arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A comparison with the iterated pullback of the section arrow identifies
the zero scheme on every test over the chart. -/
@[blueprint "HodgeAtoms.Stack.section_case_zero_of_composite_arrow"]
theorem section_case_zero_of_composite_arrow
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F)
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⟶ F)
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (v : StackInGroupoids.Hom Y X)
    {T : Scheme.{u}} (u' : StackInGroupoids.Hom (schemeStack T) Y)
    (L : InvertibleSheaf T) (σ : Γ(L.obj, ⊤))
    (hqc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
      ((SchemeEtaleZariski.nativeZariskiModuleLift T).obj L.obj)) :
    let Q := Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism v hX hY)
    let P := Sheaf.modulePullback.{u + 1} (structureSheafCommRing Y.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism u' hY (schemeStack_isDeligneMumford T))
    let R := SchemeEtaleZariski.nativeZariskiModuleLift T ⋙
      Sheaf.modulePullback.{u + 1}
        (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism T)
    Nonempty (Arrow.mk (R.map (L.obj.unitHomEquivTop.symm σ)) ≅ Arrow.mk (P.map (Q.map s))) →
      ∀ (S : Scheme.{u}) (f : S ⟶ T), L.zeroIdealSheaf σ ≤ f.ker ↔
        (locallyFreeSectionZeroSubstack hX F hF s).objects.prop ⟨op S⟩
          (((u'.vcomp v).app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩) := by
  intro Q P R he
  obtain ⟨e⟩ := he
  let t := u'.vcomp v
  let hT := schemeStack_isDeligneMumford T
  let x : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
  let J := Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hX hT)
  let α :=
    Pseudofunctor.yonedaUnitIsoApp X.toSchPseudofunctor T t
  let d : J ≅ Q ⋙ P :=
    Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hT α.symm) ≪≫
      Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso v u' hX hY hT) ≪≫
      Sheaf.modulePullbackCompIso.{u + 1} (inducedEtaleRingedToposMorphism v hX hY)
        (inducedEtaleRingedToposMorphism u' hY hT)
  let j : Arrow.mk (J.map s) ≅ Arrow.mk (P.map (Q.map s)) :=
    Arrow.isoMk' _ _ (d.app _) (d.app F) (d.hom.naturality s).symm
  let k := e ≪≫ j.symm
  refine section_case_zero_of_etale_realization hX F hF s t L σ hqc
    (Arrow.leftFunc.mapIso k) (Arrow.rightFunc.mapIso k) ?_
  exact (Iso.eq_comp_inv (Arrow.rightFunc.mapIso k)).mpr k.hom.w.symm

end HodgeAtoms.Stack
