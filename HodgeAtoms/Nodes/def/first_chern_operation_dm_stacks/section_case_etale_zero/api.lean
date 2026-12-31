module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_immersion_fiber
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.zero_ideal_is_closed_immersion_fiber
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A Zariski section whose étale realization agrees with the pullback of the stack
section up to source and target isomorphisms cuts out its scheme-theoretic inverse image. -/
theorem section_case_zero_of_etale_realization
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F)
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⟶ F)
    {T : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) X)
    (L : InvertibleSheaf T) (σ : Γ(L.obj, ⊤))
    (hqc : SheafOfModules.isQuasicoherent
      (ringCatSheaf (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1)
      ((SchemeEtaleZariski.nativeZariskiModuleLift T).obj L.obj)) :
    let x : X.toSchPseudofunctor.CoGrothendieck :=
      ⟨T, (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩
    let P := Sheaf.modulePullback.{u + 1} (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism (projectiveBundlePoint x) hX
        (schemeStack_isDeligneMumford T))
    let R := SchemeEtaleZariski.nativeZariskiModuleLift T ⋙
      Sheaf.modulePullback.{u + 1}
        (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} T).1
        (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
        (SchemeEtaleZariski.etaleZariskiRingedToposMorphism T)
    ∀ (e₀ : R.obj (SheafOfModules.unit T.ringCatSheaf) ≅ P.obj (SheafOfModules.unit
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
      (e₁ : R.obj L.obj ≅ P.obj F),
      R.map (L.obj.unitHomEquivTop.symm σ) = e₀.hom ≫ P.map s ≫ e₁.inv →
      ∀ (S : Scheme.{u}) (f : S ⟶ T), L.zeroIdealSheaf σ ≤ f.ker ↔
        (locallyFreeSectionZeroSubstack hX F hF s).objects.prop ⟨op S⟩
          ((t.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩) := by
  intro x P R e₀ e₁ he S f
  let Q := Sheaf.modulePullback.{u + 1}
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor)
    (structureSheafCommRing (schemeStack S).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism (schemeStackMap f)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford S))
  have hsch : L.zeroIdealSheaf σ ≤ f.ker ↔
      (Scheme.Modules.pullback f).map (L.obj.unitHomEquivTop.symm σ) = 0 := by
    rw [Scheme.IdealSheafData.le_ker_iff_comap_eq_bot, ← L.zeroIdealSheaf_pullbackSections]
    let M := (Scheme.Modules.pullback f).obj L.obj
    let v : Γ(M, ⊤) := f.pullbackSections L.obj ⊤ σ
    refine (((InvertibleSheaf.pullback f).obj L).zeroIdealSheaf_eq_bot_iff v).trans ?_
    have hv : v = 0 ↔ M.unitHomEquivTop.symm v =
        (0 : (show S.Modules from SheafOfModules.unit S.ringCatSheaf) ⟶ M) := by
      erw [Equiv.symm_apply_eq, M.unitHomEquivTop_zero]
    refine hv.trans ?_
    have heq : M.unitHomEquivTop.symm v = (Scheme.Modules.pullbackObjUnitIso f).inv ≫
        (Scheme.Modules.pullback f).map (L.obj.unitHomEquivTop.symm σ) :=
      Scheme.Modules.unitHomEquivTop_symm_pullbackSections f L.obj σ
    erw [heq]
    constructor
    · intro h
      apply (cancel_epi (Scheme.Modules.pullbackObjUnitIso f).inv).mp
      rw [comp_zero]
      exact h
    · intro h
      rw [h, comp_zero]
  refine hsch.trans ((zariskiPullback_eq_zero_iff_etalePullback f hqc _).trans ?_)
  change Q.map (R.map (L.obj.unitHomEquivTop.symm σ)) = 0 ↔ _
  refine Iff.trans ?_ ((etalePullback_comp_zero_iff hX s t f).trans
    ((etalePullback_section_zero_iff_imageDual_zero hX F hF s S
      (projectiveBundlePoint (⟨S, (t.app ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩⟩ :
        X.toSchPseudofunctor.CoGrothendieck))).trans
      (locallyFreeSectionZeroSubstack_objects_prop hX F hF s S _).symm))
  change _ ↔ Q.map (P.map s) = 0
  rw [he, Functor.map_comp, Functor.map_comp]
  constructor
  · intro h
    apply (cancel_mono (Q.map e₁.inv)).mp
    apply (cancel_epi (Q.map e₀.hom)).mp
    rw [zero_comp, comp_zero]
    exact h
  · intro h
    rw [h, zero_comp, comp_zero]

end HodgeAtoms.Stack
