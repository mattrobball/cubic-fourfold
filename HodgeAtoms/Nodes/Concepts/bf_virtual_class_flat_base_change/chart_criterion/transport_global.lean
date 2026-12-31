module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.transport_dm
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation.api

public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {X Y W Z : StackInGroupoids.{u}}

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
open HomologicalComplex CategoryTheory.Limits

/-- On the first degree the double comparison commutes with projection to
the source of the arrow. -/
theorem cochainDoubleFunctorMapComplexIso_projection
    {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    [HasZeroObject C] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] (n : ℤ)
    (a : Arrow C) :
    let h : (ComplexShape.up ℤ).Rel n (n + 1) := rfl
    ((cochainDoubleFunctorMapComplexIso F n).hom.app a).f n ≫ F.map (doubleXIso₀ a.hom h).hom =
      (doubleXIso₀ (F.map a.hom) h).hom := by
  intro h
  rw [(cochainDoubleFunctorMapComplexIso_spec F n a).1]
  erw [Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.comp_id]

/-- Transport the degree minus one representative of a global two-term
presentation across a square with compatible descent and truncation maps. -/
theorem RepresentsInDegree.transport_globalTwoTerm_square
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (t : StackInGroupoids.Hom W X) (k : StackInGroupoids.Hom Z W)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hW : IsDeligneMumford W) (hZ : IsDeligneMumford Z)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (k.vcomp t) (g.vcomp f))
    {B₀ : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))}
    (Q : GlobalTwoTermPresentation X hX B₀) :
    let F := inducedEtaleRingedToposMorphism f hX hY
    let G := inducedEtaleRingedToposMorphism g hY hZ
    let T := inducedEtaleRingedToposMorphism t hX hW
    let K₁ := inducedEtaleRingedToposMorphism k hW hZ
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ T).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ T).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ K₁).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ K₁).choose_spec.2
    let m := (modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso t k hX hW hZ) ≪≫
        modulePullbackCompIso.{u + 1} T K₁).symm ≪≫
      modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hX hZ a) ≪≫
      modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso f g hX hY hZ) ≪≫
      modulePullbackCompIso.{u + 1} F G
    let L := dmStackDerivedPullback f hX hY
    let LG := dmStackDerivedPullback g hY hZ
    let LT := dmStackDerivedPullback t hX hW
    let LH := dmStackDerivedPullback k hW hZ
    let i := dmDerivedPullbackCompIso t k hX hW hZ
    let j := dmEtaleDerivedTwoMorphism hX hZ a
    let v := dmDerivedPullbackCompIso f g hX hY hZ
    let α := ringedToposPullbackCochainComparison _ _ F
    let η := ringedToposPullbackCochainComparison _ _ K₁
    let FF := modulePullback.{u + 1} _ _ F
    let GG := modulePullback.{u + 1} _ _ G
    let TT := modulePullback.{u + 1} _ _ T
    let HH := modulePullback.{u + 1} _ _ K₁
    let n : ℤ := -1
    let r : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
    let K := double Q.differential r
    let K' := double (TT.map Q.differential) r
    let l := (doubleXIso₀ Q.differential r).hom
    let l' := (doubleXIso₀ (TT.map Q.differential) r).hom
    let p := Q.iso.hom
    let p' := (pullbackPresentationIso t hX hW Q).hom
    ∀ {P : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))} {E : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))} {E' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))}
    {M : (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))} {M' : (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))} {P' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing W)))}
    (ψ : B₀ ⟶ P) (e : LT.obj P ⟶ P')
    (δ : L.obj P ⟶ E) (δ' : LH.obj P' ⟶ E') (d : LG.obj E ⟶ E')
    (t : E ⟶ (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y))) n).obj M)
    (t' : E' ⟶ (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z))) n).obj M') (b : GG.obj M ⟶ M')
    (_hδ : i.hom.app P ≫ LH.map e ≫ δ' = j.hom.app P ≫ v.hom.app P ≫ LG.map δ ≫ d)
    (_ht : d ≫ t' = LG.map t ≫ ringedToposSinglePullbackComparison G (-1) M ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z))) n).map b)
    (γ : FF.obj Q.neg ⟶ M)
    (_h : RepresentsInDegree FF L α n K M (L.map (p ≫ ψ) ≫ δ ≫ t) (FF.map l ≫ γ)),
    RepresentsInDegree HH LH η n K' M'
      (LH.map (p' ≫ LT.map ψ ≫ e) ≫ δ' ≫ t')
      (HH.map l' ≫ m.hom.app Q.neg ≫ GG.map γ ≫ b) := by
  refine (pullbackPresentationIso_hom t hX hW Q).elim fun hcmp hψ => ?_
  refine fun ψ e δ δ' d t₀ t' b hδ ht γ h => ?_
  let T := inducedEtaleRingedToposMorphism t hX hW
  let TT := modulePullback.{u + 1} _ _ T
  have : TT.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ T).choose
  let r : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  exact RepresentsInDegree.transport_dm_square f g t k hX hY hW hZ a (-1)
    (double Q.differential r) hcmp (K' := double (TT.map Q.differential) r)
    ((cochainDoubleFunctorMapComplexIso TT (-1)).hom.app (Arrow.mk Q.differential))
    (doubleXIso₀ Q.differential r).hom (doubleXIso₀ (TT.map Q.differential) r).hom
    (cochainDoubleFunctorMapComplexIso_projection TT (-1) (Arrow.mk Q.differential))
    Q.iso.hom (pullbackPresentationIso t hX hW Q).hom hψ ψ e δ δ' d t₀ t' b hδ ht γ h

end HodgeAtoms.Stack
