module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.transport_source
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.represented_map
public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

variable {X Y W Z : StackInGroupoids.{u}}
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing W)))]
  [HasDerivedCategory.{u + 1}
    (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))]


open HomologicalComplex DerivedCategory
set_option backward.isDefEq.respectTransparency false in
/-- The chart representative on the first arm gives a cochain map on the actual
pulled-back resolution with prescribed derived class and degree component. -/
theorem coneSpecialization_chartSource
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (t : StackInGroupoids.Hom W X) (k : StackInGroupoids.Hom Z W)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hW : IsDeligneMumford W) (hZ : IsDeligneMumford Z)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (k.vcomp t) (g.vcomp f))
    (n : ℤ) (K : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X))) ℤ) :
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
    let β := ringedToposPullbackCochainComparison _ _ G
    let τ := ringedToposPullbackCochainComparison _ _ T
    let η := ringedToposPullbackCochainComparison _ _ K₁
    let FF := modulePullback.{u + 1} _ _ F
    let GG := modulePullback.{u + 1} _ _ G
    let TT := modulePullback.{u + 1} _ _ T
    let HH := modulePullback.{u + 1} _ _ K₁
    ∀ [_hiso : IsIso (τ.app K)]

    {P : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))}
    (ψ : DerivedCategory.Q.obj K ⟶ P)
    {M : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y))}
    (δ : L.obj P ⟶ (DerivedCategory.singleFunctor _ n).obj M)
    {K₀ : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X))) ℤ}
    (κ : K₀ ≅ K) (γ : FF.obj (K.X n) ⟶ M),
    RepresentsInDegree FF L α n K₀ M (L.map (Q.map κ.hom ≫ ψ) ≫ δ) (FF.map (κ.hom.f n) ≫ γ) →
    ∀ (ι : Q ⋙ LH ≅ HH.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q), ι.hom = η →
    let K' := (TT.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
    ∃ u : (HH.mapHomologicalComplex (ComplexShape.up ℤ)).obj K' ⟶
        (CochainComplex.singleFunctor _ n).obj (GG.obj M),
      Q.map u = (ι.app K').inv ≫ LH.map (inv (τ.app K) ≫ LT.map ψ) ≫
        i.inv.app P ≫ j.hom.app P ≫ v.hom.app P ≫ LG.map δ ≫
          derivedSingleCochainComparison GG LG β n M ≫
          (singleFunctorIsoCompQ _ n).hom.app (GG.obj M) ∧
      m.hom.app (K.X n) ≫ GG.map γ = u.f n ≫ (singleObjXSelf (ComplexShape.up ℤ) n _).hom := by
  intro F G T K₁ m L LG LT LH i j v α β τ η FF GG TT HH hiso P ψ M δ K₀ κ γ h ι hι K'
  have : FF.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose
  have : GG.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose
  have : TT.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ T).choose
  have : HH.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ K₁).choose
  rw [L.map_comp, Category.assoc] at h
  have hh := h.of_iso_source κ
  rw [← Category.assoc, ← FF.map_comp, ← comp_f, κ.inv_hom_id, id_f, FF.map_id, Category.id_comp] at hh
  have ht := coneSpecialization_transportSource f g t k hX hY hW hZ a n K
    (P := P) (M := M) (_hiso := hiso) ψ δ γ hh
  obtain ⟨u,hu,he⟩ := (representsInDegree_iff _ _ _ _ _ _ _ _).mp ht
  refine ⟨u,?_,he⟩
  change LH.map _ ≫ i.inv.app _ ≫ j.hom.app _ ≫ v.hom.app _ ≫ LG.map _ ≫
    derivedSingleCochainComparison GG LG β n M = η.app K' ≫ Q.map u ≫ (singleFunctorIsoCompQ _ n).inv.app (GG.obj M) at hu
  rw [← hι] at hu
  have step := congrArg (fun z => ι.inv.app K' ≫ z ≫ (singleFunctorIsoCompQ _ n).hom.app (GG.obj M)) hu
  simp only [Category.assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc] at step
  exact (Category.comp_id (Q.map u)).symm.trans step.symm
end HodgeAtoms.Stack
