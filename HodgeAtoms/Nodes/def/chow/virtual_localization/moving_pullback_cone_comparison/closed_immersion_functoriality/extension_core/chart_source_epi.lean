module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_source
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.represented_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_closed_immersion_criterion.slice_top_cohomology_pullback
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
/-- The source representative remains epic in the chart and its derived class
factors through the chosen map to the cochain model of the cotangent complex. -/
theorem coneSpecialization_chartSourceEpi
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
    (κ : K₀ ≅ K) (γ : FF.obj (K.X n) ⟶ M) (r : K₀.X n ⟶ K.X n),
    κ.hom.f n = r → Epi γ →
    RepresentsInDegree FF L α n K₀ M (L.map (Q.map κ.hom ≫ ψ) ≫ δ) (FF.map r ≫ γ) →
    ∀ (ι : Q ⋙ LH ≅ HH.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q), ι.hom = η →
    let K' := (TT.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
    ∀ {X₀ : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing W))) ℤ}
      (x : Q.obj X₀ ≅ LT.obj P) (b : Q.obj K' ⟶ Q.obj X₀),
    τ.app K ≫ b = LT.map ψ ≫ x.inv →
    ∃ u : (HH.mapHomologicalComplex (ComplexShape.up ℤ)).obj K' ⟶
        (CochainComplex.singleFunctor _ n).obj (GG.obj M),
      Epi (u.f n ≫ (singleObjXSelf (ComplexShape.up ℤ) n _).hom) ∧
      Q.map u = (ι.app K').inv ≫ LH.map b ≫ (ι.app X₀).hom ≫ (ι.app X₀).inv ≫ LH.map x.hom ≫
        i.inv.app P ≫ j.hom.app P ≫ v.hom.app P ≫ LG.map δ ≫
          derivedSingleCochainComparison GG LG β n M ≫
          (singleFunctorIsoCompQ _ n).hom.app (GG.obj M) ∧
      m.hom.app (K.X n) ≫ GG.map γ = u.f n ≫ (singleObjXSelf (ComplexShape.up ℤ) n _).hom := by
  intro F G T K₁ m L LG LT LH i j v α β τ η FF GG TT HH hiso P ψ M δ K₀ κ γ r hr he h ι hι K' X₀ x b hb
  subst r
  obtain ⟨u,hu,huf⟩ := coneSpecialization_chartSource f g t k hX hY hW hZ a n K
    (_hiso := hiso) ψ δ κ γ h ι hι
  refine ⟨u,?_,?_,huf⟩
  · rw [← huf]
    have : Limits.PreservesFiniteColimits GG := modulePullback_preservesFiniteColimits _ _ G
    infer_instance
  · have hbx : b ≫ x.hom = inv (τ.app K) ≫ LT.map ψ := by
      rw [← cancel_epi (τ.app K), ← Category.assoc, hb]
      exact (Category.assoc (LT.map ψ) x.inv x.hom).trans (by
        rw [x.inv_hom_id, Category.comp_id]; exact (IsIso.hom_inv_id_assoc (τ.app K) (LT.map ψ)).symm)
    rw [Iso.hom_inv_id_assoc, ← Category.assoc (LH.map b), ← LH.map_comp, hbx]
    exact hu
end HodgeAtoms.Stack
