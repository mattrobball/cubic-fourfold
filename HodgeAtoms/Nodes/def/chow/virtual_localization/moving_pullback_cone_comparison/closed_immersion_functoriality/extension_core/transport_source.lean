module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.transport_dm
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


/-- Transport to the pulled back conormal module before composing with the
map of conormal modules. This keeps the source representative on the first arm. -/
theorem coneSpecialization_transportSource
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
    (γ : FF.obj (K.X n) ⟶ M),
    RepresentsInDegree FF L α n K M (L.map ψ ≫ δ) γ →
    RepresentsInDegree HH LH η n ((TT.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (GG.obj M)
      (LH.map (inv (τ.app K) ≫ LT.map ψ) ≫ i.inv.app P ≫ j.hom.app P ≫ v.hom.app P ≫
        LG.map δ ≫ derivedSingleCochainComparison GG LG β n M)
      (m.hom.app (K.X n) ≫ GG.map γ) := by
  intro F G T K₁ m L LG LT LH i j v α β τ η FF GG TT HH hiso P ψ M δ γ h
  have : FF.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose
  have : GG.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose
  have : TT.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ T).choose
  have : HH.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ K₁).choose
  let p' := @inv _ _ _ _ (τ.app K) hiso
  let δ' := i.inv.app P ≫ j.hom.app P ≫ v.hom.app P
  let t' := LG.map δ ≫ derivedSingleCochainComparison GG LG β n M
  have h' := RepresentsInDegree.transport_dm_square f g t k hX hY hW hZ a n K hiso
    (K' := (TT.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) (𝟙 _)
    (P := P) (E := L.obj P) (E' := LG.obj (L.obj P)) (B₀ := DerivedCategory.Q.obj K)
    (M := M) (M' := GG.obj M) (P' := LT.obj P)
    (𝟙 (K.X n)) (𝟙 _) (by simp) (𝟙 _) p' (by rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]; exact (Category.comp_id _).symm) ψ (𝟙 _)
    (𝟙 _) δ' (𝟙 _) δ t' (𝟙 _)
    (by dsimp only [δ', i, j, v]; simp) (by simp; rfl) γ
    (by
      change RepresentsInDegree FF L α n K M (L.map (𝟙 _ ≫ ψ) ≫ 𝟙 _ ≫ δ) (FF.map (𝟙 _) ≫ γ)
      rw [Category.id_comp, Category.id_comp, FF.map_id, Category.id_comp]
      exact h)
  dsimp only [δ', t'] at h'
  simpa only [CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, Category.assoc] using! h'

end HodgeAtoms.Stack
