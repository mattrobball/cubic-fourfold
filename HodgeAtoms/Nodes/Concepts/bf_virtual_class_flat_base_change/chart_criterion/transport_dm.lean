module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.cochain_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.transport_presentation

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


/-- Transport a representative through a square of DM stacks when the
cochain comparison on the initial presentation is invertible. -/
theorem RepresentsInDegree.transport_dm_square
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
    ∀ (_hiso : IsIso (τ.app K))
    {K' : CochainComplex (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing W))) ℤ} (κ : K' ⟶ (TT.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
    {N : (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))} (l : K.X n ⟶ N) (l' : K'.X n ⟶ TT.obj N)
    (_hl : κ.f n ≫ TT.map l = l')
    {P : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))} {E : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))} {E' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))}
    {M : (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))} {M' : (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))} {B₀ : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))} {P' : DerivedCategory (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing W)))}
    (p : DerivedCategory.Q.obj K ⟶ B₀) (p' : DerivedCategory.Q.obj K' ⟶ LT.obj B₀)
    (_hp : p' = DerivedCategory.Q.map κ ≫ inv (τ.app K) ≫ LT.map p)
    (ψ : B₀ ⟶ P) (e : LT.obj P ⟶ P')
    (δ : L.obj P ⟶ E) (δ' : LH.obj P' ⟶ E') (d : LG.obj E ⟶ E')
    (t : E ⟶ (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y))) n).obj M)
    (t' : E' ⟶ (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z))) n).obj M') (b : GG.obj M ⟶ M')
    (_hδ : i.hom.app P ≫ LH.map e ≫ δ' = j.hom.app P ≫ v.hom.app P ≫ LG.map δ ≫ d)
    (_ht : d ≫ t' = LG.map t ≫ derivedSingleCochainComparison GG LG β n M ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z))) n).map b)
    (γ : FF.obj N ⟶ M)
    (_h : RepresentsInDegree FF L α n K M (L.map (p ≫ ψ) ≫ δ ≫ t) (FF.map l ≫ γ)),
    RepresentsInDegree HH LH η n K' M'
      (LH.map (p' ≫ LT.map ψ ≫ e) ≫ δ' ≫ t')
      (HH.map l' ≫ m.hom.app N ≫ GG.map γ ≫ b) := by
  intro F G T K₁ m L LG LT LH i j v α β τ η FF GG TT HH hiso K' κ N l l' hl P E E' M M' B₀ P' p p' hp ψ e δ δ' d t₀ t' b hδ ht γ h
  have : FF.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose
  have : GG.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose
  have : TT.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ T).choose
  have : HH.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ K₁).choose
  exact RepresentsInDegree.transport_presentation_square
    (F := FF) (G := GG) (T := TT) (H := HH) (L := L) (LG := LG) (LT := LT) (LH := LH)
    (α := α) (β := β) (τ := τ) (η := η) (K := K) (n := n) (hiso := hiso)
    i j v m (dmPullbackCochain_square f g t k hX hY hW hZ a K)
    κ l l' hl p p' hp ψ e δ δ' d t₀ t' b hδ ht γ h

end HodgeAtoms.Stack
