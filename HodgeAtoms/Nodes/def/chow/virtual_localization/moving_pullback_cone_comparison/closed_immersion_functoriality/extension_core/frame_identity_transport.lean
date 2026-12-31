module
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_unit_comparison
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

set_option cleanup.letToHave false


local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
variable {Y Z : StackInGroupoids.{0}}

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
/-- Transport a representative across a square over the identity, without
changing the complex or its derived arrow. -/
theorem coneSpecialization_frameIdentityTransport
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (k : StackInGroupoids.Hom Z X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z)
    (a : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) (k.vcomp (𝟙 X.toSchPseudofunctor)) (g.vcomp f))
    (n : ℤ) (K : CochainComplex (SheafOfModules.{1} (ringCatSheaf (EtaleRing X))) ℤ) :
    let t := 𝟙 X.toSchPseudofunctor
    let F := inducedEtaleRingedToposMorphism f hX hY
    let G := inducedEtaleRingedToposMorphism g hY hZ
    let T := inducedEtaleRingedToposMorphism t hX hX
    let K₁ := inducedEtaleRingedToposMorphism k hX hZ
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ F).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ G).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ T).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ T).choose_spec.2
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ K₁).choose
    letI := (modulePullback_preserves_kflat_and_quasi_iso _ _ K₁).choose_spec.2
    let m := (modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso t k hX hX hZ) ≪≫
        modulePullbackCompIso.{1} T K₁).symm ≪≫
      modulePullbackTwoIso.{1} (etaleRingedToposTwoCellIso hX hZ a) ≪≫
      modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso f g hX hY hZ) ≪≫
      modulePullbackCompIso.{1} F G
    let L := dmStackDerivedPullback f hX hY
    let LG := dmStackDerivedPullback g hY hZ
    let _LT := dmStackDerivedPullback t hX hX
    let LH := dmStackDerivedPullback k hX hZ
    let i := dmDerivedPullbackCompIso t k hX hX hZ
    let j := dmEtaleDerivedTwoMorphism hX hZ a
    let v := dmDerivedPullbackCompIso f g hX hY hZ
    let α := ringedToposPullbackCochainComparison _ _ F
    let β := ringedToposPullbackCochainComparison _ _ G
    let _τ := ringedToposPullbackCochainComparison _ _ T
    let η := ringedToposPullbackCochainComparison _ _ K₁
    let FF := modulePullback.{1} _ _ F
    let GG := modulePullback.{1} _ _ G
    let _TT := modulePullback.{1} _ _ T
    let HH := modulePullback.{1} _ _ K₁
    let u := dmDerivedPullbackIdentityIso X hX
    let r := modulePullbackTwoIso.{1} (etaleRingedToposIdentityIso X hX) ≪≫ modulePullbackIdIso (EtaleRing X)
    ∀ {N : Mod(X.toSchPseudofunctor)} (l : K.X n ⟶ N)
    {P : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (EtaleRing X)))} {E : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (EtaleRing Y)))} {E' : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (EtaleRing Z)))}
    {M : (SheafOfModules.{1} (ringCatSheaf (EtaleRing Y)))} {M' : (SheafOfModules.{1} (ringCatSheaf (EtaleRing Z)))}
    (ψ : DerivedCategory.Q.obj K ⟶ P)
    (δ : L.obj P ⟶ E) (δ' : LH.obj P ⟶ E') (d : LG.obj E ⟶ E')
    (t : E ⟶ (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf (EtaleRing Y))) n).obj M)
    (t' : E' ⟶ (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf (EtaleRing Z))) n).obj M') (b : GG.obj M ⟶ M')
    (_hδ : i.hom.app P ≫ LH.map (u.hom.app P) ≫ δ' = j.hom.app P ≫ v.hom.app P ≫ LG.map δ ≫ d)
    (_ht : d ≫ t' = LG.map t ≫ derivedSingleCochainComparison GG LG β n M ≫
      (DerivedCategory.singleFunctor (SheafOfModules.{1} (ringCatSheaf (EtaleRing Z))) n).map b)
    (γ : FF.obj N ⟶ M)
    (_h : RepresentsInDegree FF L α n K M (L.map ψ ≫ δ ≫ t) (FF.map l ≫ γ)),
    RepresentsInDegree HH LH η n K M'
      (LH.map ψ ≫ δ' ≫ t')
      (HH.map l ≫ HH.map (r.inv.app N) ≫ m.hom.app N ≫ GG.map γ ≫ b) := by
  intro t F G T K₁ m L LG LT LH i j v α β τ η FF GG TT HH u r N l P E E' M M' ψ δ δ' d t₀ t' b hδ ht γ h
  refine (coneSpecialization_frameUnitComparison hX K n l).elim fun hi z => z.elim fun κ hk => ?_
  have hp : u.inv.app (DerivedCategory.Q.obj K) = DerivedCategory.Q.map κ ≫ inv (τ.app K) ≫ LT.map (𝟙 _) := by
    have eq := (congrArg (fun b => inv (τ.app K) ≫ b) (LT.map_id (DerivedCategory.Q.obj K))).trans
      (Category.comp_id (inv (τ.app K)))
    exact hk.2.trans (congrArg (fun b => DerivedCategory.Q.map κ ≫ b) eq.symm)
  have hh := RepresentsInDegree.transport_dm_square (X := X) (Y := Y) (W := X) (Z := Z)
    f g t k hX hY hX hZ a n K hi κ l (l ≫ r.inv.app N) hk.1
    (𝟙 _) (u.inv.app (DerivedCategory.Q.obj K)) hp ψ (u.hom.app P)
    δ δ' d t₀ t' b hδ ht γ (by rw [Category.id_comp]; exact h)
  have hu : u.inv.app (DerivedCategory.Q.obj K) ≫ LT.map ψ ≫ u.hom.app P = ψ := by
    have unit {C : Type 2} [Category.{1} C] {F : C ⥤ C} (v : F ≅ 𝟭 C)
        {A B : C} (a : A ⟶ B) : v.inv.app A ≫ F.map a ≫ v.hom.app B = a := by
      rw [v.hom.naturality, Iso.inv_hom_id_app_assoc]
      rfl
    exact unit u ψ
  let _ : HH.Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ K₁).choose
  have aux (v : DerivedCategory.Q.obj K ⟶ P) (hv : v = ψ)
      (h : RepresentsInDegree HH LH η n K M' (LH.map v ≫ δ' ≫ t')
        (HH.map (l ≫ r.inv.app N) ≫ m.hom.app N ≫ GG.map γ ≫ b)) :
      RepresentsInDegree HH LH η n K M' (LH.map ψ ≫ δ' ≫ t')
        (HH.map l ≫ HH.map (r.inv.app N) ≫ m.hom.app N ≫ GG.map γ ≫ b) := by
    subst v
    exact (congrArg (fun q => RepresentsInDegree HH LH η n K M' (LH.map ψ ≫ δ' ≫ t') q)
      (HH.map_comp_assoc l (r.inv.app N) (m.hom.app N ≫ GG.map γ ≫ b))).mp h
  exact aux _ hu hh

end HodgeAtoms.Stack
