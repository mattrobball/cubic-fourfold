module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_frames
public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance] CategoryTheory.Pseudofunctor.StrongTrans.instBicategory
set_option backward.isDefEq.respectTransparency true

open Functor.Monoidal

attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism modulePullbackMonoidal

/-- Simultaneously choose frames on a family of charts. Their normalized
transitions are computed by the scalar relations of the original sections. -/
theorem bigJFixed_scheme_frames {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    {I : Type*} (T₀ : I → Scheme.{0})
    (t : ∀ i, (schemeStack (T₀ i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    :
    let A := fun i => AlgSpace.ofScheme.obj (T₀ i)
    let Y := fun i => ofAlgSpace (A i)
    let hY := fun i => algebraicSpace_isDeligneMumford (A i)
    let V := fun i => (⟨A i,t i,ht i⟩ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    let S := fun i => structureSheafCommRing (Y i).toSchPseudofunctor
    ∀ s : ∀ i, M.val.obj (op (V i)),
      (∀ i D (a : D ⟶ V i), Function.Bijective (fun r :
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op D) =>
          r • M.val.map a.op (s i))) →
      ∃ b : ∀ i, SheafOfModules.unit (ringCatSheaf (S i)) ≅
        (modulePullback _ _ (inducedEtaleRingedToposMorphism (t i) hX (hY i))).obj M,
      ∀ i j (R : CommRingCat.{0}) (k₀ : Spec R ⟶ T₀ i) (l₀ : Spec R ⟶ T₀ j),
        let B := AlgSpace.ofScheme.obj (Spec R)
        let k : B ⟶ A i := ⟨yoneda.map k₀⟩
        let l : B ⟶ A j := ⟨yoneda.map l₀⟩
        let hB := isRepresentableWith_strongTrans_id (U := Spec R) (P := @Etale) (fun _ => inferInstance)
        let Z := ofAlgSpace B
        let hZ := algebraicSpace_isDeligneMumford B
        let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨B,𝟙 Z.toSchPseudofunctor,hB⟩
        let f : Z.toSchPseudofunctor ⟶ (Y i).toSchPseudofunctor := schemeStackMap k₀
        let g : Z.toSchPseudofunctor ⟶ (Y j).toSchPseudofunctor := schemeStackMap l₀
        let w := f ≫ t i
        ∀ (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
          (α : w ≅ g ≫ t j) (u : R),
        let v := (representedGlobalSectionsEvaluation (Spec R)).symm ((Scheme.ΓSpecIso R).inv u)
        let D : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨B,w,hw⟩
        let a : D ⟶ V i := ⟨k,Iso.refl w⟩
        let a' : D ⟶ V j := ⟨l,α⟩
        let T := structureSheafCommRing Z.toSchPseudofunctor
        let F := inducedEtaleRingedToposMorphism f (hY i) hZ
        let G := inducedEtaleRingedToposMorphism g (hY j) hZ
        let P := modulePullback.{1} _ _ F
        let Q := modulePullback.{1} _ _ G
        letI := modulePullbackMonoidal _ _ F
        letI := modulePullbackMonoidal _ _ G
        let c := (etaleModuleCompIso (t i) f hX (hY i) hZ).app M
        let m := (etaleModuleCompIso (t j) g hX (hY j) hZ).app M
        let L := SheafOfModules.unit (ringCatSheaf T)
        ∀ d : L ⟶ L, d.val.app (op W) (1 : T.obj.obj (op W)) = chartRingSection Z W v →
          M.val.restrictₛₗ a'.op (s j) = chartRingSection X D v • M.val.restrictₛₗ a.op (s i) →
          (εIso Q ≪≫ Q.mapIso (b j) ≪≫ m.symm).hom =
            d ≫ (εIso P ≪≫ P.mapIso (b i) ≪≫ c.symm).hom ≫ (etaleModuleTwoIso α hX hZ).hom.app M := by
  intro A Y hY V S s hs
  let hA := fun i => isRepresentableWith_strongTrans_id (U := T₀ i) (P := @Etale) (fun _ => inferInstance)
  have H := bigJFixed_chart_frames hX M A t ht hA
    (fun i => (bigJFixed_unit_terminal (T₀ i)).some) s hs
  refine ⟨H.choose,?_⟩
  intro i j R k₀ l₀ B k l hB Z hZ W f g w hw α u v
  exact H.choose_spec i j B k l hB (bigJFixed_unit_terminal (Spec R)).some hw α v
end HodgeAtoms.Stack
