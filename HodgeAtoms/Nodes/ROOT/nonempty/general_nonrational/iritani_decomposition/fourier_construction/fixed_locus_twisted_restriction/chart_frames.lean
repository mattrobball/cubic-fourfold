module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_function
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

attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing modulePullbackMonoidal

/-- Simultaneously choose frames on a family of charts. Their normalized
transitions are computed by the scalar relations of the original sections. -/
theorem bigJFixed_chart_frames {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    {I : Type*} (A : I → AlgSpace.{0})
    (t : ∀ i, (ofAlgSpace (A i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hA : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (𝟙 (ofAlgSpace (A i)).toSchPseudofunctor)) :
    let Y := fun i => ofAlgSpace (A i)
    let hY := fun i => algebraicSpace_isDeligneMumford (A i)
    let U := fun i => (⟨A i,𝟙 (Y i).toSchPseudofunctor,hA i⟩ :
      AlgebraicSpaceEtaleObject (Y i).toSchPseudofunctor)
    let V := fun i => (⟨A i,t i,ht i⟩ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    let S := fun i => structureSheafCommRing (Y i).toSchPseudofunctor
    (∀ i, IsTerminal (U i)) → ∀ s : ∀ i, M.val.obj (op (V i)),
      (∀ i D (a : D ⟶ V i), Function.Bijective (fun r :
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op D) =>
          r • M.val.map a.op (s i))) →
      ∃ b : ∀ i, SheafOfModules.unit (ringCatSheaf (S i)) ≅
        (modulePullback _ _ (inducedEtaleRingedToposMorphism (t i) hX (hY i))).obj M,
      ∀ i j (B : AlgSpace.{0}) (k : B ⟶ A i) (l : B ⟶ A j)
        (hB : IsRepresentableWith (HoldsViaSome @Etale) (𝟙 (ofAlgSpace B).toSchPseudofunctor)),
        let Z := ofAlgSpace B
        let hZ := algebraicSpace_isDeligneMumford B
        let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨B,𝟙 Z.toSchPseudofunctor,hB⟩
        let f : Z.toSchPseudofunctor ⟶ (Y i).toSchPseudofunctor := ofPresheafHom k.hom
        let g : Z.toSchPseudofunctor ⟶ (Y j).toSchPseudofunctor := ofPresheafHom l.hom
        let w := f ≫ t i
        IsTerminal W → ∀ (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
          (α : w ≅ g ≫ t j) (v : globalFunctions B.obj),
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
  intro Y hY U V S hU s hs
  have H := fun i => bigJFixed_chart_normalized hX M (A i) (t i) (ht i) (hA i) (hU i) (s i) (hs i)
  refine ⟨fun i => (H i).choose,?_⟩
  intro i j B k l hB Z hZ W f g w hW hw α v D a a' T F G P Q c m L d hd he
  let r : (sectionPairPresheaf w D hX hZ).obj (op W) :=
    ⟨𝟙 B, identityPairCell B w ≪≫ (λ_ w).symm⟩
  let := modulePullbackMonoidal _ _ F
  let := modulePullbackMonoidal _ _ G
  let p := εIso P ≪≫ P.mapIso (H i).choose ≪≫ c.symm
  let q := εIso Q ≪≫ Q.mapIso (H j).choose ≪≫ m.symm
  have hv : globalFunctionsMap r.1.hom v = v := globalFunctionsMap_id_apply v
  exact bigJFixed_unit_compare hX hZ α M D W hW r _ _ v he p.hom q.hom d
    ((H i).choose_spec B k w hw (Iso.refl w) hB) ((H j).choose_spec B l w hw α hB)
    (hd.trans (congrArg (chartRingSection Z W) hv.symm))
end HodgeAtoms.Stack
