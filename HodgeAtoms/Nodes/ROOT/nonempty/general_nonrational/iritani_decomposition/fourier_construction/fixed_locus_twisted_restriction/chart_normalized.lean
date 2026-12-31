module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pair_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pair_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws.api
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
/-- An étale generator defines a frame whose transport along any space map
is evaluated by the corresponding arrow on the original chart site. -/
theorem bigJFixed_chart_normalized {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (A : AlgSpace.{0}) (t : (ofAlgSpace A).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hA : IsRepresentableWith (HoldsViaSome @Etale) (𝟙 (ofAlgSpace A).toSchPseudofunctor)) :
    let Y := ofAlgSpace A
    let hY := algebraicSpace_isDeligneMumford A
    let U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨A,𝟙 Y.toSchPseudofunctor,hA⟩
    let V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨A,t,ht⟩
    let S := structureSheafCommRing Y.toSchPseudofunctor
    IsTerminal U → ∀ s : M.val.obj (op V),
      (∀ D (i : D ⟶ V), Function.Bijective (fun r :
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op D) =>
          r • M.val.map i.op s)) →
      ∃ b : SheafOfModules.unit (ringCatSheaf S) ≅
        (modulePullback _ _ (inducedEtaleRingedToposMorphism t hX hY)).obj M,
      ∀ (B : AlgSpace.{0}) (k : B ⟶ A)
        (w : (ofAlgSpace B).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
        (α : w ≅ ofPresheafHom k.hom ≫ t)
        (hB : IsRepresentableWith (HoldsViaSome @Etale) (𝟙 (ofAlgSpace B).toSchPseudofunctor)),
        let Z := ofAlgSpace B
        let hZ := algebraicSpace_isDeligneMumford B
        let W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor := ⟨B,𝟙 Z.toSchPseudofunctor,hB⟩
        let D : AlgebraicSpaceEtaleObject X.toSchPseudofunctor := ⟨B,w,hw⟩
        let a : D ⟶ V := ⟨k,α⟩
        let g : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor := ofPresheafHom k.hom
        let T := structureSheafCommRing Z.toSchPseudofunctor
        let G := inducedEtaleRingedToposMorphism g hY hZ
        let P := modulePullback S T G
        letI := modulePullbackMonoidal S T G
        let c := (etaleModuleCompIso t g hX hY hZ).app M
        let r : (sectionPairPresheaf w D hX hZ).obj (op W) :=
          ⟨𝟙 B, identityPairCell B w ≪≫ (λ_ w).symm⟩
        (εIso P ≪≫ P.mapIso b ≪≫ c.symm).hom.val.app (op W) (1 : T.obj.obj (op W)) =
          ((etaleModuleTwoIso α hX hZ).hom.app M).val.app (op W)
            (etaleSectionPullback w hX hZ M D W r (M.val.map a.op s)) := by
  intro Y hY U V S hU s hs
  let p : (sectionPairPresheaf t V hX hY).obj (op U) :=
    ⟨𝟙 A, identityPairCell A t ≪≫ (λ_ t).symm⟩
  have H := bigJFixed_pull_frame hX hY t ht M V U p s hs hU
  let b := H.choose
  have hb := H.choose_spec
  refine ⟨b,?_⟩
  intro B k w hw α hB Z hZ W D a g T G P c r
  have K := bigJFixed_pair_map A B k hA hB
  let q := K.choose
  have hq := K.choose_spec
  have H₁ := bigJFixed_pull_composite (X := X) (Y := Y) (Z := Z) t g hX hY hZ M V U W p q s b hb
  have H₂ := bigJFixed_pull_arrow hX hZ α M V D W
    (etaleCompositeSectionPair t g hX hY hZ V U W p q) r a
    (bigJFixed_pair_cell hX A B k t ht w hw α hA hB q hq) s
  exact H₁.trans H₂
end HodgeAtoms.Stack
