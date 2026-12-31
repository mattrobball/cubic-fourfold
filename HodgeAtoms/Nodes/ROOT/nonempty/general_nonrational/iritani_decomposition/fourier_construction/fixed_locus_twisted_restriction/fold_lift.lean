module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_atlas_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.Concepts.smooth_atlas_module_restriction_public.smoothStackEtaleChartComp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.refine_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_cell
import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent
import TauCeti.AlgebraicGeometry.Morphisms.UnderlyingMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_source
public section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory Bicategory Limits TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory

local notation "SchemeMap" k:arg =>
  HodgeAtoms.Stack.ofPresheafHom (yoneda.map k)



local notation "St" => StackInGroupoids.toSchPseudofunctor
set_option backward.isDefEq.respectTransparency false
/-- Doubling the source atlas gives a fold and two sections over identity
stack squares. The comparison of each section followed by the fold is the
unit comparison. -/
theorem bigJFixed_fold_lift {X S : StackInGroupoids.{u}}
    {f : St X ⟶ St S} (A : RelativeDmCotangentPresentation f) :
    let U := fun _ : Bool => A.source.U
    let V := ∐ U
    let v : V ⟶ A.source.U := Sigma.desc (fun _ => 𝟙 A.source.U)
    let p : (schemeStack V).toSchPseudofunctor ⟶ (schemeStack A.source.U).toSchPseudofunctor :=
      SchemeMap v
    let d : SchemeMap (v ≫ A.chartMap) ≅ p ≫ SchemeMap A.chartMap :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_comp v A.chartMap)) ≪≫ Pseudofunctor.ofPresheafMapComp
          (yoneda.map v) (yoneda.map A.chartMap)
    let a := whiskerRightIso d A.base.map ≪≫ (α_ p (SchemeMap A.chartMap) A.base.map) ≪≫
      whiskerLeftIso p A.chartComm ≪≫ (α_ p A.source.map f).symm

    let u : (SchemeMap (𝟙 A.base.U) : St (schemeStack A.base.U) ⟶ St (schemeStack A.base.U)) ≅ 𝟙 _ :=
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        (yoneda.map_id A.base.U)) ≪≫ Pseudofunctor.ofPresheafMapId (yoneda.obj A.base.U)
    let z := whiskerRightIso u A.base.map ≪≫ (leftUnitor (B := SchPseudofunctor.{u}) A.base.map) ≪≫
      (rightUnitor (B := SchPseudofunctor.{u}) A.base.map).symm
    let c := (λ_ f) ≪≫ (ρ_ f).symm
    ∃ (hs : IsRepresentableWith (HoldsViaSome @Smooth) (p ≫ A.source.map))
      (hu : IsRepresentableWith (HoldsViaSome @Surjective) (p ≫ A.source.map)),
      let src : SmoothAtlas (St X) := ⟨V,p ≫ A.source.map,hs,hu⟩
      ∃ cov,
      let B : RelativeDmCotangentPresentation f := ⟨A.base,src,v ≫ A.chartMap,a,cov⟩
      ∃ (R : RelativeDmCotangentPresentationMap A B (𝟙 (St X)) (𝟙 (St S)) c)
        (I : Bool → RelativeDmCotangentPresentationMap B A (𝟙 (St X)) (𝟙 (St S)) c),
        R.baseMap = 𝟙 A.base.U ∧ HEq R.baseComm z ∧ R.sourceMap = v ∧
        HEq R.sourceComm (rightUnitor (B := SchPseudofunctor.{u}) (p ≫ A.source.map)).symm ∧
        ∀ i, (I i).baseMap = 𝟙 A.base.U ∧ HEq (I i).baseComm z ∧ (I i).sourceMap = Sigma.ι U i ∧
        ∃ e : SchemeMap (Sigma.ι U i) ≫ p ≅ 𝟙 (St (schemeStack A.source.U)),
          HEq (I i).sourceComm ((α_ (SchemeMap (Sigma.ι U i)) p A.source.map).symm ≪≫
            whiskerRightIso e A.source.map ≪≫ (leftUnitor (B := SchPseudofunctor.{u}) A.source.map) ≪≫
            (rightUnitor (B := SchPseudofunctor.{u}) A.source.map).symm) := by
  intro U V v p d a u z c
  have hv : Etale v := Stacks.AlgebraicGeometry.etale_sigmaDesc (X := U)
    (fun _ => 𝟙 A.source.U) (fun _ => inferInstance)
  have hv' : Surjective v := AlgebraicGeometry.surjective_sigmaDesc (Y := U)
    (f := fun _ => 𝟙 A.source.U)
  obtain ⟨⟨base,⟨W,m,hs,hu⟩,n,C,cov⟩,hb,hW,hm,hn,hC⟩ := bigJFixed_cover_source A v hv hv'
  change base = A.base at hb
  subst base
  change W = V at hW
  subst W
  have hm' : m = p ≫ A.source.map := eq_of_heq hm
  subst m
  have hn' : n = v ≫ A.chartMap := eq_of_heq hn
  subst n
  have hC' : C = a := eq_of_heq hC
  subst C
  refine ⟨hs,hu,cov,?_⟩
  intro B
  obtain ⟨R,hr,hr',h₀,h₁⟩ := bigJFixed_refine_lift A B rfl _ a HEq.rfl HEq.rfl v
    (Iso.refl _) rfl d.symm (by
      apply Iso.ext
      simp only [a, p, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom, Iso.refl_hom,
        id_whiskerRight, Category.comp_id, ← comp_whiskerRight_assoc, Iso.inv_hom_id, Category.id_comp])
  have L (i : Bool) :
      ∃ I : RelativeDmCotangentPresentationMap B A (𝟙 (St X)) (𝟙 (St S)) c,
        I.baseMap = 𝟙 A.base.U ∧ HEq I.baseComm z ∧ I.sourceMap = Sigma.ι U i ∧
        ∃ e : SchemeMap (Sigma.ι U i) ≫ p ≅ 𝟙 (St (schemeStack A.source.U)),
          HEq I.sourceComm ((α_ (SchemeMap (Sigma.ι U i)) p A.source.map).symm ≪≫
            whiskerRightIso e A.source.map ≪≫ (leftUnitor (B := SchPseudofunctor.{u}) A.source.map) ≪≫
            (rightUnitor (B := SchPseudofunctor.{u}) A.source.map).symm) := by
    let w := Sigma.ι U i
    have hw : w ≫ v = 𝟙 A.source.U := Sigma.ι_comp_desc (fun _ : Bool => 𝟙 A.source.U) i
    let e : SchemeMap w ≫ p ≅ 𝟙 (St (schemeStack A.source.U)) :=
      (Pseudofunctor.ofPresheafMapComp (yoneda.map w) (yoneda.map v)).symm ≪≫
      eqToIso (congrArg (fun s => HodgeAtoms.Stack.ofPresheafHom s)
        ((yoneda.map_comp w v).symm.trans ((congrArg yoneda.map hw).trans (yoneda.map_id _)))) ≪≫
        Pseudofunctor.ofPresheafMapId (yoneda.obj A.source.U)
    have hw' : w ≫ B.chartMap = A.chartMap := by
      change w ≫ v ≫ _ = _
      rw [← Category.assoc, hw, Category.id_comp]
    have hc := bigJFixed_section_cell p (SchemeMap w) (SchemeMap B.chartMap)
      (SchemeMap A.chartMap) A.source.map A.base.map f A.chartComm d e
    obtain ⟨I,hb,he,hv,ht⟩ := bigJFixed_refine_lift B A rfl _ A.chartComm HEq.rfl HEq.rfl w
      _ hw' _ hc
    refine ⟨I,hb,he,hv,e,?_⟩
    simpa only [Iso.trans_assoc] using ht
  choose I hI using L
  exact ⟨R,I,hr,hr',h₀,by simpa only [Iso.refl_trans] using h₁,hI⟩

end HodgeAtoms.Stack
