module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_identity_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso

public section
namespace HodgeAtoms.Stack

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

/-- The structure map of the induced etale ringed-topos morphism of the stack map
of the inverse of a chart isomorphism to an affine scheme stack is an isomorphism:
the morphism is between the small etale ringed topos of the algebraic space `W.V`
and that of the scheme stack of `AW` (geometric direction from the scheme-stack
topos to the `W.V` topos; the slice over `W` occurs only in the composite
chart-scheme-stack ringed morphism), the ring map beta is bijective on sections
(sectionwise values along the chart isomorphism), and the structure map
corresponds to it under the ringed hom-set equivalence of an equivalence of
etale topoi. -/
@[blueprint "stacks_08F4_induced_chart_structure_map_is_iso"]
theorem stacks08F4InducedChartStructureMapIsIso
    {Z : StackInGroupoids.{u}} (W : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
    (AW : AlgebraicGeometry.Scheme.{u}) [AlgebraicGeometry.IsAffine AW]
    (eW : W.V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj AW) :
    IsIso (inducedEtaleRingedToposMorphism (algebraicSpaceStackMap eW.inv)
      (algebraicSpace_isDeligneMumford W.V) (schemeStack_isDeligneMumford AW)).structureMap := by
  have hSub : ∀ {C : AlgSpace.{u}} (T : Scheme.{u}ᵒᵖ)
      (a b : (ofAlgSpace C).toSchPseudofunctor.obj ⟨T⟩), Subsingleton (a ⟶ b) :=
    fun T a b => inferInstanceAs (Subsingleton
      ((show ULift (Discrete _) from a).down ⟶ (show ULift (Discrete _) from b).down))
  have hcomp_id : ∀ {A B : AlgSpace.{u}} (ψ : A ≅ B),
      let η : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace A).toSchPseudofunctor :=
        (algebraicSpaceStackMap ψ.hom).vcomp (algebraicSpaceStackMap ψ.inv)
      let θ : (ofAlgSpace A).toSchPseudofunctor ⟶ (ofAlgSpace A).toSchPseudofunctor :=
        Pseudofunctor.StrongTrans.id (ofAlgSpace A).toSchPseudofunctor
      η ≅ θ := by
    intro A B ψ
    refine Pseudofunctor.StrongTrans.isoMk (fun T => Cat.Hom.isoMk (NatIso.ofComponents
      (fun x : (ofAlgSpace A).toSchPseudofunctor.obj T => eqToIso ?_)
      (fun _ => (hSub T.as _ _).elim _ _))) (fun {T T'} _ => ?_)
    · cases x with | up x =>
      cases x with | mk y =>
      show ULift.up (Discrete.mk (ψ.inv.hom.app T.as (ψ.hom.hom.app T.as y))) =
        ULift.up (Discrete.mk y)
      congr 2
      exact ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app (congrArg InducedCategory.Hom.hom ψ.hom_inv_id) T.as) y
    · apply Cat.Hom₂.ext
      ext x
      exact (hSub T'.as _ _).elim _ _
  have hcomp_iso : ∀ {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
      (hY : IsDeligneMumford Y) (p : StackInGroupoids.Hom Y X) (q : StackInGroupoids.Hom X Y)
      (α : (by exact q.vcomp p : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅
        (by exact Pseudofunctor.StrongTrans.id X.toSchPseudofunctor :
          X.toSchPseudofunctor ⟶ X.toSchPseudofunctor)),
      Sheaf.RingedToposMorphism.Iso
        ((inducedEtaleRingedToposMorphism p hX hY).comp
          (inducedEtaleRingedToposMorphism q hY hX))
        (Sheaf.RingedToposMorphism.id (structureSheafCommRing X.toSchPseudofunctor)) :=
    fun {X _} hX hY p q α =>
      Sheaf.RingedToposMorphism.Iso.trans
        (ringedToposIsoSymm (etaleRingedToposCompositionIso p q hX hY hX))
        (Sheaf.RingedToposMorphism.Iso.trans
          (etaleRingedToposTwoCellIso hX hX α)
          (etaleRingedToposIdentityIso X hX))
  have hstruct_iso : ∀ {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
      (hY : IsDeligneMumford Y)
      (F : Sheaf.RingedToposMorphism (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor))
      (G : Sheaf.RingedToposMorphism (structureSheafCommRing Y.toSchPseudofunctor)
        (structureSheafCommRing X.toSchPseudofunctor))
      (e : Sheaf.RingedToposMorphism.Iso (F.comp G)
        (Sheaf.RingedToposMorphism.id (structureSheafCommRing X.toSchPseudofunctor))),
      IsIso ((Sheaf.ringedInverseImage G.geometric).map F.structureMap ≫
        G.structureMap) := by
    intro X Y hX hY F G e
    have hcomp : IsIso (F.comp G).structureMap := by
      rw [← e.structureMap_compat]
      have h1 : IsIso ((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison
          e.toGeometricIso).hom.app (structureSheafCommRing X.toSchPseudofunctor)) :=
        ((Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison e.toGeometricIso).app
          (structureSheafCommRing X.toSchPseudofunctor)).isIso_hom
      have h2 : IsIso (Sheaf.RingedToposMorphism.id
          (structureSheafCommRing X.toSchPseudofunctor)).structureMap :=
        ((Sheaf.RingedToposMorphism.inverseImageIdentityComparison
          (etaleTopology X.toSchPseudofunctor)).app
          (structureSheafCommRing X.toSchPseudofunctor)).isIso_hom
      exact IsIso.comp_isIso' h1 h2
    rw [Sheaf.RingedToposMorphism.comp_structureMap] at hcomp
    have hc : IsIso ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison
        F.geometric G.geometric).hom.app (structureSheafCommRing X.toSchPseudofunctor)) :=
      ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison F.geometric G.geometric).app
        (structureSheafCommRing X.toSchPseudofunctor)).isIso_hom
    exact @IsIso.of_isIso_comp_left _ _ _ _ _
      ((Sheaf.RingedToposMorphism.inverseImageCompositionComparison
        F.geometric G.geometric).hom.app (structureSheafCommRing X.toSchPseudofunctor)) _ hc hcomp
  let X := ofAlgSpace W.V
  let Y := ofAlgSpace (AlgSpace.ofScheme.obj AW)
  let hX := algebraicSpace_isDeligneMumford W.V
  let hY : IsDeligneMumford Y := schemeStack_isDeligneMumford AW
  let F := inducedEtaleRingedToposMorphism (algebraicSpaceStackMap eW.inv) hX hY
  let G := inducedEtaleRingedToposMorphism (algebraicSpaceStackMap eW.hom) hY hX
  let eFG := hcomp_iso hX hY (algebraicSpaceStackMap eW.inv) (algebraicSpaceStackMap eW.hom)
    (hcomp_id eW)
  let eGF := hcomp_iso hY hX (algebraicSpaceStackMap eW.hom) (algebraicSpaceStackMap eW.inv)
    (hcomp_id eW.symm)
  have h1 : IsIso ((Sheaf.ringedInverseImage G.geometric).map F.structureMap ≫
      G.structureMap) := hstruct_iso hX hY F G eFG
  have h2 : IsIso ((Sheaf.ringedInverseImage F.geometric).map G.structureMap ≫
      F.structureMap) := hstruct_iso hY hX G F eGF
  have h3 : IsIso ((Sheaf.ringedInverseImage G.geometric ⋙
      Sheaf.ringedInverseImage F.geometric).map F.structureMap ≫
      (Sheaf.ringedInverseImage F.geometric).map G.structureMap) := by
    rw [Functor.comp_map, ← Functor.map_comp]
    exact Functor.map_isIso (Sheaf.ringedInverseImage F.geometric) _
  let eL : Sheaf.ringedInverseImage G.geometric ⋙
      Sheaf.ringedInverseImage F.geometric ≅
      𝟭 (Sheaf (etaleTopology Y.toSchPseudofunctor) CommRingCat.{u + 1}) :=
    (Sheaf.RingedToposMorphism.inverseImageCompositionComparison G.geometric F.geometric).symm ≪≫
      Sheaf.RingedToposMorphism.inverseImageTwoMorphismComparison eGF.toGeometricIso ≪≫
      Sheaf.RingedToposMorphism.inverseImageIdentityComparison (etaleTopology Y.toSchPseudofunctor)
  have hiso_abstract : ∀ {𝒞 : Type (u + 2)} [Category.{u + 1} 𝒞]
      {H : 𝒞 ⥤ 𝒞} (η : H ≅ 𝟭 𝒞) {A B : 𝒞} (a : A ⟶ B) (b : H.obj B ⟶ A),
      IsIso (b ≫ a) → IsIso (H.map a ≫ b) → IsIso a := by
    intro 𝒞 _ H η A B a b hba hab
    have hMonoH : Mono (H.map a) := mono_of_mono (H.map a) b
    have hMono : Mono a := by
      have hnat : a = η.inv.app A ≫ H.map a ≫ η.hom.app B := by
        have h := η.hom.naturality a
        simp only [Functor.id_map] at h
        rw [h, ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      rw [hnat]
      exact mono_comp _ _
    have hSplit : IsSplitEpi a :=
      ⟨⟨{ section_ := inv (b ≫ a) ≫ b, id := by rw [Category.assoc, IsIso.inv_hom_id] }⟩⟩
    exact isIso_of_mono_of_isSplitEpi a
  exact hiso_abstract eL F.structureMap
    ((Sheaf.ringedInverseImage F.geometric).map G.structureMap) h2 h3

end HodgeAtoms.Stack
