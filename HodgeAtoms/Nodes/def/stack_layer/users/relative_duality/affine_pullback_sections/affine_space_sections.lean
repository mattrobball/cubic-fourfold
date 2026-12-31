module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.affine_space_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.section_pair_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.global_sections_of_presented
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_pullback_sections.pullback_sections_universal
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image_isQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.scalar_extension_isQuasicoherent

/-!
# Sections of the pullback of a quasi-coherent module between affine algebraic spaces

For a morphism `q : A ⟶ B` of affine algebraic spaces and a quasi-coherent module `N` on `B`, the
sections of the pullback of `N` over `A` are the scalar extension of the sections of `N` over `B`.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The pullback of a quasi-coherent module along a morphism of ringed topoi is quasi-coherent. -/
@[blueprint "ringed_topos_pullback_quasicoherent"]
theorem modulePullback_isQuasicoherent {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hM : M.IsQuasicoherent) :
    ((Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hY)).obj M).IsQuasicoherent := by
  let etaMap := inducedEtaleRingedToposMorphism g hX hY
  have h1 := CategoryTheory.Sheaf.moduleInverseImage_isQuasicoherent etaMap.geometric
    (structureSheafCommRing X.toSchPseudofunctor) M hM
  let ringMap := (sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map etaMap.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))
  let : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) ringMap.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) ringMap.hom)
  let := (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
    (F := 𝟭 _) (J := _) (K := _) ringMap).isRightAdjoint
  exact CategoryTheory.Sheaf.scalarExtension_isQuasicoherent ringMap
    ((CategoryTheory.Sheaf.moduleInverseImage etaMap.geometric
      (structureSheafCommRing X.toSchPseudofunctor)).obj M) h1

/-- Maps out of a quasi-coherent module on an affine algebraic space are linear maps on sections
over the identity chart. -/
private theorem spaceSections_bijective (A : AlgSpace.{u})
    (hA : IsAffineEtaleObject (identityChart A))
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing A))) (hN : N.IsQuasicoherent)
    (K : SheafOfModules.{u + 1} (ringCatSheaf (spRing A))) :
    Function.Bijective (fun t : N ⟶ K =>
      (SheafOfModules.evaluation (ringCatSheaf (spRing A)) (op (identityChart A))).map t) := by
  obtain ⟨hT⟩ := identityChart_isTerminal A
  have hu := affineSlice_associatedSheaf_unit_isIso (ofAlgSpace A)
    (algebraicSpace_isDeligneMumford A) (identityChart A) hA
  let i : structureSheaf (ofAlgSpace A).toSchPseudofunctor ≅ ringCatSheaf (spRing A) :=
    (structureSheafComparison (ofAlgSpace A)).symm
  exact presentedSheaf_sections_bijective i hT (qcohPresentation_of_affine_terminal (ofAlgSpace A)
    (algebraicSpace_isDeligneMumford A) hT hA N hN) K

/-- Every module over the functions of an affine algebraic space is the module of sections of a
sheaf of modules. -/
private theorem exists_sheaf_with_sections (A : AlgSpace.{u})
    (hA : IsAffineEtaleObject (identityChart A))
    (Q : ModuleCat.{u + 1} ((ringCatSheaf (spRing A)).obj.obj (op (identityChart A)))) :
    ∃ K : SheafOfModules.{u + 1} (ringCatSheaf (spRing A)), Nonempty
      ((SheafOfModules.evaluation (ringCatSheaf (spRing A)) (op (identityChart A))).obj K ≅ Q) := by
  obtain ⟨hT⟩ := identityChart_isTerminal A
  have hu := affineSlice_associatedSheaf_unit_isIso (ofAlgSpace A)
    (algebraicSpace_isDeligneMumford A) (identityChart A) hA
  let i : structureSheaf (ofAlgSpace A).toSchPseudofunctor ≅ ringCatSheaf (spRing A) :=
    (structureSheafComparison (ofAlgSpace A)).symm
  exact exists_sheaf_with_terminal_sections i hT Q

/-- For a morphism `q : A ⟶ B` of affine algebraic spaces and a quasi-coherent module `N` on `B`,
every additive map out of the sections of `N` over `B` that is semilinear along the pullback of
functions extends uniquely to a linear map out of the sections over `A` of the pullback of `N`. -/
@[blueprint "affine_space_pullback_sections_universal"]
theorem spSectionPullback_existsUnique {A B : AlgSpace.{u}}
    (hA : IsAffineEtaleObject (identityChart A)) (hB : IsAffineEtaleObject (identityChart B))
    (q : A ⟶ B) (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B))) (hN : N.IsQuasicoherent)
    (Q : ModuleCat.{u + 1} ((ringCatSheaf (spRing A)).obj.obj (op (identityChart A))))
    (g : chartSections N → Q) (hadd : ∀ x y, g (x + y) = g x + g y)
    (hsmul : ∀ (b : (ringCatSheaf (spRing B)).obj.obj (op (identityChart B)))
      (x : chartSections N), g (b • x) =
        (show (ringCatSheaf (spRing A)).obj.obj (op (identityChart A)) from
          cotangentPulledBackRingSections (spRinged q).geometric (spRinged q).structureMap
            ((sectionPairsToEtaleInverseImage (algebraicSpace_isDeligneMumford B)
              (algebraicSpace_isDeligneMumford A) (Pseudofunctor.ofPresheafMap q.hom)
              (identityChart B)).hom.app (op (identityChart A)) (spSectionPair q)) b) • g x) :
    ∃! g' : ((spModPb q).obj N).val.obj (op (identityChart A)) ⟶ Q,
      ∀ m : chartSections N, g'.hom (spSectionPullback q m) = g m := by
  let p := (sectionPairsToEtaleInverseImage (algebraicSpace_isDeligneMumford B)
    (algebraicSpace_isDeligneMumford A) (Pseudofunctor.ofPresheafMap q.hom)
    (identityChart B)).hom.app (op (identityChart A)) (spSectionPair q)
  have hpv : ∀ m : chartSections N,
      spSectionPullback q m = modulePullbackPointValue (spRinged q) N p m := fun m =>
    (spSectionPullback_eq_etaleSectionPullback q m).trans
      (etaleSectionPullbackPub_eq_pointValue (X := ofAlgSpace B) (X' := ofAlgSpace A)
        (Pseudofunctor.ofPresheafMap q.hom) (algebraicSpace_isDeligneMumford B)
        (algebraicSpace_isDeligneMumford A) N (identityChart B) (identityChart A)
        (spSectionPair q) m)
  obtain ⟨g', h1, h2⟩ := modulePullbackPointValue_existsUnique (spRinged q) N p
    (evaluateDirectImageSection_sectionPair_bijective (X := ofAlgSpace B) (Y := ofAlgSpace A)
      (Pseudofunctor.ofPresheafMap q.hom) (algebraicSpace_isDeligneMumford B)
      (algebraicSpace_isDeligneMumford A) (identityChart B) (identityChart A) (spSectionPair q)
      (spSectionPair_cartesian q))
    (spaceSections_bijective B hB N hN)
    (fun M => (spaceSections_bijective A hA _ (modulePullback_isQuasicoherent
      (X := ofAlgSpace B) (Y := ofAlgSpace A) (Pseudofunctor.ofPresheafMap q.hom)
      (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A) N hN) M).2)
    (exists_sheaf_with_sections A hA) Q g hadd hsmul
  exact ⟨g', fun m => (congrArg g'.hom (hpv m)).trans (h1 m), fun g'' h'' => h2 g'' fun m =>
    (congrArg g''.hom (hpv m).symm).trans (h'' m)⟩

end HodgeAtoms.Stack
