module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_coherence
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import Mathlib.CategoryTheory.Bicategory.Functor.Cat.ObjectProperty
public import Mathlib.CategoryTheory.ObjectProperty.Kernels

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem eq_zero_of_naturality_iso {A B : Type*} [Category A] [Category B]
    [CategoryTheory.Limits.HasZeroMorphisms B] {F G : A ⥤ B} (i : F ≅ G) {M N : A}
    (q : M ⟶ N) (h : F.map q = 0) : G.map q = 0 := by
  have hnat := i.hom.naturality q
  rw [h, zero_comp] at hnat
  have h1 : G.map q = i.inv.app M ≫ (i.hom.app M ≫ G.map q) := by
    rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
  rw [h1, ← hnat, comp_zero]

/-- The zero-locus object property `P` of `locallyFreeSectionZero_isClosedSubstack` is closed under
isomorphisms in every fibre of the Deligne–Mumford stack `X`. -/
@[blueprint "locally_free_section_zero_isClosedUnderIsomorphisms"]
theorem locallyFreeSectionZero_isClosedUnderIsomorphisms
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (F : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) F)
    (s : 𝟙_ (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ⟶ F) :
    let R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
    let sDual : SheafOfModules.dual.{u + 1} F ⟶ SheafOfModules.unit.{u + 1} R :=
      (MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1} R)) ≫
        (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit.{u + 1} R)).hom
    let P : X.toSchPseudofunctor.ObjectProperty :=
      ⟨fun T x =>
        (Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
          (structureSheafCommRing (schemeStack T.as.unop).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism
            (projectiveBundlePoint (⟨T.as.unop, x⟩ : X.toSchPseudofunctor.CoGrothendieck))
            hX (schemeStack_isDeligneMumford T.as.unop))).map
          (Abelian.image.ι sDual) = 0⟩
    P.IsClosedUnderIsomorphisms := by
  refine ⟨fun T => ⟨fun {X' Y'} e h => ?_⟩⟩
  -- the arrow of test objects inducing the isomorphism on points
  let a : (⟨T.as.unop, X'⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶
      ⟨T.as.unop, Y'⟩ :=
    { base := 𝟙 T.as.unop
      fiber := e.hom ≫
        (X.toSchPseudofunctor.mapId ⟨op T.as.unop⟩).inv.toNatTrans.app Y' }
  -- transport the isomorphism on points to the point of the base-changed stack
  obtain ⟨d, -⟩ := projectiveBundlePointIso_exists a
  -- `schemeStackMap (𝟙 S)` is isomorphic to the identity on `schemeStack S`
  let u : (show (schemeStack T.as.unop).toSchPseudofunctor ⟶
        (schemeStack T.as.unop).toSchPseudofunctor from schemeStackMap (𝟙 T.as.unop)) ≅
      𝟙 (schemeStack T.as.unop).toSchPseudofunctor :=
    eqToIso (congrArg HodgeAtoms.Stack.ofPresheafHom (yoneda.map_id T.as.unop)) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapId (yoneda.obj T.as.unop)
  -- an isomorphism between the two points of `X` over `S`
  let targetY : (schemeStack T.as.unop).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
    projectiveBundlePoint (⟨T.as.unop, Y'⟩ : X.toSchPseudofunctor.CoGrothendieck)
  let α :=
    (d.trans (Bicategory.whiskerRightIso u targetY)).trans
      (Bicategory.leftUnitor targetY)
  -- the induced isomorphism of étale ringed topoi
  obtain ⟨e₀, -, -⟩ := etaleRingedToposCoherence.2.2 hX
    (schemeStack_isDeligneMumford T.as.unop) α
  -- the induced natural isomorphism between the module pullback functors
  let i := Sheaf.modulePullbackTwoIso.{u + 1} e₀
  -- unfold once and cancel the isomorphism on the left of the naturality square
  exact eq_zero_of_naturality_iso i
    (Abelian.image.ι ((MonoidalClosed.pre s).app (𝟙_ (SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) ≫
      (MonoidalClosed.unitIsoSelf (X := SheafOfModules.unit.{u + 1}
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor)))).hom)) h

end HodgeAtoms.Stack
