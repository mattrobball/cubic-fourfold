module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_taut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_exact
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_d_map_samebase

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_map_laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.cartesian_scheme_sections_descent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.tautological_quotient_factorization_transport
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.scheme_tautological_quotient_epi
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_private.projectiveBundleMap_relativeProjMap_transport
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map_public.totalStackPresheafLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback_universe
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.total_stack_presheaf_base_change_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.finiteLocallyFree_pullbackComp_unitality
import TauCeti.AlgebraicGeometry.LineBundle.Epimorphism
import TauCeti.AlgebraicGeometry.ProjectiveBundle.Map
import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.SectionsBaseChange
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.OverQuotients

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory


section StackProjectiveBundleMapOfDualEpi

set_option allowUnsafeReducibility true in
attribute [local reducible] Pseudofunctor.CoGrothendieck.map

variable {S : Scheme.{u}}
  (Y' Y : StackOver S) (hY' : IsDeligneMumford Y'.X) (hY : IsDeligneMumford Y.X)
  (u : StackOver.Hom Y' Y)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
  (E' : StackFiniteLocallyFreeModule Y'.X) {r' : ℕ}
  (hE' : ∀ (y : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : y.base), (E'.pullback y).rank t = r')
  (φ : E'.carrier ⟶ (stackFiniteLocallyFree_pullback u.left F).carrier)

local notation "m" => stackTestPointMap Y' Y u
local notation "F_et" => stackFiniteLocallyFree_toEtale F
local notation "hF_et" => stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
local notation "E'_et" => stackFiniteLocallyFree_toEtale E'
local notation "hE'_et" => stackFiniteLocallyFree_toEtale_hasRank hY' E' r' hE'

/-- The section-presheaf morphism `sections(P(E')) ⟶ m^op ⋙ sections(P(F))` induced by `φ`. -/
def stackProjectiveBundle_sectionsMapOfDualEpi
    (hEpi : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φ y).op).hom) :
    stackProjectiveBundleSections hY' E'_et hE'_et ⟶
      (m).op ⋙ stackProjectiveBundleSections hY F_et hF_et :=
  @cartesianSchemeSections_map_of_pointwise _ _ _ _ m
    (projectiveBundleTestFun hY' E'_et hE'_et) (projectiveBundleTestFun hY F_et hF_et)
    (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor)
    (projectiveBundleTestπ hY' E'_et hE'_et) (projectiveBundleTestπ hY F_et hF_et)
    (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' E'_et hE'_et a)
    (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY F_et hF_et a)
    (stackProjTestBundleMapOfDualEpi Y' Y hY' hY u F hF E' hE' φ hEpi)
    (stackProjTestBundleMapOfDualEpi_proj Y' Y hY' hY u F hF E' hE' φ hEpi)
    (fun a => stackProjTestBundleMapOfDualEpi_natural Y' Y hY' hY u F hF E' hE' φ hEpi a)

set_option allowUnsafeReducibility true in
/-- The induced morphism `P(E') ⟶ P(F)` over `u : Y' ⟶ Y`, strictly commuting with the
projections (`f.left ≫ p.left = p'.left ≫ u.left`). -/
def stackProjectiveBundle_baseChangeMapOfDualEpi
    (hEpi : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φ y).op).hom) :
    StackOver.Hom
      (stackProjectiveBundleStack Y' hY' E'_et hE'_et)
      (stackProjectiveBundleStack Y hY F_et hF_et) :=
  let L : (stackProjectiveBundleStack Y' hY' E'_et hE'_et).toOver.left ⟶
      (stackProjectiveBundleStack Y hY F_et hF_et).toOver.left :=
    totalStackPresheafBaseChangeMap u.left
    (stackProjectiveBundleSections hY' E'_et hE'_et)
    (stackProjectiveBundleSections hY F_et hF_et)
    (stackProjectiveBundle_sectionsMapOfDualEpi Y' Y hY' hY u F hF E' hE' φ hEpi)
  have hL : L ≫ (stackProjectiveBundleProj Y hY F_et hF_et).left =
      (stackProjectiveBundleProj Y' hY' E'_et hE'_et).left ≫ u.left :=
    totalStackPresheafBaseChangeMap_proj u.left _ _ _
  Over.homMk L (by
    have key1 : ∀ {a b c d : StackInGroupoids.{u}} (f : a ⟶ b) (g : b ⟶ c) (t : c ⟶ d)
        (s : b ⟶ d), g ≫ t = s → f ≫ s = f ≫ g ≫ t := by
      intro a b c d f g t s h
      rw [← h]
    have key2 : ∀ {a b c d : StackInGroupoids.{u}} (f : a ⟶ b) (g : b ⟶ c) (t : c ⟶ d),
        f ≫ g ≫ t = (f ≫ g) ≫ t := by
      intro a b c d f g t
      exact (Category.assoc f g t).symm
    have key3 : ∀ {a b c : StackInGroupoids.{u}} (f f' : a ⟶ b) (t : b ⟶ c),
        f = f' → f ≫ t = f' ≫ t := by
      intro a b c f f' t h
      rw [h]
    have key4 : ∀ {a b c : StackInGroupoids.{u}} (g : a ⟶ b) (t t' : b ⟶ c),
        t = t' → g ≫ t = g ≫ t' := by
      intro a b c g t t' h
      rw [h]
    exact (key1 L (stackProjectiveBundleProj Y hY F_et hF_et).left Y.toOver.hom
        (stackProjectiveBundleStack Y hY F_et hF_et).toOver.hom
        (Over.w (stackProjectiveBundleProj Y hY F_et hF_et))).trans
      ((key2 L (stackProjectiveBundleProj Y hY F_et hF_et).left Y.toOver.hom).trans
        ((key3 _ _ Y.toOver.hom hL).trans
          ((key2 (stackProjectiveBundleProj Y' hY' E'_et hE'_et).left u.left
              Y.toOver.hom).symm.trans
            ((key4 _ _ _ (Over.w u)).trans
              (Over.w (stackProjectiveBundleProj Y' hY' E'_et hE'_et)))))))

theorem stackProjectiveBundle_baseChangeMapOfDualEpi_proj
    (hEpi : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φ y).op).hom) :
    (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F hF E' hE' φ hEpi).left ≫
        (stackProjectiveBundleProj Y hY F_et hF_et).left =
      (stackProjectiveBundleProj Y' hY' E'_et hE'_et).left ≫ u.left :=
  totalStackPresheafBaseChangeMap_proj u.left _ _ _

/-- When `φ = 𝟙 (u^* F).carrier`, the induced base-change map `P(u^* F) ⟶ P(F)` forms a
2-Cartesian square over `u : Y' ⟶ Y`. -/
theorem stackProjectiveBundle_baseChangeMap_isTwoCartesian :
    let uF : StackFiniteLocallyFreeModule Y'.X := stackFiniteLocallyFree_pullback u.left F
    let huF : ∀ (y : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
        (uF.pullback y).rank t = ρ :=
      fun y t => hF ((m).obj y) t
    let hEpi : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
        Epi (FiniteLocallyFreeSheaf.dualFunctor.map
          (stackFiniteLocallyFree_pullbackHom (𝟙 uF.carrier) y).op).hom := fun y => by
      rw [stackFiniteLocallyFree_pullbackHom_id, op_id, CategoryTheory.Functor.map_id]
      exact IsIso.epi_of_iso _
    IsTwoCartesian
      (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F hF uF huF
        (𝟙 uF.carrier) hEpi).left
      (stackProjectiveBundleProj Y' hY' (stackFiniteLocallyFree_toEtale uF)
        (stackFiniteLocallyFree_toEtale_hasRank hY' uF ρ huF)).left
      (stackProjectiveBundleProj Y hY F_et hF_et).left u.left := by
  intro uF huF hEpi
  let uF_et := stackFiniteLocallyFree_toEtale uF
  let huF_et := stackFiniteLocallyFree_toEtale_hasRank hY' uF ρ huF
  let α := stackProjectiveBundle_sectionsMapOfDualEpi Y' Y hY' hY u F hF uF huF
    (𝟙 uF.carrier) hEpi
  have hθiso : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      IsIso (stackProjTestMapOfCarrier Y' Y hY' hY u F hF uF huF (𝟙 uF.carrier) y) := by
    intro y
    haveI hinst : IsIso (stackFiniteLocallyFree_pullbackHom (𝟙 uF.carrier) y) := by
      rw [stackFiniteLocallyFree_pullbackHom_id]
      infer_instance
    exact @stackProjTestMapOfCarrier_isIso _ Y' Y hY' hY u F _ hF uF _ huF (𝟙 uF.carrier) y
      hinst
  have hbundle_iso : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      IsIso (stackProjTestBundleMapOfDualEpi Y' Y hY' hY u F hF uF huF (𝟙 uF.carrier) hEpi y) :=
    fun y => by
      haveI := hθiso y
      exact stackProjTestBundleMapOfDualEpi_isIso Y' Y hY' hY u F hF uF huF (𝟙 uF.carrier) hEpi y
  haveI hα_iso : IsIso α := by
    dsimp only [α, stackProjectiveBundle_sectionsMapOfDualEpi]
    exact cartesianSchemeSections_map_of_pointwise_isIso _ _ _ _ _ _ _ _ hbundle_iso
  obtain ⟨L, -, hLeq, sq, hA, hfst, hsnd⟩ := totalStackPresheafBaseChangeSquare_eqMap u.left
    Y'.X.isGroupoid Y.X.isGroupoid
    (stackProjectiveBundleSections hY' uF_et huF_et)
    (stackProjectiveBundleSections hY F_et hF_et) (@asIso _ _ _ _ α hα_iso)
  rw [show (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F hF uF huF
      (𝟙 uF.carrier) hEpi).left = L from hLeq.symm]
  exact ⟨sq, hA, hfst, hsnd⟩

end StackProjectiveBundleMapOfDualEpi

section SameBaseMapOfDualEpi

variable {S : Scheme.{u}}
  (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
  (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
  (F' : StackFiniteLocallyFreeModule Y.X) {r' : ℕ}
  (hF' : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F'.pullback x).rank t = r')
  (iF : F'.carrier ⟶ F.carrier)

local notation "F_et" => stackFiniteLocallyFree_toEtale F
local notation "hF_et" => stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
local notation "F'_et" => stackFiniteLocallyFree_toEtale F'
local notation "hF'_et" => stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF'

set_option allowUnsafeReducibility true in
/-- The same-base morphism `ι : P(F') ⟶ P(F)` over `Y`, strictly satisfying
`ι.left ≫ p.left = p'.left`. -/
def stackProjectiveBundle_sameBaseMapOfDualEpi
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom iF x).op).hom) :
    StackOver.Hom
      (stackProjectiveBundleStack Y hY F'_et hF'_et)
      (stackProjectiveBundleStack Y hY F_et hF_et) :=
  let α : stackProjectiveBundleSections hY F'_et hF'_et ⟶
      stackProjectiveBundleSections hY F_et hF_et :=
    @cartesianSchemeSections_map_of_pointwise _ _ _ _ (𝟭 _)
      (projectiveBundleTestFun hY F'_et hF'_et) (projectiveBundleTestFun hY F_et hF_et)
      (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor)
      (projectiveBundleTestπ hY F'_et hF'_et) (projectiveBundleTestπ hY F_et hF_et)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY F'_et hF'_et a)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY F_et hF_et a)
      (stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi)
      (fun x => stackProjTestSameBaseMap_proj Y hY F hF F' hF' iF hEpi x)
      (fun a => stackProjTestSameBaseMap_natural Y hY F hF F' hF' iF hEpi a)
  let ιl : (stackProjectiveBundleStack Y hY F'_et hF'_et).toOver.left ⟶
      (stackProjectiveBundleStack Y hY F_et hF_et).toOver.left := totalStackPresheafMap α
  have hιp : ιl ≫ (stackProjectiveBundleProj Y hY F_et hF_et).left =
      (stackProjectiveBundleProj Y hY F'_et hF'_et).left :=
    totalStackPresheafLift_proj _ _ _ _
  Over.homMk ιl (by
    have key1 : ∀ {a b c d : StackInGroupoids.{u}} (f : a ⟶ b) (g : b ⟶ c) (t : c ⟶ d)
        (s : b ⟶ d), g ≫ t = s → f ≫ s = f ≫ g ≫ t := by
      intro a b c d f g t s h
      rw [← h]
    have key2 : ∀ {a b c d : StackInGroupoids.{u}} (f : a ⟶ b) (g : b ⟶ c) (t : c ⟶ d),
        f ≫ g ≫ t = (f ≫ g) ≫ t := by
      intro a b c d f g t
      exact (Category.assoc f g t).symm
    have key3 : ∀ {a b c : StackInGroupoids.{u}} (f f' : a ⟶ b) (t : b ⟶ c),
        f = f' → f ≫ t = f' ≫ t := by
      intro a b c f f' t h
      rw [h]
    exact (key1 ιl (stackProjectiveBundleProj Y hY F_et hF_et).left Y.toOver.hom
        (stackProjectiveBundleStack Y hY F_et hF_et).toOver.hom
        (Over.w (stackProjectiveBundleProj Y hY F_et hF_et))).trans
      ((key2 ιl (stackProjectiveBundleProj Y hY F_et hF_et).left Y.toOver.hom).trans
        ((key3 _ _ Y.toOver.hom hιp).trans
          (Over.w (stackProjectiveBundleProj Y hY F'_et hF'_et)))))

theorem stackProjectiveBundle_sameBaseMapOfDualEpi_proj
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom iF x).op).hom) :
    (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left ≫
        (stackProjectiveBundleProj Y hY F_et hF_et).left =
      (stackProjectiveBundleProj Y hY F'_et hF'_et).left := by
  show (totalStackPresheafMap
      (@cartesianSchemeSections_map_of_pointwise _ _ _ _ (𝟭 _)
        (projectiveBundleTestFun hY F'_et hF'_et) (projectiveBundleTestFun hY F_et hF_et)
        (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor)
        (projectiveBundleTestπ hY F'_et hF'_et) (projectiveBundleTestπ hY F_et hF_et)
        (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY F'_et hF'_et a)
        (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY F_et hF_et a)
        (stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi)
        (fun x => stackProjTestSameBaseMap_proj Y hY F hF F' hF' iF hEpi x)
        (fun a => stackProjTestSameBaseMap_natural Y hY F hF F' hF' iF hEpi a)) :
        (stackProjectiveBundleStack Y hY F'_et hF'_et).toOver.left ⟶
          (stackProjectiveBundleStack Y hY F_et hF_et).toOver.left) ≫
      (stackProjectiveBundleProj Y hY F_et hF_et).left =
    (stackProjectiveBundleProj Y hY F'_et hF'_et).left
  exact totalStackPresheafLift_proj _ _ _ _

set_option allowUnsafeReducibility true in
/-- Projection equality for the same-base base-change square `ιV ≫ uP = j' ≫ ι`:
both composites composed with the projection from `P(F)` agree. -/
private theorem stackProjectiveBundle_sameBase_baseChange_comm_proj
    {Y' : StackOver S} (hY' : IsDeligneMumford Y'.X) (u : StackOver.Hom Y' Y)
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
    (FV : StackFiniteLocallyFreeModule Y'.X)
    (hFV : ∀ (y : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (FV.pullback y).rank t = ρ)
    (F'V : StackFiniteLocallyFreeModule Y'.X)
    (hF'V : ∀ (y : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (F'V.pullback y).rank t = r')
    (iFV : F'V.carrier ⟶ FV.carrier)
    (hEpiV : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom iFV y).op).hom)
    (φF : FV.carrier ⟶ (stackFiniteLocallyFree_pullback u.left F).carrier)
    (hEpiIdF : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φF y).op).hom)
    (φF' : F'V.carrier ⟶ (stackFiniteLocallyFree_pullback u.left F').carrier)
    (hEpiIdF' : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φF' y).op).hom) :
    ((stackProjectiveBundle_sameBaseMapOfDualEpi Y' hY' FV hFV F'V hF'V iFV hEpiV).left ≫ (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF).left) ≫ (stackProjectiveBundleProj Y hY F_et hF_et).left =
      ((stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left ≫ (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left) ≫ (stackProjectiveBundleProj Y hY F_et hF_et).left := by
  have e1 : (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF).left ≫ (stackProjectiveBundleProj Y hY F_et hF_et).left = (stackProjectiveBundleProj Y' hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV)).left ≫ u.left :=
    stackProjectiveBundle_baseChangeMapOfDualEpi_proj Y' Y hY' hY u F hF FV hFV φF hEpiIdF
  have e2 : (stackProjectiveBundle_sameBaseMapOfDualEpi Y' hY' FV hFV F'V hF'V iFV hEpiV).left ≫ (stackProjectiveBundleProj Y' hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV)).left = (stackProjectiveBundleProj Y' hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V)).left :=
    stackProjectiveBundle_sameBaseMapOfDualEpi_proj Y' hY' FV hFV F'V hF'V iFV hEpiV
  have e3 : (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left ≫ (stackProjectiveBundleProj Y hY F_et hF_et).left = (stackProjectiveBundleProj Y hY F'_et hF'_et).left :=
    stackProjectiveBundle_sameBaseMapOfDualEpi_proj Y hY F hF F' hF' iF hEpi
  have e4 : (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left ≫ (stackProjectiveBundleProj Y hY F'_et hF'_et).left = (stackProjectiveBundleProj Y' hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V)).left ≫ u.left :=
    stackProjectiveBundle_baseChangeMapOfDualEpi_proj Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF'
  simp only [Category.assoc, e1, e3, e4]
  simp only [← Category.assoc, e2]

set_option backward.isDefEq.respectTransparency false in
set_option allowUnsafeReducibility true in
/-- Section equality for the same-base base-change square `ιV ≫ uP = j' ≫ ι`:
the two composites agree on fibers over every test scheme. -/
private theorem stackProjectiveBundle_sameBase_baseChange_comm_sec
    {Y' : StackOver S} (hY' : IsDeligneMumford Y'.X) (u : StackOver.Hom Y' Y)
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
    (FV : StackFiniteLocallyFreeModule Y'.X)
    (hFV : ∀ (y : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (FV.pullback y).rank t = ρ)
    (F'V : StackFiniteLocallyFreeModule Y'.X)
    (hF'V : ∀ (y : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (F'V.pullback y).rank t = r')
    (iFV : F'V.carrier ⟶ FV.carrier)
    (hEpiV : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom iFV y).op).hom)
    (φF : FV.carrier ⟶ (stackFiniteLocallyFree_pullback u.left F).carrier)
    (hEpiIdF : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φF y).op).hom)
    (φF' : F'V.carrier ⟶ (stackFiniteLocallyFree_pullback u.left F').carrier)
    (hEpiIdF' : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φF' y).op).hom)
    (hcompat : iFV ≫ φF = φF' ≫ stackFiniteLocallyFree_pullbackMap u.left iF) :
    ∀ (b : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (stackProjectiveBundleStack Y' hY' (stackFiniteLocallyFree_toEtale F'V)
        (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V)).X.toSchPseudofunctor.obj b),
      HEq (((( (stackProjectiveBundle_sameBaseMapOfDualEpi Y' hY' FV hFV F'V hF'V iFV hEpiV).left ≫ (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF).left).app b).toFunctor.obj x).fiber.down.as)
        (((( (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left ≫ (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left).app b).toFunctor.obj x).fiber.down.as) := by
  intro b x
  have hproj := stackProjectiveBundle_sameBase_baseChange_comm_proj Y hY F hF F' hF' iF
    hY' u hEpi FV hFV F'V hF'V iFV hEpiV φF hEpiIdF φF' hEpiIdF'
  let y : Y'.X.toSchPseudofunctor.CoGrothendieck := ⟨b.as.unop, x.base⟩
  let my := (Pseudofunctor.CoGrothendieck.map u.left).obj y
  let s := x.fiber.down.as
  have eιV : (stackProjectiveBundle_sameBaseMapOfDualEpi Y' hY' FV hFV F'V hF'V iFV hEpiV).left = totalStackPresheafMap (@cartesianSchemeSections_map_of_pointwise _ _ _ _ (𝟭 _)
      (projectiveBundleTestFun hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V))
      (projectiveBundleTestFun hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV))
      (Pseudofunctor.CoGrothendieck.forget Y'.X.toSchPseudofunctor)
      (projectiveBundleTestπ hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V))
      (projectiveBundleTestπ hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV))
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' _ _ a)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' _ _ a)
      (stackProjTestSameBaseMap Y' hY' FV hFV F'V hF'V iFV hEpiV)
      (fun x => stackProjTestSameBaseMap_proj Y' hY' FV hFV F'V hF'V iFV hEpiV x)
      (fun a => stackProjTestSameBaseMap_natural Y' hY' FV hFV F'V hF'V iFV hEpiV a)) := rfl
  have euP : (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF).left = totalStackPresheafBaseChangeMap u.left (stackProjectiveBundleSections hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV)) (stackProjectiveBundleSections hY F_et hF_et) (stackProjectiveBundle_sectionsMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF) := rfl
  have ej' : (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left = totalStackPresheafBaseChangeMap u.left (stackProjectiveBundleSections hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V)) (stackProjectiveBundleSections hY F'_et hF'_et) (stackProjectiveBundle_sectionsMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF') := rfl
  have eι : (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left = totalStackPresheafMap (@cartesianSchemeSections_map_of_pointwise _ _ _ _ (𝟭 _)
      (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF'))
      (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))
      (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor)
      (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF'))
      (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY _ _ a)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY _ _ a)
      (stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi)
      (fun x => stackProjTestSameBaseMap_proj Y hY F hF F' hF' iF hEpi x)
      (fun a => stackProjTestSameBaseMap_natural Y hY F hF F' hF' iF hEpi a)) := rfl
  have eαu : (stackProjectiveBundle_sectionsMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF) = (@cartesianSchemeSections_map_of_pointwise _ _ _ _ (stackTestPointMap Y' Y u)
      (projectiveBundleTestFun hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV))
      (projectiveBundleTestFun hY F_et hF_et)
      (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor)
      (projectiveBundleTestπ hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV))
      (projectiveBundleTestπ hY F_et hF_et)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' _ _ a)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY _ _ a)
      (stackProjTestBundleMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF)
      (stackProjTestBundleMapOfDualEpi_proj Y' Y hY' hY u F hF FV hFV φF hEpiIdF)
      (fun a => stackProjTestBundleMapOfDualEpi_natural Y' Y hY' hY u F hF FV hFV φF hEpiIdF a)) := rfl
  have eαup : (stackProjectiveBundle_sectionsMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF') = (@cartesianSchemeSections_map_of_pointwise _ _ _ _ (stackTestPointMap Y' Y u)
      (projectiveBundleTestFun hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V))
      (projectiveBundleTestFun hY F'_et hF'_et)
      (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor)
      (projectiveBundleTestπ hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V))
      (projectiveBundleTestπ hY F'_et hF'_et)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' _ _ a)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY _ _ a)
      (stackProjTestBundleMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF')
      (stackProjTestBundleMapOfDualEpi_proj Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF')
      (fun a => stackProjTestBundleMapOfDualEpi_natural Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF' a)) := rfl
  have hbc : ∀ {Y'' X'' : SchPseudofunctor.{u}} (p : Y'' ⟶ X'')
      (G : Y''.CoGrothendieckᵒᵖ ⥤ Type u) (F : X''.CoGrothendieckᵒᵖ ⥤ Type u)
      (α : G ⟶ (Pseudofunctor.CoGrothendieck.map p).op ⋙ F)
      (b' : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (y' : (totalStack (Pseudofunctor.ofPresheaf.{u + 1} G)).obj b'),
      HEq (((totalStackPresheafBaseChangeMap p G F α).app b').toFunctor.obj y').fiber.down.as
        (α.app (op ⟨b'.as.unop, y'.base⟩) y'.fiber.down.as) :=
    fun p G F α b' y' => totalStackPresheafBaseChangeMap_obj_section p G F α ⟨b'.as.unop, y'⟩
  have key1 : HEq (((( (stackProjectiveBundle_sameBaseMapOfDualEpi Y' hY' FV hFV F'V hF'V iFV hEpiV).left ≫ (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF).left).app b).toFunctor.obj x).fiber.down.as)
      ((stackProjectiveBundle_sectionsMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF).app (op y) ((@cartesianSchemeSections_map_of_pointwise _ _ _ _ (𝟭 _)
      (projectiveBundleTestFun hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V))
      (projectiveBundleTestFun hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV))
      (Pseudofunctor.CoGrothendieck.forget Y'.X.toSchPseudofunctor)
      (projectiveBundleTestπ hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V))
      (projectiveBundleTestπ hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV))
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' _ _ a)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' _ _ a)
      (stackProjTestSameBaseMap Y' hY' FV hFV F'V hF'V iFV hEpiV)
      (fun x => stackProjTestSameBaseMap_proj Y' hY' FV hFV F'V hF'V iFV hEpiV x)
      (fun a => stackProjTestSameBaseMap_natural Y' hY' FV hFV F'V hF'V iFV hEpiV a)).app (op y) s)) := by
    rw [show (((( (stackProjectiveBundle_sameBaseMapOfDualEpi Y' hY' FV hFV F'V hF'V iFV hEpiV).left ≫ (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF).left).app b).toFunctor.obj x)) =
        (((stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF).left).app b).toFunctor.obj ((((stackProjectiveBundle_sameBaseMapOfDualEpi Y' hY' FV hFV F'V hF'V iFV hEpiV).left).app b).toFunctor.obj x) from rfl, eιV, euP,
      totalStackPresheafMap_app_obj]
    exact hbc u.left _ _ _ b _
  have step1' : HEq (((( (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left).app b).toFunctor.obj x).fiber.down.as)
      ((stackProjectiveBundle_sectionsMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').app (op y) s) := by
    rw [ej']
    exact hbc u.left _ _ _ b x
  have key2 : HEq (((( (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left ≫ (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left).app b).toFunctor.obj x).fiber.down.as)
      ((@cartesianSchemeSections_map_of_pointwise _ _ _ _ (𝟭 _)
      (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF'))
      (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))
      (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor)
      (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF'))
      (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY _ _ a)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY _ _ a)
      (stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi)
      (fun x => stackProjTestSameBaseMap_proj Y hY F hF F' hF' iF hEpi x)
      (fun a => stackProjTestSameBaseMap_natural Y hY F hF F' hF' iF hEpi a)).app (op ⟨b.as.unop, (((( (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left).app b).toFunctor.obj x).base)⟩)
        (((( (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left).app b).toFunctor.obj x).fiber.down.as)) := by
    rw [show (((( (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left ≫ (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left).app b).toFunctor.obj x)) =
        (((stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left).app b).toFunctor.obj ((((stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left).app b).toFunctor.obj x) from rfl, eι,
      totalStackPresheafMap_app_obj]
    try exact HEq.rfl
  have hpt : (⟨b.as.unop, ((( (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left).app b).toFunctor.obj x).base⟩ :
      Y.X.toSchPseudofunctor.CoGrothendieck) = my := by
    have hzb : ((((stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left).app b).toFunctor.obj x).base = my.fiber := by
      rw [ej']
      exact totalStackPresheafBaseChangeMap_app_obj_base u.left _ _ _ b x
    show (⟨b.as.unop, ((((stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left).app b).toFunctor.obj x).base⟩ :
        Y.X.toSchPseudofunctor.CoGrothendieck) = ⟨my.base, my.fiber⟩
    rw [Pseudofunctor.CoGrothendieck.mk.injEq]
    exact ⟨rfl, heq_of_eq hzb⟩
  refine HEq.trans key1 (HEq.trans ?_ key2.symm)
  refine HEq.trans (b := ((@cartesianSchemeSections_map_of_pointwise _ _ _ _ (𝟭 _)
      (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF'))
      (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))
      (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor)
      (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF'))
      (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY _ _ a)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY _ _ a)
      (stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi)
      (fun x => stackProjTestSameBaseMap_proj Y hY F hF F' hF' iF hEpi x)
      (fun a => stackProjTestSameBaseMap_natural Y hY F hF F' hF' iF hEpi a)).app (op my)
        ((stackProjectiveBundle_sectionsMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').app (op y) s))) ?_ ?_
  · refine heq_of_eq ?_
    apply Subtype.ext
    have hvinner : (((@cartesianSchemeSections_map_of_pointwise _ _ _ _ (𝟭 _)
        (projectiveBundleTestFun hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V))
        (projectiveBundleTestFun hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV))
        (Pseudofunctor.CoGrothendieck.forget Y'.X.toSchPseudofunctor)
        (projectiveBundleTestπ hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V))
        (projectiveBundleTestπ hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV))
        (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' _ _ a)
        (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' _ _ a)
        (stackProjTestSameBaseMap Y' hY' FV hFV F'V hF'V iFV hEpiV)
        (fun x => stackProjTestSameBaseMap_proj Y' hY' FV hFV F'V hF'V iFV hEpiV x)
        (fun a => stackProjTestSameBaseMap_natural Y' hY' FV hFV F'V hF'V iFV hEpiV a)).app (op y) s).val =
        s.val ≫ (stackProjTestSameBaseMap Y' hY' FV hFV F'V hF'V iFV hEpiV) y) :=
      cartesianSchemeSections_map_of_pointwise_app_val _ _ _ _ _ _ _ _ _ _
    have hvout : (((stackProjectiveBundle_sectionsMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF).app (op y) ((@cartesianSchemeSections_map_of_pointwise _ _ _ _ (𝟭 _)
        (projectiveBundleTestFun hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V))
        (projectiveBundleTestFun hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV))
        (Pseudofunctor.CoGrothendieck.forget Y'.X.toSchPseudofunctor)
        (projectiveBundleTestπ hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V))
        (projectiveBundleTestπ hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV))
        (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' _ _ a)
        (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' _ _ a)
        (stackProjTestSameBaseMap Y' hY' FV hFV F'V hF'V iFV hEpiV)
        (fun x => stackProjTestSameBaseMap_proj Y' hY' FV hFV F'V hF'V iFV hEpiV x)
        (fun a => stackProjTestSameBaseMap_natural Y' hY' FV hFV F'V hF'V iFV hEpiV a)).app (op y) s)).val =
        (((@cartesianSchemeSections_map_of_pointwise _ _ _ _ (𝟭 _)
        (projectiveBundleTestFun hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V))
        (projectiveBundleTestFun hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV))
        (Pseudofunctor.CoGrothendieck.forget Y'.X.toSchPseudofunctor)
        (projectiveBundleTestπ hY' (stackFiniteLocallyFree_toEtale F'V) (stackFiniteLocallyFree_toEtale_hasRank hY' F'V r' hF'V))
        (projectiveBundleTestπ hY' (stackFiniteLocallyFree_toEtale FV) (stackFiniteLocallyFree_toEtale_hasRank hY' FV ρ hFV))
        (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' _ _ a)
        (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY' _ _ a)
        (stackProjTestSameBaseMap Y' hY' FV hFV F'V hF'V iFV hEpiV)
        (fun x => stackProjTestSameBaseMap_proj Y' hY' FV hFV F'V hF'V iFV hEpiV x)
        (fun a => stackProjTestSameBaseMap_natural Y' hY' FV hFV F'V hF'V iFV hEpiV a)).app (op y) s).val ≫
          (stackProjTestBundleMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF) y)) := by
      rw [eαu]
      exact cartesianSchemeSections_map_of_pointwise_app_val _ _ _ _ _ _ _ _ _ _
    have hvsec' : (((stackProjectiveBundle_sectionsMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').app (op y) s).val =
        s.val ≫ (stackProjTestBundleMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF') y) := by
      rw [eαup]
      exact cartesianSchemeSections_map_of_pointwise_app_val _ _ _ _ _ _ _ _ _ _
    have hvB : (((@cartesianSchemeSections_map_of_pointwise _ _ _ _ (𝟭 _)
      (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF'))
      (projectiveBundleTestFun hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))
      (Pseudofunctor.CoGrothendieck.forget Y.X.toSchPseudofunctor)
      (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F') (stackFiniteLocallyFree_toEtale_hasRank hY F' r' hF'))
      (projectiveBundleTestπ hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY _ _ a)
      (fun ⦃_ _⦄ a => projectiveBundleTestMap_isPullback hY _ _ a)
      (stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi)
      (fun x => stackProjTestSameBaseMap_proj Y hY F hF F' hF' iF hEpi x)
      (fun a => stackProjTestSameBaseMap_natural Y hY F hF F' hF' iF hEpi a)).app (op my)) ((stackProjectiveBundle_sectionsMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').app (op y) s)).val =
        (((stackProjectiveBundle_sectionsMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').app (op y) s).val ≫
          (stackProjTestSameBaseMap Y hY F hF F' hF' iF hEpi) my) :=
      cartesianSchemeSections_map_of_pointwise_app_val _ _ _ _ _ _ _ _ _ _
    refine Eq.trans hvout ?_
    rw [hvinner, hvB, hvsec']
    rw [Category.assoc, Category.assoc]
    congr 1
    -- Pointwise equality of the two composites of `projectiveBundleMap (𝟙 y.base)`.
    obtain ⟨_hvEpi, hψV⟩ := stackProjTestSameBaseMap_apply Y' hY' FV hFV F'V hF'V iFV hEpiV y
    obtain ⟨_hFEpi, hψF⟩ := stackProjTestBundleMapOfDualEpi_apply Y' Y hY' hY u F hF FV hFV φF hEpiIdF y
    obtain ⟨_hF'Epi, hψF'⟩ := stackProjTestBundleMapOfDualEpi_apply Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF' y
    obtain ⟨_hYEpi, hψY⟩ := stackProjTestSameBaseMap_apply Y hY F hF F' hF' iF hEpi my
    rw [hψV, hψF, hψF', hψY]
    rw [projectiveBundleMap_comp_pullback_universe (𝟙 y.base) (𝟙 y.base) _ _ _ _ _,
      projectiveBundleMap_comp_pullback_universe (𝟙 y.base) (𝟙 my.base) _ _ _ _ _]
    refine projectiveBundleMap_congr_pullback_universe rfl _ _ ?_
    simp only [Scheme.Modules.pullbackCongr, eqToHom_refl, Category.id_comp]
    -- Show the two dual morphisms `(pullback (𝟙 ≫ 𝟙)).obj D_F ⟶ D_{F'V}` agree.
    -- Use naturality of `(Scheme.Modules.pullbackId y.base).hom`!
    rw [Functor.map_comp, ← Category.assoc _ ((Scheme.Modules.pullbackId y.base).hom.app _),
      Category.assoc _ _ ((Scheme.Modules.pullbackId y.base).hom.app _),
      (Scheme.Modules.pullbackId y.base).hom.naturality, Functor.map_comp]
    conv_rhs =>
      pattern ((_ ≫ (Scheme.Modules.pullback (𝟙 y.base)).map _) ≫ (_ ≫ _))
      rw [Category.assoc]
      pattern ((Scheme.Modules.pullback (𝟙 y.base)).map _ ≫
        (Scheme.Modules.pullbackId y.base).hom.app _ ≫ _)
      rw [← Category.assoc]
      pattern ((Scheme.Modules.pullback (𝟙 y.base)).map _ ≫
        (Scheme.Modules.pullbackId y.base).hom.app _)
      rw [(Scheme.Modules.pullbackId y.base).hom.naturality]
    simp only [Functor.id_map]
    conv_lhs => simp only [← Category.assoc]
    conv_rhs => simp only [← Category.assoc]
    have hsuf : (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestMapOfCarrier Y' Y hY' hY u F hF FV hFV φF y).op).hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestSameBaseTheta Y' hY' FV hFV F'V hF'V iFV y).op).hom = (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestSameBaseTheta Y hY F hF F' hF' iF ((Pseudofunctor.CoGrothendieck.map (Over.Hom.left u)).obj y)).op).hom ≫ (FiniteLocallyFreeSheaf.dualFunctor.map (stackProjTestMapOfCarrier Y' Y hY' hY u F' hF' F'V hF'V φF' y).op).hom := by
      rw [← ObjectProperty.FullSubcategory.comp_hom, ← ObjectProperty.FullSubcategory.comp_hom,
        ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp]
      congr 1
      rw [stackProjTestSameBaseTheta_apply, stackProjTestMapOfCarrier_apply,
        stackProjTestMapOfCarrier_apply, stackProjTestSameBaseTheta_apply]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [← stackFiniteLocallyFree_pullbackHom_pullbackMap]
      conv_lhs => simp only [← Category.assoc]
      conv_rhs => simp only [← Category.assoc]
      conv_lhs =>
        pattern ((_ ≫ stackFiniteLocallyFree_pullbackHom _ _) ≫
          stackFiniteLocallyFree_pullbackHom _ _)
        rw [Category.assoc]
      conv_rhs =>
        pattern ((_ ≫ stackFiniteLocallyFree_pullbackHom _ _) ≫
          stackFiniteLocallyFree_pullbackHom _ _)
        rw [Category.assoc]
      rw [← stackFiniteLocallyFree_pullbackHom_comp, ← stackFiniteLocallyFree_pullbackHom_comp,
        hcompat]
    exact (Category.assoc _ _ _).trans ((congrArg _ hsuf).trans (Category.assoc _ _ _).symm)
  · congr 1 <;> first
      | exact hpt.symm
      | exact step1'.symm
      | exact hpt
      | exact step1'
      | exact congrArg _ hpt
      | exact congrArg _ hpt.symm
      | rw [hpt]

set_option allowUnsafeReducibility true in
/-- Strict commutativity of the base-change square
`ιV.left ≫ uP.left = j'.left ≫ ι.left` for `u : Y' ⟶ Y` and `iF : F'.carrier ⟶ F.carrier`. -/
theorem stackProjectiveBundle_sameBase_baseChange_comm
    {Y' : StackOver S} (hY' : IsDeligneMumford Y'.X) (u : StackOver.Hom Y' Y)
    (hEpi : ∀ x : Y.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom iF x).op).hom)
    (FV : StackFiniteLocallyFreeModule Y'.X)
    (hFV : ∀ (y : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (FV.pullback y).rank t = ρ)
    (F'V : StackFiniteLocallyFreeModule Y'.X)
    (hF'V : ∀ (y : Y'.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (F'V.pullback y).rank t = r')
    (iFV : F'V.carrier ⟶ FV.carrier)
    (hEpiV : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom iFV y).op).hom)
    (φF : FV.carrier ⟶ (stackFiniteLocallyFree_pullback u.left F).carrier)
    (hEpiIdF : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φF y).op).hom)
    (φF' : F'V.carrier ⟶ (stackFiniteLocallyFree_pullback u.left F').carrier)
    (hEpiIdF' : ∀ y : Y'.X.toSchPseudofunctor.CoGrothendieck,
      Epi (FiniteLocallyFreeSheaf.dualFunctor.map
        (stackFiniteLocallyFree_pullbackHom φF' y).op).hom)
    (hcompat : iFV ≫ φF = φF' ≫ stackFiniteLocallyFree_pullbackMap u.left iF) :
    (stackProjectiveBundle_sameBaseMapOfDualEpi Y' hY' FV hFV F'V hF'V iFV hEpiV).left ≫
      (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF).left =
    (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left ≫
      (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left := by
  refine totalStackPresheaf_eq_of_proj_eq_section_eq _ _ ?_ ?_
  · show ((stackProjectiveBundle_sameBaseMapOfDualEpi Y' hY' FV hFV F'V hF'V iFV hEpiV).left ≫
        (stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F hF FV hFV φF hEpiIdF).left) ≫
        (stackProjectiveBundleProj Y hY F_et hF_et).left =
      ((stackProjectiveBundle_baseChangeMapOfDualEpi Y' Y hY' hY u F' hF' F'V hF'V φF' hEpiIdF').left ≫
        (stackProjectiveBundle_sameBaseMapOfDualEpi Y hY F hF F' hF' iF hEpi).left) ≫
        (stackProjectiveBundleProj Y hY F_et hF_et).left
    exact stackProjectiveBundle_sameBase_baseChange_comm_proj Y hY F hF F' hF' iF
      hY' u hEpi FV hFV F'V hF'V iFV hEpiV φF hEpiIdF φF' hEpiIdF'
  · intro b x
    exact stackProjectiveBundle_sameBase_baseChange_comm_sec Y hY F hF F' hF' iF
      hY' u hEpi FV hFV F'V hF'V iFV hEpiV φF hEpiIdF φF' hEpiIdF' hcompat b x

end SameBaseMapOfDualEpi


end HodgeAtoms.Stack
