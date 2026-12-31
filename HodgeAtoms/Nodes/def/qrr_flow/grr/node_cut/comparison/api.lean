module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut

import all HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.cotangent_bundle.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp.cotangent.api
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_pull
import HodgeAtoms.Nodes.«def».qrr_flow.grr.along_operators.lof.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "CH[" X "]" => DirectSum ℤ (fun m => rationalChowGroup (StackOver.X X) m)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "hM(" Y "," n "," β ")" => stableMapDMRealization_dm Y n β
set_option quotPrecheck false in
local notation "pf(" j "," β ")" =>
  IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map j) β

/-- The étale realization of a bundle representing a marked cotangent line is isomorphic to the chosen psi module. -/
theorem qrrCutLine {F : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(F)} {t : Fin n}
    {G : StackFiniteLocallyFreeModule M(F,n,β).X} (h : QrrFlowGRRCotangentBundle F n β t G) :
    Nonempty (stackFiniteLocallyFree_toEtale G ≅ stableMapPsiPowerCotangentModule F n β
      (hM(F,n,β)).1 (chosenStableMapMarkedCotangentPresentation F n β (hM(F,n,β)).1) t) := by
  obtain ⟨v⟩ := ((QrrFlowGRRCotangentBundle_iff F n β t G).mp h).2
  rw [stableMapPsiPowerCotangentModule_def]
  obtain ⟨c, _⟩ := sheafOfModules_restrictScalars_cancel_iso
    (structureSheafComparison M(F,n,β).X).symm (stackFiniteLocallyFree_toEtale G)
  exact ⟨c.symm ≪≫ (SheafOfModules.restrictScalars (structureSheafComparison M(F,n,β).X).inv).mapIso v⟩

/-- A branch cotangent bundle pulled back through the ambient nodes agrees with the cotangent bundle pulled back through the original branch. -/
theorem qrrCutComparison {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over}
    {n : ℕ} {β : H₂(F)} {d : H₂(A)} {post : StackOver.Hom M(F,n,β) M(A,n,d)}
    (hp : QrrFlowGRRPostcomp j post) {t : Fin n}
    {G : StackFiniteLocallyFreeModule M(F,n,β).X} (hG : QrrFlowGRRCotangentBundle F n β t G)
    {B : StackFiniteLocallyFreeModule M(A,n,d).X} (hB : QrrFlowGRRCotangentBundle A n d t B)
    {Q Z : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q) (hZ : IsDeligneMumford Z)
    (x : StackInGroupoids.Hom Q M(F,n,β).X)
    (f : StackInGroupoids.Hom Q Z) (g : StackInGroupoids.Hom Z M(A,n,d).X)
    (e : Nonempty ((f ≫ g : Q.toSchPseudofunctor ⟶ M(A,n,d).X.toSchPseudofunctor) ≅ x ≫ post.left)) :
    Nonempty (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_pullback g B)) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback x G)) := by
  let y := x.vcomp post.left
  obtain ⟨a⟩ := qrrFlowGRRBundle_comp hQ hZ (hM(A,n,d)).1 f g y e B
  obtain ⟨b⟩ := stackFiniteLocallyFree_toEtale_pullback_iso y (hM(A,n,d)).1 hQ B
  obtain ⟨c⟩ := stackFiniteLocallyFree_toEtale_pullback_iso x (hM(F,n,β)).1 hQ G
  obtain ⟨v⟩ := qrrCutLine hB
  obtain ⟨w⟩ := qrrCutLine hG
  obtain ⟨i⟩ := qrrPostcompCotangent hp t hQ x
    (chosenStableMapMarkedCotangentPresentation F n β (hM(F,n,β)).1)
    (chosenStableMapMarkedCotangentPresentation A n d (hM(A,n,d)).1)
  exact ⟨a ≪≫ b.symm ≪≫ rationalSectionPullbackTarget_mapIso y hQ (hM(A,n,d)).1 v ≪≫
    i ≪≫ rationalSectionPullbackTarget_mapIso x hQ (hM(F,n,β)).1 w.symm ≪≫ c⟩

/-- Pulling a bundle back through the nodes or through the branch evaluation yields isomorphic étale modules when the two composites are isomorphic. -/
theorem qrrCutBundle {Q Z U V W : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hZ : IsDeligneMumford Z) (hU : IsDeligneMumford U)
    (hV : IsDeligneMumford V) (hW : IsDeligneMumford W)
    (f : StackInGroupoids.Hom Q Z) (g : StackInGroupoids.Hom Z W)
    (x : StackInGroupoids.Hom Q U) (y : StackInGroupoids.Hom U V) (v : StackInGroupoids.Hom V W)
    (e : Nonempty ((f ≫ g : Q.toSchPseudofunctor ⟶ W.toSchPseudofunctor) ≅ x ≫ y ≫ v))
    (E : StackFiniteLocallyFreeModule W) :
    Nonempty (stackFiniteLocallyFree_toEtale
        (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_pullback g E)) ≅
      stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback x
        (stackFiniteLocallyFree_pullback y (stackFiniteLocallyFree_pullback v E)))) := by
  obtain ⟨a⟩ := qrrFlowGRRBundle_comp hQ hZ hW f g (x.vcomp (y.vcomp v)) e E
  obtain ⟨b⟩ := qrrFlowGRRBundle_comp hQ hU hW x (y.vcomp v) (x.vcomp (y.vcomp v)) ⟨Iso.refl _⟩ E
  obtain ⟨c⟩ := qrrFlowGRRBundle_comp hU hV hW y v (y.vcomp v) ⟨Iso.refl _⟩ E
  obtain ⟨i⟩ := stackFiniteLocallyFree_toEtale_pullback_iso x hU hQ
    (stackFiniteLocallyFree_pullback (y.vcomp v) E)
  obtain ⟨j⟩ := stackFiniteLocallyFree_toEtale_pullback_iso x hU hQ
    (stackFiniteLocallyFree_pullback y (stackFiniteLocallyFree_pullback v E))
  exact ⟨a ≪≫ b.symm ≪≫ i.symm ≪≫ rationalSectionPullbackTarget_mapIso x hQ hU c.symm ≪≫ j⟩

/-- Pushing from a cut through its nodes agrees on total Chow groups with the direct pushforward along gluing. -/
theorem qrrCutPush {X Y Z : StackOver B₀} (hX : IsSeparatedDMFiniteType X)
    (hY : IsSeparatedDMFiniteType Y) (hZ : IsSeparatedDMFiniteType Z)
    (p : StackOver.Hom X Y) (q : StackOver.Hom Y Z) (pq : StackOver.Hom X Z)
    (hp : IsProperMorphismDMStacks hX hY p) (hq : IsProperMorphismDMStacks hY hZ q)
    (hpq : IsProperMorphismDMStacks hX hZ pq)
    (e : Nonempty ((p.left ≫ q.left : X.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) ≅ pq.left))
    (x : CH[X]) :
    qrrFlowGRRPush hY hZ q hq (qrrFlowGRRPush hX hY p hp x) = qrrFlowGRRPush hX hZ pq hpq x := by
  have he : qrrFlowGRRPush hX hZ pq hpq = qrrFlowGRRPush hY hZ q hq ∘ₗ qrrFlowGRRPush hX hY p hp := by
    refine DirectSum.linearMap_ext ℚ fun m => LinearMap.ext fun γ => ?_
    simp only [LinearMap.comp_apply]
    rw [qrrFlowGRRPush_lof, qrrFlowGRRPush_lof, qrrFlowGRRPush_lof,
      chowProperPushforward_comp_eq_of_iso hX hY hZ p q pq hp hq hpq e m]
    rfl
  exact (LinearMap.congr_fun he x).symm

end HodgeAtoms
