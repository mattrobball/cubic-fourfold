module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.chart_induced_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_ringed_site_equivalence
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_restriction_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization
public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

namespace HodgeAtoms.Stack

universe u

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

private theorem traceKernel_descend_chart_lift
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {H : C ⥤ E} (F : C ⥤ D) (G : D ⥤ E) [G.Full] [G.Faithful] (r : H ≅ F ⋙ G)
    {A B T R : C} (a : A ⟶ B) (l : A ⟶ T) (g : B ⟶ R) (φ : T ⟶ R)
    (s : H.obj B ⟶ H.obj T) (hs : s ≫ H.map φ = H.map g) :
    ∃ t : F.obj B ⟶ F.obj T, t ≫ F.map φ = F.map g ∧
      (F.map a ≫ t = F.map l ↔ H.map a ≫ s = H.map l) ∧
      r.hom.app B ≫ G.map t = s ≫ r.hom.app T := by
  let t := G.preimage (r.inv.app B ≫ s ≫ r.hom.app T)
  have ht : r.hom.app B ≫ G.map t = s ≫ r.hom.app T := by
    rw [show G.map t = _ from G.map_preimage _, Iso.hom_inv_id_app_assoc]
  refine ⟨t,?_,?_,ht⟩
  · apply G.map_injective
    rw [Functor.map_comp]
    apply (cancel_epi (r.hom.app B)).mp
    change _ = r.hom.app B ≫ (F ⋙ G).map g
    rw [← Category.assoc, ht, Category.assoc, ← r.hom.naturality g]
    change s ≫ r.hom.app T ≫ (F ⋙ G).map φ = _
    rw [← r.hom.naturality φ, ← Category.assoc, hs]
  · rw [← G.map_injective.eq_iff, Functor.map_comp, ← cancel_epi (r.hom.app A)]
    change r.hom.app A ≫ (F ⋙ G).map a ≫ G.map t = r.hom.app A ≫ (F ⋙ G).map l ↔ _
    rw [← r.hom.naturality_assoc, ht, ← r.hom.naturality l, ← Category.assoc, cancel_mono]

set_option backward.isDefEq.respectTransparency false in
/-- A ring lift over the chart gives a ring lift over the slice, preserving
reduction and reflecting the base equation. Its evaluations are given by
the chart comparison on underlying sections. -/
theorem traceKernel_slice_lift (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    let x := Z.v
    let J := etaleTopology Y.toSchPseudofunctor
    let K := etaleTopology (ofAlgSpace Z.V).toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism x hY (algebraicSpace_isDeligneMumford Z.V)
    let H := Sheaf.ringedInverseImage η.geometric
    let P := J.overPullback CommRingCat.{u+1} Z
    ∀ {A B T R : Sheaf J CommRingCat.{u+1}} (a : A ⟶ B) (l : A ⟶ T) (g : B ⟶ R) (φ : T ⟶ R)
      (s : H.obj B ⟶ H.obj T), s ≫ H.map φ = H.map g →
    ∃ t : P.obj B ⟶ P.obj T, t ≫ P.map φ = P.map g ∧
      (P.map a ≫ t = P.map l ↔ H.map a ≫ s = H.map l) ∧
    letI := sliceChartDense hY Z
    let F := (sliceChartFunctor hY Z).sheafPushforwardContinuous (Type (u + 1)) K (J.over Z)
    ∃ e : η.geometric.L ≅ J.overPullback (Type (u + 1)) Z ⋙ F,
      (∀ (M : Sheaf J (Type (u + 1)))
        (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
        (a : M.obj.obj (op V))
        (s : ((sectionPairFunctor x hY (algebraicSpace_isDeligneMumford Z.V)).obj V).obj.obj (op W)),
        let α := e.hom.app M
        let mate := η.geometric.adj.homEquiv M _ α
        (mate.hom.app (op V) a).hom.app (op W) s =
          M.obj.map (show sliceChartObj Z W ⟶ V from EtaleSiteHom.mk s.1 s.2.symm).op a) ∧
      ∀ (W : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
        (z : (H.obj B).obj.obj (op W)),
        t.hom.app (op ((sliceChartFunctor hY Z).obj W))
          ((e.hom.app ((sheafCompose J (forget CommRingCat.{u+1})).obj B)).hom.app (op W) z) =
        (e.hom.app ((sheafCompose J (forget CommRingCat.{u+1})).obj T)).hom.app (op W)
          (s.hom.app (op W) z) := by
  intro x J K η H P A B T R a l g φ s hs
  let := sliceChartDense hY Z
  let G := (sliceChartFunctor hY Z).sheafPushforwardContinuous CommRingCat.{u+1} K (J.over Z)
  obtain ⟨e,hsec,r,hr⟩ := traceKernel_chart_restriction_ring hY Z (sliceChartDense hY Z)
  obtain ⟨t,ht,hb,he⟩ := traceKernel_descend_chart_lift P G r a l g φ s hs
  refine ⟨t,ht,hb,e,hsec,?_⟩
  intro W z
  rw [← hr B, ← hr T]
  exact congrArg (fun k => k.hom.app (op W) z) he

end HodgeAtoms.Stack
