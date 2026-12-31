module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.chart_induced_restriction
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stacks_08F4_dm_derived_pullback_qcoh_children.stacks_08F4_ringed_site_equivalence
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_restriction_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_forward_preserves_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.slice_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.square_ring_map_section_pairs
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Sheaf

variable {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)

set_option backward.isDefEq.respectTransparency false in
/-- A chart lift takes pulled sections to pulled sections precisely as
the induced slice lift takes their restrictions along the chart arrow. -/
theorem traceKernel_slice_chart_section (Z : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    let x := Z.v
    let J := etaleTopology Y.toSchPseudofunctor
    let η := inducedEtaleRingedToposMorphism x hY (algebraicSpace_isDeligneMumford Z.V)
    let H := Sheaf.ringedInverseImage η.geometric
    let P := J.overPullback CommRingCat.{u+1} Z
    ∀ {A B T R : Sheaf J CommRingCat.{u+1}} (a : A ⟶ B) (l : A ⟶ T) (g : B ⟶ R) (φ : T ⟶ R)
      (s : H.obj B ⟶ H.obj T), s ≫ H.map φ = H.map g →
    ∃ t : P.obj B ⟶ P.obj T, t ≫ P.map φ = P.map g ∧
      (P.map a ≫ t = P.map l ↔ H.map a ≫ s = H.map l) ∧
    ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace Z.V).toSchPseudofunctor)
      (r : ((sectionPairFunctor x hY (algebraicSpace_isDeligneMumford Z.V)).obj V).obj.obj (op W))
      (b : B.obj.obj (op V)) (y : T.obj.obj (op V)),
      let p := (sectionPairsToEtaleInverseImage hY (algebraicSpace_isDeligneMumford Z.V) x V).hom.app
        (op W) r
      let k : sliceChartObj Z W ⟶ V := EtaleSiteHom.mk r.1 r.2.symm
      s.hom.app (op W) (cotangentPulledBackRingSections η.geometric (𝟙 (H.obj B)) p b) =
        cotangentPulledBackRingSections η.geometric (𝟙 (H.obj T)) p y ↔
      t.hom.app (op ((sliceChartFunctor hY Z).obj W)) (B.obj.map k.op b) = T.obj.map k.op y := by
  intro x J η H P A B T R a l g φ s hs
  let := sliceChartDense hY Z
  obtain ⟨t,ht,hb,e,hsec,he⟩ := traceKernel_slice_lift hY Z a l g φ s hs
  refine ⟨t,ht,hb,?_⟩
  intro V W r b y p k
  obtain ⟨ι,hι,hi⟩ := exists_sheafifiedRepresentableIso_inducedEtale x hY
    (algebraicSpace_isDeligneMumford Z.V)
  have hp : p = (ι.inv.app V).hom.app (op W) r := by
    dsimp only [p]
    rw [sectionPairsToEtaleInverseImage_eq, hi]
    rfl
  let D := sheafCompose J (forget CommRingCat.{u+1})
  have eval (M : Sheaf J CommRingCat.{u+1}) (z : M.obj.obj (op V)) :
      (e.hom.app (D.obj M)).hom.app (op W)
        (cotangentPulledBackRingSections η.geometric (𝟙 (H.obj M)) p z) = M.obj.map k.op z := by
    let α := e.hom.app (D.obj M)
    let g₀ := η.geometric
    refine (congrArg (α.hom.app (op W)) (pulledBackRingSections_eq_map g₀ M p z)).trans ?_
    refine (evaluateDirectImageSection_transpose g₀ α p z).symm.trans ?_
    rw [hp]
    exact (hι V (((g₀.adj.homEquiv _ _) α).hom.app (op V) z) W r).trans (hsec (D.obj M) V W z r)
  let f := (e.hom.app (D.obj T)).hom.app (op W)
  have hf : Function.Injective f := by
    intro a b h
    exact (show Function.LeftInverse ((e.inv.app (D.obj T)).hom.app (op W)) f from
      fun z => congr($(e.hom_inv_id_app (D.obj T)).hom.app (op W) z)).injective h
  rw [← hf.eq_iff]
  dsimp only [f]
  rw [← he, eval B, eval T]

end HodgeAtoms.Stack
