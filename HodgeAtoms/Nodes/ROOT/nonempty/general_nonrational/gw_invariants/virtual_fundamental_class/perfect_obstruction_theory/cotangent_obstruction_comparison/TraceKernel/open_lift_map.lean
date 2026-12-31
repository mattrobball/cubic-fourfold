module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.coefficient_map_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
public noncomputable section
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
set_option autoImplicit false

open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Ring(" U ")" => structureSheafCommRing (schemeStack U).toSchPseudofunctor

set_option quotPrecheck false in
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction


open HodgeAtoms.SchemeEtaleZariski
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)


theorem traceKernel_open_lift_map {P Y : Scheme.{u}} {A : AlgSpace.{u}}
    (e : A ≅ AlgSpace.ofScheme.obj P) (l : A ⟶ AlgSpace.ofScheme.obj Y)
    (W : Y.Opens) :
    let g := AlgSpace.ofScheme.preimage (e.inv ≫ l)
    let Z := OpenAt Y W
    ⊤ ≤ g ⁻¹ᵁ W →
    ∃ k : A ⟶ Z.V, k.hom ≫ homOfStrongTrans Z.v = l.hom ∧
      ∀ x : Γ(Y,W), ∀ h : ⊤ ≤ g ⁻¹ᵁ W,
        globalFunctionsMap k.hom ((representedGlobalSectionsEvaluation W.toScheme).symm
          (Y.restrictFunctorΓ.inv.app (op W) x)) =
        globalFunctionsMap e.hom.hom ((representedGlobalSectionsEvaluation P).symm
          (g.appLE W ⊤ h x)) := by
  intro g Z htop
  have hrange : Set.range g ⊆ Set.range W.ι := by
    rw [Scheme.Opens.range_ι]
    intro y hy
    obtain ⟨x, rfl⟩ := hy
    have hx : x ∈ g ⁻¹ᵁ W := htop trivial
    exact hx
  set ĝ : P ⟶ W.toScheme := IsOpenImmersion.lift W.ι g hrange with hĝdef
  have hĝ : ĝ ≫ W.ι = g := IsOpenImmersion.lift_fac W.ι g hrange
  have hv : homOfStrongTrans (OpenAt Y W).v = yoneda.map W.ι := by
    rw [show (OpenAt Y W).v = (ofPresheafHom (yoneda.map W.ι)).vcomp
        ((schemeEtaleComparisonFunctor Y).obj (Scheme.Etale.mk (𝟙 Y))).object.v from
        zariskiRestrictionObj_comparison_id_v Y W,
      schemeEtaleComparisonFunctor_id_obj_v]
    ext T x
    rfl
  refine ⟨e.hom ≫ AlgSpace.ofScheme.map ĝ, ?_, ?_⟩
  · calc (e.hom ≫ AlgSpace.ofScheme.map ĝ).hom ≫ homOfStrongTrans (OpenAt Y W).v
        = e.hom.hom ≫ yoneda.map (ĝ ≫ W.ι) := by
          rw [hv]
          change e.hom.hom ≫ yoneda.map ĝ ≫ yoneda.map W.ι = _
          rw [← Functor.map_comp]
      _ = e.hom.hom ≫ (e.inv ≫ l).hom := by
          rw [hĝ]
          have hmap : AlgSpace.ofScheme.map g = e.inv ≫ l :=
            AlgSpace.ofScheme.map_preimage (e.inv ≫ l)
          rw [← hmap, AlgSpace.ofScheme_map_hom]
      _ = l.hom := by
          rw [show (e.inv ≫ l).hom = e.inv.hom ≫ l.hom from rfl,
            ← Category.assoc,
            show e.hom.hom ≫ e.inv.hom = 𝟙 A.obj from
              congrArg (fun φ : A ⟶ A => φ.hom) e.hom_inv_id,
            Category.id_comp]
  · intro x h
    have e₀ : (⊤ : W.toScheme.Opens) ≤ W.ι ⁻¹ᵁ W := by
      rw [Scheme.Opens.ι_preimage_self]
    have hinv : Y.restrictFunctorΓ.inv.app (op W) = W.ι.appLE W ⊤ e₀ := by
      rw [Scheme.Opens.ι_appLE, Scheme.restrictFunctorΓ_inv_app]
      rfl
    have hΓ : ĝ.appTop (Y.restrictFunctorΓ.inv.app (op W) x) = g.appLE W ⊤ h x := by
      have appLE_congr_g : ∀ {a b : P ⟶ Y} (hab : a = b) (U : Y.Opens) (V : P.Opens)
          (h₁ : V ≤ a ⁻¹ᵁ U) (h₂ : V ≤ b ⁻¹ᵁ U), a.appLE U V h₁ = b.appLE U V h₂ := by
        intro a b hab U V h₁ h₂
        subst hab
        rfl
      have hcomp := Scheme.Hom.appLE_comp_appLE ĝ W.ι W ⊤ (ĝ ⁻¹ᵁ ⊤) e₀ le_rfl
      have hcomp2 : W.ι.appLE W ⊤ e₀ ≫ ĝ.appLE ⊤ (ĝ ⁻¹ᵁ ⊤) le_rfl = g.appLE W ⊤ h :=
        hcomp.trans (appLE_congr_g hĝ W ⊤ _ _)
      have happ : (W.ι.appLE W ⊤ e₀ ≫ ĝ.appLE ⊤ (ĝ ⁻¹ᵁ ⊤) le_rfl) x = g.appLE W ⊤ h x :=
        congrFun (congrArg (fun φ : Γ(Y, W) ⟶ Γ(P, ⊤) => (φ : Γ(Y, W) → Γ(P, ⊤))) hcomp2) x
      rw [hinv, ← happ]
      exact congrFun (congrArg (fun φ : Γ(W.toScheme, ⊤) ⟶ Γ(P, ⊤) =>
        (φ : Γ(W.toScheme, ⊤) → Γ(P, ⊤)))
        (Scheme.Hom.app_eq_appLE (f := ĝ) (U := (⊤ : W.toScheme.Opens)))) _
    calc globalFunctionsMap (e.hom ≫ AlgSpace.ofScheme.map ĝ).hom
          ((representedGlobalSectionsEvaluation W.toScheme).symm
            (Y.restrictFunctorΓ.inv.app (op W) x))
        = globalFunctionsMap e.hom.hom
            ((representedGlobalSectionsEvaluation P).symm
              (ĝ.appTop (Y.restrictFunctorΓ.inv.app (op W) x))) := by
          rw [show (e.hom ≫ AlgSpace.ofScheme.map ĝ).hom
                = e.hom.hom ≫ yoneda.map ĝ from rfl,
            ← globalFunctionsMap_comp_apply]
          exact congrArg (globalFunctionsMap e.hom.hom)
            (representedGlobalSectionsEvaluation_transport W.toScheme P ĝ _)
      _ = globalFunctionsMap e.hom.hom
            ((representedGlobalSectionsEvaluation P).symm (g.appLE W ⊤ h x)) := by
          rw [hΓ]

end HodgeAtoms.Stack
