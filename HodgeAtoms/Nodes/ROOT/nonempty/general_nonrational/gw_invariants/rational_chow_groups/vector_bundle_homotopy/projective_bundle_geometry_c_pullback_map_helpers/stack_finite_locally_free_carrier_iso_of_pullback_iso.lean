module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_twist_cancel
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundle
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.projective_bundle_pullback_sections_iso
import StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.PullbackChartRefine
import StacksFrontier.AlgebraicGeometry.Modules.MonoRestrictLocality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_dual_to_etale_of_carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Compatible pointwise isomorphisms between the pullbacks of two Cartesian finite locally
free modules assemble into an isomorphism of their carriers. -/
theorem stackFiniteLocallyFree_carrierIso_of_pullbackIso {Z : StackInGroupoids.{u}}
    {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (φ : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, M₀.pullback y ≅ M₁.pullback y)
    (hφ : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso (φ y) ≪≫
            stackFiniteLocallyFree_trans M₁ f =
          stackFiniteLocallyFree_trans M₀ f ≪≫ φ y') :
    ∃ e : M₀.carrier ≅ M₁.carrier,
      ∀ y : Z.toSchPseudofunctor.CoGrothendieck,
        (M₀.pullbackIso y).inv.app (op (Over.mk (𝟙 y))) ≫
          e.hom.val.app (op y) ≫
          (M₁.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) =
        (((Scheme.Modules.pullbackId y.base).hom.app (M₀.pullback y).obj).val.app (op ⊤) ≫
          (φ y).hom.hom.val.app (op ⊤) ≫
          ((Scheme.Modules.pullbackId y.base).inv.app (M₁.pullback y).obj).val.app (op ⊤)) := by
  let ψm : ∀ X : Z.toSchPseudofunctor.CoGrothendieckᵒᵖ,
      M₀.carrier.val.obj X ≅ M₁.carrier.val.obj X :=
    fun X =>
      { hom := (M₀.pullbackIso X.unop).hom.app (op (Over.mk (𝟙 X.unop)))
        inv := (M₀.pullbackIso X.unop).inv.app (op (Over.mk (𝟙 X.unop)))
        hom_inv_id := congrArg (fun η => η.app (op (Over.mk (𝟙 X.unop))))
          (M₀.pullbackIso X.unop).hom_inv_id
        inv_hom_id := congrArg (fun η => η.app (op (Over.mk (𝟙 X.unop))))
          (M₀.pullbackIso X.unop).inv_hom_id } ≪≫
        { hom := ((Scheme.Modules.pullbackId X.unop.base).hom.app (M₀.pullback X.unop).obj).val.app (op ⊤)
          inv := ((Scheme.Modules.pullbackId X.unop.base).inv.app (M₀.pullback X.unop).obj).val.app (op ⊤)
          hom_inv_id := congrArg (fun η => η.val.app (op ⊤))
            ((Scheme.Modules.pullbackId X.unop.base).hom_inv_id_app (M₀.pullback X.unop).obj)
          inv_hom_id := congrArg (fun η => η.val.app (op ⊤))
            ((Scheme.Modules.pullbackId X.unop.base).inv_hom_id_app (M₀.pullback X.unop).obj) } ≪≫
        { hom := (φ X.unop).hom.hom.val.app (op ⊤)
          inv := (φ X.unop).inv.hom.val.app (op ⊤)
          hom_inv_id := congrArg (fun η : M₀.pullback X.unop ⟶ M₀.pullback X.unop => η.hom.val.app (op ⊤))
            (φ X.unop).hom_inv_id
          inv_hom_id := congrArg (fun η : M₁.pullback X.unop ⟶ M₁.pullback X.unop => η.hom.val.app (op ⊤))
            (φ X.unop).inv_hom_id } ≪≫
        { hom := ((Scheme.Modules.pullbackId X.unop.base).inv.app (M₁.pullback X.unop).obj).val.app (op ⊤)
          inv := ((Scheme.Modules.pullbackId X.unop.base).hom.app (M₁.pullback X.unop).obj).val.app (op ⊤)
          hom_inv_id := congrArg (fun η => η.val.app (op ⊤))
            ((Scheme.Modules.pullbackId X.unop.base).inv_hom_id_app (M₁.pullback X.unop).obj)
          inv_hom_id := congrArg (fun η => η.val.app (op ⊤))
            ((Scheme.Modules.pullbackId X.unop.base).hom_inv_id_app (M₁.pullback X.unop).obj) } ≪≫
        { hom := (M₁.pullbackIso X.unop).inv.app (op (Over.mk (𝟙 X.unop)))
          inv := (M₁.pullbackIso X.unop).hom.app (op (Over.mk (𝟙 X.unop)))
          hom_inv_id := congrArg (fun η => η.app (op (Over.mk (𝟙 X.unop))))
            (M₁.pullbackIso X.unop).inv_hom_id
          inv_hom_id := congrArg (fun η => η.app (op (Over.mk (𝟙 X.unop))))
            (M₁.pullbackIso X.unop).hom_inv_id }
  have hcan : ∀ {S : Scheme.{u}} {A B : S.Modules} (p : A = B)
      (w : B.val.obj (op ⊤)),
      ((eqToHom p).val.app (op ⊤)) (((eqToHom p.symm).val.app (op ⊤)) w) = w := by
    intro S A B p w
    cases p
    rfl
  have hψm : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
      (t : (M₀.pullback y).obj.val.obj (op ⊤)),
      (φ y').hom.hom.val.app (op ⊤)
        ((stackFiniteLocallyFree_trans M₀ f).hom.hom.val.app (op ⊤)
          (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
              (M₀.pullback y)).symm).val.app (op ⊤))
            (f.base.pullbackSections (M₀.pullback y).obj ⊤ t))) =
      (stackFiniteLocallyFree_trans M₁ f).hom.hom.val.app (op ⊤)
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            (M₁.pullback y)).symm).val.app (op ⊤))
          (f.base.pullbackSections (M₁.pullback y).obj ⊤
            ((φ y).hom.hom.val.app (op ⊤) t))) := by
    intro y' y f t
    have h := congrArg (fun η => η.hom.hom.val.app (op ⊤)
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          (M₀.pullback y)).symm).val.app (op ⊤))
        (f.base.pullbackSections (M₀.pullback y).obj ⊤ t))) (hφ f)
    simp only [Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
      Functor.mapIso_hom, FiniteLocallyFreeSheaf.pullback_map_hom] at h
    have h' : (stackFiniteLocallyFree_trans M₁ f).hom.hom.val.app (op ⊤)
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
            (M₁.pullback y)).symm).val.app (op ⊤))
          (((Scheme.Modules.pullback f.base).map (φ y).hom.hom).val.app (op ⊤)
            (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
                (M₀.pullback y))).val.app (op ⊤))
              (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
                  (M₀.pullback y)).symm).val.app (op ⊤))
                (f.base.pullbackSections (M₀.pullback y).obj ⊤ t))))) =
        (φ y').hom.hom.val.app (op ⊤)
          ((stackFiniteLocallyFree_trans M₀ f).hom.hom.val.app (op ⊤)
            (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
                (M₀.pullback y)).symm).val.app (op ⊤))
              (f.base.pullbackSections (M₀.pullback y).obj ⊤ t))) := h
    rw [hcan (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₀.pullback y))
      (f.base.pullbackSections (M₀.pullback y).obj ⊤ t)] at h'
    have hnat : ((Scheme.Modules.pullback f.base).map (φ y).hom.hom).val.app (op ⊤)
        (f.base.pullbackSections (M₀.pullback y).obj ⊤ t) =
        f.base.pullbackSections (M₁.pullback y).obj ⊤
          ((φ y).hom.hom.val.app (op ⊤) t) :=
      Scheme.Hom.pullbackSections_naturality f.base (M₀.pullback y).obj ⊤
        (φ y).hom.hom t
    rw [hnat] at h'
    exact h'.symm
  let hpres : M₀.carrier.val ≅ M₁.carrier.val :=
    PresheafOfModules.isoMk ψm (by
      intro X Y α
      apply ModuleCat.hom_ext
      ext s
      simp only [ConcreteCategory.comp_apply]
      let s1 : (M₀.pullback X.unop).obj.val.obj (op ⊤) :=
        ((Scheme.Modules.pullbackId X.unop.base).hom.app
          (M₀.pullback X.unop).obj).val.app (op ⊤)
          ((M₀.pullbackIso X.unop).hom.app (op (Over.mk (𝟙 X.unop))) s)
      have hX0 : (M₀.pullbackIso X.unop).inv.app (op (Over.mk (𝟙 X.unop)))
          (((Scheme.Modules.pullbackId X.unop.base).inv.app
            (M₀.pullback X.unop).obj).val.app (op ⊤) s1) = s := by
        have hinv1 : ((Scheme.Modules.pullbackId X.unop.base).inv.app
            (M₀.pullback X.unop).obj).val.app (op ⊤) s1 =
            (M₀.pullbackIso X.unop).hom.app (op (Over.mk (𝟙 X.unop))) s := by
          exact congrArg (fun η => η.val.app (op ⊤)
            ((M₀.pullbackIso X.unop).hom.app (op (Over.mk (𝟙 X.unop))) s))
            ((Scheme.Modules.pullbackId X.unop.base).hom_inv_id_app (M₀.pullback X.unop).obj)
        rw [hinv1]
        exact congrArg (fun η => η.app (op (Over.mk (𝟙 X.unop))) s)
          (M₀.pullbackIso X.unop).hom_inv_id
      have h1 := stackFiniteLocallyFree_carrierProjection_naturality M₁ α
        ((φ X.unop).hom.hom.val.app (op ⊤) s1)
      have h0 := stackFiniteLocallyFree_carrierProjection_naturality M₀ α s1
      rw [hX0] at h0
      have happY : ∀ w : (M₀.pullback Y.unop).obj.val.obj (op ⊤),
          ((Scheme.Modules.pullbackId Y.unop.base).hom.app
            (M₀.pullback Y.unop).obj).val.app (op ⊤)
            (((Scheme.Modules.pullbackId Y.unop.base).inv.app
              (M₀.pullback Y.unop).obj).val.app (op ⊤) w) = w := by
        intro w
        exact congrArg (fun η => (η.app (M₀.pullback Y.unop).obj).val.app (op ⊤) w)
          (Scheme.Modules.pullbackId Y.unop.base).inv_hom_id
      have happIso : ∀ u : ((Scheme.Modules.pullback (𝟙 Y.unop.base)).obj
            (M₀.pullback Y.unop).obj).val.obj (op ⊤),
          (M₀.pullbackIso Y.unop).hom.app (op (Over.mk (𝟙 Y.unop)))
            ((M₀.pullbackIso Y.unop).inv.app (op (Over.mk (𝟙 Y.unop))) u) = u := by
        intro u
        exact congrArg (fun η => η.app (op (Over.mk (𝟙 Y.unop))) u)
          (M₀.pullbackIso Y.unop).inv_hom_id
      have hLHS : (ψm Y).hom ((M₀.carrier.val.map α) s) =
          (M₁.pullbackIso Y.unop).inv.app (op (Over.mk (𝟙 Y.unop)))
            (((Scheme.Modules.pullbackId Y.unop.base).inv.app
              (M₁.pullback Y.unop).obj).val.app (op ⊤)
              ((φ Y.unop).hom.hom.val.app (op ⊤)
                ((stackFiniteLocallyFree_trans M₀ α.unop).hom.hom.val.app (op ⊤)
                  (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α.unop.base
                      (M₀.pullback X.unop)).symm).val.app (op ⊤))
                    (α.unop.base.pullbackSections (M₀.pullback X.unop).obj ⊤ s1))))) := by
        have step1 : (M₀.pullbackIso Y.unop).hom.app (op (Over.mk (𝟙 Y.unop)))
            ((M₀.carrier.val.map α) s) =
            ((Scheme.Modules.pullbackId Y.unop.base).inv.app
              (M₀.pullback Y.unop).obj).val.app (op ⊤)
              ((stackFiniteLocallyFree_trans M₀ α.unop).hom.hom.val.app (op ⊤)
                (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α.unop.base
                    (M₀.pullback X.unop)).symm).val.app (op ⊤))
                  (α.unop.base.pullbackSections (M₀.pullback X.unop).obj ⊤ s1))) := by
          rw [← h0]
          exact happIso _
        have step2 : ((Scheme.Modules.pullbackId Y.unop.base).hom.app
            (M₀.pullback Y.unop).obj).val.app (op ⊤)
            ((M₀.pullbackIso Y.unop).hom.app (op (Over.mk (𝟙 Y.unop)))
              ((M₀.carrier.val.map α) s)) =
            (stackFiniteLocallyFree_trans M₀ α.unop).hom.hom.val.app (op ⊤)
              (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α.unop.base
                  (M₀.pullback X.unop)).symm).val.app (op ⊤))
                (α.unop.base.pullbackSections (M₀.pullback X.unop).obj ⊤ s1)) := by
          rw [step1]
          exact happY _
        show (M₁.pullbackIso Y.unop).inv.app (op (Over.mk (𝟙 Y.unop)))
            (((Scheme.Modules.pullbackId Y.unop.base).inv.app
              (M₁.pullback Y.unop).obj).val.app (op ⊤)
              ((φ Y.unop).hom.hom.val.app (op ⊤)
                (((Scheme.Modules.pullbackId Y.unop.base).hom.app
                  (M₀.pullback Y.unop).obj).val.app (op ⊤)
                  ((M₀.pullbackIso Y.unop).hom.app (op (Over.mk (𝟙 Y.unop)))
                    ((M₀.carrier.val.map α) s))))) = _
        rw [step2]
      have hRHS : (M₁.carrier.val.map α) ((ψm X).hom s) =
          (M₁.pullbackIso Y.unop).inv.app (op (Over.mk (𝟙 Y.unop)))
            (((Scheme.Modules.pullbackId Y.unop.base).inv.app
              (M₁.pullback Y.unop).obj).val.app (op ⊤)
              ((stackFiniteLocallyFree_trans M₁ α.unop).hom.hom.val.app (op ⊤)
                (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α.unop.base
                    (M₁.pullback X.unop)).symm).val.app (op ⊤))
                  (α.unop.base.pullbackSections (M₁.pullback X.unop).obj ⊤
                    ((φ X.unop).hom.hom.val.app (op ⊤) s1))))) := by
        show (M₁.carrier.val.map α)
            ((M₁.pullbackIso X.unop).inv.app (op (Over.mk (𝟙 X.unop)))
              (((Scheme.Modules.pullbackId X.unop.base).inv.app
                (M₁.pullback X.unop).obj).val.app (op ⊤)
                ((φ X.unop).hom.hom.val.app (op ⊤) s1))) = _
        exact h1.symm
      exact hLHS.trans ((congrArg (fun w => (M₁.pullbackIso Y.unop).inv.app
          (op (Over.mk (𝟙 Y.unop)))
          (((Scheme.Modules.pullbackId Y.unop.base).inv.app
            (M₁.pullback Y.unop).obj).val.app (op ⊤) w)) (hψm α.unop s1)).trans
        hRHS.symm))
  refine ⟨{ hom := ⟨hpres.hom⟩
            inv := ⟨hpres.inv⟩
            hom_inv_id := SheafOfModules.hom_ext hpres.hom_inv_id
            inv_hom_id := SheafOfModules.hom_ext hpres.inv_hom_id }, ?_⟩
  intro y
  have happIso0 : ∀ u : ((Scheme.Modules.pullback (𝟙 y.base)).obj
        (M₀.pullback y).obj).val.obj (op ⊤),
      (M₀.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))
        ((M₀.pullbackIso y).inv.app (op (Over.mk (𝟙 y))) u) = u :=
    fun u => congrArg (fun η => η.app (op (Over.mk (𝟙 y))) u)
      (M₀.pullbackIso y).inv_hom_id
  have happIso1 : ∀ u : ((Scheme.Modules.pullback (𝟙 y.base)).obj
        (M₁.pullback y).obj).val.obj (op ⊤),
      (M₁.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))
        ((M₁.pullbackIso y).inv.app (op (Over.mk (𝟙 y))) u) = u :=
    fun u => congrArg (fun η => η.app (op (Over.mk (𝟙 y))) u)
      (M₁.pullbackIso y).inv_hom_id
  apply ModuleCat.hom_ext
  ext w
  let w' : ((Scheme.Modules.pullback (𝟙 y.base)).obj
      (M₀.pullback y).obj).val.obj (op ⊤) := w
  simp only [ConcreteCategory.comp_apply]
  show (M₁.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))
      ((M₁.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
        (((Scheme.Modules.pullbackId y.base).inv.app
            (M₁.pullback y).obj).val.app (op ⊤)
          ((φ y).hom.hom.val.app (op ⊤)
            (((Scheme.Modules.pullbackId y.base).hom.app
                (M₀.pullback y).obj).val.app (op ⊤)
              ((M₀.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))
                ((M₀.pullbackIso y).inv.app (op (Over.mk (𝟙 y))) w')))))) = _
  rw [happIso1, happIso0]
  rfl

end HodgeAtoms.Stack
