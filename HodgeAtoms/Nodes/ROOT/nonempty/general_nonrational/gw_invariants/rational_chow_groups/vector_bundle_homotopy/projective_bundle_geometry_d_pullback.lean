module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree

import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Sites.Big.FullyFaithful
import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.Topology.Sheaves.Stalks
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FinitePresentation
import Mathlib.RingTheory.OrzechProperty
import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.MonoAfterBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_transApp_slice_comparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.etale_module_has_rank.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_test_module_native.projective_bundle_test_etale_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_finite_locally_free_zariski
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_equivalence_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_has_finite_local_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_sheaf_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.center_tangent_determinant_iso.short_exact_dual_of_locally_free
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackProjectiveBundle_testModuleIsoPullbackCompatible.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_presheaf_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.generatingSections_restrict_overMap
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentSiteEquivalenceOfUniv
import StacksFrontier.CategoryTheory.Sites.Modules.SliceRestrictionColimits
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Over
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Cokernels
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposModuleRestriction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposRingImageAdjunction
import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section PullbackHom

variable {Z : StackInGroupoids.{u}}

/-- Cancellation in any category: if `t ≫ t_inv = 𝟙 B` and `m` is an isomorphism, then
`(a ≫ t ≫ inv m) ≫ m ≫ t_inv = a`. -/
private theorem comp_eqToHom_cancel_iso {𝒞 : Type*} [Category 𝒞] {A B C D : 𝒞}
    (a : A ⟶ B) (t : B ⟶ C) (t_inv : C ⟶ B) (m : D ⟶ C) [IsIso m]
    (ht : t ≫ t_inv = 𝟙 B) :
    (a ≫ t ≫ inv m) ≫ m ≫ t_inv = a := by
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, ht, Category.comp_id]

/-- The `bigPresheaf` morphism at a test point `y` induced by a carrier morphism
`φ : M₀.carrier ⟶ M₁.carrier` between Cartesian finite locally free modules. -/
private def stackFiniteLocallyFree_bigPresheafHom {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (φ : M₀.carrier ⟶ M₁.carrier) (y : Z.toSchPseudofunctor.CoGrothendieck) :
    (M₀.pullback y).obj.bigPresheaf ⟶ (M₁.pullback y).obj.bigPresheaf :=
  let E : (PresheafOfModules.pushforward₀
        (Over.post (forget Z.toSchPseudofunctor) (X := y)) _).obj
        (M₀.pullback y).obj.bigPresheaf ⟶
      (PresheafOfModules.pushforward₀
        (Over.post (forget Z.toSchPseudofunctor) (X := y)) _).obj
        (M₁.pullback y).obj.bigPresheaf :=
    (M₀.pullbackIso y).inv ≫
      (PresheafOfModules.pushforward₀ (Over.forget y) _).map φ.val ≫
      (M₁.pullbackIso y).hom
  { app := fun T => E.app (op (Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber T.unop.hom)))
    naturality := fun {X Y} f => by
      apply ModuleCat.hom_ext
      ext s
      simp only [ConcreteCategory.comp_apply]
      let g : Y.unop ⟶ X.unop := f.unop
      let k : Y.unop.left ⟶ X.unop.left := g.left
      have hk : k ≫ X.unop.hom = Y.unop.hom := Over.w g
      have hfib_eq : (Pseudofunctor.CoGrothendieck.domainCartesianLift y.fiber Y.unop.hom).fiber =
          (Z.toSchPseudofunctor.map
            (X.unop.hom.op.toLoc ≫ k.op.toLoc)).toFunctor.obj y.fiber := by
        show (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op Y.unop.hom))).toFunctor.obj
            y.fiber =
          (Z.toSchPseudofunctor.map
            (X.unop.hom.op.toLoc ≫ k.op.toLoc)).toFunctor.obj y.fiber
        rw [← hk]
        exact congrArg (fun m => (Z.toSchPseudofunctor.map m).toFunctor.obj y.fiber)
          (Quiver.Hom.comp_toLoc X.unop.hom.op k.op).symm
      let ℓ : Pseudofunctor.CoGrothendieck.domainCartesianLift y.fiber Y.unop.hom ⟶ Pseudofunctor.CoGrothendieck.domainCartesianLift y.fiber X.unop.hom :=
        ⟨k, eqToHom hfib_eq ≫
          (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc k.op.toLoc).hom.toNatTrans.app
            y.fiber⟩
      have hℓ : ℓ ≫ Pseudofunctor.CoGrothendieck.cartesianLift y.fiber X.unop.hom = Pseudofunctor.CoGrothendieck.cartesianLift y.fiber Y.unop.hom := by
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hk ?_
        have hfib : (ℓ ≫ Pseudofunctor.CoGrothendieck.cartesianLift y.fiber X.unop.hom).fiber = eqToHom hfib_eq := by
          change (eqToHom hfib_eq ≫
                (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc
                  k.op.toLoc).hom.toNatTrans.app y.fiber) ≫
              (Z.toSchPseudofunctor.map k.op.toLoc).toFunctor.map (𝟙 _) ≫
              (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc
                k.op.toLoc).inv.toNatTrans.app y.fiber =
            eqToHom hfib_eq
          have hinv :
              (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc
                  k.op.toLoc).hom.toNatTrans.app y.fiber ≫
                (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc
                  k.op.toLoc).inv.toNatTrans.app y.fiber =
              𝟙 _ := by
            rw [← Cat.Hom₂.comp_app, Iso.hom_inv_id]
            rfl
          have hmapid :
              (Z.toSchPseudofunctor.map k.op.toLoc).toFunctor.map (𝟙 _) ≫
                (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc
                  k.op.toLoc).inv.toNatTrans.app y.fiber =
              (Z.toSchPseudofunctor.mapComp X.unop.hom.op.toLoc
                k.op.toLoc).inv.toNatTrans.app y.fiber :=
            (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
          refine (Category.assoc _ _ _).trans ?_
          refine (congrArg (eqToHom hfib_eq ≫ ·)
            ((congrArg (_ ≫ ·) hmapid).trans hinv)).trans (Category.comp_id _)
        exact hfib.trans (Category.id_comp _).symm
      let ℓO : Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber Y.unop.hom) ⟶ Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber X.unop.hom) :=
        Over.homMk ℓ hℓ
      exact congrArg (fun ψ => ψ.hom s) (E.naturality ℓO.op) }

/-- Extract the scheme-level morphism `M₀.pullback y ⟶ M₁.pullback y` at a test point `y`
from a carrier morphism `φ : M₀.carrier ⟶ M₁.carrier`. -/
def stackFiniteLocallyFree_pullbackHom {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (φ : M₀.carrier ⟶ M₁.carrier) (y : Z.toSchPseudofunctor.CoGrothendieck) :
    M₀.pullback y ⟶ M₁.pullback y :=
  ObjectProperty.homMk (Scheme.Modules.bigOfHom (stackFiniteLocallyFree_bigPresheafHom φ y))

/-- Action of `stackFiniteLocallyFree_pullbackHom φ y` after pulling back to any `T : Over y.base`
agrees with the conjugated carrier morphism on `Pseudofunctor.CoGrothendieck.cartesianLift y.fiber T.hom`. -/
private theorem stackFiniteLocallyFree_pullbackHom_bigApp {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (φ : M₀.carrier ⟶ M₁.carrier) (y : Z.toSchPseudofunctor.CoGrothendieck) (T : Over y.base)
    (s : Γ((Scheme.Modules.pullback T.hom).obj (M₀.pullback y).obj, ⊤)) :
    ((Scheme.Modules.pullback T.hom).map (stackFiniteLocallyFree_pullbackHom φ y).hom).app ⊤ s =
      (M₁.pullbackIso y).hom.app (op (Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber T.hom)))
        (φ.val.app (op (Pseudofunctor.CoGrothendieck.domainCartesianLift y.fiber T.hom))
          ((M₀.pullbackIso y).inv.app (op (Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber T.hom))) s)) := by
  have h := Scheme.bigPresheafFunctor_map_app_apply
    (stackFiniteLocallyFree_pullbackHom φ y).hom T s
  rw [show (stackFiniteLocallyFree_pullbackHom φ y).hom =
      Scheme.Modules.bigOfHom (stackFiniteLocallyFree_bigPresheafHom φ y) from rfl,
    Scheme.Modules.bigPresheafFunctor_map_bigOfHom] at h
  exact h.symm

/-- For ANY arrow `q : z ⟶ y` in `CoGrothendieck`, the action of
`stackFiniteLocallyFree_pullbackHom φ y` pulled back along `q.base` agrees with the conjugated
carrier morphism at `q`. -/
theorem stackFiniteLocallyFree_pullbackHom_arrowApp {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (φ : M₀.carrier ⟶ M₁.carrier) {z y : Z.toSchPseudofunctor.CoGrothendieck} (q : z ⟶ y)
    (s : Γ((Scheme.Modules.pullback q.base).obj (M₀.pullback y).obj, ⊤)) :
    ((Scheme.Modules.pullback q.base).map (stackFiniteLocallyFree_pullbackHom φ y).hom).app ⊤ s =
      (M₁.pullbackIso y).hom.app (op (Over.mk q))
        (φ.val.app (op z) ((M₀.pullbackIso y).inv.app (op (Over.mk q)) s)) := by
  refine (stackFiniteLocallyFree_pullbackHom_bigApp φ y (Over.mk q.base) s).trans ?_
  let E : (PresheafOfModules.pushforward₀
        (Over.post (forget Z.toSchPseudofunctor) (X := y)) _).obj
        (M₀.pullback y).obj.bigPresheaf ⟶
      (PresheafOfModules.pushforward₀
        (Over.post (forget Z.toSchPseudofunctor) (X := y)) _).obj
        (M₁.pullback y).obj.bigPresheaf :=
    (M₀.pullbackIso y).inv ≫
      (PresheafOfModules.pushforward₀ (Over.forget y) _).map φ.val ≫
      (M₁.pullbackIso y).hom
  change E.app (op (Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber (Over.mk q.base).hom))) s =
    E.app (op (Over.mk q)) s
  let m := (Z.toSchPseudofunctor.map (𝟙 z.base).op.toLoc).toFunctor.map q.fiber
  have hm : IsIso m := @IsGroupoid.all_isIso _ _ (Z.isGroupoid z.base) _ _ m
  let t := (Z.toSchPseudofunctor.mapComp q.base.op.toLoc
    (𝟙 z.base).op.toLoc).hom.toNatTrans.app y.fiber
  have he : (Z.toSchPseudofunctor.map
        (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber (Over.mk q.base).hom).base.op.toLoc).toFunctor.obj y.fiber =
      (Z.toSchPseudofunctor.map
        ((𝟙 z.base) ≫ q.base).op.toLoc).toFunctor.obj y.fiber := by
    change (Z.toSchPseudofunctor.map q.base.op.toLoc).toFunctor.obj y.fiber =
      (Z.toSchPseudofunctor.map (𝟙 z.base ≫ q.base).op.toLoc).toFunctor.obj y.fiber
    rw [Category.id_comp]
  let ℓ : Pseudofunctor.CoGrothendieck.domainCartesianLift y.fiber (Over.mk q.base).hom ⟶ z :=
    ⟨𝟙 z.base, ((Pseudofunctor.CoGrothendieck.cartesianLift y.fiber (Over.mk q.base).hom).fiber ≫ eqToHom he) ≫ t ≫ @inv _ _ _ _ m hm⟩
  have hℓ : ℓ ≫ q = Pseudofunctor.CoGrothendieck.cartesianLift y.fiber (Over.mk q.base).hom := by
    apply Pseudofunctor.CoGrothendieck.Hom.ext _ _ (Category.id_comp _)
    have hci : (Z.toSchPseudofunctor.mapComp q.base.op.toLoc
          (𝟙 z.base).op.toLoc).hom.toNatTrans.app y.fiber ≫
        (Z.toSchPseudofunctor.mapComp q.base.op.toLoc
          (𝟙 z.base).op.toLoc).inv.toNatTrans.app y.fiber = 𝟙 _ :=
      congrArg (fun η => η.toNatTrans.app y.fiber)
        (Z.toSchPseudofunctor.mapComp q.base.op.toLoc (𝟙 z.base).op.toLoc).hom_inv_id
    exact @comp_eqToHom_cancel_iso _ _ _ _ _ _
      ((Pseudofunctor.CoGrothendieck.cartesianLift y.fiber (Over.mk q.base).hom).fiber ≫ eqToHom he)
      ((Z.toSchPseudofunctor.mapComp q.base.op.toLoc (𝟙 z.base).op.toLoc).hom.toNatTrans.app y.fiber)
      ((Z.toSchPseudofunctor.mapComp q.base.op.toLoc (𝟙 z.base).op.toLoc).inv.toNatTrans.app y.fiber)
      m hm hci
  let ℓO : Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber (Over.mk q.base).hom) ⟶ Over.mk q := Over.homMk ℓ hℓ
  have hpost : (Over.post (forget Z.toSchPseudofunctor) (X := y)).map ℓO =
      𝟙 (Over.mk q.base) := by
    ext
    rfl
  have hnat := congrArg (fun ψ => ψ.hom s) (E.naturality ℓO.op)
  have hmap0 : (PresheafOfModules.pushforward₀Obj
        (Over.post (forget Z.toSchPseudofunctor) (X := y))
        (Scheme.bigRingCatSheaf y.base).obj
        (M₀.pullback y).obj.bigPresheaf).map ℓO.op s = s :=
    (congrArg (fun ψ => ψ.hom s)
      (PresheafOfModules.pushforward₀Obj_map
        (Over.post (forget Z.toSchPseudofunctor) (X := y)) _
        (M₀.pullback y).obj.bigPresheaf ℓO.op)).trans
      (((M₀.pullback y).obj.bigPresheaf.congr_map_apply
        (congrArg Quiver.Hom.op hpost) s).trans
        (congrArg (fun ψ => ψ.hom s)
          ((M₀.pullback y).obj.bigPresheaf.map_id (op (Over.mk q.base)))))
  have hmap1 : (PresheafOfModules.pushforward₀Obj
        (Over.post (forget Z.toSchPseudofunctor) (X := y))
        (Scheme.bigRingCatSheaf y.base).obj
        (M₁.pullback y).obj.bigPresheaf).map ℓO.op (E.app (op (Over.mk q)) s) =
      E.app (op (Over.mk q)) s :=
    (congrArg (fun ψ => ψ.hom (E.app (op (Over.mk q)) s))
      (PresheafOfModules.pushforward₀Obj_map
        (Over.post (forget Z.toSchPseudofunctor) (X := y)) _
        (M₁.pullback y).obj.bigPresheaf ℓO.op)).trans
      (((M₁.pullback y).obj.bigPresheaf.congr_map_apply
        (congrArg Quiver.Hom.op hpost) (E.app (op (Over.mk q)) s)).trans
        (congrArg (fun ψ => ψ.hom (E.app (op (Over.mk q)) s))
          ((M₁.pullback y).obj.bigPresheaf.map_id (op (Over.mk q.base)))))
  exact (congrArg (fun x => E.app (op (Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber (Over.mk q.base).hom))) x)
    hmap0.symm).trans (hnat.trans hmap1)

theorem stackFiniteLocallyFree_pullbackHom_id (M : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackHom (𝟙 M.carrier) y = 𝟙 (M.pullback y) := by
  apply ObjectProperty.hom_ext
  apply Functor.Faithful.map_injective (F := Scheme.bigPresheafFunctor y.base)
  rw [ObjectProperty.FullSubcategory.id_hom,
    show (stackFiniteLocallyFree_pullbackHom (𝟙 M.carrier) y).hom =
      Scheme.Modules.bigOfHom (stackFiniteLocallyFree_bigPresheafHom (𝟙 M.carrier) y) from rfl,
    Scheme.Modules.bigPresheafFunctor_map_bigOfHom, (Scheme.bigPresheafFunctor y.base).map_id]
  apply PresheafOfModules.hom_ext
  intro T
  apply ModuleCat.hom_ext
  ext s
  change (M.pullbackIso y).hom.app (op (Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber T.unop.hom)))
      ((M.pullbackIso y).inv.app (op (Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber T.unop.hom))) s) = s
  exact congrArg (fun φ => φ.hom s)
    (congrArg (fun φ => φ.app (op (Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber T.unop.hom))))
      (M.pullbackIso y).inv_hom_id)

theorem stackFiniteLocallyFree_pullbackHom_comp {M₀ M₁ M₂ : StackFiniteLocallyFreeModule Z}
    (φ : M₀.carrier ⟶ M₁.carrier) (ψ : M₁.carrier ⟶ M₂.carrier)
    (y : Z.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackHom (φ ≫ ψ) y =
      stackFiniteLocallyFree_pullbackHom φ y ≫ stackFiniteLocallyFree_pullbackHom ψ y := by
  apply ObjectProperty.hom_ext
  apply Functor.Faithful.map_injective (F := Scheme.bigPresheafFunctor y.base)
  have hcomp : (stackFiniteLocallyFree_pullbackHom φ y ≫
      stackFiniteLocallyFree_pullbackHom ψ y).hom =
      (stackFiniteLocallyFree_pullbackHom φ y).hom ≫
        (stackFiniteLocallyFree_pullbackHom ψ y).hom := rfl
  rw [hcomp, (Scheme.bigPresheafFunctor y.base).map_comp]
  have h01 : (Scheme.bigPresheafFunctor y.base).map (stackFiniteLocallyFree_pullbackHom φ y).hom =
      stackFiniteLocallyFree_bigPresheafHom φ y :=
    Scheme.Modules.bigPresheafFunctor_map_bigOfHom _
  have h12 : (Scheme.bigPresheafFunctor y.base).map (stackFiniteLocallyFree_pullbackHom ψ y).hom =
      stackFiniteLocallyFree_bigPresheafHom ψ y :=
    Scheme.Modules.bigPresheafFunctor_map_bigOfHom _
  have h02 : (Scheme.bigPresheafFunctor y.base).map
      (stackFiniteLocallyFree_pullbackHom (φ ≫ ψ) y).hom =
      stackFiniteLocallyFree_bigPresheafHom (φ ≫ ψ) y :=
    Scheme.Modules.bigPresheafFunctor_map_bigOfHom _
  rw [h01, h12, h02]
  apply PresheafOfModules.hom_ext
  intro T
  apply ModuleCat.hom_ext
  ext s
  let z := Pseudofunctor.CoGrothendieck.domainCartesianLift y.fiber T.unop.hom
  let q := Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift y.fiber T.unop.hom)
  let s0 := ((M₀.pullbackIso y).inv.app (op q)).hom s
  let s1 := (φ.val.app (op z)).hom s0
  have hcancel : ((M₁.pullbackIso y).inv.app (op q)).hom
      (((M₁.pullbackIso y).hom.app (op q)).hom s1) = s1 :=
    congrArg (fun η => η.hom s1) (congrArg (fun η => η.app (op q)) (M₁.pullbackIso y).hom_inv_id)
  change ((M₂.pullbackIso y).hom.app (op q)).hom ((ψ.val.app (op z)).hom s1) =
    ((M₂.pullbackIso y).hom.app (op q)).hom ((ψ.val.app (op z)).hom
      (((M₁.pullbackIso y).inv.app (op q)).hom (((M₁.pullbackIso y).hom.app (op q)).hom s1)))
  rw [hcancel]

theorem stackFiniteLocallyFree_pullbackHom_zero {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (y : Z.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackHom (0 : M₀.carrier ⟶ M₁.carrier) y = 0 := by
  apply ObjectProperty.hom_ext
  apply Functor.Faithful.map_injective (F := Scheme.bigPresheafFunctor y.base)
  rw [show (0 : M₀.pullback y ⟶ M₁.pullback y).hom = 0 from rfl,
    show (stackFiniteLocallyFree_pullbackHom (0 : M₀.carrier ⟶ M₁.carrier) y).hom =
      Scheme.Modules.bigOfHom (stackFiniteLocallyFree_bigPresheafHom 0 y) from rfl,
    Scheme.Modules.bigPresheafFunctor_map_bigOfHom, Functor.map_zero]
  apply PresheafOfModules.hom_ext
  intro T
  apply ModuleCat.hom_ext
  ext s
  change (M₁.pullbackIso y).hom.app _ (0 : M₁.carrier.val.obj _) = 0
  exact map_zero _

/-- Pointwise extraction of a carrier morphism is natural with respect to
`stackFiniteLocallyFree_trans`. -/
theorem stackFiniteLocallyFree_pullbackHom_trans {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (φ : M₀.carrier ⟶ M₁.carrier)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    (FiniteLocallyFreeSheaf.pullback f.base).map (stackFiniteLocallyFree_pullbackHom φ y) ≫
        (stackFiniteLocallyFree_trans M₁ f).hom =
      (stackFiniteLocallyFree_trans M₀ f).hom ≫ stackFiniteLocallyFree_pullbackHom φ y' := by
  apply (Scheme.Modules.isFiniteLocallyFree y'.base).ι.map_injective
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Vop
  apply ModuleCat.hom_ext
  ext s
  let V : y'.base.Opens := Vop.unop
  let y'_V : Z.toSchPseudofunctor.CoGrothendieck :=
    ⟨V.toScheme, (Z.toSchPseudofunctor.map (Quiver.Hom.toLoc (op V.ι))).toFunctor.obj y'.fiber⟩
  let j_V : y'_V ⟶ y' := ⟨V.ι, 𝟙 _⟩
  let x0 : Γ((Scheme.Modules.pullback f.base).obj (M₀.pullback y).obj, V) :=
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₀.pullback y))).val.app (op V) s
  let x1 : Γ((Scheme.Modules.pullback f.base).obj (M₁.pullback y).obj, V) :=
    ((Scheme.Modules.pullback f.base).map (stackFiniteLocallyFree_pullbackHom φ y).hom).app V x0
  have htrans_app : ∀ {a b : Z.toSchPseudofunctor.CoGrothendieck}
      (M : StackFiniteLocallyFreeModule Z) (g : a ⟶ b) (W : a.base.Opens)
      (x : Γ((Scheme.Modules.pullback g.base).obj (M.pullback b).obj, W)),
      ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (M.pullback b)).symm ≫
          (stackFiniteLocallyFree_trans M g).hom.hom).app W x) =
        (stackFiniteLocallyFree_transApp M g W).hom x := by
    intro a b M g W x
    have hmor : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (M.pullback b)).symm ≫
          (stackFiniteLocallyFree_trans M g).hom.hom =
        ⟨(PresheafOfModules.isoMk (fun W' => stackFiniteLocallyFree_transApp M g W'.unop)
          (fun {_ _} h => stackFiniteLocallyFree_trans_naturality M g h)).hom⟩ := by
      change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (M.pullback b)).symm ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (M.pullback b)) ≫ _ = _
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    exact congrArg (fun ψ => ψ.app W x) hmor
  have hcancel : ∀ {S : Scheme.{u}} {F G : S.Modules} (h : F = G) (W : S.Opens) (t : Γ(F, W)),
      (eqToHom h.symm).app W ((eqToHom h).app W t) = t := by
    intro S F G h W t
    exact congrArg (fun ψ => ψ.app W t) (eqToIso h).hom_inv_id
  have hu0 : (stackFiniteLocallyFree_trans M₀ f).hom.hom.val.app (op V) s =
      (stackFiniteLocallyFree_transApp M₀ f V).hom x0 := by
    have h := htrans_app M₀ f V x0
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    rw [show (eqToHom
          (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₀.pullback y)).symm).app V x0 = s from
      hcancel (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₀.pullback y)) V s] at h
    exact h
  have ht1 : (((FiniteLocallyFreeSheaf.pullback f.base).map
        (stackFiniteLocallyFree_pullbackHom φ y)).hom.val.app (op V) s) =
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (M₁.pullback y)).symm).app V x1 := by
    rw [FiniteLocallyFreeSheaf.pullback_map_hom]
    rfl
  have hu1 : (stackFiniteLocallyFree_trans M₁ f).hom.hom.val.app (op V)
        (((FiniteLocallyFreeSheaf.pullback f.base).map
          (stackFiniteLocallyFree_pullbackHom φ y)).hom.val.app (op V) s) =
      (stackFiniteLocallyFree_transApp M₁ f V).hom x1 := by
    rw [ht1]
    have h := htrans_app M₁ f V x1
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  have htransβ : ∀ (M : StackFiniteLocallyFreeModule Z)
      (t : Γ((Scheme.Modules.pullback f.base).obj (M.pullback y).obj, V)),
      V.ι.pullbackSectionsLE (M.pullback y').obj V ⊤ (by simp)
          ((stackFiniteLocallyFree_transApp M f V).hom t) =
        (M.pullbackIso y').hom.app (op (Over.mk j_V))
          ((M.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))
            (Scheme.Modules.bigSectionsRestrictLE (M.pullback y).obj V.ι rfl V ⊤
              (by simp) t)) := by
    intro M t
    let β := V.ι.pullbackSectionsLE (M.pullback y').obj V ⊤ (by simp)
    have hβ : Function.Bijective β :=
      Scheme.Modules.bijective_pullbackSectionsLE_ι (M.pullback y').obj V ⊤ rfl
    change β ((Equiv.ofBijective β hβ).symm _) = _
    exact (Equiv.ofBijective β hβ).apply_symm_apply _
  have hα : Scheme.Modules.bigSectionsRestrictLE (M₁.pullback y).obj V.ι rfl V ⊤ (by simp) x1 =
      ((Scheme.Modules.pullback (V.ι ≫ f.base)).map
          (stackFiniteLocallyFree_pullbackHom φ y).hom).app ⊤
        (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤ (by simp) x0) := by
    have hnatPSL := Scheme.Hom.pullbackSectionsLE_naturality V.ι
      ((Scheme.Modules.pullback f.base).obj (M₀.pullback y).obj) V ⊤ (by simp)
      (((Scheme.Modules.pullback f.base).map (stackFiniteLocallyFree_pullbackHom φ y).hom)) x0
    have hnatPC := congrArg (fun ψ => ψ.app ⊤
        (V.ι.pullbackSectionsLE ((Scheme.Modules.pullback f.base).obj (M₀.pullback y).obj)
          V ⊤ (by simp) x0))
      ((Scheme.Modules.pullbackComp V.ι f.base).hom.naturality
        (stackFiniteLocallyFree_pullbackHom φ y).hom)
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hnatPC
    rw [Scheme.Modules.bigSectionsRestrictLE_apply, Scheme.Modules.bigSectionsRestrictLE_apply]
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
      Category.comp_id]
    rw [← hnatPSL]
    exact hnatPC
  have hβφ : ∀ u : Γ((M₀.pullback y').obj, V),
      V.ι.pullbackSectionsLE (M₁.pullback y').obj V ⊤ (by simp)
          ((stackFiniteLocallyFree_pullbackHom φ y').hom.val.app (op V) u) =
        (M₁.pullbackIso y').hom.app (op (Over.mk j_V))
          (φ.val.app (op y'_V) ((M₀.pullbackIso y').inv.app (op (Over.mk j_V))
            (V.ι.pullbackSectionsLE (M₀.pullback y').obj V ⊤ (by simp) u))) := by
    intro u
    have h1 := Scheme.Modules.bigPresheafOpensAddEquiv_naturality
      (stackFiniteLocallyFree_pullbackHom φ y').hom V u
    have h2 := stackFiniteLocallyFree_pullbackHom_arrowApp φ j_V
      ((M₀.pullback y').obj.bigPresheafOpensAddEquiv V u)
    rw [Scheme.Modules.bigPresheafOpensAddEquiv_apply,
      Scheme.Modules.bigPresheafOpensAddEquiv_apply] at h1
    rw [Scheme.Modules.bigPresheafOpensAddEquiv_apply] at h2
    exact h1.symm.trans h2
  have hβ1 : Function.Bijective
      (V.ι.pullbackSectionsLE (M₁.pullback y').obj V ⊤ (by simp)) :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι (M₁.pullback y').obj V ⊤ rfl
  apply hβ1.1
  change V.ι.pullbackSectionsLE (M₁.pullback y').obj V ⊤ (by simp)
      ((stackFiniteLocallyFree_trans M₁ f).hom.hom.val.app (op V)
        (((FiniteLocallyFreeSheaf.pullback f.base).map
          (stackFiniteLocallyFree_pullbackHom φ y)).hom.val.app (op V) s)) =
    V.ι.pullbackSectionsLE (M₁.pullback y').obj V ⊤ (by simp)
      ((stackFiniteLocallyFree_pullbackHom φ y').hom.val.app (op V)
        ((stackFiniteLocallyFree_trans M₀ f).hom.hom.val.app (op V) s))
  rw [hu1, htransβ M₁ x1, hα]
  have harr := stackFiniteLocallyFree_pullbackHom_arrowApp φ (j_V ≫ f)
    (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤ (by simp) x0)
  change (M₁.pullbackIso y').hom.app (op (Over.mk j_V))
      ((M₁.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))
        (((Scheme.Modules.pullback (j_V ≫ f).base).map
          (stackFiniteLocallyFree_pullbackHom φ y).hom).app ⊤
          (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤ (by simp) x0))) = _
  rw [harr, hu0]
  refine Eq.trans ?_ (hβφ ((stackFiniteLocallyFree_transApp M₀ f V).hom x0)).symm
  rw [htransβ M₀ x0]
  have hcancel1 : ((M₁.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))).hom
      (((M₁.pullbackIso y).hom.app (op (Over.mk (j_V ≫ f)))).hom
        ((φ.val.app (op y'_V)).hom (((M₀.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))).hom
          (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤ (by simp) x0)))) =
      (φ.val.app (op y'_V)).hom (((M₀.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))).hom
        (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤ (by simp) x0)) :=
    congrArg (fun η => η.hom
      ((φ.val.app (op y'_V)).hom (((M₀.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))).hom
        (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤ (by simp) x0))))
      (congrArg (fun η => η.app (op (Over.mk (j_V ≫ f)))) (M₁.pullbackIso y).hom_inv_id)
  have hcancel0 : ((M₀.pullbackIso y').inv.app (op (Over.mk j_V))).hom
      (((M₀.pullbackIso y').hom.app (op (Over.mk j_V))).hom
        (((M₀.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))).hom
          (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤ (by simp) x0))) =
      ((M₀.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))).hom
        (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤ (by simp) x0) :=
    congrArg (fun η => η.hom
      (((M₀.pullbackIso y).inv.app (op (Over.mk (j_V ≫ f)))).hom
        (Scheme.Modules.bigSectionsRestrictLE (M₀.pullback y).obj V.ι rfl V ⊤ (by simp) x0)))
      (congrArg (fun η => η.app (op (Over.mk j_V))) (M₀.pullbackIso y').hom_inv_id)
  exact congrArg (fun a => ((M₁.pullbackIso y').hom.app (op (Over.mk j_V))).hom a)
    (hcancel1.trans (congrArg (fun b => (φ.val.app (op y'_V)).hom b) hcancel0.symm))

/-- Pointwise extraction commutes with `stackFiniteLocallyFree_pullbackMap`. -/
theorem stackFiniteLocallyFree_pullbackHom_pullbackMap {W : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom W Z) {M₀ M₁ : StackFiniteLocallyFreeModule Z}
    (φ : M₀.carrier ⟶ M₁.carrier) (w : W.toSchPseudofunctor.CoGrothendieck) :
    stackFiniteLocallyFree_pullbackHom (stackFiniteLocallyFree_pullbackMap p φ) w =
      stackFiniteLocallyFree_pullbackHom φ ((Pseudofunctor.CoGrothendieck.map p).obj w) := by
  apply ObjectProperty.hom_ext
  apply Functor.Faithful.map_injective (F := Scheme.bigPresheafFunctor w.base)
  apply PresheafOfModules.hom_ext
  intro T
  apply ModuleCat.hom_ext
  ext s
  have hL := stackFiniteLocallyFree_pullbackHom_bigApp (stackFiniteLocallyFree_pullbackMap p φ)
    w T.unop s
  let q := (Pseudofunctor.CoGrothendieck.map p).map (Pseudofunctor.CoGrothendieck.cartesianLift w.fiber T.unop.hom)
  have hR := stackFiniteLocallyFree_pullbackHom_arrowApp φ q s
  have hmapL : ((Scheme.bigPresheafFunctor w.base).map
      (stackFiniteLocallyFree_pullbackHom (stackFiniteLocallyFree_pullbackMap p φ) w).hom).app T s =
      ((Scheme.Modules.pullback T.unop.hom).map
        (stackFiniteLocallyFree_pullbackHom (stackFiniteLocallyFree_pullbackMap p φ) w).hom).app ⊤ s :=
    Scheme.bigPresheafFunctor_map_app_apply _ T.unop s
  have hmapR : ((Scheme.bigPresheafFunctor w.base).map
      (stackFiniteLocallyFree_pullbackHom φ ((Pseudofunctor.CoGrothendieck.map p).obj w)).hom).app T s =
      ((Scheme.Modules.pullback q.base).map
        (stackFiniteLocallyFree_pullbackHom φ ((Pseudofunctor.CoGrothendieck.map p).obj w)).hom).app ⊤ s :=
    Scheme.bigPresheafFunctor_map_app_apply _ T.unop s
  have hval : ((stackFiniteLocallyFree_pullbackMap p φ).val.app (op (Pseudofunctor.CoGrothendieck.domainCartesianLift w.fiber T.unop.hom))) =
      φ.val.app (op ((Pseudofunctor.CoGrothendieck.map p).obj (Pseudofunctor.CoGrothendieck.domainCartesianLift w.fiber T.unop.hom))) :=
    congrArg (fun η => η.app (op (Pseudofunctor.CoGrothendieck.domainCartesianLift w.fiber T.unop.hom)))
      (stackFiniteLocallyFree_pullbackMap_val p φ)
  have hmid :
      (((stackFiniteLocallyFree_pullback p M₁).pullbackIso w).hom.app
          (op (Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift w.fiber T.unop.hom))))
        (((stackFiniteLocallyFree_pullbackMap p φ).val.app (op (Pseudofunctor.CoGrothendieck.domainCartesianLift w.fiber T.unop.hom)))
          ((((stackFiniteLocallyFree_pullback p M₀).pullbackIso w).inv.app
            (op (Over.mk (Pseudofunctor.CoGrothendieck.cartesianLift w.fiber T.unop.hom)))) s)) =
      ((M₁.pullbackIso ((Pseudofunctor.CoGrothendieck.map p).obj w)).hom.app (op (Over.mk q)))
        ((φ.val.app (op ((Pseudofunctor.CoGrothendieck.map p).obj (Pseudofunctor.CoGrothendieck.domainCartesianLift w.fiber T.unop.hom))))
          (((M₀.pullbackIso ((Pseudofunctor.CoGrothendieck.map p).obj w)).inv.app
            (op (Over.mk q))) s)) := by
    rw [hval]
    rfl
  exact (hmapL.trans (hL.trans (hmid.trans hR.symm))).trans hmapR.symm

/-- Pointwise extraction of the tautological inclusion recovers `tautologicalInclAtPoint`. -/
theorem stackFiniteLocallyFree_pullbackHom_tautInclusion {S : Scheme.{u}}
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
      (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    (stackFiniteLocallyFree_pullbackHom
      (stackTautologicalLineSubbundle Y hY F hF).inclusion y).hom =
      tautologicalInclAtPoint Y hY F hF y := by
  let F_et := stackFiniteLocallyFree_toEtale F
  let hF_et := stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF
  let P := stackProjectiveBundleStack Y hY F_et hF_et
  let p := stackProjectiveBundleProj Y hY F_et hF_et
  let taut := stackTautologicalLineSubbundle Y hY F hF
  let x := stackProjTestPoint Y hY F_et hF_et y
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro Vop
  apply ModuleCat.hom_ext
  ext s
  let V : y.base.Opens := Vop.unop
  let y_V : P.X.toSchPseudofunctor.CoGrothendieck := Pseudofunctor.CoGrothendieck.domainCartesianLift y.fiber (Over.mk V.ι).hom
  let j_V : y_V ⟶ y := Pseudofunctor.CoGrothendieck.cartesianLift y.fiber (Over.mk V.ι).hom
  have hβ1 : Function.Bijective (V.ι.pullbackSectionsLE (F.pullback x).obj V ⊤ (by simp)) :=
    Scheme.Modules.bijective_pullbackSectionsLE_ι (F.pullback x).obj V ⊤ rfl
  apply hβ1.1
  have h1 := Scheme.Hom.pullbackSectionsLE_naturality V.ι (taut.line.pullback y).obj V ⊤
    (by simp) (stackFiniteLocallyFree_pullbackHom taut.inclusion y).hom s
  have h2 := stackFiniteLocallyFree_pullbackHom_arrowApp taut.inclusion j_V
    (V.ι.pullbackSectionsLE (taut.line.pullback y).obj V ⊤ (by simp) s)
  refine (h1.symm.trans h2).trans ?_
  let aY := (Pseudofunctor.CoGrothendieck.map p.left).map j_V
  let xV := stackProjTestPoint Y hY F_et hF_et y_V
  have hbc := tautologicalInclAtPoint_baseChange Y hY F hF j_V
  have hbc_app : ((tautologicalInclAtPoint Y hY F hF y_V).val.app (op ⊤)).hom
      (((tautologicalLineTrans Y hY F_et hF_et j_V).hom.hom.val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
            (tautologicalLineObj Y hY F_et hF_et y)).symm).val.app (op ⊤)).hom
          (V.ι.pullbackSectionsLE (taut.line.pullback y).obj V ⊤ (by simp) s))) =
      ((stackFiniteLocallyFree_trans F aY).hom.hom.val.app (op ⊤)).hom
        (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
            (F.pullback x)).symm).val.app (op ⊤)).hom
          ((((Scheme.Modules.pullback j_V.base).map
            (tautologicalInclAtPoint Y hY F hF y)).val.app (op ⊤)).hom
            (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
                (tautologicalLineObj Y hY F_et hF_et y))).val.app (op ⊤)).hom
              (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
                  (tautologicalLineObj Y hY F_et hF_et y)).symm).val.app (op ⊤)).hom
                (V.ι.pullbackSectionsLE (taut.line.pullback y).obj V ⊤ (by simp) s))))) :=
    congrArg (fun η => (η.val.app (op ⊤)).hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
          (tautologicalLineObj Y hY F_et hF_et y)).symm).val.app (op ⊤)).hom
        (V.ι.pullbackSectionsLE (taut.line.pullback y).obj V ⊤ (by simp) s))) hbc
  have hcancelL : ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
        (tautologicalLineObj Y hY F_et hF_et y))).val.app (op ⊤)).hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
          (tautologicalLineObj Y hY F_et hF_et y)).symm).val.app (op ⊤)).hom
        (V.ι.pullbackSectionsLE (taut.line.pullback y).obj V ⊤ (by simp) s)) =
      V.ι.pullbackSectionsLE (taut.line.pullback y).obj V ⊤ (by simp) s :=
    congrArg (fun η : (Scheme.Modules.pullback j_V.base).obj
          (tautologicalLineObj Y hY F_et hF_et y).obj ⟶
        (Scheme.Modules.pullback j_V.base).obj (tautologicalLineObj Y hY F_et hF_et y).obj =>
      (η.val.app (op ⊤)).hom (V.ι.pullbackSectionsLE (taut.line.pullback y).obj V ⊤ (by simp) s))
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
        (tautologicalLineObj Y hY F_et hF_et y))).inv_hom_id
  rw [hcancelL] at hbc_app
  have hnatPSL : (((Scheme.Modules.pullback j_V.base).map
      (tautologicalInclAtPoint Y hY F hF y)).val.app (op ⊤)).hom
      (V.ι.pullbackSectionsLE (taut.line.pullback y).obj V ⊤ (by simp) s) =
    V.ι.pullbackSectionsLE (F.pullback x).obj V ⊤ (by simp)
      (((tautologicalInclAtPoint Y hY F hF y).val.app (op V)).hom s) :=
    Scheme.Hom.pullbackSectionsLE_naturality V.ι
      (taut.line.pullback y).obj V ⊤ (by simp) (tautologicalInclAtPoint Y hY F hF y) s
  rw [hnatPSL] at hbc_app
  have htrans_top := stackFiniteLocallyFree_transApp_top_slice F aY
  have htrans_el : ((stackFiniteLocallyFree_trans F aY).hom.hom.val.app (op ⊤)).hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
          (F.pullback x)).symm).val.app (op ⊤)).hom
        (V.ι.pullbackSectionsLE (F.pullback x).obj V ⊤ (by simp)
          (((tautologicalInclAtPoint Y hY F hF y).val.app (op V)).hom s))) =
      (((Scheme.Modules.pullbackId xV.base).hom.app (F.pullback xV).obj).val.app (op ⊤)).hom
        (((F.pullbackIso xV).hom.app (op (Over.mk (𝟙 xV)))).hom
          (((F.pullbackIso x).inv.app (op (Over.mk aY))).hom
            (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj aY.base
                (F.pullback x))).val.app (op ⊤)).hom
              (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
                  (F.pullback x)).symm).val.app (op ⊤)).hom
                (V.ι.pullbackSectionsLE (F.pullback x).obj V ⊤ (by simp)
                  (((tautologicalInclAtPoint Y hY F hF y).val.app (op V)).hom s)))))) :=
    congrArg (fun η => η.hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
          (F.pullback x)).symm).val.app (op ⊤)).hom
        (V.ι.pullbackSectionsLE (F.pullback x).obj V ⊤ (by simp)
          (((tautologicalInclAtPoint Y hY F hF y).val.app (op V)).hom s)))) htrans_top
  have hcancelF : ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj aY.base
        (F.pullback x))).val.app (op ⊤)).hom
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
          (F.pullback x)).symm).val.app (op ⊤)).hom
        (V.ι.pullbackSectionsLE (F.pullback x).obj V ⊤ (by simp)
          (((tautologicalInclAtPoint Y hY F hF y).val.app (op V)).hom s))) =
      V.ι.pullbackSectionsLE (F.pullback x).obj V ⊤ (by simp)
        (((tautologicalInclAtPoint Y hY F hF y).val.app (op V)).hom s) :=
    congrArg (fun η : (Scheme.Modules.pullback aY.base).obj (F.pullback x).obj ⟶
        (Scheme.Modules.pullback aY.base).obj (F.pullback x).obj =>
      (η.val.app (op ⊤)).hom (V.ι.pullbackSectionsLE (F.pullback x).obj V ⊤ (by simp)
        (((tautologicalInclAtPoint Y hY F hF y).val.app (op V)).hom s)))
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj aY.base (F.pullback x))).inv_hom_id
  rw [hcancelF] at htrans_el
  change ((F.pullbackIso x).hom.app (op (Over.mk aY))).hom
      (((F.pullbackIso xV).inv.app (op (Over.mk (𝟙 xV)))).hom
        ((((Scheme.Modules.pullbackId xV.base).inv.app (F.pullback xV).obj).val.app (op ⊤)).hom
          (((tautologicalInclAtPoint Y hY F hF y_V).val.app (op ⊤)).hom
            (((tautologicalLineTrans Y hY F_et hF_et j_V).hom.hom.val.app (op ⊤)).hom
              (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj j_V.base
                  (tautologicalLineObj Y hY F_et hF_et y)).symm).val.app (op ⊤)).hom
                (V.ι.pullbackSectionsLE (taut.line.pullback y).obj V ⊤ (by simp) s)))))) =
    V.ι.pullbackSectionsLE (F.pullback x).obj V ⊤ (by simp)
      (((tautologicalInclAtPoint Y hY F hF y).val.app (op V)).hom s)
  rw [hbc_app, htrans_el]
  let z2 := V.ι.pullbackSectionsLE (F.pullback x).obj V ⊤ (by simp)
    (((tautologicalInclAtPoint Y hY F hF y).val.app (op V)).hom s)
  let z1 := ((F.pullbackIso x).inv.app (op (Over.mk aY))).hom z2
  let z0 := ((F.pullbackIso xV).hom.app (op (Over.mk (𝟙 xV)))).hom z1
  have hcancelId : (((Scheme.Modules.pullbackId xV.base).inv.app (F.pullback xV).obj).val.app (op ⊤)).hom
      ((((Scheme.Modules.pullbackId xV.base).hom.app (F.pullback xV).obj).val.app (op ⊤)).hom z0) = z0 :=
    congrArg (fun η : (Scheme.Modules.pullback (𝟙 xV.base)).obj (F.pullback xV).obj ⟶
        (Scheme.Modules.pullback (𝟙 xV.base)).obj (F.pullback xV).obj => (η.val.app (op ⊤)).hom z0)
      ((Scheme.Modules.pullbackId xV.base).hom_inv_id_app (F.pullback xV).obj)
  change ((F.pullbackIso x).hom.app (op (Over.mk aY))).hom
      (((F.pullbackIso xV).inv.app (op (Over.mk (𝟙 xV)))).hom
        ((((Scheme.Modules.pullbackId xV.base).inv.app (F.pullback xV).obj).val.app (op ⊤)).hom
          ((((Scheme.Modules.pullbackId xV.base).hom.app (F.pullback xV).obj).val.app (op ⊤)).hom z0))) = z2
  rw [hcancelId]
  have h1 : ((F.pullbackIso xV).inv.app (op (Over.mk (𝟙 xV)))).hom z0 = z1 :=
    congrArg (fun η : _ ⟶ _ => (η.app (op (Over.mk (𝟙 xV)))).hom z1) (F.pullbackIso xV).hom_inv_id
  have h2 : ((F.pullbackIso x).hom.app (op (Over.mk aY))).hom z1 = z2 :=
    congrArg (fun η : _ ⟶ _ => (η.app (op (Over.mk aY))).hom z2) (F.pullbackIso x).inv_hom_id
  exact (congrArg (((F.pullbackIso x).hom.app (op (Over.mk aY))).hom) h1).trans h2

end PullbackHom


end HodgeAtoms.Stack
