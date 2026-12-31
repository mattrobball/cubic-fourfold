module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_base_change
public import StacksFrontier.CategoryTheory.Adjunction.Mates
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_square_mate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_topos_cochain_compatibility
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The base-change bijection on maps has the explicit formula given by evaluation
of the original counit on the changed base. -/
theorem bijective_mateEvaluation {C D E J : Type*} [Category* C] [Category* D]
    [Category* E] [Category* J] {F : C ⥤ D} {G : D ⥤ C}
    {L : E ⥤ J} {R : J ⥤ E} {U : C ⥤ E} {P : D ⥤ J}
    (A : F ⊣ G) (B : L ⊣ R) (θ : F ⋙ P ≅ U ⋙ L)
    (h : IsIso (mateEquiv A B θ.inv)) (M : D) (N : E) :
    Function.Bijective (fun t : N ⟶ U.obj (G.obj M) =>
      L.map t ≫ θ.inv.app (G.obj M) ≫ P.map (A.counit.app M)) := by
  let i := asIso ((mateEquiv A B θ.inv).app M)
  let e := (Iso.homCongr (Iso.refl N) i).trans (B.homEquiv N (P.obj M)).symm
  suffices he : (fun t : N ⟶ U.obj (G.obj M) =>
      L.map t ≫ θ.inv.app (G.obj M) ≫ P.map (A.counit.app M)) = e from he.symm ▸ e.bijective
  funext t
  change _ = (B.homEquiv _ _).symm (𝟙 _ ≫ t ≫ (mateEquiv A B θ.inv).app M)
  rw [Category.id_comp, Stacks.CategoryTheory.mateEquiv_app_eq_homEquiv,
    B.homEquiv_naturality_left_symm]
  simp only [Functor.id_obj, Equiv.symm_apply_apply]

/-- For an étale change of base and a representable morphism, maps into the
pulled-back direct image are determined by, and realize, arbitrary evaluation
maps on the fibre product. -/
theorem dmModuleMateEvaluation {X S W : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom X S) (u : StackInGroupoids.Hom W S)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hW : IsDeligneMumford W)
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (M : DifferentialStackModules X) (N : DifferentialStackModules W) :
    let D := twoFibreProductStack f u
    let hD : IsDeligneMumford D := dmStackFibreProduct_isDeligneMumford f u hX hS hW
    let p : StackInGroupoids.Hom D X := TauCeti.Stack.twoFiberProduct.fst.{1,0} f u
    let q : StackInGroupoids.Hom D W := TauCeti.Stack.twoFiberProduct.snd.{1,0} f u
    let θ := dmModuleSquareOfCell f p u q (twoFibreProductComm f u) hS hX hW hD
    let G := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)
    Function.Bijective (fun t : N ⟶ (dmModulePullback u hS hW).obj (G.obj M) =>
      (dmModulePullback q hW hD).map t ≫ θ.inv.app (G.obj M) ≫
        (dmModulePullback p hX hD).map ((dmModulePullbackAdj f hS hX).counit.app M)) := by
  intro D hD p q θ G
  refine bijective_mateEvaluation (dmModulePullbackAdj f hS hX) (dmModulePullbackAdj q hW hD)
    (U := dmModulePullback u hS hW) (P := dmModulePullback p hX hD) θ ?_ M N
  have h := isIso_etaleModuleMate f u hX hS hW hD p q rfl rfl hf hu (twoFibreProductComm f u) HEq.rfl
  rw [etaleSquareMate_eq] at h
  dsimp only [θ, dmModuleSquareOfCell]
  rw [dmModulePullbackComp_eq_etaleModuleCompIso, dmModulePullbackComp_eq_etaleModuleCompIso,
    etaleModuleCompIso_eq, etaleModuleCompIso_eq]
  unfold dmModulePullbackAdj dmModulePullback
  erw [Iso.trans_inv, Iso.trans_inv, Category.assoc]
  exact h

end HodgeAtoms
