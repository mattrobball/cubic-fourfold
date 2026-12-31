module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.ringed_square_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.module_pullback_square.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# The base-change map of a strictly commuting square of stacks, in adjoint form
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

local notation "Φ(" f ", " hX ", " hY ")" => inducedEtaleRingedToposMorphism f hX hY
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

/-- If the mate of a square of left adjoints is invertible at an object, then maps to the value of
the right adjoint correspond to maps on the other side of the square, through the counit. -/
theorem bijective_transpose_of_isIso_mate {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] {G : A ⥤ C} {H : B ⥤ D} {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D}
    {R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (α : TwoSquare G L₁ L₂ H) (N : B) (E : C)
    (h : IsIso ((mateEquiv adj₁ adj₂ α).app N)) :
    Function.Bijective fun x : E ⟶ G.obj (R₁.obj N) =>
      L₂.map x ≫ α.app (R₁.obj N) ≫ H.map (adj₁.counit.app N) := by
  have e : (fun x : E ⟶ G.obj (R₁.obj N) =>
      L₂.map x ≫ α.app (R₁.obj N) ≫ H.map (adj₁.counit.app N)) =
      (adj₂.homEquiv E (H.obj N)).symm ∘ fun x => x ≫ (mateEquiv adj₁ adj₂ α).app N := by
    funext x
    rw [Function.comp_apply, Adjunction.homEquiv_counit]
    rw [← mateEquiv_counit adj₁ adj₂ α N]
    exact ((congrArg (· ≫ adj₂.counit.app (H.obj N)) (L₂.map_comp x _)).trans
      (Category.assoc _ _ _)).symm
  rw [e]
  refine (Equiv.bijective _).comp ?_
  refine ⟨fun x y hxy => (cancel_mono ((mateEquiv adj₁ adj₂ α).app N)).mp hxy, fun y =>
    ⟨y ≫ inv ((mateEquiv adj₁ adj₂ α).app N), ?_⟩⟩
  exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) (IsIso.inv_hom_id _)).trans
    (Category.comp_id y))

/-- The same for functors, adjunctions and squares which are equal to ones with an invertible
mate. -/
private theorem bijective_transpose_of_heq {A B C D : Type*} [Category* A] [Category* B]
    [Category* C] [Category* D] {G G' : A ⥤ C} {H H' : B ⥤ D} {L₁ L₁' : A ⥤ B} {R₁ : B ⥤ A}
    {L₂ L₂' : C ⥤ D} {R₂ : D ⥤ C} (hG : G = G') (hH : H = H') (h₁ : L₁ = L₁') (h₂ : L₂ = L₂')
    {adj₁ : L₁ ⊣ R₁} {adj₁' : L₁' ⊣ R₁} {adj₂ : L₂ ⊣ R₂} {adj₂' : L₂' ⊣ R₂}
    (ha₁ : HEq adj₁ adj₁') (ha₂ : HEq adj₂ adj₂') {α : G ⋙ L₂ ≅ L₁ ⋙ H} {α' : G' ⋙ L₂' ≅ L₁' ⋙ H'}
    (hα : HEq α α') (N : B) (E : C)
    (h : IsIso ((mateEquiv adj₁' adj₂' α'.hom).app N)) :
    Function.Bijective fun x : E ⟶ G.obj (R₁.obj N) =>
      L₂.map x ≫ α.hom.app (R₁.obj N) ≫ H.map (adj₁.counit.app N) := by
  subst hG hH h₁ h₂
  cases eq_of_heq ha₁
  cases eq_of_heq ha₂
  cases eq_of_heq hα
  exact bijective_transpose_of_isIso_mate adj₁ adj₂ α.hom N E h

/-- The comparison of module pullbacks along an equality of maps. -/
private theorem etalePullbackTwoIso_eqToIso {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) {f g : StackInGroupoids.Hom Y X} (e : f = g) :
    etalePullbackTwoIso hX hY (eqc e) = dmModulePullbackCongr hX hY e := by
  subst e
  have h : etalePullbackTwoIso hX hY (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory f) =
      Iso.refl _ := by
    have h2 := etalePullbackTwoIso_trans hX hY
      (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory f)
      (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory f)
    rw [Iso.refl_trans] at h2
    have h3 := congrArg (fun z => z ≪≫ (etalePullbackTwoIso hX hY
      (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory f)).symm) h2
    simpa only [Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl] using h3.symm
  rw [dmModulePullbackCongr_def]
  exact h

variable {X S Y T : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
  (g : StackInGroupoids.Hom T S) (k : StackInGroupoids.Hom Y X) (q : StackInGroupoids.Hom Y T)
  (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hY : IsDeligneMumford Y)
  (hT : IsDeligneMumford T) (comm : q.vcomp g = k.vcomp f)

unseal dmModulePullback in
/-- The comparison of iterated module pullbacks around a strictly commuting square of stacks is the
one of the induced square of small étale topoi. -/
theorem dmModulePullbackSquare_eq_modulePullbackSquareIso :
    dmModulePullbackSquare hY hT hX hS q g k f comm =
      Sheaf.modulePullbackSquareIso Φ(f, hS, hX) Φ(k, hX, hY) Φ(g, hS, hT) Φ(q, hT, hY)
        (etaleRingedToposCompositionIso g q hS hT hY) (etaleRingedToposCompositionIso f k hS hX hY)
        (etaleRingedToposTwoCellIso hS hY (eqc comm.symm)) := by
  have h : dmModulePullbackCongr hS hY comm =
      (Sheaf.modulePullbackTwoIso.{u + 1}
        (etaleRingedToposTwoCellIso hS hY (eqc comm.symm))).symm := by
    refine Eq.trans ?_ (congrArg Iso.symm
      ((etalePullbackTwoIso_eq hS hY (eqc comm.symm)).symm.trans
        (etalePullbackTwoIso_eqToIso hS hY comm.symm))).symm
    rw [dmModulePullbackCongr_def, dmModulePullbackCongr_def]
    exact Iso.ext rfl
  rw [dmModulePullbackSquare_def, h, dmModulePullbackComp_eq_etaleModuleCompIso,
    dmModulePullbackComp_eq_etaleModuleCompIso, Sheaf.modulePullbackSquareIso_eq,
    etaleModuleCompIso_eq, etaleModuleCompIso_eq]
  rfl

unseal dmModulePullback in
/-- The same comparison, with the pullback functors of the small étale topoi. -/
private theorem dmModulePullbackSquare_heq :
    HEq (dmModulePullbackSquare hY hT hX hS q g k f comm)
      (Sheaf.modulePullbackSquareIso Φ(f, hS, hX) Φ(k, hX, hY) Φ(g, hS, hT) Φ(q, hT, hY)
        (etaleRingedToposCompositionIso g q hS hT hY) (etaleRingedToposCompositionIso f k hS hX hY)
        (etaleRingedToposTwoCellIso hS hY (eqc comm.symm))) :=
  (heq_of_eq (dmModulePullbackSquare_eq_modulePullbackSquareIso f g k q hX hS hY hT comm)).trans
    HEq.rfl

/-- If the base-change map of modules around a strictly commuting square of stacks is invertible at
`N`, then maps to the pullback of the direct image of `N` correspond to maps to the pullback
of `N`. -/
theorem bijective_dmModulePullbackSquare_counit
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (E : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor)))
    (h : IsIso ((Sheaf.modulePullbackSquareMate Φ(f, hS, hX) Φ(k, hX, hY) Φ(g, hS, hT) Φ(q, hT, hY)
        (etaleRingedToposCompositionIso g q hS hT hY) (etaleRingedToposCompositionIso f k hS hX hY)
        (etaleRingedToposTwoCellIso hS hY (eqc comm.symm))).app N)) :
    Function.Bijective fun x : E ⟶ (dmModulePullback g hS hT).obj
        ((Sheaf.moduleDirectImage Φ(f, hS, hX)).obj N) =>
      (dmModulePullback q hT hY).map x ≫
        (dmModulePullbackSquare hY hT hX hS q g k f comm).hom.app
          ((Sheaf.moduleDirectImage Φ(f, hS, hX)).obj N) ≫
        (dmModulePullback k hX hY).map ((dmModulePullbackAdj f hS hX).counit.app N) := by
  rw [Sheaf.modulePullbackSquareMate_eq] at h
  exact bijective_transpose_of_heq (dmModulePullback_def g hS hT) (dmModulePullback_def k hX hY)
    (dmModulePullback_def f hS hX) (dmModulePullback_def q hT hY) (dmModulePullbackAdj_heq f hS hX)
    (dmModulePullbackAdj_heq q hT hY)
    (dmModulePullbackSquare_heq f g k q hX hS hY hT comm) N E h

end HodgeAtoms
