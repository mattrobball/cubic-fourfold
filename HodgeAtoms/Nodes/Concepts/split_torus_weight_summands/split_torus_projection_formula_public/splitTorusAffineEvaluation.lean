module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.direct_image_unit_evaluation
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.group_product_chart
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusAffineEvaluation.structure_sheaf_scheme_chart_sections
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- Affine evaluation for the split torus direct image: one family of sections of the
direct image, indexed by the lifted character lattice, whose values on every affine
étale chart are transported to the Laurent monomials on the fibre product torus. -/
@[blueprint "split_torus_affine_evaluation"]
theorem splitTorusAffineEvaluation {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let N := (Sheaf.moduleDirectImage φ).obj
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)))
    ∃ σ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) → N.sections,
      ∀ V : AlgebraicSpaceEtaleObject Y.X.toSchPseudofunctor, IsAffineEtaleObject V →
        ∃ (U : Scheme.{u}) (_ : IsAffine U) (_ : V.V ≅ AlgSpace.ofScheme.obj U) (f : U ⟶ S)
          (ρ : (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V) ≃+*
            Γ(U, ⊤))
          (E : N.val.obj (op V) ≃+ Scheme.Γ.obj (op (pullback T.X.hom f))),
          (∀ (a : (ringCatSheaf (structureSheafCommRing Y.X.toSchPseudofunctor)).obj.obj (op V))
              (x : N.val.obj (op V)),
            E (a • x) = (Scheme.Γ.map (pullback.snd T.X.hom f).op) (ρ a) * E x) ∧
          ∀ i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)),
            E ((σ i).eval (op V)) =
              (Scheme.Γ.map (pullback.fst T.X.hom f).op)
                (splitTorusMonomial S (fun j : Fin r => i.down.toAdd j)) := by
  intro T P hP p φ N
  obtain ⟨σ, hσ⟩ := exists_directImageUnit_evaluation p hY hP
  refine ⟨fun i => σ (splitTorusMonomialMultiplication Y (fun j => i.down.toAdd j)),
    fun V hV => ?_⟩
  obtain ⟨U, hU, ⟨eV⟩⟩ := hV
  obtain ⟨f, w, hw, s, hs, hfst, hcart⟩ := exists_groupProduct_chart T.X Y hY hP V eV
  obtain ⟨E, hlin, hval⟩ := hσ V ⟨_, w, hw⟩ s hcart
  obtain ⟨ρ, hρ, hρs⟩ := exists_structureSheaf_schemeChart_equiv V eV
  obtain ⟨ρT, hρT, -⟩ := exists_structureSheaf_schemeChart_equiv
    (X := P) ⟨AlgSpace.ofScheme.obj (pullback T.X.hom f), w, hw⟩ (Iso.refl _)
  refine ⟨U, hU, eV, f, ρ, E.trans ρT.toAddEquiv, fun a x => ?_, fun i => ?_⟩
  · obtain ⟨a, rfl⟩ := hρs a
    refine (congrArg ρT (hlin a x)).trans ((map_mul ρT _ _).trans ?_)
    refine congrArg (· * ρT (E x)) ?_
    refine (hρT _).trans ?_
    rw [globalFunctionsMap_apply_val]
    refine Eq.trans ?_ ((globalFunctions_val_map a (pullback.snd T.X.hom f)
      (eV.inv.hom.app (op U) (𝟙 U))).trans
        (congrArg (Scheme.Γ.map (pullback.snd T.X.hom f).op) (hρ a).symm))
    have hy : s.1.hom.app (op (pullback T.X.hom f)) (𝟙 (pullback T.X.hom f)) =
        V.V.obj.map (pullback.snd T.X.hom f).op (eV.inv.hom.app (op U) (𝟙 U)) := by
      rw [hs]
      refine Eq.trans ?_ (NatTrans.naturality_apply eV.inv.hom (pullback.snd T.X.hom f).op (𝟙 U))
      exact congrArg (eV.inv.hom.app (op (pullback T.X.hom f)))
        ((Category.id_comp (pullback.snd T.X.hom f)).trans
          (Category.comp_id (pullback.snd T.X.hom f)).symm)
    exact congrArg (β := Γ(pullback T.X.hom f, ⊤))
      (fun y : V.V.obj.obj (op (pullback T.X.hom f)) =>
        a.val (V.V.obj.elementsMk (op (pullback T.X.hom f)) y)) hy
  · obtain ⟨b, hb, hb'⟩ := splitTorusMonomialMultiplication_spec Y (fun j => i.down.toAdd j)
    refine (congrArg ρT ((hval _).trans (hb' _))).trans ?_
    refine (hρT _).trans ((hb _ _).trans ?_)
    refine congrArg (fun t : pullback T.X.hom f ⟶ T.X.left => (Scheme.Γ.map t.op)
      (splitTorusMonomial S (fun j => i.down.toAdd j))) ?_
    exact (hfst (op (pullback T.X.hom f)) (𝟙 _)).trans (Category.id_comp _)

end HodgeAtoms
