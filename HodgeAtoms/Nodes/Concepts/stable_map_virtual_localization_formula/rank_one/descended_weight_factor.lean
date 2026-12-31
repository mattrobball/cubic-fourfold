module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.section_scalar
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.carrier_laws.face_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.labelled_descent_unique
import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.monomial_scaling
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.cell_projector
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.descended_factor
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- A factor through the weight projector descends across a Cartesian atlas when the
other bundle has the scalar cell of the same weight. -/
theorem exists_descended_weight_factor {S : Scheme.{0}} {r : ℕ} (Y : StackOver S)
    {Q : StackInGroupoids.{0}} (t : StackInGroupoids.Hom Y.X Q) (hY : IsDeligneMumford Y.X)
    (hP : IsDeligneMumford
      (groupSchemeActionProduct (splitTorusOver S (ULift.{0} (Fin r))).X Y).X)
    (B : StackFiniteLocallyFreeModule Q) (M : DifferentialStackModules Y.X)
    (eps : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t B)) ≅ M) :
    let P := (groupSchemeActionProduct (splitTorusOver S (ULift.{0} (Fin r))).X Y).X
    let p : StackInGroupoids.Hom P Y.X :=
      groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{0} (Fin r))).X Y
    let L := dmModulePullback p hY hP
    ∀ (cell : (p ≫ t : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ p ≫ t)
      (l : L.obj M ≅ L.obj M) (_ : IsQuotientModuleLinearization t p p hY hP B M eps cell l)
      (χ : Fin r → ℤ) (π : M ⟶ M)
      (_ : l.hom ≫ L.map π = L.map π ≫ (λ_ (L.obj M)).inv ≫
        (splitTorusMonomialMultiplication Y χ ▷ L.obj M) ≫ (λ_ (L.obj M)).hom)
      (_ : L.map π ≫ l.hom = l.hom ≫ L.map π)
      (f : (stackFiniteLocallyFree_pullback t B).carrier ⟶
        (stackFiniteLocallyFree_pullback t B).carrier)
      (_ : (SheafOfModules.restrictScalars (structureSheafComparison Y.X).hom).map
        (stackFiniteLocallyFree_toEtaleMap f) = eps.hom ≫ π ≫ eps.inv)
      (_ : IsTwoCartesianWithCell (F := Y.X) (X := Q) (F' := P) (X' := Y.X) t t p p cell)
      (_ : ∀ x : Q.toSchPseudofunctor.CoGrothendieck,
      ∃ (y : Y.X.toSchPseudofunctor.CoGrothendieck)
        (f : (Pseudofunctor.CoGrothendieck.map t).obj y ⟶ x),
        Flat f.base ∧ LocallyOfFinitePresentation f.base ∧ Surjective f.base)
    (K : StackFiniteLocallyFreeModule Q)
    (i : (stackFiniteLocallyFree_pullback t B).carrier ⟶
      (stackFiniteLocallyFree_pullback t K).carrier)
    (r : (stackFiniteLocallyFree_pullback t K).carrier ⟶
      (stackFiniteLocallyFree_pullback t B).carrier)
      (_ : ∀ (x : P.toSchPseudofunctor.CoGrothendieck)
      (m : (stackFiniteLocallyFree_pullback p
        (stackFiniteLocallyFree_pullback t K)).carrier.val.obj (op x)),
      gammaSmul' (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_pullback t K))
        (Scheme.Γ.map (show x.base ⟶ _ from x.fiber.fst.down.as).op (splitTorusMonomial S χ))
        ((stackModuleCellMap (W := P) (F := Y.X) (Z := Y.X) (X := Q) p t p t cell K).val.app
          (op x) m) = m),
    ∃ (u : B.carrier ⟶ K.carrier) (v : K.carrier ⟶ B.carrier),
      stackFiniteLocallyFree_pullbackMap t u = f ≫ i ∧
      stackFiniteLocallyFree_pullbackMap t v = r ≫ f := by
  intro P p L cell l h χ π ha hb f hf cart cover K i r hK
  refine (quotientCell_weightProjector Y t hY hP B M eps cell l h χ π ha hb f hf).elim fun h₁ h₂ => ?_
  refine exists_descended_factor t p cell cart cover B K f i r
    (fun x => Scheme.Γ.map (show x.base ⟶ _ from x.fiber.fst.down.as).op (splitTorusMonomial S χ))
    (fun x => Scheme.Γ.map (show x.base ⟶ _ from x.fiber.fst.down.as).op (splitTorusMonomial S (-χ)))
    (fun x => ?_) h₁ h₂ hK
  let g := (Scheme.Γ.map (show x.base ⟶ _ from x.fiber.fst.down.as).op).hom
  exact (map_mul g (splitTorusMonomial S (-χ)) (splitTorusMonomial S χ)).symm.trans
    ((congrArg g ((mul_comm _ _).trans (splitTorusMonomial_mul_neg S χ))).trans (map_one g))

end HodgeAtoms
