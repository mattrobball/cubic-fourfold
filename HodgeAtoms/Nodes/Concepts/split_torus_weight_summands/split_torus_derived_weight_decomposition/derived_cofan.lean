module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_in_groupoids_on_site
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projection_summand
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.tensor_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derived_group_algebra_coproduct
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.tensor_unit_family_iso
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection_single
public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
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

/-- Transposed monomial actions give a coproduct of copies of K
in the derived category. -/
theorem derivedMonomialCofan {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (hK : IsDmSmallQcoh hY K) :
    let Y := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let RX := structureSheafCommRing Y.X.toSchPseudofunctor
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let Ld := Sheaf.ringedToposTotalLeftPullback RX RP φ
    let da := (Sheaf.derivedPullbackDirectImageAdjunction RX RP φ).derivedAdj
    Nonempty (IsColimit (Cofan.mk _ (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
      da.homEquiv K (Ld.obj K)
        (derivedUnitAction (Z := P) (splitTorusMonomialMultiplication Y i.down) (Ld.obj K))))) := by
  intro Z T P hP p RX RP φ Ld da
  let I := ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r))
  let : HasCoproducts.{u + 1} (DerivedCategory.{u + 1} (DifferentialStackModules Z.X)) :=
    (derivedSheafModules_hasCoproducts_and_isIdempotentComplete (ringCatSheaf RX)).1
  obtain ⟨hc⟩ := derivedSheafMonoidalClosed RX
  let := hc
  have : (tensorLeft K).IsLeftAdjoint := (ihom.adjunction K).isLeftAdjoint
  let s := DerivedCategory.singleFunctor (DifferentialStackModules Z.X) 0
  let inc (i : I) := s.map (groupAlgebraCoordIncl Z.X r i.down)
  let u := HodgeAtoms.Stack.etaleDerivedTensorUnitIso Z.X
  let j (i : I) := (ρ_ K).inv ≫ (K ◁ (u.hom ≫ inc i))
  have : IsIso (Sigma.desc inc) := derivedGroupAlgebra_isIso_sigmaDesc r Y
  have hj : IsIso (Sigma.desc (Cofan.mk _ j).inj) := tensorUnitFamily_isIso_sigmaDesc K inc u
  refine nonempty_isColimit_cofan_of_iso j (Cofan.isColimitOfIsIsoSigmaDesc (Cofan.mk _ j))
    (fun _ => Iso.refl K) (splitTorusDerivedProjectionIso r Z hY K hK).symm _ ?_
  intro i
  rw [Iso.refl_hom, Category.id_comp, Iso.symm_hom]
  exact (inc_comp_splitTorusDerivedProjectionIso_inv r Z hY K hK i.down).symm.trans
    (Category.assoc _ _ _).symm

end HodgeAtoms
