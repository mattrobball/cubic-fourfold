module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice
import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow.nodal_inputs_slice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_pullback_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.dm_etale_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.mate_isomorphism_under_equivalence_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "R(" m ")" => unboundedTotalDirectImage m
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- Invertibility of the derived base-change comparison of a 2-Cartesian square of
Deligne–Mumford stacks in any universe `u` is independent of the choice of Cartesian apex and
agrees with invertibility on the canonical two-fibre product. -/
theorem nodalCartesianDerivedComparison_isIso_iff_twoFibreProduct
    {X S Y T : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hP : IsDeligneMumford (twoFibreProductStack f g))
    (A : DerivedCategory.{u + 1} (Mod[X])) :
    IsIso (nodalCartesianDerivedComparison sq hX hS hY hT A) ↔
      IsIso ((dmDerivedBaseChangeComparison f g hX hS hT hP).app A) := by
  let P : StackInGroupoids.{u} := twoFibreProductStack f g
  let p : StackInGroupoids.Hom P X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let r : StackInGroupoids.Hom P T := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  let sqP : Square[P.toSchPseudofunctor; p, r; f, g] :=
    TwoCartesianSquareAt.mk
      { isGroupoidValued_source := X.isGroupoid
        isGroupoidValued_target := S.isGroupoid
        isGroupoidValued_base := T.isGroupoid
        apex := P.toSchPseudofunctor
        fst := p
        snd := r
        comm := twoFibreProductComm.{u, u + 1} f g
        isEquivalence := fun b => by
          obtain ⟨T⟩ := b
          have hiso :
              Pseudofunctor.StrongTrans.isoApp (twoFibreProductComm.{u, u + 1} f g) ⟨op T⟩ =
                { hom := (twoFibreProductComm.{u, u + 1} f g).hom.as.app ⟨op T⟩
                  inv := (twoFibreProductComm.{u, u + 1} f g).inv.as.app ⟨op T⟩
                  hom_inv_id := congrArg (fun m => m.as.app ⟨op T⟩)
                    (twoFibreProductComm.{u, u + 1} f g).hom_inv_id
                  inv_hom_id := congrArg (fun m => m.as.app ⟨op T⟩)
                    (twoFibreProductComm.{u, u + 1} f g).inv_hom_id } :=
            Iso.ext (Pseudofunctor.StrongTrans.isoApp_hom _ _)
          rw [hiso]
          exact twoFibreProductStack_square_isEquivalence f g T }
      rfl HEq.rfl HEq.rfl
  have hcellP : cartesianSquareCell sqP = twoFibreProductComm.{u, u + 1} f g :=
    (cartesianSquareCell_eq_comm sqP).trans (TwoCartesianSquareAt.comm_mk_self _ rfl HEq.rfl HEq.rfl)
  have hPeq : nodalCartesianDerivedComparison sqP hX hS hP hT A =
      (dmDerivedBaseChangeComparison f g hX hS hT hP).app A := by
    obtain ⟨-, -, -, -, -, -, -, hCompEq⟩ :=
      dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
    rw [nodalCartesianDerivedComparison_def, dmDerivedBaseChangeComparison_eq, hcellP,
      ← hCompEq hS hT hP g r, ← hCompEq hS hX hP f p]
  have hcomm : (TwoCartesianSquareAt.mk sq.square sq.apex_eq sq.fst_heq sq.snd_heq).comm =
      cartesianSquareCell sq :=
    cartesianSquareCell_eq sq
  have hLiftEq : ∀ b,
      ((twoFibreProductLift.{u, u + 1, u, u + 1} f g k q (cartesianSquareCell sq)).app b).toFunctor.IsEquivalence := by
    intro b
    rw [← hcomm]
    exact twoCartesianSquareAt_lift_app_isEquivalence sq.square k q sq.apex_eq
      sq.fst_heq sq.snd_heq b
  let e : Bicategory.Equivalence Y.toSchPseudofunctor P.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
      (twoFibreProductLift.{u, u + 1, u, u + 1} f g k q (cartesianSquareCell sq))
  let ep := twoFibreProductLift_fstIso.{u, u + 1, u, u + 1} f g k q (cartesianSquareCell sq)
  let eq := twoFibreProductLift_sndIso.{u, u + 1, u, u + 1} f g k q (cartesianSquareCell sq)
  let sq_e : Square[Y.toSchPseudofunctor; e.hom, q; r, 𝟙 T.toSchPseudofunctor] :=
    twoCartesianSquareAt_of_fiberwiseEquiv_comp q r e.hom hLiftEq eq
  have hcell_e : cartesianSquareCell sq_e =
      eq ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) q).symm :=
    cartesianSquareCell_twoCartesianSquareAt_of_fiberwiseEquiv_comp q r e.hom hLiftEq eq
  have hcoh : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ep f ≪≫
        cartesianSquareCell sq =
      (Pseudofunctor.StrongTrans.associator e.hom p f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) e.hom (cartesianSquareCell sqP) ≪≫
        (Pseudofunctor.StrongTrans.associator e.hom r g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq_e) g ≪≫
        Pseudofunctor.StrongTrans.associator q (𝟙 T.toSchPseudofunctor) g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q
          (Pseudofunctor.StrongTrans.leftUnitor g) := by
    apply Iso.ext
    rw [hcellP, hcell_e]
    have htri : (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) q).inv ▷ g ≫
        (Bicategory.associator (B := SchPseudofunctor.{u}) q (𝟙 T.toSchPseudofunctor) g).hom ≫
        q ◁ (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) g).hom =
        𝟙 (show Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor from q ≫ g) := by
      rw [Bicategory.triangle (B := SchPseudofunctor.{u}) q g, ← Bicategory.comp_whiskerRight,
        Iso.inv_hom_id]
      exact Bicategory.id_whiskerRight (B := SchPseudofunctor.{u}) q g
    simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerRightIso_hom,
      Bicategory.whiskerLeftIso_hom, Bicategory.comp_whiskerRight, Category.assoc]
    have htri' : (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) q).inv ▷ g ≫
        (Pseudofunctor.StrongTrans.associator q (𝟙 T.toSchPseudofunctor) g).hom ≫
        q ◁ (Pseudofunctor.StrongTrans.leftUnitor g).hom =
        𝟙 (show Y.toSchPseudofunctor ⟶ S.toSchPseudofunctor from q ≫ g) := htri
    rw [htri', Category.comp_id]
    exact twoFibreProductLift_comm.{u, u + 1, u, u + 1} f g k q (cartesianSquareCell sq)
  have hpaste := nodalCartesianDerivedComparison_paste sqP sq_e sq ep
    (Pseudofunctor.StrongTrans.leftUnitor g) hcoh hX hS hP hT hY hT A
  have hsq_e_iso : IsIso (nodalCartesianDerivedComparison sq_e hP hT hY hT
      ((L(E[p, hX, hP])).obj A)) := by
    rw [nodalCartesianDerivedComparison_def, dmDerivedBaseChangeComparisonOfCell_eq]
    let eId : L(E[𝟙 T.toSchPseudofunctor, hT, hT]) ≅ 𝟭 _ := dmDerivedPullbackIdentityIso T hT
    let eqG : DerivedCategory.{u + 1} (Mod[T]) ≌ DerivedCategory.{u + 1} (Mod[T]) :=
      CategoryTheory.Equivalence.mk L(E[𝟙 T.toSchPseudofunctor, hT, hT]) (𝟭 _)
        (eId.symm ≪≫ (Functor.rightUnitor _).symm)
        (Functor.rightUnitor _ ≪≫ eId)
    have hE : (L(E[e.hom, hP, hY])).IsEquivalence := by
      rw [← dmStackDerivedPullback_eq]
      exact dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence e hP hY
    let eqH : DerivedCategory.{u + 1} (Mod[P]) ≌ DerivedCategory.{u + 1} (Mod[Y]) :=
      (L(E[e.hom, hP, hY])).asEquivalence
    let θ := ((dmDerivedPullbackCompIso (𝟙 T.toSchPseudofunctor) q hT hT hY).symm ≪≫
        (dmEtaleDerivedTwoMorphism hT hY (cartesianSquareCell sq_e)).symm ≪≫
        dmDerivedPullbackCompIso r e.hom hT hP hY).symm
    exact mate_isIso_of_equivalence_square
      (derivedPullbackDirectImageAdjunction _ _ E[r, hT, hP]).derivedAdj
      (derivedPullbackDirectImageAdjunction _ _ E[q, hT, hY]).derivedAdj
      eqG.toAdjunction eqH.toAdjunction
      (fun B => NatIso.isIso_app_of_isIso eqG.unitIso.hom B)
      (fun B => NatIso.isIso_app_of_isIso eqG.counitIso.hom B)
      (fun B => NatIso.isIso_app_of_isIso eqH.unitIso.hom B)
      (fun B => NatIso.isIso_app_of_isIso eqH.counitIso.hom B)
      θ ((L(E[p, hX, hP])).obj A)
  rw [← hpaste, ← hPeq]
  have : IsIso ((dmEtaleDerivedTriangleComparison g (𝟙 T.toSchPseudofunctor) g
      (Pseudofunctor.StrongTrans.leftUnitor g) hT hS hT).inv.app ((R(E[f, hS, hX])).obj A)) :=
    NatIso.inv_app_isIso _ _
  have : IsIso ((R(E[q, hT, hY])).map
      ((dmEtaleDerivedTriangleComparison p e.hom k ep hP hX hY).hom.app A)) :=
    @Functor.map_isIso _ _ _ _ _ _ _ _ (NatIso.hom_app_isIso _ _)
  have : IsIso (nodalCartesianDerivedComparison sq_e hP hT hY hT ((L(E[p, hX, hP])).obj A)) :=
    hsq_e_iso
  rw [isIso_comp_left_iff, isIso_comp_right_iff]
  exact (NatIso.isIso_map_iff (dmDerivedPullbackIdentityIso T hT)
    (nodalCartesianDerivedComparison sqP hX hS hP hT A))

/-- Étale base change along a scheme chart holds at any specified 2-Cartesian apex for a
representable morphism of Deligne–Mumford stacks in any universe `u`. -/
theorem nodalCartesianDerivedComparison_isIso_of_etale_univ
    {X S Y : StackInGroupoids.{u}} {W : Scheme.{u}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom (schemeStack W) S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y (schemeStack W)}
    (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hW : IsDeligneMumford (schemeStack W))
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (A : DerivedCategory.{u + 1} (Mod[X])) :
    IsIso (nodalCartesianDerivedComparison sq hX hS hY hW A) := by
  have hP := dmStackFibreProduct_isDeligneMumford f g hX hS hW
  rw [nodalCartesianDerivedComparison_isIso_iff_twoFibreProduct sq hX hS hY hW hP A]
  exact dmEtaleBaseChange f g hX hS hW hP hf hg A

end HodgeAtoms
