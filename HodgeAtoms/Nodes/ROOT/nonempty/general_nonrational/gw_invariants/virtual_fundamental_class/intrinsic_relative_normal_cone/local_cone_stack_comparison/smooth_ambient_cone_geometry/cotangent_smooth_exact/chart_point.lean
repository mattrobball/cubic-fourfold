module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_smooth_chart_conormal_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine_cover_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.api
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement.relativeDmCotangentCommonRefinement_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes.chart_map_at

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "Rep" T:max => StackInGroupoids.toSchPseudofunctor (schemeStack T)

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Every point of `P` lies in the image of an affine étale chart of `P ×_S V`, for an affine scheme `V`
smooth over the algebraic stack `S`. -/
@[blueprint "cotangent_smooth_exact_chart_through_point"]
theorem exists_affineChart_through {S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
    {P : Scheme.{u}} (p : Rep P ⟶ S.toSchPseudofunctor) (a : SmoothAtlas S.toSchPseudofunctor)
    (y : P) :
    ∃ (R : CommRingCat.{u}) (V : Scheme.{u}) (_ : V ≅ Spec R) (v : Rep V ⟶ S.toSchPseudofunctor)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) v) (Q : Scheme.{u}) (_ : IsAffine Q)
      (x : Rep Q ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p v)
      (_ : IsRepresentableWith (HoldsViaSome @Etale) x) (r : Q ⟶ P) (s : Q ⟶ V)
      (_ : Iso (C := (Rep Q ⟶ Rep P)) (x ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v) (schemeStackMap r))
      (_ : Iso (C := (Rep Q ⟶ Rep V)) (x ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v) (schemeStackMap s))
      (z : Q), Smooth r ∧ r z = y := by
  let Uobj : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj P, HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 P)),
      schemeMap_isRepresentableWith (𝟙 P) (P := @Etale) inferInstance⟩
  let Ppres := RelativeDmCotangentPresentation.ofSmoothAtlas (X := schemeStack P) (S := S)
    (f := p) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)) hS a
  obtain ⟨cover⟩ := relativeDmCotangent_affineCover_exists (P := Ppres) Uobj (Iso.refl _)
  obtain ⟨V, j, z, hz⟩ := cover.jointlySurjective y
  -- The base-change morphism to the affine open of the atlas.
  let vV : (schemeStack V.val.toScheme).toSchPseudofunctor ⟶ S.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map V.val.ι) ≫ Ppres.base.map
  have hv : IsRepresentableWith (HoldsViaSome @Smooth) vV := cover.smoothBase V
  let a0 : (schemeStack P).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom
      ((Iso.refl (AlgSpace.ofScheme.obj P)).inv.hom) ≫ Uobj.v
  have ha0 : a0 ≅ 𝟙 (schemeStack P).toSchPseudofunctor := by
    show (HodgeAtoms.Stack.ofPresheafHom (𝟙 ((AlgSpace.ofScheme.obj P).obj)) ≫
        Uobj.v) ≅ 𝟙 (schemeStack P).toSchPseudofunctor
    rw [← strongTrans_id_ofPresheafHom_algSpace]
    exact Bicategory.leftUnitor _ ≪≫ eqToIso (by
      show HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 P)) = 𝟙 _
      rw [yoneda.map_id]
      exact (strongTrans_id_ofPresheafHom_algSpace
        (A := AlgSpace.ofScheme.obj P)).symm)
  let schr : (schemeStack (cover.W V j)).toSchPseudofunctor ⟶
      (schemeStack P).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map (cover.p V j))
  let schs : (schemeStack (cover.W V j)).toSchPseudofunctor ⟶
      (schemeStack V.val.toScheme).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map (cover.t V j))
  let a1 : (schemeStack (cover.W V j)).toSchPseudofunctor ⟶
      (schemeStack P).toSchPseudofunctor := schr ≫ a0
  let chartW := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p vV a1 schs (cover.square V j)
  have hchartW : IsRepresentableWith (HoldsViaSome @Etale) chartW := cover.etaleX V j
  have erW : chartW ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p vV ≅
      schemeStackMap (cover.p V j) :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} p vV a1 schs (cover.square V j) ≪≫
      Bicategory.whiskerLeftIso schr ha0 ≪≫ Bicategory.rightUnitor schr
  have esW : chartW ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p vV ≅
      schemeStackMap (cover.t V j) :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} p vV a1 schs (cover.square V j)
  exact ⟨CommRingCat.of Γ(Ppres.base.U, V.val), V.val.toScheme, V.property.isoSpec, vV, hv,
    cover.W V j, cover.affine V j, chartW, hchartW, cover.p V j, cover.t V j, erW, esW, z,
    cover.smooth V j, hz⟩

end HodgeAtoms.Stack
