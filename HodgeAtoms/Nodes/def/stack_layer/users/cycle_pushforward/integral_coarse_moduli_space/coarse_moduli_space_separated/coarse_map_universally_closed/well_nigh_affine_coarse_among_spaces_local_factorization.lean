module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_q_surjective
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import Mathlib.CategoryTheory.Sites.IsSheafFor
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_lifted_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_point_identities
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_pullback_paste
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_pullback_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_affines
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.local_comparison_full_affine_lift_x_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_geometric_injective_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.coarse_comparison_ess_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.pullback_stack_chart_factors
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_ff_groupoid_invariants_integral
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_data
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.stack_div_eq_nfc_of_anchor.separated_hom_of_presheaf_is_separated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.comp_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_sep.separated_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.relative_diagonal_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.etale_local_lift_of_geom
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.groupoid_scheme_of_affine_scheme_groupoid
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_precomp
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_equalizer_factorization
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_surj_mono_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_closed.scheme_stack_hom_representation

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- Pointed affine etale atlas of an algebraic space (child of `wellNighAffine_coarse_among_spaces_factorization_atPoint`). -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_atlas
    (A : AlgSpace.{u}) :
    ∀ (ptA : Points A.obj),
      ∃ (VA : Scheme.{u}) (a : yoneda.obj VA ⟶ A.obj),
        IsAffine VA ∧
        (MorphismProperty.presheaf (@Etale) a) ∧
        (MorphismProperty.presheaf (@IsSeparated) a) ∧
        ptA ∈ Set.range (Points.map a) := by
  intro ptA
  obtain ⟨U0, a0, hE0⟩ := A.property.exists_etaleAtlas
  have hrep := hE0.etale.rep
  obtain ⟨ptRep, rfl⟩ := Points.exists_rep ptA
  -- The base change of the atlas along the field point is an etale surjective scheme
  -- over the residue spectrum, hence gives a scheme point of the atlas.
  have hBase : ∃ (Z0 : Scheme.{u}) (fst0 : yoneda.obj Z0 ⟶ yoneda.obj U0)
      (pZ : Z0 ⟶ ptRep.S) (g : yoneda.obj ptRep.S ⟶ A.obj),
      Etale pZ ∧ Surjective pZ ∧
      (fst0 ≫ a0 = yoneda.map pZ ≫ g) ∧
      (g = CategoryTheory.yonedaEquiv.symm ptRep.x) ∧
      ∃ (z0 : Z0), True := by
    classical
    let g : yoneda.obj ptRep.S ⟶ A.obj := yonedaEquiv.symm ptRep.x
    obtain ⟨Z0, snd0, fst0, hpb0⟩ := hrep g
    have hEtale : Etale snd0 := hE0.etale.2 g fst0 snd0 hpb0
    have hSurj : Surjective snd0 := hE0.surjective.2 g fst0 snd0 hpb0
    have hpull : fst0 ≫ a0 = yoneda.map snd0 ≫ g := hpb0.w
    obtain ⟨K, hK, ⟨eK⟩⟩ := ptRep.isSpecOfField
    let _ := hK.toField
    have hNonemptyS : Nonempty ptRep.S := by
      have h1 : Nonempty (Spec (CommRingCat.of K)) := inferInstance
      obtain ⟨s0⟩ := h1
      exact ⟨eK.inv s0⟩
    obtain ⟨s0⟩ := hNonemptyS
    obtain ⟨z0, _⟩ := hSurj.surj s0
    exact ⟨Z0, fst0, snd0, g, hEtale, hSurj, hpull, rfl, z0, trivial⟩
  obtain ⟨Z0, fst0, pZ, g0, _hEtaleZ, _hSurjZ, hpull0, hg0, z0, _⟩ := hBase
  set f0 : Z0 ⟶ U0 := yoneda.preimage fst0 with hf0
  set u0 : U0 := f0 z0 with hu0
  have hcover : ∃ i, u0 ∈ Set.range (U0.affineOpenCover.f i) :=
    ⟨U0.affineOpenCover.idx u0, U0.affineOpenCover.covers u0⟩
  obtain ⟨i, hi⟩ := hcover
  set VA : Scheme.{u} := Spec (U0.affineOpenCover.X i) with hVA
  set incl : VA ⟶ U0 := U0.affineOpenCover.f i with hincl
  have hVAaff : IsAffine VA := by
    infer_instance
  obtain ⟨v0, hv0⟩ := hi
  set a : yoneda.obj VA ⟶ A.obj := (yoneda.map incl) ≫ a0 with ha
  have hAet : (MorphismProperty.presheaf (@Etale) a) := by
    have hBaseStable : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have hStable : (MorphismProperty.presheaf (@Etale.{u})).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition
        (F := CategoryTheory.yoneda) (P := @Etale.{u})
    have hIncl : (MorphismProperty.presheaf (@Etale) (yoneda.map incl)) :=
      MorphismProperty.relative_map inferInstance
    exact MorphismProperty.comp_mem _ _ _ hIncl hE0.etale
  have hRange : Points.mk ptRep ∈ Set.range (Points.map a) := by
    refine ⟨schemePoint VA v0, ?_⟩
    have h1 : Points.map (yoneda.map incl) (schemePoint VA v0) =
        schemePoint U0 (incl v0) := schemePoint_map incl v0
    have h2 : Points.map a0 (schemePoint U0 (incl v0)) = Points.mk ptRep := by
      have h3 : Points.map a0 (schemePoint U0 (incl v0)) =
          Points.map g0 (schemePoint ptRep.S (pZ z0)) := by
        rw [hv0, hu0]
        calc Points.map a0 (schemePoint U0 (f0 z0))
            = Points.map a0 (Points.map (yoneda.map f0) (schemePoint Z0 z0)) := by
              rw [schemePoint_map f0 z0]
          _ = Points.map (yoneda.map pZ ≫ g0) (schemePoint Z0 z0) := by
              have hfst : yoneda.map f0 = fst0 := by
                simp [hf0]
              rw [hfst]
              rw [← hpull0]
              exact (pointsMap_comp fst0 a0 (schemePoint Z0 z0)).symm
          _ = Points.map g0 (Points.map (yoneda.map pZ) (schemePoint Z0 z0)) := by
              exact pointsMap_comp (yoneda.map pZ) g0 (schemePoint Z0 z0)
          _ = Points.map g0 (schemePoint ptRep.S (pZ z0)) := by
              rw [schemePoint_map pZ z0]
      rw [h3]
      rw [schemePoint_eq, Points.map_mk]
      apply (points_mk_eq_iff (X := A.obj)).2
      refine ⟨Spec (ptRep.S.residueField (pZ z0)),
        ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        𝟙 _, ptRep.S.fromSpecResidueField (pZ z0), ?_⟩
      rw [hg0]
      simp only [yoneda_obj_map, op_id, unop_id, Quiver.Hom.unop_op,
        Category.id_comp]
      simp [CategoryTheory.yonedaEquiv_symm_app_apply, CategoryTheory.Functor.map_id]
    calc Points.map a (schemePoint VA v0)
        = Points.map a0 (Points.map (yoneda.map incl) (schemePoint VA v0)) := by
          rw [ha]
          exact pointsMap_comp (yoneda.map incl) a0 (schemePoint VA v0)
      _ = Points.map a0 (schemePoint U0 (incl v0)) := by rw [h1]
      _ = Points.mk ptRep := h2
  -- Separatedness: every base change of `a` embeds by a monomorphism into a product with the
  -- affine (hence separated) scheme `VA`.
  have hSep : MorphismProperty.presheaf (@IsSeparated) a := by
    refine ⟨hAet.1, ?_⟩
    intro T Z g fst snd hpb
    let fst' : Z ⟶ VA := yoneda.preimage fst
    have hfst : yoneda.map fst' = fst := yoneda.map_preimage fst
    let tV : VA ⟶ ⊤_ Scheme.{u} := Limits.terminal.from VA
    let tT : T ⟶ ⊤_ Scheme.{u} := Limits.terminal.from T
    let m : Z ⟶ Limits.pullback tV tT :=
      Limits.pullback.lift fst' snd (Limits.terminal.hom_ext _ _)
    have hm : Mono m := by
      constructor
      intro S u u' huu
      apply yoneda.map_injective
      apply hpb.hom_ext
      · rw [← hfst, ← yoneda.map_comp, ← yoneda.map_comp]
        congr 1
        simpa [m] using congrArg (· ≫ Limits.pullback.fst tV tT) huu
      · rw [← yoneda.map_comp, ← yoneda.map_comp]
        congr 1
        simpa [m] using congrArg (· ≫ Limits.pullback.snd tV tT) huu
    have hsnd : snd = m ≫ Limits.pullback.snd tV tT := by simp [m]
    rw [hsnd]
    have h1 : IsSeparated m := by infer_instance
    have h2 : IsSeparated (Limits.pullback.snd tV tT) := by infer_instance
    infer_instance
  exact ⟨VA, a, hVAaff, hAet, hSep, hRange⟩

/-- The étale 2-fibre product of `W` with the algebraic space `A` along the map induced by
an affine étale atlas piece is an algebraic stack. Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etalePullback
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (VA : Scheme.{u}) (hVA : IsAffine VA)
    (a : yoneda.obj VA ⟶ A.obj)
    (hAet : (MorphismProperty.presheaf (@Etale) a)) :
    ∃ (W' : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom W' W)
        (snd : StackInGroupoids.Hom W' (schemeStack VA)),
      IsAlgebraicStack W' ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom a)) (fst.vcomp h)) ∧
      HodgeAtoms.Stack.IsTwoCartesian fst snd h (HodgeAtoms.Stack.ofPresheafHom a) := by
  let aSt : StackInGroupoids.Hom (schemeStack VA) (ofAlgSpace A) :=
    HodgeAtoms.Stack.ofPresheafHom a
  let W' : StackInGroupoids.{u} := twoFibreProductStack h aSt
  let fst : StackInGroupoids.Hom W' W :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h aSt
  let snd : StackInGroupoids.Hom W' (schemeStack VA) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} h aSt
  have hAlg : IsAlgebraicStack W' :=
    twoFibreProduct_isAlgebraicStack h aSt hW
      (algebraicSpace_isArtinStack A)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj VA)).isAlgebraicStack
  have hCell : Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp aSt) (fst.vcomp h)) :=
    ⟨(twoFibreProductComm h aSt).inv.as⟩
  have hCart : HodgeAtoms.Stack.IsTwoCartesian fst snd h aSt :=
    stackTwoFibreProductCartesianCell_isTwoCartesian h aSt
  exact ⟨W', fst, snd, hAlg, hCell, hCart⟩

/-- Relation-invariant affine chart of the pullback through the lifted point: after a field
extension `r : κ' → κ`, a point `j` of `VA` with the same `A`-image as the base change of
`xκ`; the pulled-back presentation `P = V ×_W W'`; an affine open `V0 ⊂ P` which is the full
preimage of an open substack `W0 ⊂ W'` (a 2-cartesian square), with finite flat locally finitely
presented surjective restriction `π0 : h_V0 → W0`; and a map `z : κ' → V0` whose image point
has image `r ≫ iV ≫ q` in `U` and the image of `j` in `A`. Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (y : U)
    (κ : Scheme.{u}) (hκ : IsSpecOfField κ) (iV : κ ⟶ V)
    (xκ : W.toSchPseudofunctor.obj ⟨op κ⟩)
    (hxκ : pt (yoneda.obj U) ((w.app ⟨op κ⟩).toFunctor.obj xκ) = iV ≫ q)
    (hbase : y ∈ Set.range (iV ≫ q))
    (VA : Scheme.{u}) (hVA : IsAffine VA)
    (a : yoneda.obj VA ⟶ A.obj)
    (hAet : (MorphismProperty.presheaf (@Etale) a))
    (hAsep : (MorphismProperty.presheaf (@IsSeparated) a))
    (hr : Points.mk ⟨κ, hκ,
        pt A.obj ((h.app ⟨op κ⟩).toFunctor.obj xκ)⟩ ∈ Set.range (Points.map a))
    (W' : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom W' W)
    (snd : StackInGroupoids.Hom W' (schemeStack VA)) (hW' : IsAlgebraicStack W')
    (comm : Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom a)) (fst.vcomp h)))
    (hCart : HodgeAtoms.Stack.IsTwoCartesian fst snd h
      (HodgeAtoms.Stack.ofPresheafHom a)) :
    ∃ (κ' : Scheme.{u}) (hκ' : IsSpecOfField κ') (r : κ' ⟶ κ) (j : κ' ⟶ VA),
      pt A.obj ((h.app ⟨op κ'⟩).toFunctor.obj
          ((W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ)) = a.app (op κ') j ∧
      ∃ (P : Scheme.{u}) (pV : P ⟶ V) (pW' : StackInGroupoids.Hom (schemeStack P) W'),
        HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) pW'
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) fst v ∧
      ∃ (W0 : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W0 W')
        (V0 : Scheme.{u}) (o : V0 ⟶ P) (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
        (z : κ' ⟶ V0),
        AlgebraicGeometry.IsOpenImmersion o ∧
        HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) π0
          (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) ι pW' ∧
        IsAlgebraicStack W0 ∧
        IsRepresentableWith
          (fun Y T (r : Y ⟶ yoneda.obj T) =>
            ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
              e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p)
          (F := W0.toSchPseudofunctor) (G := W'.toSchPseudofunctor) ι ∧
        IsAffine V0 ∧
        IsRepresentableWith
          (fun Y T (q : Y ⟶ yoneda.obj T) =>
            ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
              e.hom ≫ q = yoneda.map p ∧
              IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
          (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0 ∧
        pt (yoneda.obj U)
            ((w.app ⟨op κ'⟩).toFunctor.obj
              ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).vcomp
                  (π0.vcomp (ι.vcomp fst))).app
                  ⟨op κ'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ'))))) =
          r ≫ iV ≫ q ∧
        pt A.obj
            ((h.app ⟨op κ'⟩).toFunctor.obj
              ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).vcomp
                  (π0.vcomp (ι.vcomp fst))).app
                  ⟨op κ'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ'))))) =
          a.app (op κ') j := by
  obtain ⟨κ', hκ', r, j, p, hj, hp⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_liftedPoint
      W V v hv A h κ hκ xκ VA a hr
  obtain ⟨P, pV, pW', hP⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_presentationPullback
      W V hV v hv A h VA hVA a hAet hAsep W' fst snd comm hCart
  exact ⟨κ', hκ', r, j, hj, P, pV, pW', hP,
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_chart
      W hW V hV v hv U w q hU hq hmod A h κ hκ iV xκ hxκ VA hVA a hAet hAsep
      W' fst snd hW' comm hCart κ' hκ' r j p hj hp P pV pW' hP⟩

/-- A morphism representable by open immersions is representable with any property of
scheme morphisms that holds for open immersions, read on etale presentations. -/
theorem isRepresentableWith_holdsViaSome_of_isRepresentableOpenImmersion
    {X Y : StackInGroupoids.{u}} {f : X.Hom Y} {P : MorphismProperty Scheme.{u}}
    (hf : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p) f)
    (hP : ∀ {S T : Scheme.{u}} (p : S ⟶ T) [AlgebraicGeometry.IsOpenImmersion p], P p) :
    IsRepresentableWith (HoldsViaSome P) f := by
  refine ⟨X.isGroupoid, Y.isGroupoid, fun T t => ?_⟩
  obtain ⟨R, Z, eZ, p, hpe, hpOpen⟩ := hf.2.2 T t
  haveI : AlgebraicGeometry.IsOpenImmersion p := hpOpen
  refine ⟨R, ⟨Z, eZ.hom, EtaleAtlas.of_isIso eZ.hom⟩, ?_⟩
  have hpre : yoneda.preimage (eZ.hom ≫ R.toBase) = p :=
    yoneda.map_injective (by rw [yoneda.map_preimage, hpe])
  show P (yoneda.preimage (eZ.hom ≫ R.toBase))
  rw [hpre]
  exact hP p

/-- A presheaf morphism to an algebraic space that is separated on scheme base changes
induces a morphism of stacks representable with separated projections on etale
presentations. -/
private theorem isRepresentableWith_holdsViaSome_isSeparated_of_presheaf
    {Y : Scheme.{u}} {W : AlgSpace.{u}} (a : yoneda.obj Y ⟶ W.obj)
    (ha : MorphismProperty.presheaf @IsSeparated a) :
    IsRepresentableWith (HoldsViaSome @IsSeparated)
      (HodgeAtoms.Stack.ofPresheafHom a) := by
  refine ⟨(schemeStack Y).isGroupoid, (ofAlgSpace W).isGroupoid, fun T t => ?_⟩
  let τ : yoneda.obj T ⟶ W.obj := homOfStrongTrans t
  have hpb := ha.rep.isPullback' τ
  have hS : IsSeparated (ha.rep.snd τ) := ha.property_snd τ
  obtain ⟨R, eZ, hb⟩ := exists_spaceRep_toBase_eq (X := AlgSpace.ofScheme.obj Y)
    (Y := W) (m := HodgeAtoms.Stack.ofPresheafHom a) (t := t)
    (IsAlgebraicSpace.yoneda_obj (ha.rep.pullback τ)) hpb
  refine ⟨R, ⟨ha.rep.pullback τ, (eqToIso eZ).symm.hom, EtaleAtlas.of_isIso _⟩, ?_⟩
  have hpre : yoneda.preimage ((eqToIso eZ).symm.hom ≫ R.toBase) =
      ha.rep.snd τ := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, hb]
    simp [eqToHom_trans]
  show IsSeparated (yoneda.preimage ((eqToIso eZ).symm.hom ≫ R.toBase))
  rw [hpre]
  exact hS

/-- Stabilizer preservation transfers along a fibrewise equivalence and an isomorphism
of the composite. -/
private theorem isStabilizerPreserving_of_equivalence_comp_iso
    {X Y W : StackInGroupoids.{u}} {L : X.Hom Y} {g : Y.Hom W} {f : X.Hom W}
    (hL : ∀ b : Scheme.{u}ᵒᵖ, ((L.app ⟨b⟩).toFunctor.IsEquivalence))
    (hg : IsStabilizerPreserving g)
    (e : @Iso (X.toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (L.vcomp g) f) :
    IsStabilizerPreserving f := by
  rw [isStabilizerPreserving_iff]
  intro T x'
  set θ := (Cat.Hom.toNatIso
    (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩)).app x' with hθdef
  have hLstab : Function.Bijective
      (fun α : x' ⟶ x' => (L.app ⟨op T⟩).toFunctor.map α) := by
    haveI := hL (op T)
    exact ⟨fun γ γ' hγ => CategoryTheory.Functor.Faithful.map_injective hγ,
      fun α => CategoryTheory.Functor.Full.map_surjective α⟩
  have hcompstab := (((isStabilizerPreserving_iff g).mp hg) T _).comp hLstab
  have hnat : ∀ γ : x' ⟶ x',
      θ.hom ≫ (f.app ⟨op T⟩).toFunctor.map γ =
        ((L.vcomp g).app ⟨op T⟩).toFunctor.map γ ≫ θ.hom := by
    intro γ
    rw [hθdef]
    exact ((Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp e ⟨op T⟩)).hom.naturality γ).symm
  constructor
  · intro γ γ' hγ
    have hγ' : (f.app ⟨op T⟩).toFunctor.map γ = (f.app ⟨op T⟩).toFunctor.map γ' := hγ
    apply hcompstab.1
    show ((L.vcomp g).app ⟨op T⟩).toFunctor.map γ =
      ((L.vcomp g).app ⟨op T⟩).toFunctor.map γ'
    apply (CategoryTheory.cancel_mono θ.hom).mp
    rw [← hnat γ, ← hnat γ', hγ']
  · intro α
    obtain ⟨γ, hγ⟩ := hcompstab.2 (θ.hom ≫ α ≫ θ.inv)
    have hγ' : ((L.vcomp g).app ⟨op T⟩).toFunctor.map γ = θ.hom ≫ α ≫ θ.inv := hγ
    refine ⟨γ, ?_⟩
    show (f.app ⟨op T⟩).toFunctor.map γ = α
    apply (CategoryTheory.cancel_epi θ.hom).mp
    rw [hnat γ, hγ']
    simp [Category.assoc]

/-- A morphism representable by open immersions is stabilizer-preserving. -/
theorem isStabilizerPreserving_of_isRepresentableOpenImmersion
    {X Y : StackInGroupoids.{u}} {f : X.Hom Y}
    (hf : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p) f) :
    IsStabilizerPreserving f := by
  rw [isStabilizerPreserving_iff]
  intro T x
  let tι : (schemeStack T).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor :=
    pointTrans Y.toSchPseudofunctor T ((f.app ⟨op T⟩).toFunctor.obj x)
  obtain ⟨R, hR⟩ := hf.2.2 T tι
  obtain ⟨Z, εZ, p, hεp, hpOpen⟩ := hR
  haveI : AlgebraicGeometry.IsOpenImmersion p := hpOpen
  have htobj : (tι.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) =
      (Y.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj
        ((f.app ⟨op T⟩).toFunctor.obj x) := rfl
  let isoT : (tι.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
      (f.app ⟨op T⟩).toFunctor.obj x :=
    (eqToIso htobj).trans
      ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId' ((𝟙 T).op.toLoc) (by simp))).app
        ((f.app ⟨op T⟩).toFunctor.obj x))
  set pairObj : ((f.app ⟨op T⟩).toFunctor.obj x ≅
        (f.app ⟨op T⟩).toFunctor.obj x) →
      Limits.CategoricalPullback (f.app ⟨op T⟩).toFunctor
        (tι.app ⟨op T⟩).toFunctor :=
    fun e => ⟨x, ULift.up (Discrete.mk (𝟙 T)), e.trans isoT.symm⟩ with hpairObjdef
  have htoBase : ∀ β : ((f.app ⟨op T⟩).toFunctor.obj x ≅
        (f.app ⟨op T⟩).toFunctor.obj x),
      R.toBase.app (op T) (R.pointOf (pairObj β)) = 𝟙 T := by
    intro β
    rw [SpaceRep.toBase_app]
    obtain ⟨e⟩ := (R.pointOf_eq_iff).mp (R.pointOf_objOf (R.pointOf (pairObj β)))
    have hsnd : (R.objOf (R.pointOf (pairObj β))).snd =
        ULift.up (Discrete.mk (𝟙 T)) := by
      apply ULift.ext
      apply Discrete.ext
      exact Discrete.eq_of_hom ((Limits.CategoricalPullback.π₂ _ _).mapIso e).hom
    rw [hsnd]
    rfl
  have hσ : ∀ β : ((f.app ⟨op T⟩).toFunctor.obj x ≅
        (f.app ⟨op T⟩).toFunctor.obj x),
      ∃ σ : T ⟶ Z, σ ≫ p = 𝟙 T ∧
        yoneda.map σ = yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv := by
    intro β
    refine ⟨yoneda.preimage (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv), ?_,
      yoneda.map_preimage _⟩
    apply yoneda.map_injective
    calc yoneda.map (yoneda.preimage
            (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv) ≫ p)
        = (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv) ≫ yoneda.map p := by
          rw [yoneda.map_comp, yoneda.map_preimage]
      _ = yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ R.toBase := by
          rw [← hεp]
          have hassoc :
              (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ εZ.inv) ≫
                  (εZ.hom ≫ R.toBase) =
                yonedaEquiv.symm (R.pointOf (pairObj β)) ≫
                  (εZ.inv ≫ εZ.hom) ≫ R.toBase := by
            simp only [Category.assoc]
          rw [hassoc, εZ.inv_hom_id, Category.id_comp]
      _ = yoneda.map (𝟙 T) := by
          apply (CategoryTheory.yonedaEquiv).injective
          have h1 : CategoryTheory.yonedaEquiv
              (yonedaEquiv.symm (R.pointOf (pairObj β)) ≫ R.toBase) =
              R.toBase.app (op T) (R.pointOf (pairObj β)) := by
            rw [CategoryTheory.yonedaEquiv_comp]
            simp
          rw [h1, htoBase β, CategoryTheory.yonedaEquiv_yoneda_map]
  have hpairIso : ∀ β₁ β₂ : ((f.app ⟨op T⟩).toFunctor.obj x ≅
        (f.app ⟨op T⟩).toFunctor.obj x),
      Nonempty (pairObj β₁ ≅ pairObj β₂) := by
    intro β₁ β₂
    obtain ⟨σ₁, hσ₁p, hσ₁eq⟩ := hσ β₁
    obtain ⟨σ₂, hσ₂p, hσ₂eq⟩ := hσ β₂
    have hσσ : σ₁ = σ₂ := (CategoryTheory.cancel_mono p).mp (hσ₁p.trans hσ₂p.symm)
    have hyy : R.pointOf (pairObj β₁) = R.pointOf (pairObj β₂) := by
      have e1 : yonedaEquiv.symm (R.pointOf (pairObj β₁)) =
          yoneda.map σ₁ ≫ εZ.hom := by
        rw [hσ₁eq, Category.assoc, εZ.inv_hom_id, Category.comp_id]
      have e2 : yonedaEquiv.symm (R.pointOf (pairObj β₂)) =
          yoneda.map σ₂ ≫ εZ.hom := by
        rw [hσ₂eq, Category.assoc, εZ.inv_hom_id, Category.comp_id]
      have hsymm : yonedaEquiv.symm (R.pointOf (pairObj β₁)) =
          yonedaEquiv.symm (R.pointOf (pairObj β₂)) := by
        rw [e1, e2, hσσ]
      have h3 := congrArg CategoryTheory.yonedaEquiv hsymm
      simpa using h3
    exact (R.pointOf_eq_iff).mp hyy
  constructor
  · intro α α' hα
    haveI : IsIso α := by
      have := Y.isGroupoid T
      infer_instance
    haveI : IsIso α' := by
      have := Y.isGroupoid T
      infer_instance
    set γ : x ⟶ x := α ≫ (asIso α').inv with hγdef
    have hγ : (f.app ⟨op T⟩).toFunctor.map γ = 𝟙 _ := by
      simp [hγdef, hα]
    let morph : pairObj ((f.app ⟨op T⟩).toFunctor.mapIso (asIso α')) ⟶
        pairObj ((f.app ⟨op T⟩).toFunctor.mapIso (asIso α')) :=
      ⟨γ, 𝟙 _, by
        show (f.app ⟨op T⟩).toFunctor.map γ ≫
            (pairObj ((f.app ⟨op T⟩).toFunctor.mapIso (asIso α'))).iso.hom =
          (pairObj ((f.app ⟨op T⟩).toFunctor.mapIso (asIso α'))).iso.hom ≫
            (tι.app ⟨op T⟩).toFunctor.map (𝟙 _)
        simp [hpairObjdef, hγ, Category.assoc]⟩
    haveI : Subsingleton (pairObj ((f.app ⟨op T⟩).toFunctor.mapIso (asIso α')) ⟶
        pairObj ((f.app ⟨op T⟩).toFunctor.mapIso (asIso α'))) :=
      R.subsingleton_hom (op T) _ _
    have heq : morph = 𝟙 _ := Subsingleton.elim _ _
    have hγid : γ = 𝟙 x := by
      have h4 := congrArg Limits.CategoricalPullback.Hom.fst heq
      simpa [morph] using h4
    calc α = γ ≫ α' := by
          simp [hγdef, Category.assoc]
      _ = α' := by rw [hγid, Category.id_comp]
  · intro α
    haveI : IsIso α := by
      have := Y.isGroupoid T
      infer_instance
    obtain ⟨e⟩ := hpairIso (asIso α) (Iso.refl _)
    refine ⟨e.hom.fst, ?_⟩
    have hsndid : e.hom.snd = 𝟙 _ := Discrete.hom_eq
    have h1 : (pairObj (Iso.refl _)).iso.hom = isoT.inv := by
      show ((Iso.refl _).trans isoT.symm).hom = isoT.inv
      simp
    have h2 : (pairObj (asIso α)).iso.hom = α ≫ isoT.inv := by
      show ((asIso α).trans isoT.symm).hom = α ≫ isoT.inv
      simp
    have hw' : (f.app ⟨op T⟩).toFunctor.map e.hom.fst ≫ isoT.inv = α ≫ isoT.inv := by
      have h := e.hom.w
      rw [hsndid, CategoryTheory.Functor.map_id, Category.comp_id, h1, h2] at h
      exact h
    exact (CategoryTheory.cancel_mono isoT.inv).mp hw'

/-- Quasi-compactness of the presentation quotient map `q` (from its integrality; `q`
need not be flat) and etaleness of the induced quotient map `e` and of its base change
along `q`: the projection `B ×_U V → V` from the scheme pullback is etale (Stacks
Project, Lemma 106.13.5, Tag 0DUQ, and Lemma 39.23.7, Tag 0DT9, the quotient
comparison for invariant rings). Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_etalePullback
    (W0 W : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0) (hW : IsAlgebraicStack W)
    (V0 V : Scheme.{u}) (hV0 : IsAffine V0) (hV : IsAffine V)
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv0 : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (B : Scheme.{u}) (hB : IsAffine B)
    (w0 : StackInGroupoids.Hom W0 (schemeStack B)) (q0 : V0 ⟶ B)
    (hq0int : IsIntegralHom q0)
    (hmod0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π0.vcomp w0)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0))))
    (haff0 : ∀ (C : Scheme.{u}) (_hC : IsAffine C)
      (g : StackInGroupoids.Hom W0 (schemeStack C)),
      ∃! d : B ⟶ C,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) g))
    (g : StackInGroupoids.Hom W0 W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hg_sep : IsRepresentableWith (HoldsViaSome @IsSeparated) g)
    (hg_stab : IsStabilizerPreserving g)
    (e : B ⟶ U)
    (heMod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)))
      (g.vcomp w))) :
    QuasiCompact q ∧ Etale (Limits.pullback.snd e q) ∧ Etale e := by
  haveI : IsIntegralHom q := hq
  obtain ⟨he, -⟩ := wellNighAffine_coarse_etaleAtlas W0 W hW0 hW V0 V hV0 hV π0 v hv0 hv
    U w q hU hmod haff B hB w0 haff0 g hg_et hg_stab e heMod
  haveI : Etale e := he
  exact ⟨inferInstance, inferInstance, he⟩

/-- A presheaf morphism to an algebraic space that is separated on scheme base changes
induces a morphism of stacks representable with separated projections in the intrinsic
sense. Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism`. -/
private theorem isRepresentableWith_isSeparatedHom_of_presheaf
    {Y : Scheme.{u}} {W : AlgSpace.{u}} (a : yoneda.obj Y ⟶ W.obj)
    (ha : MorphismProperty.presheaf @IsSeparated a) :
    IsRepresentableWith IsSeparatedHom
      (HodgeAtoms.Stack.ofPresheafHom a) := by
  refine ⟨(schemeStack Y).isGroupoid, (ofAlgSpace W).isGroupoid, fun T t => ?_⟩
  let τ : yoneda.obj T ⟶ W.obj := homOfStrongTrans t
  have hpb := ha.rep.isPullback' τ
  haveI : IsSeparated (ha.rep.snd τ) := ha.property_snd τ
  obtain ⟨R, eZ, hb⟩ := exists_spaceRep_toBase_eq (X := AlgSpace.ofScheme.obj Y)
    (Y := W) (m := HodgeAtoms.Stack.ofPresheafHom a) (t := t)
    (IsAlgebraicSpace.yoneda_obj (ha.rep.pullback τ)) hpb
  refine ⟨R, ?_⟩
  have hpre : yoneda.preimage ((eqToIso eZ).symm.hom ≫ R.toBase) =
      ha.rep.snd τ := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage, hb]
    simp [eqToHom_trans]
  have heq : (eqToIso eZ).symm.hom ≫ R.toBase = yoneda.map (ha.rep.snd τ) := by
    rw [← yoneda.map_preimage ((eqToIso eZ).symm.hom ≫ R.toBase), hpre]
  haveI : (MorphismProperty.presheaf @IsSeparated.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso (P := @IsSeparated.{u}) (F := yoneda)
  have hsep : MorphismProperty.presheaf @IsSeparated
      ((eqToIso eZ).symm.hom ≫ R.toBase) := by
    rw [heq]
    exact MorphismProperty.relative_map (P := @IsSeparated.{u}) (F := yoneda)
      (f := ha.rep.snd τ) (by infer_instance)
  exact isSeparatedHom_of_presheaf_isSeparated R.toBase
    (((MorphismProperty.presheaf @IsSeparated).cancel_left_of_respectsIso
      (eqToIso eZ).symm.hom R.toBase).mp hsep)

/-- A morphism representable by open immersions is representable with separated
projections in the intrinsic sense, since open immersions are separated. Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism`. -/
private theorem isRepresentableWith_isSeparatedHom_of_isRepresentableOpenImmersion
    {X Y : StackInGroupoids.{u}} {f : X.Hom Y}
    (hf : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p) f) :
    IsRepresentableWith IsSeparatedHom f := by
  refine ⟨X.isGroupoid, Y.isGroupoid, fun T t => ?_⟩
  obtain ⟨R, Z, eZ, p, hpe, hpOpen⟩ := hf.2.2 T t
  haveI : AlgebraicGeometry.IsOpenImmersion p := hpOpen
  refine ⟨R, ?_⟩
  haveI : (MorphismProperty.presheaf @IsSeparated.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso (P := @IsSeparated.{u}) (F := yoneda)
  have hsep : MorphismProperty.presheaf @IsSeparated (eZ.hom ≫ R.toBase) := by
    rw [hpe]
    exact MorphismProperty.relative_map (P := @IsSeparated.{u}) (F := yoneda)
      (f := p) (by infer_instance)
  exact isSeparatedHom_of_presheaf_isSeparated R.toBase
    (((MorphismProperty.presheaf @IsSeparated).cancel_left_of_respectsIso
      eZ.hom R.toBase).mp hsep)

/-- The composite of two morphisms of stacks representable with separated projections
in the intrinsic sense is again representable with separated projections. Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism`. -/
private theorem isRepresentableWith_isSeparatedHom_comp
    {X Y Z : StackInGroupoids.{u}} {f : X.Hom Y} {g : Y.Hom Z}
    (hf : IsRepresentableWith IsSeparatedHom f)
    (hg : IsRepresentableWith IsSeparatedHom g) :
    IsRepresentableWith IsSeparatedHom (f.vcomp g) := by
  refine ⟨hf.1, hg.2.1, fun T t => ?_⟩
  obtain ⟨R, hR⟩ := hg.2.2 T t
  obtain ⟨Q, φ, hfac, hpb⟩ := spaceRep_vcomp_of_representable f g t hf R
  refine ⟨Q, ?_⟩
  rw [hfac]
  exact isSeparatedHom_comp_of_pullbacks φ R.toBase (fun Z z => by
    obtain ⟨W, k, q, h, hq⟩ := hpb Z z
    exact ⟨W, k, q, h, hq⟩) hR

/-- Essential surjectivity of the comparison for the cartesian square: an object of `W`
over `T` together with a `B`-point over `T` having the same `U`-point lifts to an object
of `W0` over `T`. Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_essSurj
    (W0 W : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0) (hW : IsAlgebraicStack W)
    (V0 V : Scheme.{u}) (hV0 : IsAffine V0) (hV : IsAffine V)
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv0 : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (B : Scheme.{u}) (hB : IsAffine B)
    (w0 : StackInGroupoids.Hom W0 (schemeStack B)) (q0 : V0 ⟶ B)
    (hq0int : IsIntegralHom q0)
    (hmod0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π0.vcomp w0)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0))))
    (haff0 : ∀ (C : Scheme.{u}) (_hC : IsAffine C)
      (g : StackInGroupoids.Hom W0 (schemeStack C)),
      ∃! d : B ⟶ C,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) g))
    (g : StackInGroupoids.Hom W0 W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hg_sep : IsRepresentableWith (HoldsViaSome @IsSeparated) g)
    (hg_stab : IsStabilizerPreserving g)
    (e : B ⟶ U)
    (heMod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)))
      (g.vcomp w))) :
    ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩) (b : T ⟶ B),
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = b ≫ e →
      ∃ y0 : W0.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty (((g.app ⟨op T⟩).toFunctor.obj y0) ≅ x) ∧
        pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj y0) = b := by
  exact wellNighAffine_coarse_essSurj W0 W hW0 hW V0 V hV0 hV π0 v hv0 hv U w q hU hmod haff
    B hB w0 haff0 g hg_et hg_stab e heMod

/-- The fibre of the presentation map `q0 : V0 ⟶ B` over a geometric point is a single
orbit of the finite flat groupoid presenting `W0`, where `q0` is the composite of the
presentation `π0` (representable by schemes with finite, flat, locally of finite
presentation, surjective representing projections: Stacks Definition 106.13.1,
Tag 0DUL) and the affine categorical quotient `w0`, up to 2-isomorphism, and `q0` is
integral: two geometric points of the atlas scheme `V0` lying over the same geometric
point of `B` under `q0` have isomorphic images in `W0` (Stacks Lemma 106.13.4,
Tag 0DUP, via Groupoids Lemma 39.23.6, Tag 03BL, for the finite flat groupoid: the
relation morphism to `V0 ×_B V0` is surjective on geometric points, so a point of the
fibre product comes from the relation, and a relation point is an isomorphism in
`W0`). Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism_geom`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism_fibreRelated
    (W0 : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0)
    (V0 : Scheme.{u}) (hV0 : IsAffine V0)
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (hv0 : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0)
    (B : Scheme.{u}) (hB : IsAffine B)
    (w0 : StackInGroupoids.Hom W0 (schemeStack B)) (q0 : V0 ⟶ B)
    (hq0int : IsIntegralHom q0)
    (hmod0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π0.vcomp w0)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0))))
    (haff0 : ∀ (C : Scheme.{u}) (_hC : IsAffine C)
      (g : StackInGroupoids.Hom W0 (schemeStack C)),
      ∃! d : B ⟶ C,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) g))
    (K : Type u) [Field K] [IsAlgClosed K]
    (a b : (schemeStack V0).toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩)
    (hpt : pt (yoneda.obj B)
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0)).app
          ⟨op (Spec (.of K))⟩).toFunctor.obj a) =
      pt (yoneda.obj B)
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0)).app
          ⟨op (Spec (.of K))⟩).toFunctor.obj b)) :
    Nonempty (((π0.app ⟨op (Spec (.of K))⟩).toFunctor.obj a) ≅
      ((π0.app ⟨op (Spec (.of K))⟩).toFunctor.obj b)) := by
  classical
  have hvMap : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        ((@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) :
          MorphismProperty Scheme.{u}) yoneda q) π0 :=
    ⟨hv0.1, hv0.2.1, fun T t => by
      obtain ⟨R, Z, e, p, hcomm, hFin, hFlat, hLfp, hSurj⟩ := hv0.2.2 T t
      exact ⟨R, ⟨Z, T, p, ⟨⟨⟨hFin, hFlat⟩, hLfp⟩, hSurj⟩,
        ⟨Arrow.isoMk e (Iso.refl _) (by simp [hcomm])⟩⟩⟩⟩
  haveI := hV0
  obtain ⟨Rrep, R, hR, ε, G, ht_id, hs_id, hsFin, hsFlat, hsLfp, hsSurj0,
      htFin, htFlat, htLfp, htSurj0⟩ :=
    wellNighAffine_groupoid_data W0 hW0 V0 (hV := hV0) π0 hvMap
  haveI := hR
  let U0 : Scheme.{u} :=
    Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))
  let qcanon : V0 ⟶ U0 :=
    V0.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
      (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom)))
  have hqcanonπ : qcanon = G.source.affineCoequalizerπ G.target := by
    rw [Scheme.Hom.affineCoequalizerπ_def]
    simp only [qcanon, Scheme.isoSpec_hom, Subring.subtype]
  obtain ⟨wcanon, hmodcanon, -⟩ :=
    wellNighAffine_coarse_among_affines W0 hW0 V0 hV0 π0 hv0 Rrep R ε G.source G.target
      G.unit ht_id hs_id G.unit_source G.unit_target hR hsFin hsFlat hsLfp hsSurj0
      htFin htFlat htLfp htSurj0 U0 qcanon rfl (by
        change qcanon ≫ 𝟙 _ = _
        rw [Category.comp_id]
        exact hqcanonπ)
  have hU0 : IsAffine U0 := inferInstanceAs (IsAffine (Spec _))
  obtain ⟨d, hdmod, -⟩ := haff0 U0 hU0 wcanon
  have hqcanon_eq : qcanon = q0 ≫ d := by
    let x : (schemeStack V0).toSchPseudofunctor.obj ⟨op V0⟩ := ⟨⟨𝟙 V0⟩⟩
    obtain ⟨m0⟩ := hmod0
    obtain ⟨mcanon⟩ := hmodcanon
    obtain ⟨md⟩ := hdmod
    have h0 := hom_eq (yoneda.obj B) ((m0.app ⟨op V0⟩).toNatTrans.app x)
    have hcanon := hom_eq (yoneda.obj U0) ((mcanon.app ⟨op V0⟩).toNatTrans.app x)
    have hdpt := hom_eq (yoneda.obj U0)
      ((md.app ⟨op V0⟩).toNatTrans.app ((π0.app ⟨op V0⟩).toFunctor.obj x))
    change pt (yoneda.obj B) ((w0.app ⟨op V0⟩).toFunctor.obj
        ((π0.app ⟨op V0⟩).toFunctor.obj x)) = 𝟙 V0 ≫ q0 at h0
    change pt (yoneda.obj U0) ((wcanon.app ⟨op V0⟩).toFunctor.obj
        ((π0.app ⟨op V0⟩).toFunctor.obj x)) = 𝟙 V0 ≫ qcanon at hcanon
    change pt (yoneda.obj B) ((w0.app ⟨op V0⟩).toFunctor.obj
          ((π0.app ⟨op V0⟩).toFunctor.obj x)) ≫ d =
        pt (yoneda.obj U0) ((wcanon.app ⟨op V0⟩).toFunctor.obj
          ((π0.app ⟨op V0⟩).toFunctor.obj x)) at hdpt
    simpa only [Category.id_comp, Category.assoc] using
      hcanon.symm.trans (hdpt.symm.trans (congrArg (· ≫ d) h0))
  have haPtq : pt (yoneda.obj V0) a ≫ q0 = pt (yoneda.obj V0) b ≫ q0 := hpt
  have hcanon_eq : pt (yoneda.obj V0) a ≫ qcanon = pt (yoneda.obj V0) b ≫ qcanon := by
    rw [hqcanon_eq, ← Category.assoc, ← Category.assoc, haPtq]
  obtain ⟨GS, _ho, _ha, _hs, _ht, -, -, -, hfibre⟩ :=
    groupoidSchemeOfAffineSchemeGroupoid V0 R G hsFin hsFlat hsLfp htFin htFlat htLfp
  obtain ⟨r, hr_t, hr_s⟩ := hfibre K (pt (yoneda.obj V0) a) (pt (yoneda.obj V0) b)
    hcanon_eq
  let ξ : Rrep.space.obj (op (Spec (.of K))) := ε.hom.app (op (Spec (.of K))) r
  let c := Rrep.objOf ξ
  have hsrc : pt (yoneda.obj V0) c.fst = r ≫ G.source := by
    have h1 : Rrep.toSource.app (op (Spec (.of K))) ξ = r ≫ G.source :=
      congrArg (fun k : yoneda.obj R ⟶ yoneda.obj V0 =>
        k.app (op (Spec (.of K))) r) hs_id
    rw [SpaceRep.toSource_app] at h1
    exact h1
  have htgt : pt (yoneda.obj V0) c.snd = r ≫ G.target := by
    have h1 : Rrep.toBase.app (op (Spec (.of K))) ξ = r ≫ G.target :=
      congrArg (fun k : yoneda.obj R ⟶ yoneda.obj V0 =>
        k.app (op (Spec (.of K))) r) ht_id
    rw [SpaceRep.toBase_app] at h1
    exact h1
  have e1 : c.fst = (show (schemeStack V0).toSchPseudofunctor.obj
      ⟨op (Spec (.of K))⟩ from ⟨⟨r ≫ G.source⟩⟩) := by
    rw [← hsrc]
    rfl
  have e2 : c.snd = (show (schemeStack V0).toSchPseudofunctor.obj
      ⟨op (Spec (.of K))⟩ from ⟨⟨r ≫ G.target⟩⟩) := by
    rw [← htgt]
    rfl
  obtain ⟨i⟩ : Nonempty ((π0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
        (show (schemeStack V0).toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩
          from ⟨⟨r ≫ G.source⟩⟩) ≅
      (π0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
        (show (schemeStack V0).toSchPseudofunctor.obj ⟨op (Spec (.of K))⟩
          from ⟨⟨r ≫ G.target⟩⟩)) :=
    ⟨eqToIso (by rw [e1]) ≪≫ c.iso ≪≫ eqToIso (by rw [e2])⟩
  rw [hr_s, hr_t] at i
  have haeq : (show (schemeStack V0).toSchPseudofunctor.obj
      ⟨op (Spec (.of K))⟩ from ⟨⟨pt (yoneda.obj V0) a⟩⟩) = a := pt_injective rfl
  have hbeq : (show (schemeStack V0).toSchPseudofunctor.obj
      ⟨op (Spec (.of K))⟩ from ⟨⟨pt (yoneda.obj V0) b⟩⟩) = b := pt_injective rfl
  exact ⟨eqToIso (congrArg ((π0.app ⟨op (Spec (.of K))⟩).toFunctor.obj) haeq) ≪≫
    i.symm ≪≫ eqToIso (congrArg ((π0.app ⟨op (Spec (.of K))⟩).toFunctor.obj) hbeq)⟩

/-- Geometric-point form of morphism lifting: at every geometric point of `T`, the morphism
`α` lifts to `W0`. Equal `B`-points at a geometric point give isomorphic objects of `W0`
(the fibre of `q0` over a geometric point is one orbit of the presenting groupoid, Stacks
Project, Lemma 106.13.4, Tag 0DUP; see the fibre-related child), and stabilizer
preservation adjusts that isomorphism to hit `α` exactly. Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism_geom
    (W0 W : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0)
    (V0 : Scheme.{u}) (hV0 : IsAffine V0)
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (hv0 : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0)
    (B : Scheme.{u}) (hB : IsAffine B)
    (w0 : StackInGroupoids.Hom W0 (schemeStack B)) (q0 : V0 ⟶ B)
    (hq0int : IsIntegralHom q0)
    (hmod0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π0.vcomp w0)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0))))
    (haff0 : ∀ (C : Scheme.{u}) (_hC : IsAffine C)
      (g : StackInGroupoids.Hom W0 (schemeStack C)),
      ∃! d : B ⟶ C,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) g))
    (g : StackInGroupoids.Hom W0 W)
    (hg_stab : IsStabilizerPreserving g)
    (T : Scheme.{u})
    (y0 y0' : W0.toSchPseudofunctor.obj ⟨op T⟩)
    (α : (g.app ⟨op T⟩).toFunctor.obj y0 ⟶ (g.app ⟨op T⟩).toFunctor.obj y0')
    (β : (w0.app ⟨op T⟩).toFunctor.obj y0 ⟶ (w0.app ⟨op T⟩).toFunctor.obj y0')
    (K : Type u) [Field K] [IsAlgClosed K] (b : Spec (.of K) ⟶ T) :
    ∃ γ : (W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0 ⟶
        (W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0',
      (g.app ⟨op (Spec (.of K))⟩).toFunctor.map γ =
        (g.naturalityObjIso b.op.toLoc y0).hom ≫
          (W.toSchPseudofunctor.map b.op.toLoc).toFunctor.map α ≫
          (g.naturalityObjIso b.op.toLoc y0').inv := by
  obtain ⟨a, ⟨ea⟩⟩ := wellNighAffine_coarse_geometric_injective_atlas_lift W0 hW0 V0 hV0 π0 hv0 K
    ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0)
  obtain ⟨b', ⟨eb⟩⟩ := wellNighAffine_coarse_geometric_injective_atlas_lift W0 hW0 V0 hV0 π0 hv0 K
    ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')
  have hptT : pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj y0) =
      pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj y0') :=
    hom_eq (yoneda.obj B) β
  have hzv : pt (yoneda.obj B)
        ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0)) =
      b ≫ pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj y0) := by
    have h2 : pt (yoneda.obj B)
          ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0)) =
        pt (yoneda.obj B) (((schemeStack B).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
          ((w0.app ⟨op T⟩).toFunctor.obj y0)) :=
      hom_eq (yoneda.obj B) ((w0.naturalityObjIso b.op.toLoc y0).hom)
    have h3 : pt (yoneda.obj B)
          (((schemeStack B).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((w0.app ⟨op T⟩).toFunctor.obj y0)) =
        b ≫ pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj y0) :=
      pt_map (yoneda.obj B) b _
    rw [h2, h3]
  have hzv' : pt (yoneda.obj B)
        ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')) =
      b ≫ pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj y0') := by
    have h2 : pt (yoneda.obj B)
          ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')) =
        pt (yoneda.obj B) (((schemeStack B).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
          ((w0.app ⟨op T⟩).toFunctor.obj y0')) :=
      hom_eq (yoneda.obj B) ((w0.naturalityObjIso b.op.toLoc y0').hom)
    have h3 : pt (yoneda.obj B)
          (((schemeStack B).toSchPseudofunctor.map b.op.toLoc).toFunctor.obj
            ((w0.app ⟨op T⟩).toFunctor.obj y0')) =
        b ≫ pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj y0') :=
      pt_map (yoneda.obj B) b _
    rw [h2, h3]
  have hptK : pt (yoneda.obj B)
        ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0)) =
      pt (yoneda.obj B)
        ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
          ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')) := by
    rw [hzv, hzv', hptT]
  have hmodpt := modification_pointwise_iff.mp hmod0
  have hqa : pt (yoneda.obj B)
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0)).app
          ⟨op (Spec (.of K))⟩).toFunctor.obj a) =
      pt (yoneda.obj B) ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
        ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0)) := by
    calc pt (yoneda.obj B)
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0)).app
            ⟨op (Spec (.of K))⟩).toFunctor.obj a)
        = pt (yoneda.obj B)
            (((π0.vcomp w0).app ⟨op (Spec (.of K))⟩).toFunctor.obj a) :=
          (hmodpt (Spec (.of K)) a).symm
      _ = pt (yoneda.obj B)
            ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
              ((π0.app ⟨op (Spec (.of K))⟩).toFunctor.obj a)) := rfl
      _ = pt (yoneda.obj B) ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0)) :=
          hom_eq (yoneda.obj B) ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.map ea.hom)
  have hqb : pt (yoneda.obj B)
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0)).app
          ⟨op (Spec (.of K))⟩).toFunctor.obj b') =
      pt (yoneda.obj B) ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
        ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')) := by
    calc pt (yoneda.obj B)
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0)).app
            ⟨op (Spec (.of K))⟩).toFunctor.obj b')
        = pt (yoneda.obj B)
            (((π0.vcomp w0).app ⟨op (Spec (.of K))⟩).toFunctor.obj b') :=
          (hmodpt (Spec (.of K)) b').symm
      _ = pt (yoneda.obj B)
            ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
              ((π0.app ⟨op (Spec (.of K))⟩).toFunctor.obj b')) := rfl
      _ = pt (yoneda.obj B) ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.obj
            ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0')) :=
          hom_eq (yoneda.obj B) ((w0.app ⟨op (Spec (.of K))⟩).toFunctor.map eb.hom)
  obtain ⟨ef⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism_fibreRelated
      W0 hW0 V0 hV0 π0 hv0 B hB w0 q0 hq0int hmod0 haff0 K a b'
      (hqa.trans (hptK.trans hqb.symm))
  let e : ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0) ≅
      ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0') :=
    ea.symm.trans (ef.trans eb)
  have hbij := (isStabilizerPreserving_iff g).mp hg_stab (Spec (.of K))
    ((W0.toSchPseudofunctor.map b.op.toLoc).toFunctor.obj y0)
  obtain ⟨a, ha⟩ := hbij.surjective
    (((g.naturalityObjIso b.op.toLoc y0).hom ≫
        (W.toSchPseudofunctor.map b.op.toLoc).toFunctor.map α ≫
        (g.naturalityObjIso b.op.toLoc y0').inv) ≫
      (g.app ⟨op (Spec (.of K))⟩).toFunctor.map e.inv)
  have ha' : (g.app ⟨op (Spec (.of K))⟩).toFunctor.map a =
      ((g.naturalityObjIso b.op.toLoc y0).hom ≫
        (W.toSchPseudofunctor.map b.op.toLoc).toFunctor.map α ≫
        (g.naturalityObjIso b.op.toLoc y0').inv) ≫
      (g.app ⟨op (Spec (.of K))⟩).toFunctor.map e.inv := ha
  refine ⟨a ≫ e.hom, ?_⟩
  rw [Functor.map_comp, ha']
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
  simp

/-- Etale-local form of morphism lifting: after an etale surjective base change `Z ⟶ T`,
the morphism `α` lifts to `W0`. The pullback of the relative diagonal of the representably
etale morphism `g` along the point `(y0, y0', α)` is an etale algebraic space over `T`
representing lifts of `α`; it is separated (the intrinsic separatedness of `g`), and the
geometric-point lifts above say it is surjective over `T`, so an etale presentation by a
scheme `Z` gives the cover and the universal lift (Stacks Project, Lemma 106.13.5,
Tag 0DUQ, and Lemma 106.13.7, Tag 0DUS). Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism_etaleLocal
    (W0 W : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0) (hW : IsAlgebraicStack W)
    (V0 : Scheme.{u}) (hV0 : IsAffine V0)
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (hv0 : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0)
    (B : Scheme.{u}) (hB : IsAffine B)
    (w0 : StackInGroupoids.Hom W0 (schemeStack B)) (q0 : V0 ⟶ B)
    (hq0int : IsIntegralHom q0)
    (hmod0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π0.vcomp w0)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0))))
    (haff0 : ∀ (C : Scheme.{u}) (_hC : IsAffine C)
      (g : StackInGroupoids.Hom W0 (schemeStack C)),
      ∃! d : B ⟶ C,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) g))
    (g : StackInGroupoids.Hom W0 W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hg_sep : IsRepresentableWith (HoldsViaSome @IsSeparated) g)
    (hg_sepHom : IsRepresentableWith IsSeparatedHom g)
    (hg_stab : IsStabilizerPreserving g)
    (T : Scheme.{u})
    (y0 y0' : W0.toSchPseudofunctor.obj ⟨op T⟩)
    (α : (g.app ⟨op T⟩).toFunctor.obj y0 ⟶ (g.app ⟨op T⟩).toFunctor.obj y0')
    (β : (w0.app ⟨op T⟩).toFunctor.obj y0 ⟶ (w0.app ⟨op T⟩).toFunctor.obj y0') :
    ∃ (Z : Scheme.{u}) (p : Z ⟶ T)
      (γZ : (W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y0 ⟶
        (W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y0'),
      Etale p ∧ Surjective p ∧
      (g.app ⟨op Z⟩).toFunctor.map γZ =
        (g.naturalityObjIso p.op.toLoc y0).hom ≫
          (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α ≫
          (g.naturalityObjIso p.op.toLoc y0').inv := by
  apply liftMorphism_etaleLocal_ofGeom_ofRelativeDiagonal g
    (isRepresentableEtale_relativeStackDiagonal hg_et) T y0 y0' α
  intro K _ _ b
  exact wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism_geom
    W0 W hW0 V0 hV0 π0 hv0 B hB w0 q0 hq0int hmod0 haff0 g hg_stab T y0 y0' α β K b

/-- Descent of a lift along an etale cover: a lift of `α` after an etale surjective base
change `p : Z ⟶ T` descends to a lift over `T`. Two lifts of the same morphism agree by
stabilizer preservation (their ratio is an automorphism mapping to the identity), so the
lift over `Z` agrees on overlaps and descends by the stack condition for `W0`. Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism_descent
    (W0 W : StackInGroupoids.{u})
    (g : StackInGroupoids.Hom W0 W)
    (hg_stab : IsStabilizerPreserving g)
    (T : Scheme.{u})
    (y0 y0' : W0.toSchPseudofunctor.obj ⟨op T⟩)
    (α : (g.app ⟨op T⟩).toFunctor.obj y0 ⟶ (g.app ⟨op T⟩).toFunctor.obj y0')
    (Z : Scheme.{u}) (p : Z ⟶ T)
    (γZ : (W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y0 ⟶
      (W0.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y0')
    (hpEt : Etale p) (hpSurj : Surjective p)
    (hγZ : (g.app ⟨op Z⟩).toFunctor.map γZ =
      (g.naturalityObjIso p.op.toLoc y0).hom ≫
        (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α ≫
        (g.naturalityObjIso p.op.toLoc y0').inv) :
    ∃ γ : y0 ⟶ y0', (g.app ⟨op T⟩).toFunctor.map γ = α := by
  classical
  haveI : W0.toSchPseudofunctor.IsPrestack Scheme.fppfTopology :=
    W0.isStack.toIsPrestack
  haveI : W.toSchPseudofunctor.IsPrestack Scheme.fppfTopology :=
    W.isStack.toIsPrestack
  haveI := hpEt
  haveI := hpSurj
  have hR : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology T :=
    Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage p)
  have hfaith : ∀ {B : Scheme.{u}} {a b : W0.toSchPseudofunctor.obj ⟨op B⟩}
      {f₁ f₂ : a ⟶ b},
      (g.app ⟨op B⟩).toFunctor.map f₁ = (g.app ⟨op B⟩).toFunctor.map f₂ → f₁ = f₂ := by
    intro B a b f₁ f₂ h
    have hf₂ : IsIso f₂ := (W0.isGroupoid B).all_isIso f₂
    have hbij := (isStabilizerPreserving_iff g).mp hg_stab B b
    have hr : (g.app ⟨op B⟩).toFunctor.map (inv f₂ ≫ f₁) =
        (g.app ⟨op B⟩).toFunctor.map (𝟙 b) := by
      rw [Functor.map_comp, Functor.map_inv, h, IsIso.inv_hom_id, CategoryTheory.Functor.map_id]
    have hr_id : inv f₂ ≫ f₁ = 𝟙 b := hbij.injective hr
    have h3 : f₂ ≫ (inv f₂ ≫ f₁) = f₂ ≫ 𝟙 b := congrArg (fun t => f₂ ≫ t) hr_id
    simpa only [← Category.assoc, IsIso.hom_inv_id, Category.id_comp, Category.comp_id]
      using h3
  have hex : ∀ {S : Scheme.{u}} (q : S ⟶ T),
      Sieve.generate (Presieve.singleton p) q → ∃ u : S ⟶ Z, u ≫ p = q := by
    intro S q hq
    obtain ⟨Y, u, g0, hg0, hcomp⟩ := hq
    cases hg0
    exact ⟨u, hcomp⟩
  let s : ∀ ⦃S : Scheme.{u}⦄ (q : S ⟶ T), Sieve.generate (Presieve.singleton p) q →
      ((W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj y0 ⟶
        (W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.obj y0') :=
    fun {S} q hq => Pseudofunctor.LocallyDiscreteOpToCat.pullHom γZ
      (Classical.choose (hex q hq)) q q (Classical.choose_spec (hex q hq))
      (Classical.choose_spec (hex q hq))
  have hτγ : (Pseudofunctor.StrongTrans.mapPullHom g) γZ =
      (W.toSchPseudofunctor.map p.op.toLoc).toFunctor.map α := by
    rw [Pseudofunctor.StrongTrans.mapPullHom_def, hγZ]
    simp [Category.assoc]
  have hpull : ∀ {S Y : Scheme.{u}} (f : Y ⟶ T) (u : S ⟶ Y) (q : S ⟶ T) (hu : u ≫ f = q),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom
          ((W.toSchPseudofunctor.map f.op.toLoc).toFunctor.map α) u q q hu hu =
        (W.toSchPseudofunctor.map q.op.toLoc).toFunctor.map α :=
    fun f u q hu => W.toSchPseudofunctor.mapComp'_naturality_2 f.op.toLoc u.op.toLoc
      q.op.toLoc (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, hu]) α
  have hτs : ∀ {S : Scheme.{u}} (q : S ⟶ T) (hq : Sieve.generate (Presieve.singleton p) q),
      (Pseudofunctor.StrongTrans.mapPullHom g) (s q hq) =
        (W.toSchPseudofunctor.map q.op.toLoc).toFunctor.map α := by
    intro S q hq
    have h1 : (Pseudofunctor.StrongTrans.mapPullHom g) (s q hq) =
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom ((Pseudofunctor.StrongTrans.mapPullHom g) γZ)
          (Classical.choose (hex q hq)) q q (Classical.choose_spec (hex q hq))
          (Classical.choose_spec (hex q hq)) :=
      g.mapPullHom_pullHom γZ _ q q _ _
    rw [h1, hτγ]
    exact hpull p _ q _
  have hs : ∀ ⦃S : Scheme.{u}⦄ (q : S ⟶ T) (hq : Sieve.generate (Presieve.singleton p) q)
      ⦃S' : Scheme.{u}⦄ (h : S' ⟶ S) (q' : S' ⟶ T)
      (hq' : Sieve.generate (Presieve.singleton p) q') (e : h ≫ q = q'),
      Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s q hq) h q' q' e e = s q' hq' := by
    intro S q hq S' h q' hq' e
    apply hfaith
    have hτ : (Pseudofunctor.StrongTrans.mapPullHom g)
        (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s q hq) h q' q' e e) =
        (Pseudofunctor.StrongTrans.mapPullHom g) (s q' hq') := by
      calc (Pseudofunctor.StrongTrans.mapPullHom g)
            (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s q hq) h q' q' e e)
          = Pseudofunctor.LocallyDiscreteOpToCat.pullHom ((Pseudofunctor.StrongTrans.mapPullHom g) (s q hq))
              h q' q' e e := g.mapPullHom_pullHom _ _ _ _ _ _
        _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom
              ((W.toSchPseudofunctor.map q.op.toLoc).toFunctor.map α) h q' q' e e := by
            rw [hτs q hq]
        _ = (W.toSchPseudofunctor.map q'.op.toLoc).toFunctor.map α := hpull q h q' e
        _ = (Pseudofunctor.StrongTrans.mapPullHom g) (s q' hq') := (hτs q' hq').symm
    have key : ∀ φ : (W0.toSchPseudofunctor.map q'.op.toLoc).toFunctor.obj y0 ⟶
        (W0.toSchPseudofunctor.map q'.op.toLoc).toFunctor.obj y0',
        (g.app ⟨op S'⟩).toFunctor.map φ =
          (g.naturalityObjIso q'.op.toLoc y0).hom ≫ (Pseudofunctor.StrongTrans.mapPullHom g) φ ≫
            (g.naturalityObjIso q'.op.toLoc y0').inv := by
      intro φ
      rw [Pseudofunctor.StrongTrans.mapPullHom_def]
      simp [Category.assoc]
    rw [key (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s q hq) h q' q' e e),
      key (s q' hq'), hτ]
  obtain ⟨γ, hγ⟩ := Pseudofunctor.IsPrestack.exists_map_eq
    (F := W0.toSchPseudofunctor) (J := Scheme.fppfTopology) hR s hs
  refine ⟨γ, ?_⟩
  apply Pseudofunctor.IsPrestack.hom_ext (F := W.toSchPseudofunctor)
    (J := Scheme.fppfTopology) hR
  intro S q hq
  have h1 : (Pseudofunctor.StrongTrans.mapPullHom g) ((W0.toSchPseudofunctor.map q.op.toLoc).toFunctor.map γ) =
      (W.toSchPseudofunctor.map q.op.toLoc).toFunctor.map α := by
    rw [hγ q hq]
    exact hτs q hq
  rw [(Pseudofunctor.StrongTrans.mapPullHom_map g)] at h1
  exact h1

/-- Morphism lifting for the comparison, for `g` separated in the intrinsic sense: a
morphism in `W` together with a compatible
morphism in the stack of `B` between the images of two objects of `W0` lifts to a
morphism in `W0`. Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism
    (W0 W : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0) (hW : IsAlgebraicStack W)
    (V0 : Scheme.{u}) (hV0 : IsAffine V0)
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (hv0 : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0)
    (B : Scheme.{u}) (hB : IsAffine B)
    (w0 : StackInGroupoids.Hom W0 (schemeStack B)) (q0 : V0 ⟶ B)
    (hq0int : IsIntegralHom q0)
    (hmod0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π0.vcomp w0)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0))))
    (haff0 : ∀ (C : Scheme.{u}) (_hC : IsAffine C)
      (g : StackInGroupoids.Hom W0 (schemeStack C)),
      ∃! d : B ⟶ C,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) g))
    (g : StackInGroupoids.Hom W0 W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hg_sep : IsRepresentableWith (HoldsViaSome @IsSeparated) g)
    (hg_sepHom : IsRepresentableWith IsSeparatedHom g)
    (hg_stab : IsStabilizerPreserving g) :
    ∀ (T : Scheme.{u})
      (y0 y0' : W0.toSchPseudofunctor.obj ⟨op T⟩)
      (α : (g.app ⟨op T⟩).toFunctor.obj y0 ⟶ (g.app ⟨op T⟩).toFunctor.obj y0')
      (β : (w0.app ⟨op T⟩).toFunctor.obj y0 ⟶ (w0.app ⟨op T⟩).toFunctor.obj y0'),
      ∃ γ : y0 ⟶ y0',
        (g.app ⟨op T⟩).toFunctor.map γ = α ∧
        (w0.app ⟨op T⟩).toFunctor.map γ = β := by
  intro T y0 y0' α β
  obtain ⟨Z, p, γZ, hpEt, hpSurj, hγZ⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism_etaleLocal
      W0 W hW0 hW V0 hV0 π0 hv0 B hB w0 q0 hq0int hmod0 haff0 g hg_et hg_sep hg_sepHom
      hg_stab T y0 y0' α β
  obtain ⟨γ, hγ⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism_descent
      W0 W g hg_stab T y0 y0' α Z p γZ hpEt hpSurj hγZ
  exact ⟨γ, hγ, Discrete.hom_eq⟩

/-- The square of `g`, `w0`, `w` and the induced map `e` is 2-cartesian: the comparison
functor from `W0` to the 2-fibre product of `w` and `e` is an equivalence on every test
scheme, with the commutativity cell supplied by the modification `heMod`. Essential
surjectivity is the lift property for the representable etale stabilizer-preserving
morphism `g`, and full faithfulness on fibres is stabilizer preservation (Stacks
Project, Lemma 106.13.5, Tag 0DUQ). Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare
    (W0 W : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0) (hW : IsAlgebraicStack W)
    (V0 V : Scheme.{u}) (hV0 : IsAffine V0) (hV : IsAffine V)
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv0 : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (B : Scheme.{u}) (hB : IsAffine B)
    (w0 : StackInGroupoids.Hom W0 (schemeStack B)) (q0 : V0 ⟶ B)
    (hq0int : IsIntegralHom q0)
    (hmod0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π0.vcomp w0)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0))))
    (haff0 : ∀ (C : Scheme.{u}) (_hC : IsAffine C)
      (g : StackInGroupoids.Hom W0 (schemeStack C)),
      ∃! d : B ⟶ C,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) g))
    (g : StackInGroupoids.Hom W0 W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hg_sep : IsRepresentableWith (HoldsViaSome @IsSeparated) g)
    (hg_sepHom : IsRepresentableWith IsSeparatedHom g)
    (hg_stab : IsStabilizerPreserving g)
    (e : B ⟶ U)
    (heMod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)))
      (g.vcomp w))) :
    HodgeAtoms.Stack.IsTwoCartesian g w0 w
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)) := by
  obtain ⟨cellM⟩ := heMod
  haveI : ∀ a, IsGroupoid ((schemeStack U).toSchPseudofunctor.obj a) :=
    fun a => (schemeStack U).isGroupoid a.as.unop
  haveI : ∀ a, IsIso (cellM.app a) := fun a => Cat.Hom₂.isIso_of_isIso_app _
  have cellIso : @Iso (W0.toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp w)
      (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e))) :=
    (Pseudofunctor.StrongTrans.isoMk (fun a => asIso (cellM.app a))
      (fun f => cellM.naturality f)).symm
  refine ⟨⟨fun T => W.isGroupoid T, fun T => (schemeStack U).isGroupoid T,
    fun T => (schemeStack B).isGroupoid T, W0.toSchPseudofunctor, g, w0,
    cellIso, ?_⟩, rfl, HEq.rfl, HEq.rfl⟩
  intro b
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨?_⟩
    intro X Y f g' hfg'
    haveI : IsGroupoid (W0.toSchPseudofunctor.obj ⟨b⟩) := W0.isGroupoid _
    have h1 : (g.app ⟨b⟩).toFunctor.map f = (g.app ⟨b⟩).toFunctor.map g' := by
      have h := congrArg Limits.CategoricalPullback.Hom.fst hfg'
      rw [Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst,
        Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst] at h
      exact h
    have hbij := (isStabilizerPreserving_iff g).mp hg_stab b.unop X
    have hauto : (g.app ⟨b⟩).toFunctor.map (f ≫ inv g') = 𝟙 _ := by simp [h1]
    have hid : f ≫ inv g' = 𝟙 X :=
      hbij.1 (hauto.trans (((g.app ⟨b⟩).toFunctor.map_id X).symm))
    calc f = (f ≫ inv g') ≫ g' := by simp
      _ = g' := by rw [hid]; simp
  · refine ⟨?_⟩
    intro X Y φ
    obtain ⟨γ, hγ1, hγ2⟩ :=
      wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_liftMorphism
        W0 W hW0 hW V0 hV0 π0 hv0 B hB w0 q0 hq0int hmod0 haff0 g hg_et hg_sep hg_sepHom hg_stab
        b.unop X Y φ.fst φ.snd
    refine ⟨γ, ?_⟩
    apply Limits.CategoricalPullback.hom_ext
    · rw [Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_fst]
      exact hγ1
    · rw [Limits.CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback_obj_map_snd]
      exact hγ2
  · refine ⟨?_⟩
    intro pb
    have hpt : pt (yoneda.obj U) ((w.app ⟨b⟩).toFunctor.obj pb.fst) =
        pt (yoneda.obj B) pb.snd ≫ e := by
      have h1 := hom_eq (yoneda.obj U) pb.iso.hom
      have h2 : pt (yoneda.obj U)
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)).app ⟨b⟩).toFunctor.obj pb.snd) =
          pt (yoneda.obj B) pb.snd ≫ e := rfl
      rw [h1, h2]
    obtain ⟨y0, ⟨e1⟩, hy0⟩ :=
      wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare_essSurj
        W0 W hW0 hW V0 V hV0 hV π0 v hv0 hv U w q hU hq hmod haff B hB w0 q0 hq0int
        hmod0 haff0 g hg_et hg_sep hg_stab e ⟨cellM⟩ b.unop pb.fst
        (pt (yoneda.obj B) pb.snd) hpt
    have hobj : (w0.app ⟨b⟩).toFunctor.obj y0 = pb.snd := by
      apply ULift.ext
      apply Discrete.ext
      exact hy0
    exact ⟨y0, ⟨Limits.CategoricalPullback.mkIso e1 (eqToIso hobj) Discrete.hom_eq⟩⟩

/-- The induced map between affine categorical quotients along a representable etale,
intrinsically separated, stabilizer-preserving morphism of well-nigh affine stacks is etale and the
induced square is 2-cartesian (Stacks Project, Lemma 106.13.5, Tag 0DUQ). Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale
    (W0 W : StackInGroupoids.{u})
    (hW0 : IsAlgebraicStack W0) (hW : IsAlgebraicStack W)
    (V0 V : Scheme.{u}) (hV0 : IsAffine V0) (hV : IsAffine V)
    (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv0 : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (B : Scheme.{u}) (hB : IsAffine B)
    (w0 : StackInGroupoids.Hom W0 (schemeStack B)) (q0 : V0 ⟶ B)
    (hq0int : IsIntegralHom q0)
    (hmod0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π0.vcomp w0)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0))))
    (haff0 : ∀ (C : Scheme.{u}) (_hC : IsAffine C)
      (g : StackInGroupoids.Hom W0 (schemeStack C)),
      ∃! d : B ⟶ C,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) g))
    (g : StackInGroupoids.Hom W0 W)
    (hg_et : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hg_sep : IsRepresentableWith (HoldsViaSome @IsSeparated) g)
    (hg_sepHom : IsRepresentableWith IsSeparatedHom g)
    (hg_stab : IsStabilizerPreserving g)
    (e : B ⟶ U)
    (heMod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)))
      (g.vcomp w))) :
    Etale e ∧ HodgeAtoms.Stack.IsTwoCartesian g w0 w
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)) := by
  obtain ⟨_, _, hEtale⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_etalePullback
      W0 W hW0 hW V0 V hV0 hV π0 v hv0 hv U w q hU hq hmod haff B hB w0 q0 hq0int
      hmod0 haff0 g hg_et hg_sep hg_stab e heMod
  exact ⟨hEtale,
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale_cartesianSquare
      W0 W hW0 hW V0 V hV0 hV π0 v hv0 hv U w q hU hq hmod haff B hB w0 q0 hq0int
      hmod0 haff0 g hg_et hg_sep hg_sepHom hg_stab e heMod⟩

/-- Cartesian etale neighborhood of `y` in `U` cut out by the invariant affine chart of the
pullback. Produces the affine categorical quotient of the open substack and its cartesian
etale square. Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (y : U)
    (κ : Scheme.{u}) (hκ : IsSpecOfField κ) (iV : κ ⟶ V)
    (xκ : W.toSchPseudofunctor.obj ⟨op κ⟩)
    (hxκ : pt (yoneda.obj U) ((w.app ⟨op κ⟩).toFunctor.obj xκ) = iV ≫ q)
    (hbase : y ∈ Set.range (iV ≫ q))
    (VA : Scheme.{u}) (hVA : IsAffine VA)
    (a : yoneda.obj VA ⟶ A.obj)
    (hAet : (MorphismProperty.presheaf (@Etale) a))
    (hAsep : (MorphismProperty.presheaf (@IsSeparated) a))
    (hr : Points.mk ⟨κ, hκ,
        pt A.obj ((h.app ⟨op κ⟩).toFunctor.obj xκ)⟩ ∈ Set.range (Points.map a))
    (κ' : Scheme.{u}) (hκ' : IsSpecOfField κ') (r : κ' ⟶ κ)
    (xκ' : W.toSchPseudofunctor.obj ⟨op κ'⟩) (j : κ' ⟶ VA)
    (hBaseChange : xκ' =
      (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ)
    (hxκ' : pt (yoneda.obj U) ((w.app ⟨op κ'⟩).toFunctor.obj xκ') = r ≫ iV ≫ q)
    (hAchart : pt A.obj ((h.app ⟨op κ'⟩).toFunctor.obj xκ') = a.app (op κ') j)
    (W' : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom W' W)
    (snd : StackInGroupoids.Hom W' (schemeStack VA)) (hW' : IsAlgebraicStack W')
    (comm : Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom a)) (fst.vcomp h)))
    (hCart : HodgeAtoms.Stack.IsTwoCartesian fst snd h
      (HodgeAtoms.Stack.ofPresheafHom a))
    (P : Scheme.{u}) (pV : P ⟶ V) (pW' : StackInGroupoids.Hom (schemeStack P) W')
    (hCartP : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) pW'
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map pV)) fst v)
    (W0 : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W0 W')
    (hW0 : IsAlgebraicStack W0)
    (hι : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p)
      (F := W0.toSchPseudofunctor) (G := W'.toSchPseudofunctor) ι)
    (V0 : Scheme.{u}) (o : V0 ⟶ P) (π0 : StackInGroupoids.Hom (schemeStack V0) W0)
    (z : κ' ⟶ V0)
    (ho : AlgebraicGeometry.IsOpenImmersion o)
    (hCart0 : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack P) π0
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map o)) ι pW')
    (hV0 : IsAffine V0)
    (hπ0 : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0)
    (hUpt : pt (yoneda.obj U)
        ((w.app ⟨op κ'⟩).toFunctor.obj
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).vcomp
              (π0.vcomp (ι.vcomp fst))).app
              ⟨op κ'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ'))))) = r ≫ iV ≫ q)
    (hApt : pt A.obj
        ((h.app ⟨op κ'⟩).toFunctor.obj
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).vcomp
              (π0.vcomp (ι.vcomp fst))).app
              ⟨op κ'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ'))))) =
      a.app (op κ') j) :
    ∃ (B : Scheme.{u}) (e : B ⟶ U) (q0 : V0 ⟶ B)
      (w0 : StackInGroupoids.Hom W0 (schemeStack B)),
      IsAffine B ∧ Etale e ∧ y ∈ Set.range e ∧
      IsIntegralHom q0 ∧ Surjective q0 ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (π0.vcomp w0)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0))) ∧
      (∀ (C : Scheme.{u}) (_hC : IsAffine C)
        (g : StackInGroupoids.Hom W0 (schemeStack C)),
        ∃! d : B ⟶ C,
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) g)) ∧
      HodgeAtoms.Stack.IsTwoCartesian (ι.vcomp fst) w0 w
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)) ∧
      pt (yoneda.obj U)
          ((w.app ⟨op V0⟩).toFunctor.obj
            (((π0.vcomp (ι.vcomp fst)).app ⟨op V0⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 V0))))) = q0 ≫ e := by
  classical
  -- The affine categorical quotient of `W0`, from the groupoid of `π0`.
  have hπ0map : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        ((@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) :
          MorphismProperty Scheme.{u}) yoneda q) π0 := by
    refine ⟨hπ0.1, hπ0.2.1, fun T t => ?_⟩
    obtain ⟨R, Z, eZ, p, hpe, hFin, hFlat, hLfp, hSurj⟩ := hπ0.2.2 T t
    exact ⟨R, ⟨Z, T, p, ⟨⟨⟨hFin, hFlat⟩, hLfp⟩, hSurj⟩,
      ⟨Arrow.isoMk eZ (Iso.refl _) (by simp [hpe])⟩⟩⟩
  haveI : IsAffine V0 := hV0
  obtain ⟨Rrep, R, hR, ε, G, ht_id, hs_id, hsFin, hsFlat, hsLfp, hsSurj,
      htFin, htFlat, htLfp, htSurj⟩ :=
    wellNighAffine_groupoid_data W0 hW0 V0 (hV := hV0) π0 hπ0map
  letI := hR
  set s : R ⟶ V0 := G.source with hsdef
  set t : R ⟶ V0 := G.target with htdef
  set sec : V0 ⟶ R := G.unit with hsecdef
  have hsSec : sec ≫ s = 𝟙 V0 := G.unit_source
  have htSec : sec ≫ t = 𝟙 V0 := G.unit_target
  set B : Scheme.{u} := s.affineCoequalizer t with hBdef
  set q0 : V0 ⟶ B := s.affineCoequalizerπ t with hq0def
  have hBaff : IsAffine B := by
    rw [hBdef]
    infer_instance
  have hq0int : IsIntegralHom q0 := by
    rw [hq0def, Scheme.Hom.affineCoequalizerπ_def]
    exact finite_ff_groupoid_invariants_integral G hsFin hsFlat hsLfp htFin htFlat htLfp
  obtain ⟨w0, hmod0, haff0⟩ :=
    wellNighAffine_coarse_among_affines W0 hW0 V0 hV0 π0 hπ0 Rrep R ε s t sec
      ht_id hs_id hsSec htSec hR hsFin hsFlat hsLfp hsSurj htFin htFlat htLfp htSurj
      B q0 rfl (by simp [hq0def])
  have hq0surj : Surjective q0 :=
    wellNighAffine_coarse_spaces_q_surjective W0 hW0 V0 hV0 π0 hπ0 B w0 q0 hBaff hq0int
      hmod0 haff0
  obtain ⟨e, heMod, _heUniq⟩ := haff0 U hU ((ι.vcomp fst).vcomp w)
  -- Representability and stabilizer properties of `fst` and `ι`.
  obtain ⟨cellW, hlift⟩ := hCart.exists_lift_isEquivalence
  have haSt_et : IsRepresentableWith (HoldsViaSome @Etale)
      (HodgeAtoms.Stack.ofPresheafHom a) :=
    isRepresentableEtale_of_presheaf a hAet
  have hfst_et : IsRepresentableWith (HoldsViaSome @Etale) fst :=
    isRepresentableWith_fst_of_isTwoCartesian hCart haSt_et
  have hP_et : ∀ {S T : Scheme.{u}} (p : S ⟶ T)
      [AlgebraicGeometry.IsOpenImmersion p], Etale p := fun p _ => inferInstance
  have hι_et : IsRepresentableWith (HoldsViaSome @Etale) ι :=
    isRepresentableWith_holdsViaSome_of_isRepresentableOpenImmersion hι hP_et
  have hg_et : IsRepresentableWith (HoldsViaSome @Etale) (ι.vcomp fst) :=
    compositionRepresentable_of_comp
      (fun k l hk hl => by haveI := hk; haveI := hl; infer_instance) ι fst hι_et hfst_et
  have haSt_sep : IsRepresentableWith (HoldsViaSome @IsSeparated)
      (HodgeAtoms.Stack.ofPresheafHom a) :=
    isRepresentableWith_holdsViaSome_isSeparated_of_presheaf a hAsep
  have hfst_sep : IsRepresentableWith (HoldsViaSome @IsSeparated) fst :=
    isRepresentableWith_fst_of_isTwoCartesian hCart haSt_sep
  have hP_sep : ∀ {S T : Scheme.{u}} (p : S ⟶ T)
      [AlgebraicGeometry.IsOpenImmersion p], IsSeparated p := fun p _ => inferInstance
  have hι_sepH : IsRepresentableWith (HoldsViaSome @IsSeparated) ι :=
    isRepresentableWith_holdsViaSome_of_isRepresentableOpenImmersion hι hP_sep
  have hg_sepH : IsRepresentableWith (HoldsViaSome @IsSeparated) (ι.vcomp fst) :=
    compositionRepresentable_of_comp
      (fun k l hk hl => by haveI := hk; haveI := hl; infer_instance) ι fst hι_sepH hfst_sep
  have haSt_sepHom : IsRepresentableWith IsSeparatedHom
      (HodgeAtoms.Stack.ofPresheafHom a) :=
    isRepresentableWith_isSeparatedHom_of_presheaf a hAsep
  have hfst_sepHom : IsRepresentableWith IsSeparatedHom fst :=
    isRepresentableWith_fst_of_isTwoCartesian hCart haSt_sepHom
  have hι_sepHom : IsRepresentableWith IsSeparatedHom ι :=
    isRepresentableWith_isSeparatedHom_of_isRepresentableOpenImmersion hι
  have hg_sepHom : IsRepresentableWith IsSeparatedHom (ι.vcomp fst) :=
    isRepresentableWith_isSeparatedHom_comp hι_sepHom hfst_sepHom
  -- Stabilizer preservation of `fst`, transported from the canonical projection.
  let aSt : StackInGroupoids.Hom (schemeStack VA) (ofAlgSpace A) :=
    HodgeAtoms.Stack.ofPresheafHom a
  let fstc : StackInGroupoids.Hom (twoFibreProductStack h aSt) W :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} h aSt
  have hfstcanon_stab : IsStabilizerPreserving fstc := by
    rw [isStabilizerPreserving_iff]
    intro T x'
    constructor
    · intro γ γ' hγ
      exact Limits.CategoricalPullback.hom_ext hγ Discrete.hom_eq
    · intro α
      exact ⟨⟨α, 𝟙 _, Discrete.hom_eq⟩, rfl⟩
  have hfst_stab : IsStabilizerPreserving fst :=
    isStabilizerPreserving_of_equivalence_comp_iso (fun b => hlift b) hfstcanon_stab
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} h
        (HodgeAtoms.Stack.ofPresheafHom a) fst snd cellW)
  have hι_stab : IsStabilizerPreserving ι :=
    isStabilizerPreserving_of_isRepresentableOpenImmersion hι
  have hg_stab : IsStabilizerPreserving (ι.vcomp fst) := by
    rw [isStabilizerPreserving_iff]
    intro T x
    exact (((isStabilizerPreserving_iff fst).mp hfst_stab) T _).comp
      (((isStabilizerPreserving_iff ι).mp hι_stab) T x)
  obtain ⟨het, hcart⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood_inducedCartesianEtale
      W0 W hW0 hW V0 V hV0 hV π0 v hπ0 hv U w q hU hq hmod haff B hBaff w0 q0 hq0int
      hmod0 haff0 (ι.vcomp fst) hg_et hg_sepH hg_sepHom hg_stab e heMod
  -- The point `y` lies in the image of `e`, via the given point `z`.
  have hy : y ∈ Set.range e := by
    obtain ⟨s, hs⟩ := hbase
    obtain ⟨K, hK, ⟨eκ⟩⟩ := hκ
    have hsub : ∀ a b : κ, a = b := by
      intro a b
      letI := hK.toField
      have h1 : eκ.hom a = eκ.hom b := by
        haveI : ((eκ.hom a : PrimeSpectrum (K : Type u))).asIdeal.IsPrime :=
          ((eκ.hom a : PrimeSpectrum (K : Type u))).isPrime
        haveI : ((eκ.hom b : PrimeSpectrum (K : Type u))).asIdeal.IsPrime :=
          ((eκ.hom b : PrimeSpectrum (K : Type u))).isPrime
        have h2 : ((eκ.hom a : PrimeSpectrum (K : Type u))).asIdeal = ⊥ :=
          Ideal.eq_bot_of_prime _
        have h3 : ((eκ.hom b : PrimeSpectrum (K : Type u))).asIdeal = ⊥ :=
          Ideal.eq_bot_of_prime _
        exact PrimeSpectrum.ext (h2.trans h3.symm)
      have h2 := congrArg (fun t => eκ.inv t) h1
      simpa using h2
    obtain ⟨K', hK', ⟨eκ'⟩⟩ := hκ'
    letI := hK'.toField
    have hne : Nonempty κ' := by
      have h1 : Nonempty (Spec (CommRingCat.of K')) := inferInstance
      obtain ⟨s0⟩ := h1
      exact ⟨eκ'.inv s0⟩
    obtain ⟨pt'⟩ := hne
    set ξ0 : (schemeStack V0).toSchPseudofunctor.obj ⟨op κ'⟩ :=
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).app ⟨op κ'⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 κ'))) with hξ0def
    have hptξ0 : pt (yoneda.obj V0) ξ0 = z := by
      rw [hξ0def]
      rfl
    have h1 : pt (yoneda.obj B)
          ((w0.app ⟨op κ'⟩).toFunctor.obj ((π0.app ⟨op κ'⟩).toFunctor.obj ξ0)) =
        z ≫ q0 := by
      obtain ⟨m0⟩ := hmod0
      calc pt (yoneda.obj B)
            ((w0.app ⟨op κ'⟩).toFunctor.obj ((π0.app ⟨op κ'⟩).toFunctor.obj ξ0))
          = pt (yoneda.obj B) (((π0.vcomp w0).app ⟨op κ'⟩).toFunctor.obj ξ0) := rfl
        _ = pt (yoneda.obj B)
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0)).app
                ⟨op κ'⟩).toFunctor.obj ξ0) :=
            hom_eq (yoneda.obj B) ((m0.app ⟨op κ'⟩).toNatTrans.app ξ0)
        _ = z ≫ q0 := by
            show (pt (yoneda.obj V0) ξ0) ≫ q0 = z ≫ q0
            rw [hptξ0]
    have h2 : pt (yoneda.obj U)
          ((w.app ⟨op κ'⟩).toFunctor.obj
            (((ι.vcomp fst).app ⟨op κ'⟩).toFunctor.obj
              ((π0.app ⟨op κ'⟩).toFunctor.obj ξ0))) = (z ≫ q0) ≫ e := by
      obtain ⟨me⟩ := heMod
      calc pt (yoneda.obj U)
            ((w.app ⟨op κ'⟩).toFunctor.obj
              (((ι.vcomp fst).app ⟨op κ'⟩).toFunctor.obj
                ((π0.app ⟨op κ'⟩).toFunctor.obj ξ0)))
          = pt (yoneda.obj U)
              ((((ι.vcomp fst).vcomp w).app ⟨op κ'⟩).toFunctor.obj
                ((π0.app ⟨op κ'⟩).toFunctor.obj ξ0)) := rfl
        _ = pt (yoneda.obj U)
              (((w0.vcomp (HodgeAtoms.Stack.ofPresheafHom
                  (yoneda.map e))).app ⟨op κ'⟩).toFunctor.obj
                ((π0.app ⟨op κ'⟩).toFunctor.obj ξ0)) :=
            (hom_eq (yoneda.obj U)
              ((me.app ⟨op κ'⟩).toNatTrans.app
                ((π0.app ⟨op κ'⟩).toFunctor.obj ξ0))).symm
        _ = (z ≫ q0) ≫ e := by
            show (pt (yoneda.obj B)
                ((w0.app ⟨op κ'⟩).toFunctor.obj
                  ((π0.app ⟨op κ'⟩).toFunctor.obj ξ0))) ≫ e = (z ≫ q0) ≫ e
            rw [h1]
    have h3 : pt (yoneda.obj U)
          ((w.app ⟨op κ'⟩).toFunctor.obj
            (((ι.vcomp fst).app ⟨op κ'⟩).toFunctor.obj
              ((π0.app ⟨op κ'⟩).toFunctor.obj ξ0))) = r ≫ iV ≫ q := hUpt
    have key : (z ≫ q0) ≫ e = r ≫ iV ≫ q := h2.symm.trans h3
    refine ⟨(z ≫ q0) pt', ?_⟩
    have hval := congrArg (fun f : κ' ⟶ U => f pt') key
    calc e ((z ≫ q0) pt') = (r ≫ iV ≫ q) pt' := hval
      _ = q (iV (r pt')) := rfl
      _ = q (iV s) := by rw [hsub (r pt') s]
      _ = y := hs
  -- The tautological point equation.
  have hptfinal : pt (yoneda.obj U)
        ((w.app ⟨op V0⟩).toFunctor.obj
          (((π0.vcomp (ι.vcomp fst)).app ⟨op V0⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 V0))))) = q0 ≫ e := by
    obtain ⟨m0⟩ := hmod0
    obtain ⟨me⟩ := heMod
    let u0 : (schemeStack V0).toSchPseudofunctor.obj ⟨op V0⟩ :=
      ULift.up (Discrete.mk (𝟙 V0))
    let y0 : W0.toSchPseudofunctor.obj ⟨op V0⟩ := (π0.app ⟨op V0⟩).toFunctor.obj u0
    have h1 : pt (yoneda.obj B) ((w0.app ⟨op V0⟩).toFunctor.obj y0) = q0 := by
      have hm0 := hom_eq (yoneda.obj B) ((m0.app ⟨op V0⟩).toNatTrans.app u0)
      have hq0 : pt (yoneda.obj B)
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0)).app
              ⟨op V0⟩).toFunctor.obj u0) = q0 := by
        show 𝟙 V0 ≫ q0 = q0
        exact CategoryTheory.Category.id_comp q0
      calc pt (yoneda.obj B) ((w0.app ⟨op V0⟩).toFunctor.obj y0)
          = pt (yoneda.obj B) (((π0.vcomp w0).app ⟨op V0⟩).toFunctor.obj u0) := rfl
        _ = pt (yoneda.obj B)
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0)).app
                ⟨op V0⟩).toFunctor.obj u0) := hm0
        _ = q0 := hq0
    have h2m := hom_eq (yoneda.obj U) ((me.app ⟨op V0⟩).toNatTrans.app y0)
    calc pt (yoneda.obj U)
          ((w.app ⟨op V0⟩).toFunctor.obj
            (((π0.vcomp (ι.vcomp fst)).app ⟨op V0⟩).toFunctor.obj u0))
        = pt (yoneda.obj U) ((((ι.vcomp fst).vcomp w).app ⟨op V0⟩).toFunctor.obj y0) :=
          rfl
      _ = pt (yoneda.obj U)
            (((w0.vcomp (HodgeAtoms.Stack.ofPresheafHom
                (yoneda.map e))).app ⟨op V0⟩).toFunctor.obj y0) := h2m.symm
      _ = pt (yoneda.obj B) ((w0.app ⟨op V0⟩).toFunctor.obj y0) ≫ e := rfl
      _ = q0 ≫ e := by rw [h1]
  exact ⟨B, e, q0, w0, hBaff, het, hy, hq0int, hq0surj, hmod0, haff0, hcart, hptfinal⟩

/-- Scheme map `b : B → VA` from the affine categorical property of the open substack's
quotient, using the cartesian etale neighborhood `e : B → U`. Child of
`wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleFactorization
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (y : U)
    (κ : Scheme.{u}) (hκ : IsSpecOfField κ) (iV : κ ⟶ V)
    (xκ : W.toSchPseudofunctor.obj ⟨op κ⟩)
    (hxκ : pt (yoneda.obj U) ((w.app ⟨op κ⟩).toFunctor.obj xκ) = iV ≫ q)
    (hbase : y ∈ Set.range (iV ≫ q))
    (VA : Scheme.{u}) (hVA : IsAffine VA)
    (a : yoneda.obj VA ⟶ A.obj)
    (hAet : (MorphismProperty.presheaf (@Etale) a))
    (hAsep : (MorphismProperty.presheaf (@IsSeparated) a))
    (hr : Points.mk ⟨κ, hκ,
        pt A.obj ((h.app ⟨op κ⟩).toFunctor.obj xκ)⟩ ∈ Set.range (Points.map a))
    (κ' : Scheme.{u}) (hκ' : IsSpecOfField κ') (r : κ' ⟶ κ)
    (xκ' : W.toSchPseudofunctor.obj ⟨op κ'⟩) (j : κ' ⟶ VA)
    (hBaseChange : xκ' =
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (r ≫ iV))).vcomp v).app
        ⟨op κ'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ'))))
    (hxκ' : pt (yoneda.obj U) ((w.app ⟨op κ'⟩).toFunctor.obj xκ') = r ≫ iV ≫ q)
    (hAchart : pt A.obj ((h.app ⟨op κ'⟩).toFunctor.obj xκ') = a.app (op κ') j)
    (W' : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom W' W)
    (snd : StackInGroupoids.Hom W' (schemeStack VA)) (hW' : IsAlgebraicStack W')
    (comm : Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom a)) (fst.vcomp h)))
    (W0 : StackInGroupoids.{u}) (ι : StackInGroupoids.Hom W0 W')
    (hW0 : IsAlgebraicStack W0)
    (hι : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧ AlgebraicGeometry.IsOpenImmersion p)
      (F := W0.toSchPseudofunctor) (G := W'.toSchPseudofunctor) ι)
    (V0 : Scheme.{u}) (π0 : StackInGroupoids.Hom (schemeStack V0) W0) (z : κ' ⟶ V0)
    (hV0 : IsAffine V0)
    (hπ0 : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V0).toSchPseudofunctor) (G := W0.toSchPseudofunctor) π0)
    (hUpt : pt (yoneda.obj U)
        ((w.app ⟨op κ'⟩).toFunctor.obj
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).vcomp
              (π0.vcomp (ι.vcomp fst))).app
              ⟨op κ'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ'))))) = r ≫ iV ≫ q)
    (hApt : pt A.obj
        ((h.app ⟨op κ'⟩).toFunctor.obj
          ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map z)).vcomp
              (π0.vcomp (ι.vcomp fst))).app
              ⟨op κ'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ'))))) =
      a.app (op κ') j)
    (B : Scheme.{u}) (e : B ⟶ U) (q0 : V0 ⟶ B)
    (hB : IsAffine B) (hEt : Etale e)
    (w0 : StackInGroupoids.Hom W0 (schemeStack B))
    (hmod0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π0.vcomp w0)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0))))
    (haff0 : ∀ (C : Scheme.{u}) (_hC : IsAffine C)
      (g : StackInGroupoids.Hom W0 (schemeStack C)),
      ∃! d : B ⟶ C,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))) g))
    (hCart0 : HodgeAtoms.Stack.IsTwoCartesian (ι.vcomp fst) w0 w
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e))) :
    ∃ (b : B ⟶ VA),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map b)))
        (ι.vcomp snd)) ∧
      pt (yoneda.obj VA)
          ((((π0.vcomp (ι.vcomp snd)).app ⟨op V0⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 V0))))) = q0 ≫ b ∧
      ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩) (t : T ⟶ B),
        pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = t ≫ e →
          pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) = a.app (op T) (t ≫ b) := by
  classical
  obtain ⟨b, hbMod, _hbUniq⟩ := haff0 VA hVA (ι.vcomp snd)
  refine ⟨b, hbMod, ?_, ?_⟩
  · obtain ⟨m0⟩ := hmod0
    obtain ⟨mb⟩ := hbMod
    let u0 : (schemeStack V0).toSchPseudofunctor.obj ⟨op V0⟩ := ULift.up (Discrete.mk (𝟙 V0))
    let y0 : W0.toSchPseudofunctor.obj ⟨op V0⟩ := (π0.app ⟨op V0⟩).toFunctor.obj u0
    have h1 : pt (yoneda.obj B) ((w0.app ⟨op V0⟩).toFunctor.obj y0) = q0 := by
      have hm0 := hom_eq (yoneda.obj B) ((m0.app ⟨op V0⟩).toNatTrans.app u0)
      have hq0 : pt (yoneda.obj B)
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0)).app ⟨op V0⟩).toFunctor.obj u0) =
          q0 := by
        show 𝟙 V0 ≫ q0 = q0
        exact Category.id_comp q0
      calc pt (yoneda.obj B) ((w0.app ⟨op V0⟩).toFunctor.obj y0)
          = pt (yoneda.obj B) (((π0.vcomp w0).app ⟨op V0⟩).toFunctor.obj u0) := rfl
        _ = pt (yoneda.obj B)
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q0)).app ⟨op V0⟩).toFunctor.obj u0) :=
            hm0
        _ = q0 := hq0
    have h2 := hom_eq (yoneda.obj VA) ((mb.app ⟨op V0⟩).toNatTrans.app y0)
    have h3 : pt (yoneda.obj VA)
        (((w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map b))).app ⟨op V0⟩).toFunctor.obj
          y0) = pt (yoneda.obj B) ((w0.app ⟨op V0⟩).toFunctor.obj y0) ≫ b := rfl
    calc pt (yoneda.obj VA) ((((π0.vcomp (ι.vcomp snd)).app ⟨op V0⟩).toFunctor.obj u0))
        = pt (yoneda.obj VA) (((ι.vcomp snd).app ⟨op V0⟩).toFunctor.obj y0) := rfl
      _ = pt (yoneda.obj VA)
            (((w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map b))).app ⟨op V0⟩).toFunctor.obj
              y0) := h2.symm
      _ = pt (yoneda.obj B) ((w0.app ⟨op V0⟩).toFunctor.obj y0) ≫ b := h3
      _ = q0 ≫ b := by rw [h1]
  · intro T x t hwt
    obtain ⟨mc⟩ := comm
    obtain ⟨mb⟩ := hbMod
    rcases hCart0 with ⟨⟨_hgrW, _hgrU, _hgrB, apex, fst', snd', comm', hEquiv⟩,
      hapex, hfstEq, hsndEq⟩
    cases hapex
    have hfst' : fst' = ι.vcomp fst := eq_of_heq hfstEq
    have hsnd' : snd' = w0 := eq_of_heq hsndEq
    subst fst'
    subst snd'
    have hEqT := hEquiv (op T)
    let tObj : (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩ := ULift.up (Discrete.mk t)
    have hte : pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) =
        pt (yoneda.obj U)
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)).app ⟨op T⟩).toFunctor.obj tObj) :=
      hwt
    let α : (w.app ⟨op T⟩).toFunctor.obj x ≅
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)).app ⟨op T⟩).toFunctor.obj tObj :=
      { hom := homOfEq (yoneda.obj U) hte
        inv := homOfEq (yoneda.obj U) hte.symm
        hom_inv_id := rfl
        inv_hom_id := rfl }
    let target : Limits.CategoricalPullback (w.app ⟨op T⟩).toFunctor
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e)).app ⟨op T⟩).toFunctor :=
      { fst := x, snd := tObj, iso := α }
    obtain ⟨x0, ⟨eIso⟩⟩ := hEqT.essSurj.mem_essImage target
    let φ1 : ((ι.vcomp fst).app ⟨op T⟩).toFunctor.obj x0 ≅ x :=
      (Limits.CategoricalPullback.π₁ _ _).mapIso eIso
    let φ2 : (w0.app ⟨op T⟩).toFunctor.obj x0 ≅ tObj :=
      (Limits.CategoricalPullback.π₂ _ _).mapIso eIso
    have hw0 : pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj x0) = t :=
      hom_eq (yoneda.obj B) φ2.hom
    have hsnd : pt (yoneda.obj VA) (((ι.vcomp snd).app ⟨op T⟩).toFunctor.obj x0) = t ≫ b := by
      have hm := hom_eq (yoneda.obj VA) ((mb.app ⟨op T⟩).toNatTrans.app x0)
      calc pt (yoneda.obj VA) (((ι.vcomp snd).app ⟨op T⟩).toFunctor.obj x0)
          = pt (yoneda.obj VA)
              (((w0.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map b))).app
                ⟨op T⟩).toFunctor.obj x0) := hm.symm
        _ = pt (yoneda.obj B) ((w0.app ⟨op T⟩).toFunctor.obj x0) ≫ b := rfl
        _ = t ≫ b := by rw [hw0]
    have hcomm := hom_eq A.obj ((mc.app ⟨op T⟩).toNatTrans.app ((ι.app ⟨op T⟩).toFunctor.obj x0))
    have hφ1 := hom_eq A.obj ((h.app ⟨op T⟩).toFunctor.map φ1.hom)
    calc pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x)
        = pt A.obj ((h.app ⟨op T⟩).toFunctor.obj (((ι.vcomp fst).app ⟨op T⟩).toFunctor.obj x0)) :=
          hφ1.symm
      _ = pt A.obj (((fst.vcomp h).app ⟨op T⟩).toFunctor.obj ((ι.app ⟨op T⟩).toFunctor.obj x0)) :=
          rfl
      _ = pt A.obj (((snd.vcomp (HodgeAtoms.Stack.ofPresheafHom a)).app ⟨op T⟩).toFunctor.obj
            ((ι.app ⟨op T⟩).toFunctor.obj x0)) := hcomm.symm
      _ = a.app (op T) (pt (yoneda.obj VA) (((ι.vcomp snd).app ⟨op T⟩).toFunctor.obj x0)) := rfl
      _ = a.app (op T) (t ≫ b) := by rw [hsnd]

/-- Pullback step of `wellNighAffine_coarse_among_spaces_factorization_atPoint`: given the atlas,
the pointed etale neighborhood. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (y : U)
    (hAtlas : ∀ (ptA : Points A.obj),
      ∃ (VA : Scheme.{u}) (a : yoneda.obj VA ⟶ A.obj),
        IsAffine VA ∧
        (MorphismProperty.presheaf (@Etale) a) ∧
        (MorphismProperty.presheaf (@IsSeparated) a) ∧
        ptA ∈ Set.range (Points.map a)) :
    ∃ (B : Scheme.{u}) (e : B ⟶ U) (d : AlgSpace.ofScheme.obj B ⟶ A),
      IsAffine B ∧ Etale e ∧
      y ∈ Set.range e ∧
      (∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩)
          (t : T ⟶ B),
        pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = t ≫ e →
          pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) = (d.hom.app (op T) t)) := by
  classical
  have hqSurj : Surjective q :=
    wellNighAffine_coarse_spaces_q_surjective W hW V hV v hv U w q hU hq hmod haff
  obtain ⟨v₀, hv₀⟩ := hqSurj.surj y
  set κ : Scheme.{u} := Spec (V.residueField v₀) with hκ
  have hκf : IsField (V.residueField v₀) := Field.toIsField _
  let hκi : IsSpecOfField κ := ⟨V.residueField v₀, hκf, ⟨Iso.refl _⟩⟩
  let iV : κ ⟶ V := V.fromSpecResidueField v₀
  let tκ : StackInGroupoids.Hom (schemeStack κ) W :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map iV)).vcomp v
  let xκ : W.toSchPseudofunctor.obj ⟨op κ⟩ :=
    (tκ.app ⟨op κ⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ)))
  set ptA : Points A.obj := Points.mk ⟨κ, hκi,
    pt A.obj ((h.app ⟨op κ⟩).toFunctor.obj xκ)⟩ with hptA
  obtain ⟨VA, a, hVA, hAet, hAsep, hr⟩ := hAtlas ptA
  obtain ⟨W', fst, snd, hW', comm, hCartesian⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etalePullback
      W hW A h VA hVA a hAet
  have hxκ : pt (yoneda.obj U) ((w.app ⟨op κ⟩).toFunctor.obj xκ) = iV ≫ q := by
    classical
    obtain ⟨m⟩ := hmod
    set yκ : (schemeStack V).toSchPseudofunctor.obj ⟨op κ⟩ :=
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map iV)).app ⟨op κ⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 κ))) with hyκ
    have hptV : pt (yoneda.obj V) yκ = iV := by
      rw [hyκ]
      rfl
    have hmodPt : pt (yoneda.obj U) (((v.vcomp w).app ⟨op κ⟩).toFunctor.obj yκ) =
        pt (yoneda.obj U)
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app ⟨op κ⟩).toFunctor.obj yκ) :=
      hom_eq (yoneda.obj U) ((m.app ⟨op κ⟩).toNatTrans.app yκ)
    have hptQ : pt (yoneda.obj U)
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app ⟨op κ⟩).toFunctor.obj yκ) =
          iV ≫ q := by
      show (pt (yoneda.obj V) yκ) ≫ q = iV ≫ q
      rw [hptV]
    calc pt (yoneda.obj U) ((w.app ⟨op κ⟩).toFunctor.obj xκ)
        = pt (yoneda.obj U) (((v.vcomp w).app ⟨op κ⟩).toFunctor.obj yκ) := rfl
      _ = pt (yoneda.obj U)
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app ⟨op κ⟩).toFunctor.obj
              yκ) := hmodPt
      _ = iV ≫ q := hptQ
  have hbase : y ∈ Set.range (iV ≫ q) := by
    obtain ⟨s⟩ := (inferInstance : Nonempty κ)
    have hs : iV s = v₀ := Scheme.fromSpecResidueField_apply v₀ s
    refine ⟨s, ?_⟩
    rw [← hv₀]
    have h2 : (iV ≫ q) s = q v₀ := by
      rw [show (iV ≫ q) s = q (iV s) from rfl, hs]
    exact h2
  obtain ⟨κ', hκ', r, j, hAchart0, P, pV, pW', hCartP,
      W0, ι, V0, o, π0, z, ho, hCartV0, hW0, hι, hV0, hπ0, hUpt, hApt⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine
      W hW V hV v hv U w q hU hq hmod haff A h y κ hκi iV xκ hxκ hbase
        VA hVA a hAet hAsep hr W' fst snd hW' comm hCartesian
  -- The base change of `xκ` along `r` is isomorphic to the `W`-point given by `r ≫ iV`.
  set xκ' : W.toSchPseudofunctor.obj ⟨op κ'⟩ :=
    (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (r ≫ iV))).vcomp v).app
      ⟨op κ'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ'))) with hxκ'def
  have hBaseChange : xκ' =
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (r ≫ iV))).vcomp v).app
        ⟨op κ'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 κ'))) := rfl
  have hxκ' : pt (yoneda.obj U) ((w.app ⟨op κ'⟩).toFunctor.obj xκ') = r ≫ iV ≫ q := by
    obtain ⟨m⟩ := hmod
    set yκ' : (schemeStack V).toSchPseudofunctor.obj ⟨op κ'⟩ :=
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (r ≫ iV))).app ⟨op κ'⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 κ'))) with hyκ'
    have hptV : pt (yoneda.obj V) yκ' = r ≫ iV := by
      rw [hyκ']
      rfl
    have hmodPt : pt (yoneda.obj U) (((v.vcomp w).app ⟨op κ'⟩).toFunctor.obj yκ') =
        pt (yoneda.obj U)
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app ⟨op κ'⟩).toFunctor.obj yκ') :=
      hom_eq (yoneda.obj U) ((m.app ⟨op κ'⟩).toNatTrans.app yκ')
    have hptQ : pt (yoneda.obj U)
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app ⟨op κ'⟩).toFunctor.obj yκ') =
          r ≫ iV ≫ q := by
      show (pt (yoneda.obj V) yκ') ≫ q = r ≫ iV ≫ q
      rw [hptV, Category.assoc]
    calc pt (yoneda.obj U) ((w.app ⟨op κ'⟩).toFunctor.obj xκ')
        = pt (yoneda.obj U) (((v.vcomp w).app ⟨op κ'⟩).toFunctor.obj yκ') := rfl
      _ = pt (yoneda.obj U)
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app ⟨op κ'⟩).toFunctor.obj
              yκ') := hmodPt
      _ = r ≫ iV ≫ q := hptQ
  have hAchart : pt A.obj ((h.app ⟨op κ'⟩).toFunctor.obj xκ') = a.app (op κ') j := by
    rw [← hAchart0]
    let u : (schemeStack κ).toSchPseudofunctor.obj ⟨op κ⟩ := ULift.up (Discrete.mk (𝟙 κ))
    have heq : xκ' = (tκ.app ⟨op κ'⟩).toFunctor.obj
        (((schemeStack κ).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj u) := by
      show (v.app ⟨op κ'⟩).toFunctor.obj
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (r ≫ iV))).app ⟨op κ'⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 κ')))) =
        (v.app ⟨op κ'⟩).toFunctor.obj
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map iV)).app ⟨op κ'⟩).toFunctor.obj
            (((schemeStack κ).toSchPseudofunctor.map r.op.toLoc).toFunctor.obj u))
      congr 1
    have e := (Cat.Hom.toNatIso (tκ.naturality r.op.toLoc)).app u
    apply hom_eq A.obj
    exact (h.app ⟨op κ'⟩).toFunctor.map (eqToHom heq ≫ e.hom)
  set xr : W.toSchPseudofunctor.obj ⟨op κ'⟩ :=
    (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ with hxrdef
  have hBaseChangeR : xr =
      (W.toSchPseudofunctor.map r.op.toLoc).toFunctor.obj xκ := rfl
  have hAchartR : pt A.obj ((h.app ⟨op κ'⟩).toFunctor.obj xr) = a.app (op κ') j :=
    hAchart0
  have hxκr : pt (yoneda.obj U) ((w.app ⟨op κ'⟩).toFunctor.obj xr) = r ≫ iV ≫ q := by
    have hnat := hom_eq (yoneda.obj U)
      (((Cat.Hom.toNatIso (w.naturality r.op.toLoc)).app xκ).hom)
    calc pt (yoneda.obj U) ((w.app ⟨op κ'⟩).toFunctor.obj xr)
        = pt (yoneda.obj U)
            (((W.toSchPseudofunctor.map r.op.toLoc ≫ w.app ⟨op κ'⟩).toFunctor).obj xκ) :=
          rfl
      _ = pt (yoneda.obj U)
            (((w.app ⟨op κ⟩ ≫
              (schemeStack U).toSchPseudofunctor.map r.op.toLoc).toFunctor).obj xκ) :=
          hnat
      _ = r ≫ (iV ≫ q) := congrArg (fun s => r ≫ s) hxκ
  obtain ⟨B, e, q0, w0, hB, hEt, hy, _hq0Int, _hq0Surj, hmod0, haff0, hCart0, _hqe⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleNeighborhood
      W hW V hV v hv U w q hU hq hmod haff A h y κ hκi iV xκ hxκ hbase
        VA hVA a hAet hAsep hr κ' hκ' r xr j hBaseChangeR hxκr hAchartR
        W' fst snd hW' comm hCartesian P pV pW' hCartP W0 ι hW0 hι V0 o π0 z ho hCartV0
        hV0 hπ0 hUpt hApt
  obtain ⟨b, _hFactorMod, _hbChart, hb⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_etaleFactorization
      W hW V hV v hv U w q hU hq hmod haff A h y κ hκi iV xκ hxκ hbase
        VA hVA a hAet hAsep hr κ' hκ' r xκ' j hBaseChange hxκ' hAchart
        W' fst snd hW' comm W0 ι hW0 hι V0 π0 z hV0 hπ0 hUpt hApt B e q0 hB hEt
        w0 hmod0 haff0 hCart0
  refine ⟨B, e, (AlgSpace.homFromSchemeEquiv B A).symm (a.app (op B) b), hB, hEt, hy, ?_⟩
  intro T x t hwt
  have hd : ((AlgSpace.homFromSchemeEquiv B A).symm (a.app (op B) b)).hom.app (op T) t
      = a.app (op T) (t ≫ b) := by
    rw [AlgSpace.homFromSchemeEquiv_symm_app]
    have hnat : A.obj.map t.op (a.app (op B) b) = a.app (op T) (t ≫ b) := by
      have h := congrArg (fun (k : (yoneda.obj VA).obj (op B) ⟶ A.obj.obj (op T)) => k b)
        (a.naturality t.op)
      simp only [CategoryTheory.comp_apply] at h
      rw [show (yoneda.obj VA).map t.op b = t ≫ b from rfl] at h
      exact h.symm
    exact hnat
  rw [hd]
  exact hb T x t hwt

/-- Base change of the integral quotient `q` along an arbitrary map `s : T → U`.
With `P = V ×_U T` the fibre product of `q` and `s`, the projection `p1 : P → T` is integral
and surjective, and the `W`-point over `P` obtained by pulling `v` back along the projection
`P → V` (the image under `v` of the identity point of `P` mapped to `V`) has `w`-image `p1`
followed by `s`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_overlap_cover
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (T : Scheme.{u}) (s : T ⟶ U) :
    IsIntegralHom (Limits.pullback.snd q s) ∧ Surjective (Limits.pullback.snd q s) ∧
      pt (yoneda.obj U) ((w.app ⟨op (Limits.pullback q s)⟩).toFunctor.obj
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Limits.pullback.fst q s))).vcomp v).app
          ⟨op (Limits.pullback q s)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (Limits.pullback q s)))))) =
        Limits.pullback.snd q s ≫ s := by
  have hqSurj : Surjective q :=
    wellNighAffine_coarse_spaces_q_surjective W hW V hV v hv U w q hU hq hmod haff
  classical
  have : IsIntegralHom q := hq
  have : Surjective q := hqSurj
  set P : Scheme.{u} := Limits.pullback q s with hP
  set e1 : P ⟶ V := Limits.pullback.fst q s with he1
  set p1 : P ⟶ T := Limits.pullback.snd q s with hp1
  have hpull : e1 ≫ q = p1 ≫ s := Limits.pullback.condition
  have hp1Int : IsIntegralHom p1 := by
    rw [hp1]
    infer_instance
  have hp1Surj : Surjective p1 := by
    rw [hp1]
    infer_instance
  set tP : StackInGroupoids.Hom (schemeStack P) W :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp v with htP
  set x : W.toSchPseudofunctor.obj ⟨op P⟩ :=
    (tP.app ⟨op P⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 P))) with hx
  refine ⟨hp1Int, hp1Surj, ?_⟩
  obtain ⟨m⟩ := hmod
  set y : (schemeStack V).toSchPseudofunctor.obj ⟨op P⟩ :=
    ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).app ⟨op P⟩).toFunctor.obj
      (ULift.up (Discrete.mk (𝟙 P))) with hy
  have hptV : pt (yoneda.obj V) y = e1 := by
    rw [hy]
    rfl
  have hmodPt : pt (yoneda.obj U)
      (((v.vcomp w).app ⟨op P⟩).toFunctor.obj y) =
      pt (yoneda.obj U)
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app ⟨op P⟩).toFunctor.obj y) := by
    exact hom_eq (yoneda.obj U) ((m.app ⟨op P⟩).toNatTrans.app y)
  have hptQ : pt (yoneda.obj U)
      (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app ⟨op P⟩).toFunctor.obj y) =
      e1 ≫ q := by
    show (pt (yoneda.obj V) y) ≫ q = e1 ≫ q
    rw [hptV]
  have hwxEq : ((w.app ⟨op P⟩).toFunctor.obj x) =
      (((v.vcomp w).app ⟨op P⟩).toFunctor.obj y) := by
    rfl
  calc pt (yoneda.obj U) ((w.app ⟨op P⟩).toFunctor.obj x)
      = pt (yoneda.obj U) (((v.vcomp w).app ⟨op P⟩).toFunctor.obj y) := by rw [hwxEq]
    _ = pt (yoneda.obj U)
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app ⟨op P⟩).toFunctor.obj y) :=
        hmodPt
    _ = e1 ≫ q := hptQ
    _ = p1 ≫ s := hpull

/-- The 2-cartesian pullback stack of `W` over `U` along a flat morphism `eS : S → U`, with
the pulled-back finite flat presentation `P = V ×_U S → W_S`. Child of
`wellNighAffine_coarse_among_spaces_factorization_overlap_descent`. -/
theorem wellNighAffine_coarse_among_spaces_factorization_overlap_descent_pullbackStack
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (S : Scheme.{u}) (hS : IsAffine S) (eS : S ⟶ U) (hFlS : Flat eS) :
    ∃ (Ws : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom Ws W)
      (snd : StackInGroupoids.Hom Ws (schemeStack S)),
      IsAlgebraicStack Ws ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS))) (fst.vcomp w)) ∧
      HodgeAtoms.Stack.IsTwoCartesian fst snd w
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS)) ∧
      ∃ (P : Scheme.{u}) (e1 : P ⟶ V) (p1 : P ⟶ S),
        IsAffine P ∧ IsIntegralHom p1 ∧ Surjective p1 ∧ CategoryTheory.IsPullback e1 p1 q eS ∧
        ∃ (vS : StackInGroupoids.Hom (schemeStack P) Ws),
          IsRepresentableWith
            (fun Y T (r : Y ⟶ yoneda.obj T) =>
              ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
                e.hom ≫ r = yoneda.map p ∧
                IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
            (F := (schemeStack P).toSchPseudofunctor) (G := Ws.toSchPseudofunctor) vS ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (vS.vcomp snd) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (vS.vcomp fst)
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp v)) := by
  classical
  have hqSurj : Surjective q :=
    wellNighAffine_coarse_spaces_q_surjective W hW V hV v hv U w q hU hq hmod haff
  haveI : IsIntegralHom q := hq
  haveI : Surjective q := hqSurj
  haveI : IsAffine V := hV
  haveI : IsAffine S := hS
  haveI : IsAffine U := hU
  let eSSt : StackInGroupoids.Hom (schemeStack S) (schemeStack U) :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS)
  let Ws : StackInGroupoids.{u} := twoFibreProductStack w eSSt
  let fst : StackInGroupoids.Hom Ws W :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} w eSSt
  let snd : StackInGroupoids.Hom Ws (schemeStack S) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} w eSSt
  have hAlg : IsAlgebraicStack Ws :=
    twoFibreProduct_isAlgebraicStack w eSSt hW
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)).isAlgebraicStack
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj S)).isAlgebraicStack
  have hcomm : Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp eSSt) (fst.vcomp w)) :=
    ⟨(twoFibreProductComm w eSSt).inv.as⟩
  have hCart : HodgeAtoms.Stack.IsTwoCartesian fst snd w eSSt :=
    stackTwoFibreProductCartesianCell_isTwoCartesian w eSSt
  set P : Scheme.{u} := Limits.pullback q eS with hPdef
  set e1 : P ⟶ V := Limits.pullback.fst q eS with he1def
  set p1 : P ⟶ S := Limits.pullback.snd q eS with hp1def
  have hpull : e1 ≫ q = p1 ≫ eS := Limits.pullback.condition
  have hPaff : IsAffine P := by
    rw [hPdef]
    infer_instance
  have hp1int : IsIntegralHom p1 := by
    rw [hp1def]
    infer_instance
  have hp1surj : Surjective p1 := by
    rw [hp1def]
    infer_instance
  have hpb : CategoryTheory.IsPullback e1 p1 q eS := by
    rw [he1def, hp1def]
    exact { w := hpull, isLimit' := ⟨Limits.pullbackIsPullback q eS⟩ }
  obtain ⟨m⟩ := hmod
  let F1 : StackInGroupoids.Hom (schemeStack P) (schemeStack U) :=
    ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp v).vcomp w
  let F2 : StackInGroupoids.Hom (schemeStack P) (schemeStack U) :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1)).vcomp eSSt
  have hobjEq : ∀ (T : Scheme.{u}) (x : (schemeStack P).toSchPseudofunctor.obj ⟨op T⟩),
      (F1.app ⟨op T⟩).toFunctor.obj x = (F2.app ⟨op T⟩).toFunctor.obj x := by
    intro T x
    apply ULift.ext
    apply Discrete.ext
    show pt (yoneda.obj U) ((F1.app ⟨op T⟩).toFunctor.obj x) =
      pt (yoneda.obj U) ((F2.app ⟨op T⟩).toFunctor.obj x)
    set t : T ⟶ P := x.down.as with ht
    set yV : (schemeStack V).toSchPseudofunctor.obj ⟨op T⟩ :=
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).app ⟨op T⟩).toFunctor.obj x with hyV
    have hptV : pt (yoneda.obj V) yV = t ≫ e1 := rfl
    have hm := hom_eq (yoneda.obj U) ((m.app ⟨op T⟩).toNatTrans.app yV)
    have hptQ : pt (yoneda.obj U)
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app ⟨op T⟩).toFunctor.obj yV) =
        (t ≫ e1) ≫ q := by
      show (pt (yoneda.obj V) yV) ≫ q = (t ≫ e1) ≫ q
      rw [hptV]
    have hptR : pt (yoneda.obj U) ((F2.app ⟨op T⟩).toFunctor.obj x) =
        (t ≫ p1) ≫ eS := rfl
    calc pt (yoneda.obj U) ((F1.app ⟨op T⟩).toFunctor.obj x)
        = pt (yoneda.obj U) (((v.vcomp w).app ⟨op T⟩).toFunctor.obj yV) := rfl
      _ = pt (yoneda.obj U)
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app ⟨op T⟩).toFunctor.obj yV) :=
          hm
      _ = (t ≫ e1) ≫ q := hptQ
      _ = t ≫ (e1 ≫ q) := CategoryTheory.Category.assoc t e1 q
      _ = t ≫ (p1 ≫ eS) := congrArg (fun s => t ≫ s) hpull
      _ = (t ≫ p1) ≫ eS := (CategoryTheory.Category.assoc t p1 eS).symm
      _ = pt (yoneda.obj U) ((F2.app ⟨op T⟩).toFunctor.obj x) := hptR.symm
  have hcell : @Iso ((schemeStack P).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory F1 F2 :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso (hobjEq b.as.unop x))
        (fun {x y} f => Discrete.hom_eq)))
      (by
        intro a b f
        ext x
        exact Discrete.hom_eq)
  let vS : StackInGroupoids.Hom (schemeStack P) Ws :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} w eSSt
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp v)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1)) hcell
  have hl1 : Nonempty (@Iso ((schemeStack P).toSchPseudofunctor ⟶ W.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (vS.vcomp fst)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp v)) :=
    ⟨TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} w eSSt _ _ hcell⟩
  have hl2 : Nonempty (@Iso ((schemeStack P).toSchPseudofunctor ⟶
        (schemeStack S).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (vS.vcomp snd)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))) :=
    ⟨TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} w eSSt _ _ hcell⟩
  have hmodSnd : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp snd) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))) :=
    ⟨hl2.some.hom.as⟩
  have hmodFst : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp fst)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp v)) :=
    ⟨hl1.some.hom.as⟩
  have hCartV : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack V) vS
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)) fst v := by
    apply presentationPullbackPaste W Ws V S P v (AlgSpace.ofScheme.obj U) w
      (yoneda.map eS) fst snd hCart e1 p1 _ vS hl1 hl2
    intro T x y hxy
    have hmT : pt (yoneda.obj U)
          (((v.vcomp w).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) = x ≫ q := by
      have hm := hom_eq (yoneda.obj U)
        ((m.app ⟨op T⟩).toNatTrans.app (ULift.up (Discrete.mk x)))
      calc pt (yoneda.obj U)
            (((v.vcomp w).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))
          = pt (yoneda.obj U)
              (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map q)).app ⟨op T⟩).toFunctor.obj
                (ULift.up (Discrete.mk x))) := hm
        _ = x ≫ q := rfl
    have heq : x ≫ q = y ≫ eS := hmT.symm.trans hxy
    exact ⟨Limits.pullback.lift x y heq,
      ⟨Limits.pullback.lift_fst x y heq, Limits.pullback.lift_snd x y heq⟩,
      fun t ht => Limits.pullback.hom_ext
        (ht.1.trans (Limits.pullback.lift_fst x y heq).symm)
        (ht.2.trans (Limits.pullback.lift_snd x y heq).symm)⟩
  have hvS : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := Ws.toSchPseudofunctor) vS :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_presentationProperties
      W V hV v hv Ws fst P e1 vS hCartV
  exact ⟨Ws, fst, snd, hAlg, hcomm, hCart, P, e1, p1, hPaff, hp1int, hp1surj, hpb,
    vS, hvS, hmodSnd, hmodFst⟩

/-- Flat descent of the chart map through `p1 : P ⟶ S`: the scheme morphism `φ : P ⟶ T`
giving `g` on `P`-points factors uniquely through `p1`. This is the flat base change of
the invariant-ring equalizer in Stacks Project, Lemma 39.23.5(3) (Tag 03BK), used in the
final paragraph of Lemma 106.13.4 (Tag 0DUP).
Child of `wellNighAffine_coarse_among_spaces_factorization_overlap_descent_baseChangeInitial`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_overlap_descent_baseChangeInitial_chartFactors
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (S : Scheme.{u}) (hS : IsAffine S) (eS : S ⟶ U) (hFlS : Flat eS)
    (Ws : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom Ws W)
    (snd : StackInGroupoids.Hom Ws (schemeStack S))
    (hWsAlg : IsAlgebraicStack Ws)
    (commWs : Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS))) (fst.vcomp w)))
    (hCartWs : HodgeAtoms.Stack.IsTwoCartesian fst snd w
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS)))
    (P : Scheme.{u}) (e1 : P ⟶ V) (p1 : P ⟶ S)
    (hPaff : IsAffine P) (hp1int : IsIntegralHom p1) (hp1surj : Surjective p1)
    (hpull : e1 ≫ q = p1 ≫ eS)
    (vS : StackInGroupoids.Hom (schemeStack P) Ws)
    (hvS : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := Ws.toSchPseudofunctor) vS)
    (hmodSnd : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp snd) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))))
    (hmodFst : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp fst)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp v)))
    (T : Scheme.{u}) (_hT : IsAffine T)
    (g : StackInGroupoids.Hom Ws (schemeStack T))
    (φ : P ⟶ T)
    (hφ : ∀ (Y : Scheme.{u}) (a : Y ⟶ P),
      pt (yoneda.obj T) (((vS.vcomp g).app ⟨op Y⟩).toFunctor.obj
        (show (schemeStack P).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨a⟩⟩)) = a ≫ φ) :
    ∃! d : S ⟶ T, p1 ≫ d = φ := by
  exact wellNighAffine_pullbackStack_chartFactors W hW V hV v hv U w q hU hmod haff S hS eS hFlS
    Ws fst snd hCartWs P e1 p1 hpull vS hvS hmodSnd hmodFst T _hT g φ hφ

/-- Pointwise verification for the descended map: if `d : S ⟶ T` satisfies `p1 ≫ d = φ`
for the chart map `φ` of `g`, then `snd` followed by the stack map of `d` is related by
a modification to `g`, checked on points of `W_S` fppf-locally through the chart `vS`.
Child of `wellNighAffine_coarse_among_spaces_factorization_overlap_descent_baseChangeInitial`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_overlap_descent_baseChangeInitial_pointwise
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (S : Scheme.{u}) (hS : IsAffine S) (eS : S ⟶ U) (hFlS : Flat eS)
    (Ws : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom Ws W)
    (snd : StackInGroupoids.Hom Ws (schemeStack S))
    (hWsAlg : IsAlgebraicStack Ws)
    (commWs : Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS))) (fst.vcomp w)))
    (hCartWs : HodgeAtoms.Stack.IsTwoCartesian fst snd w
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS)))
    (P : Scheme.{u}) (e1 : P ⟶ V) (p1 : P ⟶ S)
    (hPaff : IsAffine P) (hp1int : IsIntegralHom p1) (hp1surj : Surjective p1)
    (hpull : e1 ≫ q = p1 ≫ eS)
    (vS : StackInGroupoids.Hom (schemeStack P) Ws)
    (hvS : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := Ws.toSchPseudofunctor) vS)
    (hmodSnd : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp snd) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))))
    (hmodFst : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp fst)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp v)))
    (T : Scheme.{u}) (_hT : IsAffine T)
    (g : StackInGroupoids.Hom Ws (schemeStack T))
    (φ : P ⟶ T)
    (hφ : ∀ (Y : Scheme.{u}) (a : Y ⟶ P),
      pt (yoneda.obj T) (((vS.vcomp g).app ⟨op Y⟩).toFunctor.obj
        (show (schemeStack P).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨a⟩⟩)) = a ≫ φ)
    (d : S ⟶ T) (hd : p1 ≫ d = φ) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
      g) := by
  classical
  obtain ⟨mSnd⟩ := hmodSnd
  apply modification_pointwise_iff.mpr
  intro B y
  change pt (yoneda.obj T)
      (((snd.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d))).app ⟨op B⟩).toFunctor.obj y) =
    pt (yoneda.obj T) ((g.app ⟨op B⟩).toFunctor.obj y)
  show pt (yoneda.obj S) ((snd.app ⟨op B⟩).toFunctor.obj y) ≫ d =
    pt (yoneda.obj T) ((g.app ⟨op B⟩).toFunctor.obj y)
  let tι : (schemeStack B).toSchPseudofunctor.StrongTrans Ws.toSchPseudofunctor :=
    pointTrans Ws.toSchPseudofunctor B y
  obtain ⟨R, hR⟩ := hvS.2.2 B tι
  obtain ⟨Z, εZ, p, hεp, _, hpFlat, hpLfp, hpSurj⟩ := hR
  haveI : Flat p := hpFlat
  haveI : Surjective p := hpSurj
  set ξ : R.space.obj (op Z) := εZ.hom.app (op Z) (𝟙 Z) with hξdef
  set cZ := R.objOf ξ with hcZdef
  set a : Z ⟶ P := pt (yoneda.obj P) cZ.fst with hadef
  have hsndpt : pt (yoneda.obj B) cZ.snd = p := by
    have h1 : R.toBase.app (op Z) ξ = p := by
      have h2 := congrArg (fun k : yoneda.obj Z ⟶ yoneda.obj B => k.app (op Z) (𝟙 Z)) hεp
      simpa [hξdef] using h2
    rw [SpaceRep.toBase_app] at h1
    exact h1
  have hfst : cZ.fst = (show (schemeStack P).toSchPseudofunctor.obj ⟨op Z⟩ from ⟨⟨a⟩⟩) := rfl
  set yZ : Ws.toSchPseudofunctor.obj ⟨op Z⟩ :=
    (Ws.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj y with hyZdef
  have hyZ : (tι.app ⟨op Z⟩).toFunctor.obj cZ.snd = yZ := by
    have h1 : (tι.app ⟨op Z⟩).toFunctor.obj cZ.snd =
        (Ws.toSchPseudofunctor.map (pt (yoneda.obj B) cZ.snd).op.toLoc).toFunctor.obj y := rfl
    rw [hsndpt] at h1
    exact h1
  have hptGZ : pt (yoneda.obj T) ((g.app ⟨op Z⟩).toFunctor.obj yZ) = a ≫ φ := by
    calc pt (yoneda.obj T) ((g.app ⟨op Z⟩).toFunctor.obj yZ)
        = pt (yoneda.obj T) (((vS.vcomp g).app ⟨op Z⟩).toFunctor.obj cZ.fst) := by
          rw [← hyZ]
          exact (hom_eq (yoneda.obj T)
            ((g.app ⟨op Z⟩).toFunctor.mapIso cZ.iso).hom).symm
      _ = a ≫ φ := by
          rw [hfst]
          exact hφ Z a
  have hptSZ : pt (yoneda.obj S) ((snd.app ⟨op Z⟩).toFunctor.obj yZ) = a ≫ p1 := by
    calc pt (yoneda.obj S) ((snd.app ⟨op Z⟩).toFunctor.obj yZ)
        = pt (yoneda.obj S) (((vS.vcomp snd).app ⟨op Z⟩).toFunctor.obj cZ.fst) := by
          rw [← hyZ]
          exact (hom_eq (yoneda.obj S)
            ((snd.app ⟨op Z⟩).toFunctor.mapIso cZ.iso).hom).symm
      _ = pt (yoneda.obj S)
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1)).app ⟨op Z⟩).toFunctor.obj
              cZ.fst) :=
          hom_eq (yoneda.obj S) ((mSnd.app ⟨op Z⟩).toNatTrans.app cZ.fst)
      _ = a ≫ p1 := rfl
  have hrestrS : pt (yoneda.obj S) ((snd.app ⟨op Z⟩).toFunctor.obj yZ) =
      p ≫ pt (yoneda.obj S) ((snd.app ⟨op B⟩).toFunctor.obj y) := by
    have hnat := hom_eq (yoneda.obj S)
      (((Cat.Hom.toNatIso (snd.naturality p.op.toLoc)).app y).hom)
    calc pt (yoneda.obj S) ((snd.app ⟨op Z⟩).toFunctor.obj yZ)
        = pt (yoneda.obj S)
            (((Ws.toSchPseudofunctor.map p.op.toLoc ≫ snd.app ⟨op Z⟩).toFunctor).obj y) :=
          rfl
      _ = pt (yoneda.obj S)
            (((snd.app ⟨op B⟩ ≫
              (schemeStack S).toSchPseudofunctor.map p.op.toLoc).toFunctor).obj y) := hnat
      _ = p ≫ pt (yoneda.obj S) ((snd.app ⟨op B⟩).toFunctor.obj y) := rfl
  have hrestrT : pt (yoneda.obj T) ((g.app ⟨op Z⟩).toFunctor.obj yZ) =
      p ≫ pt (yoneda.obj T) ((g.app ⟨op B⟩).toFunctor.obj y) := by
    have hnat := hom_eq (yoneda.obj T)
      (((Cat.Hom.toNatIso (g.naturality p.op.toLoc)).app y).hom)
    calc pt (yoneda.obj T) ((g.app ⟨op Z⟩).toFunctor.obj yZ)
        = pt (yoneda.obj T)
            (((Ws.toSchPseudofunctor.map p.op.toLoc ≫ g.app ⟨op Z⟩).toFunctor).obj y) := rfl
      _ = pt (yoneda.obj T)
            (((g.app ⟨op B⟩ ≫
              (schemeStack T).toSchPseudofunctor.map p.op.toLoc).toFunctor).obj y) := hnat
      _ = p ≫ pt (yoneda.obj T) ((g.app ⟨op B⟩).toFunctor.obj y) := rfl
  have hcomp : p ≫ (pt (yoneda.obj S) ((snd.app ⟨op B⟩).toFunctor.obj y) ≫ d) =
      p ≫ pt (yoneda.obj T) ((g.app ⟨op B⟩).toFunctor.obj y) := by
    calc p ≫ (pt (yoneda.obj S) ((snd.app ⟨op B⟩).toFunctor.obj y) ≫ d)
        = pt (yoneda.obj S) ((snd.app ⟨op Z⟩).toFunctor.obj yZ) ≫ d := by
          rw [← CategoryTheory.Category.assoc, ← hrestrS]
      _ = (a ≫ p1) ≫ d := by rw [hptSZ]
      _ = a ≫ φ := by rw [CategoryTheory.Category.assoc, hd]
      _ = pt (yoneda.obj T) ((g.app ⟨op Z⟩).toFunctor.obj yZ) := hptGZ.symm
      _ = p ≫ pt (yoneda.obj T) ((g.app ⟨op B⟩).toFunctor.obj y) := hrestrT
  haveI : CategoryTheory.Epi p := AlgebraicGeometry.Flat.epi_of_flat_of_surjective p
  exact (CategoryTheory.cancel_epi p).mp hcomp

/-- Flat base change of the affine-target initiality of `w` to the pullback stack `W_S` over
`S` (Stacks Project, Lemma 106.12.4 / Tag 0DUJ, applied to Tag 0DUR's uniqueness paragraph).
Child of `wellNighAffine_coarse_among_spaces_factorization_overlap_descent`. -/
theorem wellNighAffine_coarse_among_spaces_factorization_overlap_descent_baseChangeInitial
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (S : Scheme.{u}) (hS : IsAffine S) (eS : S ⟶ U) (hFlS : Flat eS)
    (Ws : StackInGroupoids.{u}) (fst : StackInGroupoids.Hom Ws W)
    (snd : StackInGroupoids.Hom Ws (schemeStack S))
    (hWsAlg : IsAlgebraicStack Ws)
    (commWs : Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS))) (fst.vcomp w)))
    (hCartWs : HodgeAtoms.Stack.IsTwoCartesian fst snd w
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eS)))
    (P : Scheme.{u}) (e1 : P ⟶ V) (p1 : P ⟶ S)
    (hPaff : IsAffine P) (hp1int : IsIntegralHom p1) (hp1surj : Surjective p1)
    (hpull : e1 ≫ q = p1 ≫ eS)
    (vS : StackInGroupoids.Hom (schemeStack P) Ws)
    (hvS : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := Ws.toSchPseudofunctor) vS)
    (hmodSnd : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp snd) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))))
    (hmodFst : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp fst)
      ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map e1)).vcomp v))) :
    ∀ (T : Scheme.{u}) (_hT : IsAffine T)
      (g : StackInGroupoids.Hom Ws (schemeStack T)),
      ∃! d : S ⟶ T,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          g) := by
  intro T hT g
  obtain ⟨φ, hφeq, -⟩ := schemeStackHom_representation (vS.vcomp g)
  have hφ : ∀ (Y : Scheme.{u}) (a : Y ⟶ P),
      pt (yoneda.obj T) (((vS.vcomp g).app ⟨op Y⟩).toFunctor.obj
        (show (schemeStack P).toSchPseudofunctor.obj ⟨op Y⟩ from ⟨⟨a⟩⟩)) = a ≫ φ := by
    intro Y a
    rw [hφeq]
    rfl
  obtain ⟨d, hd, huniq⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_overlap_descent_baseChangeInitial_chartFactors
      W hW V hV v hv U w q hU hq hmod haff S hS eS hFlS Ws fst snd hWsAlg commWs hCartWs
      P e1 p1 hPaff hp1int hp1surj hpull vS hvS hmodSnd hmodFst T hT g φ hφ
  refine ⟨d, ?_, ?_⟩
  · exact wellNighAffine_coarse_among_spaces_factorization_overlap_descent_baseChangeInitial_pointwise
      W hW V hV v hv U w q hU hq hmod haff S hS eS hFlS Ws fst snd hWsAlg commWs hCartWs
      P e1 p1 hPaff hp1int hp1surj hpull vS hvS hmodSnd hmodFst T hT g φ hφ d hd
  · intro d' hd'
    apply huniq
    obtain ⟨m⟩ := hd'
    obtain ⟨mSnd⟩ := hmodSnd
    let idPt : (schemeStack P).toSchPseudofunctor.obj ⟨op P⟩ :=
      show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩
    let y : Ws.toSchPseudofunctor.obj ⟨op P⟩ :=
      (vS.app ⟨op P⟩).toFunctor.obj idPt
    have hSndPt : pt (yoneda.obj S) ((snd.app ⟨op P⟩).toFunctor.obj y) = p1 := by
      have h := hom_eq (yoneda.obj S) ((mSnd.app ⟨op P⟩).toNatTrans.app idPt)
      have hL : pt (yoneda.obj S) (((vS.vcomp snd).app ⟨op P⟩).toFunctor.obj idPt) =
          pt (yoneda.obj S) ((snd.app ⟨op P⟩).toFunctor.obj y) := rfl
      have hR : pt (yoneda.obj S)
            (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1)).app ⟨op P⟩).toFunctor.obj idPt) =
          𝟙 P ≫ p1 := rfl
      rw [hL, hR, Category.id_comp] at h
      exact h
    have h := hom_eq (yoneda.obj T) ((m.app ⟨op P⟩).toNatTrans.app y)
    have hL : pt (yoneda.obj T)
          (((snd.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d'))).app ⟨op P⟩).toFunctor.obj y) =
        pt (yoneda.obj S) ((snd.app ⟨op P⟩).toFunctor.obj y) ≫ d' := rfl
    have hR : pt (yoneda.obj T) ((g.app ⟨op P⟩).toFunctor.obj y) =
        pt (yoneda.obj T) (((vS.vcomp g).app ⟨op P⟩).toFunctor.obj idPt) := rfl
    rw [hL, hSndPt, hR] at h
    have hφid := hφ P (𝟙 P)
    rw [Category.id_comp] at hφid
    -- the point `idPt` is the `⟨⟨𝟙 P⟩⟩` point used in `hφ`
    have hid : (show (schemeStack P).toSchPseudofunctor.obj ⟨op P⟩ from ⟨⟨𝟙 P⟩⟩) = idPt := rfl
    rw [hid] at hφid
    rw [hφid] at h
    exact h

/-- Equalizer conclusion over the pullback stack: two maps `S → A` agreeing with the map from
`W_S` on all its points are equal, using the equalizer scheme of the two maps, its
affineness, and the base-changed initiality. Child of
`wellNighAffine_coarse_among_spaces_factorization_overlap_descent`. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_overlap_descent_equalizer
    (Ws : StackInGroupoids.{u})
    (hWsAlg : IsAlgebraicStack Ws)
    (P : Scheme.{u}) (hPaff : IsAffine P)
    (vS : StackInGroupoids.Hom (schemeStack P) Ws)
    (hvS : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack P).toSchPseudofunctor) (G := Ws.toSchPseudofunctor) vS)
    (S : Scheme.{u}) (hS : IsAffine S)
    (snd : StackInGroupoids.Hom Ws (schemeStack S))
    (p1 : P ⟶ S) (hp1int : IsIntegralHom p1) (hp1surj : Surjective p1)
    (hmodSnd : Nonempty (Pseudofunctor.StrongTrans.Modification
      (vS.vcomp snd) (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p1))))
    (haffS : ∀ (T : Scheme.{u}) (_hT : IsAffine T)
      (g : StackInGroupoids.Hom Ws (schemeStack T)),
      ∃! d : S ⟶ T,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          g))
    (A : AlgSpace.{u}) (hWsA : StackInGroupoids.Hom Ws (ofAlgSpace A))
    (f g : yoneda.obj S ⟶ A.obj)
    (hpt : ∀ (T : Scheme.{u}) (y : Ws.toSchPseudofunctor.obj ⟨op T⟩),
      pt A.obj ((hWsA.app ⟨op T⟩).toFunctor.obj y) =
        f.app (op T) (pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)) ∧
      pt A.obj ((hWsA.app ⟨op T⟩).toFunctor.obj y) =
        g.app (op T) (pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y))) :
    f = g := by
  classical
  let d₁ : AlgSpace.ofScheme.obj S ⟶ A :=
    (AlgSpace.homFromSchemeEquiv S A).symm (f.app (op S) (𝟙 S))
  let d₂ : AlgSpace.ofScheme.obj S ⟶ A :=
    (AlgSpace.homFromSchemeEquiv S A).symm (g.app (op S) (𝟙 S))
  have hd₁app : ∀ (T : Scheme.{u}) (t : T ⟶ S), d₁.hom.app (op T) t = f.app (op T) t := by
    intro T t
    rw [AlgSpace.homFromSchemeEquiv_symm_app]
    have h := congrArg (fun (k : (yoneda.obj S).obj (op S) ⟶ A.obj.obj (op T)) => k (𝟙 S))
      (f.naturality t.op)
    simp only [CategoryTheory.comp_apply] at h
    rw [show (yoneda.obj S).map t.op (𝟙 S) = t from rfl] at h
    exact h.symm
  have hd₂app : ∀ (T : Scheme.{u}) (t : T ⟶ S), d₂.hom.app (op T) t = g.app (op T) t := by
    intro T t
    rw [AlgSpace.homFromSchemeEquiv_symm_app]
    have h := congrArg (fun (k : (yoneda.obj S).obj (op S) ⟶ A.obj.obj (op T)) => k (𝟙 S))
      (g.naturality t.op)
    simp only [CategoryTheory.comp_apply] at h
    rw [show (yoneda.obj S).map t.op (𝟙 S) = t from rfl] at h
    exact h.symm
  have hd₁ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom d₁.hom)) hWsA) := by
    apply modification_pointwise_iff.mpr
    intro T y
    change pt A.obj (((snd.vcomp (HodgeAtoms.Stack.ofPresheafHom d₁.hom)).app
        ⟨op T⟩).toFunctor.obj y) =
      pt A.obj ((hWsA.app ⟨op T⟩).toFunctor.obj y)
    show d₁.hom.app (op T) (pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)) =
      pt A.obj ((hWsA.app ⟨op T⟩).toFunctor.obj y)
    rw [hd₁app]
    exact ((hpt T y).1).symm
  have hd₂ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom d₂.hom)) hWsA) := by
    apply modification_pointwise_iff.mpr
    intro T y
    change pt A.obj (((snd.vcomp (HodgeAtoms.Stack.ofPresheafHom d₂.hom)).app
        ⟨op T⟩).toFunctor.obj y) =
      pt A.obj ((hWsA.app ⟨op T⟩).toFunctor.obj y)
    show d₂.hom.app (op T) (pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)) =
      pt A.obj ((hWsA.app ⟨op T⟩).toFunctor.obj y)
    rw [hd₂app]
    exact ((hpt T y).2).symm
  have hpt' : ∀ (T : Scheme.{u}) (y : Ws.toSchPseudofunctor.obj ⟨op T⟩),
      pt A.obj ((hWsA.app ⟨op T⟩).toFunctor.obj y) =
        d₁.hom.app (op T) (pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)) ∧
      pt A.obj ((hWsA.app ⟨op T⟩).toFunctor.obj y) =
        d₂.hom.app (op T) (pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)) := by
    intro T y
    rw [hd₁app, hd₂app]
    exact hpt T y
  obtain ⟨E, ι, w', hMono, hSurj, hClosed, hmodw', hEqd⟩ :=
    wellNighAffine_coarse_spaces_equalizer_factorization
      Ws hWsAlg P hPaff vS hvS S snd p1 hS hp1int hmodSnd A hWsA d₁ d₂ hd₁ hd₂ hpt' hp1surj
  have hEaff : IsAffine E :=
    wellNighAffine_coarse_spaces_surj_mono_affine E S ι hMono hSurj hClosed hS
  obtain ⟨dd, hdd, -⟩ := haffS E hEaff w'
  haveI : CategoryTheory.Mono ι := hMono
  have hddι : dd ≫ ι = 𝟙 S := by
    have hid : Nonempty (Pseudofunctor.StrongTrans.Modification
        (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 S)))) snd) := by
      apply modification_pointwise_iff.mpr
      intro T y
      change pt (yoneda.obj S)
          (((snd.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 S)))).app
            ⟨op T⟩).toFunctor.obj y) =
        pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)
      show (pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)) ≫ (𝟙 S) =
        pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)
      exact Category.comp_id _
    have hcomp : Nonempty (Pseudofunctor.StrongTrans.Modification
        (snd.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (dd ≫ ι)))) snd) := by
      apply modification_pointwise_iff.mpr
      intro T y
      obtain ⟨m1⟩ := hdd
      obtain ⟨m2⟩ := hmodw'
      have h1 := hom_eq (yoneda.obj E) ((m1.app ⟨op T⟩).toNatTrans.app y)
      have h2 := hom_eq (yoneda.obj S) ((m2.app ⟨op T⟩).toNatTrans.app y)
      change pt (yoneda.obj S)
          (((snd.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (dd ≫ ι)))).app
            ⟨op T⟩).toFunctor.obj y) =
        pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)
      show ((pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)) ≫ dd) ≫ ι =
        pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)
      calc ((pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)) ≫ dd) ≫ ι
          = (pt (yoneda.obj E) ((w'.app ⟨op T⟩).toFunctor.obj y)) ≫ ι :=
            congrArg (fun s => s ≫ ι) h1
        _ = pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y) := h2
    exact ((haffS S hS snd).unique hid hcomp).symm
  have hEq : yoneda.map ι ≫ f = yoneda.map ι ≫ g := by
    have h := congrArg (fun k : AlgSpace.ofScheme.obj E ⟶ A => k.hom) hEqd
    ext X t
    obtain ⟨T⟩ := X
    have hh := congrArg (fun k : yoneda.obj E ⟶ A.obj => k.app (op T) t) h
    change f.app (op T) (t ≫ ι) = g.app (op T) (t ≫ ι)
    rw [← hd₁app, ← hd₂app]
    exact hh
  calc f = (𝟙 (yoneda.obj S)) ≫ f := (Category.id_comp f).symm
    _ = (yoneda.map (dd ≫ ι)) ≫ f := by rw [hddι]; simp
    _ = yoneda.map dd ≫ (yoneda.map ι ≫ f) := by rw [yoneda.map_comp, Category.assoc]
    _ = yoneda.map dd ≫ (yoneda.map ι ≫ g) := by rw [hEq]
    _ = (yoneda.map (dd ≫ ι)) ≫ g := by rw [← Category.assoc, ← yoneda.map_comp]
    _ = g := by rw [hddι]; simp

/-- Uniqueness of two maps to an algebraic space on one affine scheme flat over `U`.
This is the uniqueness step after flat base change in Tag 0DUR. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_overlap_descent
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (S : Scheme.{u}) (hS : IsAffine S) (eS : S ⟶ U) (hFlS : Flat eS)
    (f g : yoneda.obj S ⟶ A.obj)
    (hf : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩)
      (t : T ⟶ S),
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = t ≫ eS →
        pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) = f.app (op T) t)
    (hg : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩)
      (t : T ⟶ S),
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = t ≫ eS →
        pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) = g.app (op T) t) :
    f = g := by
  obtain ⟨Ws, fst, snd, hWsAlg, commWs, hCartWs, P, e1, p1, hPaff, hp1int, hp1surj,
      hpull, vS, hvS, hmodSnd, hmodFst⟩ :=
    wellNighAffine_coarse_among_spaces_factorization_overlap_descent_pullbackStack
      W hW V hV v hv U w q hU hq hmod haff S hS eS hFlS
  have haffS := wellNighAffine_coarse_among_spaces_factorization_overlap_descent_baseChangeInitial
    W hW V hV v hv U w q hU hq hmod haff S hS eS hFlS Ws fst snd hWsAlg commWs hCartWs
    P e1 p1 hPaff hp1int hp1surj hpull.toCommSq.w vS hvS hmodSnd hmodFst
  have hptWs : ∀ (T : Scheme.{u}) (y : Ws.toSchPseudofunctor.obj ⟨op T⟩),
      pt A.obj (((fst.vcomp h).app ⟨op T⟩).toFunctor.obj y) =
        f.app (op T) (pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)) ∧
      pt A.obj (((fst.vcomp h).app ⟨op T⟩).toFunctor.obj y) =
        g.app (op T) (pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y)) := by
    intro T y
    obtain ⟨m⟩ := commWs
    have hm := hom_eq (yoneda.obj U) ((m.app ⟨op T⟩).toNatTrans.app y)
    have hwt : pt (yoneda.obj U)
        ((w.app ⟨op T⟩).toFunctor.obj ((fst.app ⟨op T⟩).toFunctor.obj y)) =
        pt (yoneda.obj S) ((snd.app ⟨op T⟩).toFunctor.obj y) ≫ eS := hm.symm
    exact ⟨hf T _ _ hwt, hg T _ _ hwt⟩
  exact wellNighAffine_coarse_among_spaces_factorization_overlap_descent_equalizer
    Ws hWsAlg P hPaff vS hvS S hS snd p1 hp1int hp1surj hmodSnd haffS A (fst.vcomp h)
    f g hptWs

/-- Under the finite flat presentation, integral composite, and affine-target universal
property in the hypotheses, a map to an algebraic space factors after an étale
neighborhood of each point of U. The conclusion states the factorization on every
scheme-valued point lying over that neighborhood. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_atPoint
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (y : U) :
    ∃ (B : Scheme.{u}) (e : B ⟶ U) (d : AlgSpace.ofScheme.obj B ⟶ A),
      IsAffine B ∧ Etale e ∧
      y ∈ Set.range e ∧
      (∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩)
          (t : T ⟶ B),
        pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = t ≫ e →
          pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) = (d.hom.app (op T) t)) := by
  have hAtlas : ∀ (ptA : Points A.obj),
      ∃ (VA : Scheme.{u}) (a : yoneda.obj VA ⟶ A.obj),
        IsAffine VA ∧
        (MorphismProperty.presheaf (@Etale) a) ∧
      (MorphismProperty.presheaf (@IsSeparated) a) ∧
        ptA ∈ Set.range (Points.map a) :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_atlas A
  exact wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback
    W hW V hV v hv U w q hU hq hmod haff A h y hAtlas

/-- Under the same hypotheses, local maps to an algebraic space that factor the
map from W on their respective pullbacks agree whenever their maps to U agree. -/
private theorem wellNighAffine_coarse_among_spaces_factorization_overlap
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A))
    (I : Type u) (B : I → Scheme.{u})
    (e : ∀ i, B i ⟶ U)
    (d : ∀ i, AlgSpace.ofScheme.obj (B i) ⟶ A)
    (hB : ∀ i, IsAffine (B i))
    (hEt : ∀ i, Etale (e i))
    (hCover : ∀ p : Points (yoneda.obj U),
      ∃ i, p ∈ Set.range (Points.map (AlgSpace.ofScheme.map (e i)).hom))
    (hFactor : ∀ i (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩)
        (t : T ⟶ B i),
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = t ≫ e i →
        pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) = (d i).hom.app (op T) t) :
    ∀ i j (T : Scheme.{u}) (tᵢ : T ⟶ B i) (tⱼ : T ⟶ B j),
      tᵢ ≫ e i = tⱼ ≫ e j →
        (d i).hom.app (op T) tᵢ = (d j).hom.app (op T) tⱼ := by
  intro i j T tᵢ tⱼ hEqU
  let S : Scheme.{u} := Limits.pullback (e i) (e j)
  let pᵢ : S ⟶ B i := Limits.pullback.fst (e i) (e j)
  let pⱼ : S ⟶ B j := Limits.pullback.snd (e i) (e j)
  let eS : S ⟶ U := pᵢ ≫ e i
  have hS : IsAffine S := by infer_instance
  have hFlS : Flat eS := by infer_instance
  let f : yoneda.obj S ⟶ A.obj := yoneda.map pᵢ ≫ (d i).hom
  let g : yoneda.obj S ⟶ A.obj := yoneda.map pⱼ ≫ (d j).hom
  have hf : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩)
      (t : T ⟶ S),
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = t ≫ eS →
        pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) = f.app (op T) t := by
    intro T x t hwt
    have hwtᵢ : pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) =
        (t ≫ pᵢ) ≫ e i := by simpa [eS, Category.assoc] using hwt
    change pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) =
      (d i).hom.app (op T) (t ≫ pᵢ)
    exact hFactor i T x (t ≫ pᵢ) hwtᵢ
  have hg : ∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩)
      (t : T ⟶ S),
      pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = t ≫ eS →
        pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) = g.app (op T) t := by
    intro T x t hwt
    have hproj : pᵢ ≫ e i = pⱼ ≫ e j := Limits.pullback.condition
    have hwtⱼ : pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) =
        (t ≫ pⱼ) ≫ e j := by
      calc
        _ = t ≫ eS := hwt
        _ = (t ≫ pᵢ) ≫ e i := by simp [eS, Category.assoc]
        _ = t ≫ (pᵢ ≫ e i) := Category.assoc _ _ _
        _ = t ≫ (pⱼ ≫ e j) := congrArg (fun r => t ≫ r) hproj
        _ = (t ≫ pⱼ) ≫ e j := (Category.assoc _ _ _).symm
    change pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) =
      (d j).hom.app (op T) (t ≫ pⱼ)
    exact hFactor j T x (t ≫ pⱼ) hwtⱼ
  have hfg := wellNighAffine_coarse_among_spaces_factorization_overlap_descent
    W hW V hV v hv U w q hU hq hmod haff A h S hS eS hFlS f g hf hg
  let t : T ⟶ S := Limits.pullback.lift tᵢ tⱼ hEqU
  have hti : t ≫ pᵢ = tᵢ := Limits.pullback.lift_fst tᵢ tⱼ hEqU
  have htj : t ≫ pⱼ = tⱼ := Limits.pullback.lift_snd tᵢ tⱼ hEqU
  have hApp := congrArg (fun k : yoneda.obj S ⟶ A.obj => k.app (op T) t) hfg
  change ((yoneda.map pᵢ ≫ (d i).hom).app (op T) t) =
    ((yoneda.map pⱼ ≫ (d j).hom).app (op T) t) at hApp
  have hLeft : (yoneda.map pᵢ ≫ (d i).hom).app (op T) t =
      (d i).hom.app (op T) (t ≫ pᵢ) := by rfl
  have hRight : (yoneda.map pⱼ ≫ (d j).hom).app (op T) t =
      (d j).hom.app (op T) (t ≫ pⱼ) := by rfl
  rw [hLeft, hRight, hti, htj] at hApp
  exact hApp

/-- The local factorization data in the existence proof for an algebraic-space target. -/
@[blueprint "well_nigh_affine_coarse_among_spaces_local_factorization"]
theorem wellNighAffine_coarse_among_spaces_local_factorization
    (W : StackInGroupoids.{u})
    (hW : IsAlgebraicStack W)
    (V : Scheme.{u}) (hV : IsAffine V)
    (v : StackInGroupoids.Hom (schemeStack V) W)
    (hv : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack V).toSchPseudofunctor) (G := W.toSchPseudofunctor) v)
    (U : Scheme.{u}) (w : StackInGroupoids.Hom W (schemeStack U)) (q : V ⟶ U)
    (hU : IsAffine U) (hq : IsIntegralHom q)
    (hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (v.vcomp w)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map q))))
    (haff : ∀ (A : Scheme.{u}) (_hA : IsAffine A)
      (h : StackInGroupoids.Hom W (schemeStack A)),
      ∃! d : U ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map d)))
          h))
    (A : AlgSpace.{u}) (h : StackInGroupoids.Hom W (ofAlgSpace A)) :
    ∃ (I : Type u) (B : I → Scheme.{u}) (e : ∀ i, B i ⟶ U)
        (d : ∀ i, AlgSpace.ofScheme.obj (B i) ⟶ A),
      (∀ i, IsAffine (B i)) ∧
      (∀ i, Etale (e i)) ∧
      (∀ p : Points (yoneda.obj U),
        ∃ i, p ∈ Set.range (Points.map (AlgSpace.ofScheme.map (e i)).hom)) ∧
      (∀ i j (T : Scheme.{u}) (tᵢ : T ⟶ B i) (tⱼ : T ⟶ B j),
        tᵢ ≫ e i = tⱼ ≫ e j →
          (d i).hom.app (op T) tᵢ = (d j).hom.app (op T) tⱼ) ∧
      (∀ i (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩)
          (t : T ⟶ B i),
        pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = t ≫ e i →
          pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) = (d i).hom.app (op T) t) := by
  classical
  have hPointwise : ∀ y : U,
      ∃ (B : Scheme.{u}) (e : B ⟶ U) (d : AlgSpace.ofScheme.obj B ⟶ A),
        IsAffine B ∧ Etale e ∧
        y ∈ Set.range e ∧
        (∀ (T : Scheme.{u}) (x : W.toSchPseudofunctor.obj ⟨op T⟩)
            (t : T ⟶ B),
          pt (yoneda.obj U) ((w.app ⟨op T⟩).toFunctor.obj x) = t ≫ e →
            pt A.obj ((h.app ⟨op T⟩).toFunctor.obj x) = (d.hom.app (op T) t)) := by
    intro y
    exact wellNighAffine_coarse_among_spaces_factorization_atPoint
      W hW V hV v hv U w q hU hq hmod haff A h y
  choose B e d hB hEt hCoverOnScheme hFactor using hPointwise
  have hPointRep : ∀ p : Points (yoneda.obj U), ∃ y : U, schemePoint U y = p := by
    intro p
    obtain ⟨a, rfl⟩ := Points.exists_rep p
    have hres : ∀ {S Y : Scheme.{u}}, IsSpecOfField S → ∀ f : S ⟶ Y,
        ∃ (y : Y) (k : S ⟶ Spec (Y.residueField y)),
          k ≫ Y.fromSpecResidueField y = f := by
      intro S Y hS f
      obtain ⟨K, hK, ⟨e⟩⟩ := hS
      let _ := hK.toField
      have h := Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField
        K Y (e.inv ≫ f)
      exact ⟨_, e.hom ≫ Spec.map _, by rw [Category.assoc, h, Iso.hom_inv_id_assoc]⟩
    obtain ⟨y, k, hk⟩ := hres a.isSpecOfField a.x
    refine ⟨y, ?_⟩
    rw [schemePoint_eq]
    apply (points_mk_eq_iff (X := yoneda.obj U)).2
    refine ⟨a.S, a.isSpecOfField, k, 𝟙 a.S, ?_⟩
    simp only [yoneda_obj_map, op_id, unop_id, Quiver.Hom.unop_op,
      Category.id_comp]
    exact hk
  have hSchemePointMap {B : Scheme.{u}} (f : B ⟶ U) (y : B) :
      Points.map (AlgSpace.ofScheme.map f).hom (schemePoint B y) = schemePoint U (f y) := by
    change Points.map (yoneda.map f) (schemePoint B y) = schemePoint U (f y)
    simp only [schemePoint_eq, Points.map_mk]
    refine Points.sound ⟨Spec (B.residueField y),
      ⟨B.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (f.residueFieldMap y), ?_⟩
    simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
      Category.id_comp]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f y).symm
  have hCover : ∀ p : Points (yoneda.obj U),
      ∃ i, p ∈ Set.range (Points.map (AlgSpace.ofScheme.map (e i)).hom) := by
    intro p
    obtain ⟨y, hpy⟩ := hPointRep p
    obtain ⟨b, hby⟩ := hCoverOnScheme y
    refine ⟨y, ⟨schemePoint (B y) b, ?_⟩⟩
    rw [hSchemePointMap, hby, hpy]
  have hOverlap := wellNighAffine_coarse_among_spaces_factorization_overlap
    W hW V hV v hv U w q hU hq hmod haff A h U B e d
    hB hEt hCover hFactor
  exact ⟨U, B, e, d, hB, hEt, hCover, hOverlap, hFactor⟩

end HodgeAtoms.Stack
