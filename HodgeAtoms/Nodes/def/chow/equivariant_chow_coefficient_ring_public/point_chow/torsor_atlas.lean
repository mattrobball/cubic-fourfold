module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.detection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.integral_lift
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.to_point

public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_pure_dim

import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.unit_torsor_square
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_dimension_step.scheme_stack_map_points
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- An étale atlas of a split torus quotient lifts to an étale atlas of the
source over a smooth surjective scheme of the torus relative dimension. -/
theorem exists_torusQuotient_atlas_pullback (V : AffineEquivariantDMStack k r)
    {A : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack A)
      (stackActionQuotient Tgrp V.stack V.action).X)
    (he : IsRepresentableWith (HoldsViaSome @Etale) a)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) a) :
    let Q := stackActionQuotient Tgrp V.stack V.action
    let σ := Q.str ((a.app ⟨op A⟩).toFunctor.obj
      (show ULift.{u+1} (Discrete (A ⟶ A)) from ⟨⟨𝟙 A⟩⟩))
    ∃ (E : Scheme.{u}) (f : E ⟶ A) (b : StackInGroupoids.Hom (schemeStack E) V.toStackOver.X),
      Surjective f ∧ SmoothOfRelativeDimension r f ∧
      IsRepresentableWith (HoldsViaSome @Etale) b ∧
      IsRepresentableWith (HoldsViaSome @Surjective) b ∧
      yoneda.preimage (homOfStrongTrans (b.vcomp V.toStackOver.toBase)) = f ≫ σ := by
  intro Q σ
  let q := stackActionQuotientForget Tgrp V.stack V.action
  let c := a.vcomp q.left
  let x := (a.app ⟨op A⟩).toFunctor.obj
    (show ULift.{u+1} (Discrete (A ⟶ A)) from ⟨⟨𝟙 A⟩⟩)
  let y := (q.left.app ⟨op A⟩).toFunctor.obj x
  let s := SliceExtension.g y
  let P : QuotientStackObj (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k)))) (Over.mk s) :=
    (SliceExtension.base_eq y).symm ▸ y.1.fiber
  have hsσ : s = σ := StackOver.Hom.str_app q A x
  have hd : SmoothOfRelativeDimension r (Grp.X Tgrp).hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := k) r
  have hsm : Smooth (Grp.X Tgrp).hom :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hd).1
  obtain ⟨v, t, hv, ht⟩ := exists_common_unit_torsor_square Tgrp V.stack V.action
  have hP := ht P c ⟨eqToIso (SliceExtension.mk_eta y).symm⟩
  let W := twoFibreProductStack v a
  let p : StackInGroupoids.Hom W V.toStackOver.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u+1,u} v a
  let l : StackInGroupoids.Hom W (schemeStack A) :=
    TauCeti.Stack.twoFiberProduct.snd.{u+1,u} v a
  have hsquare : IsTwoCartesian p l v a :=
    ⟨stackTwoFibreProductCartesianSquare v a, rfl, HEq.rfl, HEq.rfl⟩
  have hout : IsTwoCartesian (A := W) (B := schemeStack (Spec (CommRingCat.of k)))
      (C := schemeStack A) (D := (quotientStackOver (Grp.X Tgrp) (Over.mk (𝟙 (Spec (CommRingCat.of k))))).X)
      (p.vcomp V.toStackOver.toBase) l t c :=
    isTwoCartesian_paste_left (isTwoCartesian_swap hv) hsquare rfl rfl
  obtain ⟨e, heqv, _, j, _⟩ := exists_apex_equivalence_both_edges hP hout
  have he' : ∀ T, (e.app T).toFunctor.IsEquivalence := fun T => heqv T.as
  let E := e.equivalenceOfIsEquivalence
  let b : StackInGroupoids.Hom (schemeStack P.E.left) V.toStackOver.X := e.vcomp p
  refine ⟨P.E.left, P.π.left, b, P.isTorsor.isSurjective,
    @fppfTorsor_smoothOfRelativeDimension _ (Grp.X Tgrp) _ _ _ P.act P.π P.isTorsor r hd,
    (isRepresentableWith_fst_of_isTwoCartesian hsquare he).comp_equivalence E,
    (isRepresentableWith_fst_of_isTwoCartesian hsquare hs).comp_equivalence E, ?_⟩
  have h := comp_preimage_homOfStrongTrans (b.vcomp V.toStackOver.toBase) (𝟙 P.E.left)
  rw [Category.id_comp] at h
  refine h.trans ?_
  have hj := (j.app ⟨op P.E.left⟩).toNatTrans.app
    (show ULift.{u+1} (Discrete (P.E.left ⟶ P.E.left)) from ⟨⟨𝟙 P.E.left⟩⟩)
  have hpt := hom_eq (yoneda.obj (Spec (CommRingCat.of k))) hj
  refine hpt.trans ?_
  rw [HodgeAtoms.schemeStackMap_def]
  change 𝟙 P.E.left ≫ P.E.hom = P.π.left ≫ σ
  rw [Category.id_comp, ← hsσ]
  exact (Over.w P.π).symm

end HodgeAtoms.Stack
