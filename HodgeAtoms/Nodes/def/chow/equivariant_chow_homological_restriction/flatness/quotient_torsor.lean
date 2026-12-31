module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.torsor_dm
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_comparison
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Pt" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
set_option quotPrecheck false in
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

set_option backward.isDefEq.respectTransparency false in
/-- The marked atlas of a quotient is the pullback of the neutral section of the classifying stack,
and that section pulls every classifying map back to the total space of its torsor. -/
private theorem exists_atlas_torsor_square {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] [QuasiCompact G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    ∃ t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X,
      IsTwoCartesian (stackActionQuotientAtlasMap G X A).left (OnBase X).toBase
        (stackActionQuotientForget G X A).left t ∧
      ∀ {B : Over S} (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
        (c : StackInGroupoids.Hom (schemeStack B.left)
          (quotientStackOver G.X (Over.mk (𝟙 S))).X),
        Nonempty ((c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
          (show (quotientStackOver G.X (Over.mk (𝟙 S))).X.toSchPseudofunctor.obj ⟨op B.left⟩ from
            SliceExtension.mk B.hom P)) →
        IsTwoCartesian (schemeStackMap P.E.hom) (schemeStackMap P.π.left) t c := by
  obtain ⟨Φ, hΦ, θ, -, full, ess⟩ := markedUnit_cartesian G X A
  obtain ⟨k, t, sq, ht, eK, -⟩ := stackActionQuotient_unit_naturalSquare G X A Φ hΦ full ess
  obtain ⟨σ⟩ := stackActionQuotientAtlasMap_iso_of_total G X A k Φ θ eK
  refine ⟨t, isTwoCartesian_of_iso_top_bot σ (Iso.refl _) sq, ?_⟩
  let a : StackInGroupoids.Hom (schemeStack S) (quotientStackOver G.X (Over.mk (𝟙 S))).X :=
    quotientAtlasMap G.X (Over.mk (𝟙 S))
  obtain ⟨N, s, hs, _, ha⟩ := quotientAtlasMap_point G.X (Over.mk (𝟙 S)) (𝟙 S)
  obtain ⟨i⟩ := torsor_classifyingMap_total_iso G N a ⟨eqToIso ha⟩ t ht
  have := (quotientStackOver G.X (Over.mk (𝟙 S))).X.isGroupoid S
  have m := (i.hom.as.app ⟨op S⟩).toNatTrans.app ⟨⟨s.left⟩⟩
  have h₁ : s.left ≫ N.π.left = 𝟙 S := congrArg CommaMorphism.left hs
  have h₂ : s.left ≫ N.E.hom = 𝟙 S := (Over.w s).trans (Category.id_comp _)
  have compare : ∀ (x y : S ⟶ S), x = 𝟙 S → y = 𝟙 S →
      ((a.app ⟨op S⟩).toFunctor.obj ⟨⟨x⟩⟩ ⟶ (t.app ⟨op S⟩).toFunctor.obj ⟨⟨y⟩⟩) →
      Nonempty ((a.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩ ≅
        (t.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩) := by
    rintro _ _ rfl rfl f
    have : IsIso f := IsGroupoid.all_isIso f
    exact ⟨asIso f⟩
  obtain ⟨j⟩ := compare _ _ h₁ h₂ m
  intro B P c hc
  exact torsor_total_isTwoCartesian G.X P c hc N s hs t ⟨j.symm ≪≫ eqToIso ha⟩

/-- The marked atlas of the quotient by a split torus of rank `r` pulls back along every map from
a scheme to a smooth surjection of schemes of relative dimension `r`. -/
theorem exists_quotientAtlas_torsor (W : FppfSliceStack Pt)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) W.val) {B : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack B) (stackActionQuotient Tgrp W A).X) :
    ∃ (E : Scheme.{u}) (π : E ⟶ B) (b : StackInGroupoids.Hom (schemeStack E) (OnBase W).X),
      Surjective π ∧ SmoothOfRelativeDimension r π ∧
        IsTwoCartesian b (schemeStackMap π) (stackActionQuotientAtlasMap Tgrp W A).left a := by
  have hd : SmoothOfRelativeDimension r (Grp.X Tgrp).hom :=
    splitTorusGroup_smoothOfRelativeDimension (k := k) r
  have hsm : Smooth (Grp.X Tgrp).hom :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hd).1
  let v : StackInGroupoids.Hom (OnBase W).X (stackActionQuotient Tgrp W A).X :=
    (stackActionQuotientAtlasMap Tgrp W A).left
  obtain ⟨t, hv, ht⟩ := exists_atlas_torsor_square Tgrp W A
  let q := stackActionQuotientForget Tgrp W A
  let c := a.vcomp q.left
  let x := (a.app ⟨op B⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (B ⟶ B)) from ⟨⟨𝟙 B⟩⟩)
  let y := (q.left.app ⟨op B⟩).toFunctor.obj x
  let s := SliceExtension.g y
  let P : QuotientStackObj (Grp.X Tgrp) (Over.mk (𝟙 Pt)) (Over.mk s) :=
    (SliceExtension.base_eq y).symm ▸ y.1.fiber
  have hP := ht P c ⟨eqToIso (SliceExtension.mk_eta y).symm⟩
  let p : StackInGroupoids.Hom (twoFibreProductStack v a) (OnBase W).X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v a
  let l : StackInGroupoids.Hom (twoFibreProductStack v a) (schemeStack B) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v a
  have hsquare : IsTwoCartesian p l v a :=
    ⟨stackTwoFibreProductCartesianSquare v a, rfl, HEq.rfl, HEq.rfl⟩
  have hout : IsTwoCartesian (p.vcomp (OnBase W).toBase) l t c :=
    isTwoCartesian_paste_left (isTwoCartesian_swap hv) hsquare rfl rfl
  obtain ⟨e, he, ⟨i, hi⟩, -⟩ := exists_apex_equivalence_both_edges hP hout
  have hfe : e.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mpr fun T => he (op T)
  obtain ⟨j⟩ := nonempty_iso_of_modification_isIso i hi
  exact ⟨P.E.left, P.π.left, e.vcomp p, P.isTorsor.isSurjective,
    @fppfTorsor_smoothOfRelativeDimension _ (Grp.X Tgrp) _ _ _ P.act P.π P.isTorsor r hd,
    isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot j (Iso.refl _)
      (isTwoCartesian_swap (isTwoCartesian_vcomp_fiberwiseEquiv hfe hsquare)))⟩

end HodgeAtoms.Stack
