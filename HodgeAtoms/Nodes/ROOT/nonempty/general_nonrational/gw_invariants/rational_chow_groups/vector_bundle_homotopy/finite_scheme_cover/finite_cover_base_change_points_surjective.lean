module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Topology.Inseparable
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_surjective_geom_point_lift
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.closed_substack_etale_descent_scheme_test_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.base_change_rep_etale
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

attribute [local instance] CategoryTheory.uliftCategory

universe u

local notation "schemeOverAsStack" Z =>
  StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (Over.hom Z)))

/-- The range of the `Z`-side projection points map of the base change in
`finite_cover_base_change_points_surjective` is exactly the preimage of the point support of
`W` under the points map of `p`. -/
private theorem finite_cover_base_change_points_surjective_range {B : Scheme.{u}}
    (X : StackOver B)
    (Z : Over B)
    (p : StackOver.Hom (schemeOverAsStack Z) X)
    (W : IntegralClosedSubstack X)
    (UW : Scheme.{u})
    (uw : StackInGroupoids.Hom (schemeStack UW) W.W.toStack)
    (het : IsRepresentableWith (HoldsViaSome @Etale) uw)
    (hsj : IsRepresentableWith (HoldsViaSome @Surjective) uw)
    (S : Scheme.{u})
    (R : SpaceRep p.left
      (Pseudofunctor.StrongTrans.vcomp uw (W.W.inclusionOver X).left))
    (e : yoneda.obj S ≅ R.space) :
    Set.range (Classical.choose (exists_continuous_points_map_mk
        (HodgeAtoms.schemeStackMap (yoneda.preimage (e.hom ≫ R.toSource))))) =
      (Classical.choose (exists_continuous_points_map_mk p.left)) ⁻¹'
        Set.range (Classical.choose
          (exists_continuous_points_map_mk (W.W.inclusionOver X).left)) := by
  set ψ := Classical.choose (exists_continuous_points_map_mk
    (HodgeAtoms.schemeStackMap (yoneda.preimage (e.hom ≫ R.toSource)))) with hψdef
  set pF := Classical.choose (exists_continuous_points_map_mk p.left) with hpdef
  set iF := Classical.choose (exists_continuous_points_map_mk
    (W.W.inclusionOver X).left) with hidef
  obtain ⟨-, hψmk⟩ := Classical.choose_spec (exists_continuous_points_map_mk
    (HodgeAtoms.schemeStackMap (yoneda.preimage (e.hom ≫ R.toSource))))
  obtain ⟨-, hpmk⟩ := Classical.choose_spec (exists_continuous_points_map_mk p.left)
  obtain ⟨-, himk⟩ := Classical.choose_spec (exists_continuous_points_map_mk
    (W.W.inclusionOver X).left)
  rw [← hψdef] at hψmk
  rw [← hpdef] at hpmk
  rw [← hidef] at himk
  apply Set.Subset.antisymm
  · -- Forward containment: a point of `S` maps into the preimage, via `R.objOf`.
    rintro _ ⟨a, rfl⟩
    obtain ⟨a_rep, ha_rep⟩ := StackPoints.exists_rep a
    obtain ⟨L, hL, ⟨⟨s_mor⟩⟩⟩ := a_rep
    set r : R.space.obj (op L) := e.hom.app (op L) s_mor with hrdef
    set c := R.objOf r with hcdef
    have hptfst : pt (yoneda.obj Z.left) c.fst =
        s_mor ≫ yoneda.preimage (e.hom ≫ R.toSource) := by
      calc pt (yoneda.obj Z.left) c.fst = R.toSource.app (op L) r :=
            (R.toSource_app (op L) r).symm
        _ = (e.hom ≫ R.toSource).app (op L) s_mor := rfl
        _ = (yoneda.map (yoneda.preimage (e.hom ≫ R.toSource))).app (op L) s_mor := by
            rw [yoneda.map_preimage]
        _ = s_mor ≫ yoneda.preimage (e.hom ≫ R.toSource) := rfl
    have hfst : c.fst = ⟨⟨s_mor ≫ yoneda.preimage (e.hom ≫ R.toSource)⟩⟩ :=
      ULift.ext (Discrete.ext hptfst)
    have hobj : ((HodgeAtoms.schemeStackMap (yoneda.preimage (e.hom ≫ R.toSource))).app
        ⟨op L⟩).toFunctor.obj ⟨⟨s_mor⟩⟩ = c.fst := by
      apply pt_injective
      rw [hptfst]
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
    have hψa : ψ a = Quot.mk _ ⟨L, hL, c.fst⟩ := by
      have h1 : ψ a = Quot.mk _ ⟨L, hL,
          ((HodgeAtoms.schemeStackMap (yoneda.preimage (e.hom ≫ R.toSource))).app
            ⟨op L⟩).toFunctor.obj ⟨⟨s_mor⟩⟩⟩ := by
        rw [← ha_rep]
        exact hψmk ⟨L, hL, ⟨⟨s_mor⟩⟩⟩
      rw [h1, hobj]
    have hiso' : (X.X.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
          ((p.left.app ⟨op L⟩).toFunctor.obj c.fst) ≅
        (X.X.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj
          (((W.W.inclusionOver X).left.app ⟨op L⟩).toFunctor.obj
            ((uw.app ⟨op L⟩).toFunctor.obj c.snd)) :=
      (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId ⟨op L⟩)).app _ ≪≫ c.iso ≪≫
        ((Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId ⟨op L⟩)).app _).symm
    refine ⟨Quot.mk _ ⟨L, hL, (uw.app ⟨op L⟩).toFunctor.obj c.snd⟩, ?_⟩
    have step1 : iF (Quot.mk _ ⟨L, hL, (uw.app ⟨op L⟩).toFunctor.obj c.snd⟩) =
        (Quot.mk _ ⟨L, hL, ((W.W.inclusionOver X).left.app ⟨op L⟩).toFunctor.obj
          ((uw.app ⟨op L⟩).toFunctor.obj c.snd)⟩ :
          dmFiniteTypeProperStacks.points X.X) :=
      himk ⟨L, hL, (uw.app ⟨op L⟩).toFunctor.obj c.snd⟩
    have step2 : (Quot.mk _ ⟨L, hL, ((W.W.inclusionOver X).left.app ⟨op L⟩).toFunctor.obj
          ((uw.app ⟨op L⟩).toFunctor.obj c.snd)⟩ :
          dmFiniteTypeProperStacks.points X.X) =
        Quot.mk _ ⟨L, hL, (p.left.app ⟨op L⟩).toFunctor.obj c.fst⟩ :=
      (StackPoints.mk_eq_of_pullback_iso hL hL hL (𝟙 L) (𝟙 L) hiso').symm
    have step3 : (Quot.mk _ ⟨L, hL, (p.left.app ⟨op L⟩).toFunctor.obj c.fst⟩ :
        dmFiniteTypeProperStacks.points X.X) = pF (ψ a) := by
      rw [hψa]
      exact (hpmk ⟨L, hL, c.fst⟩).symm
    exact step1.trans (step2.trans step3)
  · -- Reverse containment: lift a `W`-point to `UW` over an algebraic closure, then use the
    -- fibre equivalence of `R` and `e` to produce an `S`-point over `b`.
    intro b hb
    obtain ⟨w, hw⟩ := hb
    obtain ⟨b_rep, hb_rep⟩ := StackPoints.exists_rep b
    obtain ⟨w_rep, hw_rep⟩ := StackPoints.exists_rep w
    obtain ⟨Kb, hKb, bx⟩ := b_rep
    obtain ⟨Kw, hKw, wx⟩ := w_rep
    set zb : Kb ⟶ Z.left := pt (yoneda.obj Z.left) bx with hzbdef
    have hpFb : pF b = Quot.mk _ ⟨Kb, hKb, (p.left.app ⟨op Kb⟩).toFunctor.obj bx⟩ := by
      rw [← hb_rep]
      exact hpmk ⟨Kb, hKb, bx⟩
    have hiFw : iF w = Quot.mk _ ⟨Kw, hKw,
        ((W.W.inclusionOver X).left.app ⟨op Kw⟩).toFunctor.obj wx⟩ := by
      rw [← hw_rep]
      exact himk ⟨Kw, hKw, wx⟩
    rw [hpFb, hiFw] at hw
    have hcollapse : ∀ {a b : StackFieldPoint X.X.toSchPseudofunctor},
        Relation.EqvGen StackPoints.Rel a b → StackPoints.Rel a b := by
      intro a b h
      induction h with
      | rel a b hab => exact hab
      | refl a =>
        exact StackPoints.rel_iff.mpr ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
      | symm a b _ ih =>
        obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp ih
        exact StackPoints.rel_iff.mpr ⟨L, hL, j, i, ⟨e.symm⟩⟩
      | trans a b c _ _ ihab ihbc =>
        exact StackPoints.rel_iff.mpr
          (StackPoints.rel_trans (StackPoints.rel_iff.mp ihab) (StackPoints.rel_iff.mp ihbc))
    have hrel := hcollapse (StackPoints.mk_eq_mk.mp hw.symm)
    obtain ⟨L0, hL0, iZ, jW, ⟨isoX⟩⟩ := StackPoints.rel_iff.mp hrel
    set zL0 := ((schemeOverAsStack Z).X.toSchPseudofunctor.map iZ.op.toLoc).toFunctor.obj bx
      with hzL0def
    set wL0 := ((W.W.toStackOver X).X.toSchPseudofunctor.map jW.op.toLoc).toFunctor.obj wx
      with hwL0def
    have hisoZ : (p.left.app ⟨op L0⟩).toFunctor.obj zL0 ≅
        ((W.W.inclusionOver X).left.app ⟨op L0⟩).toFunctor.obj wL0 :=
      (Cat.Hom.toNatIso (p.left.naturality iZ.op.toLoc)).app bx ≪≫ isoX ≪≫
        (Cat.Hom.toNatIso ((W.W.inclusionOver X).left.naturality jW.op.toLoc)).symm.app wx
    obtain ⟨k0, hk0, ⟨eL0⟩⟩ := hL0
    letI : Field k0 := hk0.toField
    set L1 : Scheme.{u} := Spec (CommRingCat.of (AlgebraicClosure k0)) with hL1def
    have hL1 : IsSpecOfField L1 :=
      ⟨CommRingCat.of (AlgebraicClosure k0), Field.toIsField _, ⟨Iso.refl _⟩⟩
    set ι0 : L1 ⟶ L0 :=
      Spec.map (CommRingCat.ofHom (algebraMap k0 (AlgebraicClosure k0))) ≫ eL0.inv with hι0def
    set zL1 := ((schemeOverAsStack Z).X.toSchPseudofunctor.map ι0.op.toLoc).toFunctor.obj zL0
      with hzL1def
    set wL1 := (W.W.toStack.toSchPseudofunctor.map ι0.op.toLoc).toFunctor.obj wL0 with hwL1def
    have hisoZ1 : (p.left.app ⟨op L1⟩).toFunctor.obj zL1 ≅
        ((W.W.inclusionOver X).left.app ⟨op L1⟩).toFunctor.obj wL1 :=
      (Cat.Hom.toNatIso (p.left.naturality ι0.op.toLoc)).app zL0 ≪≫
        (X.X.toSchPseudofunctor.map ι0.op.toLoc).toFunctor.mapIso hisoZ ≪≫
        (Cat.Hom.toNatIso ((W.W.inclusionOver X).left.naturality ι0.op.toLoc)).symm.app wL0
    set xw : StackInGroupoids.Hom (schemeStack L1) W.W.toStack :=
      (StackInGroupoids.yonedaEquiv L1 W.W.toStack).inverse.obj wL1 with hxwdef
    obtain ⟨y, ⟨hyiso⟩⟩ := etaleSurjective_geomPointLift uw het hsj (AlgebraicClosure k0) xw
    set uw_obj := (y.app ⟨op L1⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (L1 ⟶ L1)) from ⟨⟨𝟙 L1⟩⟩) with huwdef
    have hiso_uw : (uw.app ⟨op L1⟩).toFunctor.obj uw_obj ≅ wL1 :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hyiso ⟨op L1⟩)).app
          (show ULift.{u + 1} (Discrete (L1 ⟶ L1)) from ⟨⟨𝟙 L1⟩⟩) ≪≫
        (StackInGroupoids.yonedaEquiv L1 W.W.toStack).counitIso.app wL1
    set c1 : Limits.CategoricalPullback (p.left.app ⟨op L1⟩).toFunctor
        ((Pseudofunctor.StrongTrans.vcomp uw (W.W.inclusionOver X).left).app
          ⟨op L1⟩).toFunctor :=
      ⟨zL1, uw_obj, hisoZ1 ≪≫
        (((W.W.inclusionOver X).left.app ⟨op L1⟩).toFunctor.mapIso hiso_uw).symm⟩ with hc1def
    set r1 : R.space.obj (op L1) := R.pointOf c1 with hr1def
    have hθ : Nonempty (R.objOf r1 ≅ c1) :=
      (R.pointOf_eq_iff).mp ((R.pointOf_objOf r1).trans hr1def)
    obtain ⟨θ⟩ := hθ
    set s1 : (yoneda.obj S).obj (op L1) := e.inv.app (op L1) r1 with hs1def
    have hkey : s1 ≫ yoneda.preimage (e.hom ≫ R.toSource) = ι0 ≫ iZ ≫ zb := by
      have he1 : e.hom.app (op L1) s1 = r1 := by
        have h := congrArg (fun φ : R.space ⟶ R.space => φ.app (op L1) r1) e.inv_hom_id
        exact h
      have step1 : s1 ≫ yoneda.preimage (e.hom ≫ R.toSource) =
          R.toSource.app (op L1) r1 := by
        have hpre : yoneda.map (yoneda.preimage (e.hom ≫ R.toSource)) =
            e.hom ≫ R.toSource := yoneda.map_preimage _
        have happ := congrArg (fun φ : yoneda.obj S ⟶ yoneda.obj Z.left =>
          φ.app (op L1) s1) hpre
        calc s1 ≫ yoneda.preimage (e.hom ≫ R.toSource)
            = (yoneda.map (yoneda.preimage (e.hom ≫ R.toSource))).app (op L1) s1 := rfl
          _ = (e.hom ≫ R.toSource).app (op L1) s1 := happ
          _ = R.toSource.app (op L1) r1 := congrArg (R.toSource.app (op L1)) he1
      have step2 : R.toSource.app (op L1) r1 = pt (yoneda.obj Z.left) (R.objOf r1).fst :=
        R.toSource_app (op L1) r1
      have step3 : pt (yoneda.obj Z.left) (R.objOf r1).fst =
          pt (yoneda.obj Z.left) zL1 :=
        hom_eq (yoneda.obj Z.left) (asIso θ.hom.fst).hom
      have step4 : pt (yoneda.obj Z.left) zL1 = ι0 ≫ iZ ≫ zb := by
        have h1 : pt (yoneda.obj Z.left) zL1 =
            (yoneda.obj Z.left).map ι0.op (pt (yoneda.obj Z.left) zL0) := pt_map _ _ _
        have h2 : pt (yoneda.obj Z.left) zL0 =
            (yoneda.obj Z.left).map iZ.op zb := pt_map _ _ _
        rw [h1, h2]
        exact (Category.assoc ι0 iZ zb).symm
      exact step1.trans (step2.trans (step3.trans step4))
    refine ⟨Quot.mk _ ⟨L1, hL1, ⟨⟨s1⟩⟩⟩, ?_⟩
    have hψa' : ψ (Quot.mk _ ⟨L1, hL1, ⟨⟨s1⟩⟩⟩ : StackPoints (schemeStack S)) =
        Quot.mk _ ⟨L1, hL1, ⟨⟨s1 ≫ yoneda.preimage (e.hom ≫ R.toSource)⟩⟩⟩ := by
      have hobj1 : ((HodgeAtoms.schemeStackMap (yoneda.preimage (e.hom ≫ R.toSource))).app
            ⟨op L1⟩).toFunctor.obj ⟨⟨s1⟩⟩ =
          (⟨⟨s1 ≫ yoneda.preimage (e.hom ≫ R.toSource)⟩⟩ :
            (schemeStack Z.left).toSchPseudofunctor.obj ⟨op L1⟩) := by
        apply pt_injective
        exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
      have h1 := hψmk ⟨L1, hL1, ⟨⟨s1⟩⟩⟩
      rw [hobj1] at h1
      exact h1
    rw [hψa', ← hb_rep]
    have hobjEq : ((schemeOverAsStack Z).X.toSchPseudofunctor.map (𝟙 L1).op.toLoc).toFunctor.obj
          (⟨⟨s1 ≫ yoneda.preimage (e.hom ≫ R.toSource)⟩⟩ :
            (schemeStack Z.left).toSchPseudofunctor.obj ⟨op L1⟩) =
        ((schemeOverAsStack Z).X.toSchPseudofunctor.map (ι0 ≫ iZ).op.toLoc).toFunctor.obj bx := by
      apply pt_injective (P := yoneda.obj Z.left)
      have e1 : pt (yoneda.obj Z.left)
          (((schemeOverAsStack Z).X.toSchPseudofunctor.map (𝟙 L1).op.toLoc).toFunctor.obj
            (⟨⟨s1 ≫ yoneda.preimage (e.hom ≫ R.toSource)⟩⟩ :
              (schemeStack Z.left).toSchPseudofunctor.obj ⟨op L1⟩)) =
          s1 ≫ yoneda.preimage (e.hom ≫ R.toSource) := by
        have h := pt_map (yoneda.obj Z.left) (𝟙 L1)
          (⟨⟨s1 ≫ yoneda.preimage (e.hom ≫ R.toSource)⟩⟩ :
            (schemeStack Z.left).toSchPseudofunctor.obj ⟨op L1⟩)
        calc pt (yoneda.obj Z.left)
              (((schemeOverAsStack Z).X.toSchPseudofunctor.map (𝟙 L1).op.toLoc).toFunctor.obj
                (⟨⟨s1 ≫ yoneda.preimage (e.hom ≫ R.toSource)⟩⟩ :
                  (schemeStack Z.left).toSchPseudofunctor.obj ⟨op L1⟩))
            = (yoneda.obj Z.left).map (𝟙 L1).op
                (pt (yoneda.obj Z.left)
                  (⟨⟨s1 ≫ yoneda.preimage (e.hom ≫ R.toSource)⟩⟩ :
                    (schemeStack Z.left).toSchPseudofunctor.obj ⟨op L1⟩)) := h
          _ = (𝟙 L1) ≫ (s1 ≫ yoneda.preimage (e.hom ≫ R.toSource)) := rfl
          _ = s1 ≫ yoneda.preimage (e.hom ≫ R.toSource) := Category.id_comp _
      have e2 : pt (yoneda.obj Z.left)
          (((schemeOverAsStack Z).X.toSchPseudofunctor.map (ι0 ≫ iZ).op.toLoc).toFunctor.obj bx) =
          ι0 ≫ iZ ≫ zb := by
        have h := pt_map (yoneda.obj Z.left) (ι0 ≫ iZ) bx
        exact h
      rw [e1, e2]
      exact hkey
    exact StackPoints.mk_eq_of_pullback_iso hL1 hKb hL1 (𝟙 L1) (ι0 ≫ iZ) (eqToIso hobjEq)

/-- If a morphism of schemes `f : S ⟶ Z` lifts generalizations that stay in its range, then so
does the chosen points map of the induced morphism of scheme stacks: a generalization `b` of the
image of a point `a` that lies in the range is the image of a generalization of `a`. -/
private theorem finite_cover_base_change_points_surjective_lift_of_scheme {S Z : Scheme.{u}}
    (f : S ⟶ Z)
    (hf : ∀ (s : S) (z : Z), z ⤳ f s → z ∈ Set.range f → ∃ s' : S, s' ⤳ s ∧ f s' = z) :
    ∀ (a : dmFiniteTypeProperStacks.points (schemeStack S))
      (b : dmFiniteTypeProperStacks.points (schemeStack Z)),
      @Specializes _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack Z)) b
        (Classical.choose (exists_continuous_points_map_mk (HodgeAtoms.schemeStackMap f)) a) →
      b ∈ Set.range
        (Classical.choose (exists_continuous_points_map_mk (HodgeAtoms.schemeStackMap f))) →
      ∃ a' : dmFiniteTypeProperStacks.points (schemeStack S),
        @Specializes _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack S)) a' a ∧
          Classical.choose (exists_continuous_points_map_mk (HodgeAtoms.schemeStackMap f)) a' =
            b := by
  set ψ := Classical.choose (exists_continuous_points_map_mk (HodgeAtoms.schemeStackMap f))
    with hψdef
  obtain ⟨-, hψmk⟩ := Classical.choose_spec
    (exists_continuous_points_map_mk (HodgeAtoms.schemeStackMap f))
  rw [← hψdef] at hψmk
  set φS : S → StackPoints (schemeStack S) := StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) with hφSdef
  set φZ : Z → StackPoints (schemeStack Z) := StackPoints.ofScheme
    (Pseudofunctor.StrongTrans.id (schemeStack Z).toSchPseudofunctor) with hφZdef
  have hS : IsHomeomorph φS := isHomeomorph_stackPointsOfScheme_id S
  have hZ : IsHomeomorph φZ := isHomeomorph_stackPointsOfScheme_id Z
  -- The points map of `f` on stack points agrees with `f` on scheme points.
  have hkey : ∀ s : S, ψ (φS s) = φZ (f s) := by
    intro s
    have hKs : IsSpecOfField (Spec (S.residueField s)) :=
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
    have hKz : IsSpecOfField (Spec (Z.residueField (f s))) :=
      ⟨Z.residueField (f s), Field.toIsField _, ⟨Iso.refl _⟩⟩
    have hr : Spec.map (f.residueFieldMap s) ≫ Z.fromSpecResidueField (f s) =
        S.fromSpecResidueField s ≫ f :=
      f.SpecMap_residueFieldMap_fromSpecResidueField s
    rw [hφSdef, hφZdef, StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj,
      StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk]
    refine (hψmk ⟨Spec (S.residueField s), hKs, _⟩).trans ?_
    refine StackPoints.mk_eq_of_pullback_iso hKs hKz hKs (𝟙 _)
      (Spec.map (f.residueFieldMap s)) (eqToIso ?_)
    apply pt_injective (P := yoneda.obj Z)
    change 𝟙 _ ≫ ((S.fromSpecResidueField s ≫ 𝟙 S) ≫ f) =
      Spec.map (f.residueFieldMap s) ≫ Z.fromSpecResidueField (f s) ≫ 𝟙 Z
    simp only [Category.id_comp, Category.comp_id, hr]
  intro a b hab hb
  rw [dmFiniteTypeProperStacks_pointsTopology] at hab
  rw [dmFiniteTypeProperStacks_pointsTopology]
  obtain ⟨s, rfl⟩ := hS.surjective a
  obtain ⟨z, rfl⟩ := hZ.surjective b
  obtain ⟨a0, ha0⟩ := hb
  obtain ⟨s0, rfl⟩ := hS.surjective a0
  rw [hkey] at ha0 hab
  have hz : z = f s0 := (hZ.injective ha0).symm
  have hzs : z ⤳ f s := hZ.isInducing.specializes_iff.mp hab
  obtain ⟨s', hs', hfs'⟩ := hf s z hzs ⟨s0, hz.symm⟩
  refine ⟨φS s', ?_, ?_⟩
  · have h := hs'.map hS.continuous
    exact h
  · rw [hkey, hfs']

/-- The `Z`-side projection `f : S ⟶ Z` of the base change of an etale chart `uw` of a closed
substack `W` of `X` along `p` factors as `g ≫ i` with `i` a closed immersion (the inclusion of the
closed subscheme `V` of `Z` representing `W ×_X Z`) and `g` a generalizing map (the base change of
`uw` along `V ⟶ W`, a representable etale morphism of scheme stacks). -/
private theorem finite_cover_base_change_points_surjective_factor {B : Scheme.{u}}
    (X : StackOver B) (Z : Over B) (p : StackOver.Hom (schemeOverAsStack Z) X)
    (W : IntegralClosedSubstack X) (UW : Scheme.{u})
    (uw : StackInGroupoids.Hom (schemeStack UW) W.W.toStack)
    (het : IsRepresentableWith (HoldsViaSome @Etale) uw)
    (S : Scheme.{u})
    (R : SpaceRep p.left
      (Pseudofunctor.StrongTrans.vcomp uw (W.W.inclusionOver X).left))
    (e : yoneda.obj S ≅ R.space) :
    ∃ (V : Scheme.{u}) (i : V ⟶ Z.left) (g : S ⟶ V),
      AlgebraicGeometry.IsClosedImmersion i ∧ g ≫ i = yoneda.preimage (e.hom ≫ R.toSource) ∧
        GeneralizingMap g := by
  -- A representable etale morphism `c` of scheme stacks from `S` to `V` lifts generalizations:
  -- the morphism of schemes it induces (its value at the identity of `S`) is generalizing.
  have hgen : ∀ {S V : Scheme.{u}}
      (c : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor),
      IsRepresentableWith (HoldsViaSome @Etale) c →
      GeneralizingMap ⇑(show S ⟶ V from pt (yoneda.obj V) ((c.app ⟨op S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))) := by
    intro S V c hc
    set g : S ⟶ V := pt (yoneda.obj V) ((c.app ⟨op S⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) with hgdef
    -- On `b`-points, `c` is composition with `g`.
    have hcx : ∀ {b : Scheme.{u}} (x : (schemeStack S).toSchPseudofunctor.obj ⟨op b⟩),
        pt (yoneda.obj V) ((c.app ⟨op b⟩).toFunctor.obj x) = pt (yoneda.obj S) x ≫ g := by
      intro b x
      have hx : x = ((schemeStack S).toSchPseudofunctor.map
          (pt (yoneda.obj S) x).op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) := by
        apply pt_injective (P := yoneda.obj S)
        change _ = pt (yoneda.obj S) x ≫ 𝟙 S
        exact (Category.comp_id _).symm
      have h1 := hom_eq (yoneda.obj V) ((Cat.Hom.toNatIso
        (c.naturality (pt (yoneda.obj S) x).op.toLoc)).app
          (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)).hom
      conv_lhs => rw [hx]
      exact h1.trans rfl
    obtain ⟨-, -, hrep⟩ := hc
    obtain ⟨Rc, π, hπ⟩ := hrep V (Pseudofunctor.StrongTrans.id _)
    set h : π.U ⟶ V := yoneda.preimage (π.a ≫ Rc.toBase) with hhdef
    have hπ' : Etale h := hπ
    -- The `S`-coordinate of an element of the representing space, followed by `g`, is its base.
    have hfstpt : ∀ {b : Scheme.{u}} (y : Rc.space.obj (op b)),
        pt (yoneda.obj S) (Rc.objOf y).fst ≫ g = Rc.toBase.app (op b) y := by
      intro b y
      rw [← hcx, SpaceRep.toBase_app]
      exact hom_eq (yoneda.obj V) (Rc.objOf y).iso.hom
    -- Restriction of the `S`-coordinate.
    have hres : ∀ {b b' : Scheme.{u}} (v : b' ⟶ b) (y : Rc.space.obj (op b)),
        pt (yoneda.obj S) (Rc.objOf (Rc.space.map v.op y)).fst =
          v ≫ pt (yoneda.obj S) (Rc.objOf y).fst := by
      intro b b' v y
      have h1 : Rc.pointOf ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c
          (Pseudofunctor.StrongTrans.id _) v.op).obj (Rc.objOf y)) = Rc.space.map v.op y := by
        rw [Rc.pointOf_restrict, Rc.pointOf_objOf]
      obtain ⟨θ⟩ := Rc.pointOf_eq_iff.mp ((Rc.pointOf_objOf _).trans h1.symm)
      exact (hom_eq (yoneda.obj S) θ.hom.fst).trans rfl
    set r : Rc.space.obj (op π.U) := π.a.app (op π.U) (𝟙 π.U) with hrdef
    set k : π.U ⟶ S := pt (yoneda.obj S) (Rc.objOf r).fst with hkdef
    have hkh : k ≫ g = h := by
      rw [hkdef, hfstpt r, hhdef]
      have h2 := congrArg (fun φ : yoneda.obj π.U ⟶ yoneda.obj V => φ.app (op π.U) (𝟙 π.U))
        (yoneda.map_preimage (π.a ≫ Rc.toBase))
      simp only [yoneda_map_app] at h2
      exact h2.symm
    -- `k` is surjective.
    have hksurj : ∀ s : S, ∃ x : π.U, k x = s := by
      intro s
      set L : Scheme.{u} := Spec (S.residueField s) with hLdef
      set ι : L ⟶ S := S.fromSpecResidueField s with hιdef
      have hiso : (c.app ⟨op L⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (L ⟶ S)) from ⟨⟨ι⟩⟩) ≅
          ((Pseudofunctor.StrongTrans.id (schemeStack V).toSchPseudofunctor).app
            ⟨op L⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (L ⟶ V)) from ⟨⟨ι ≫ g⟩⟩) :=
        eqToIso (pt_injective (hcx _))
      set cs : Limits.CategoricalPullback (c.app ⟨op L⟩).toFunctor
          ((Pseudofunctor.StrongTrans.id (schemeStack V).toSchPseudofunctor).app
            ⟨op L⟩).toFunctor := ⟨_, _, hiso⟩ with hcsdef
      set rs : Rc.space.obj (op L) := Rc.pointOf cs with hrsdef
      obtain ⟨hrr, hsurj⟩ := π.isEtaleAtlas.surjective
      set gs : yoneda.obj L ⟶ Rc.space := yonedaEquiv.symm rs with hgsdef
      have hn : Surjective (hrr.snd gs) := hsurj gs (hrr.fst gs) (hrr.snd gs) (hrr.isPullback gs)
      obtain ⟨q, hq⟩ := hn.surj (IsLocalRing.closedPoint (S.residueField s))
      set m : hrr.pullback gs ⟶ π.U := hrr.fst' gs with hmdef
      set n : hrr.pullback gs ⟶ L := hrr.snd gs with hndef
      have hsq : yoneda.map m ≫ π.a = yoneda.map n ≫ gs := by
        rw [hmdef, hrr.map_fst']
        exact hrr.w gs
      have hπa : ∀ {X : Scheme.{u}} (t : X ⟶ π.U), π.a.app (op X) t = Rc.space.map t.op r := by
        intro X t
        have hπa0 : π.a = yonedaEquiv.symm r := by
          rw [hrdef, ← yonedaEquiv_apply, Equiv.symm_apply_apply]
        rw [hπa0]
        rfl
      have hgsa : ∀ {X : Scheme.{u}} (t : X ⟶ L), gs.app (op X) t = Rc.space.map t.op rs := by
        intro X t
        rw [hgsdef]
        rfl
      have hel := congrArg yonedaEquiv hsq
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map,
        hπa, hgsa] at hel
      have hmk : m ≫ k = n ≫ ι := by
        have e1 := hres m r
        have e2 := hres n rs
        rw [hel] at e1
        rw [← e1, e2]
        obtain ⟨θ⟩ := Rc.pointOf_eq_iff.mp ((Rc.pointOf_objOf rs).trans hrsdef)
        exact congrArg (n ≫ ·) (hom_eq (yoneda.obj S) θ.hom.fst)
      refine ⟨m q, ?_⟩
      have := congrArg (fun φ : hrr.pullback gs ⟶ S => φ q) hmk
      simp only [Scheme.Hom.comp_apply] at this
      rw [this, hq]
      exact S.fromSpecResidueField_apply s _
    intro s v' hv'
    obtain ⟨x, rfl⟩ := hksurj s
    have hgk : ∀ y : π.U, g (k y) = h y := fun y => by
      rw [← hkh]; rfl
    rw [hgk] at hv'
    have hflat : Flat h := inferInstance
    obtain ⟨x', hx', hhx'⟩ := Flat.generalizingMap h hv'
    exact ⟨k x', hx'.map k.continuous, by rw [hgk, hhx']⟩
  have hJ := IntrinsicConeDescent.closedSubstack_etale_descent_scheme_test_exists (Z := X.X)
  obtain ⟨J, EJ, ⟨θJ⟩⟩ := hJ W.W Z.left p.left
  set fstQ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (W.W.inclusionOver X).left p.left
    with hfstQ
  have hQ : IsGroupoidValued
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (W.W.inclusionOver X).left p.left) :=
    (TauCeti.AlgebraicGeometry.StackInGroupoids.twoFiberProduct
      (W.W.inclusionOver X).left p.left).isGroupoid
  have h1 := isRepresentableEtale_twoFiberProduct_fst het hQ fstQ
  have i1 : ∀ a, ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} uw fstQ).app
      a).toFunctor.IsEquivalence := fun a =>
    TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app uw fstQ a
  set E1 := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} uw fstQ) with hE1
  have h2 := IsRepresentableWith.comp_equivalence E1 h1
  have i2 : ∀ a, ((TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u}
      (W.W.inclusionOver X).left p.left uw).app a).toFunctor.IsEquivalence := fun a =>
    TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app
      (W.W.inclusionOver X).left p.left uw a
  set E2' := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u}
      (W.W.inclusionOver X).left p.left uw) with hE2'
  set E2 := E2'.symm with hE2
  have h3 := IsRepresentableWith.comp_equivalence E2 h2
  have i3 : ∀ a, ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p.left
      (uw ≫ (W.W.inclusionOver X).left)).app a).toFunctor.IsEquivalence := fun a =>
    TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app p.left
      (uw ≫ (W.W.inclusionOver X).left) a
  set E3 := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p.left
      (uw ≫ (W.W.inclusionOver X).left)) with hE3
  have h4 := IsRepresentableWith.comp_equivalence E3 h3
  set E4 := R.bicategoricalEquivalence with hE4
  have h5 := IsRepresentableWith.comp_equivalence E4 h4
  have hES : ∀ b, ((Pseudofunctor.ofPresheafMap.{u + 1} e.hom).app b).toFunctor.IsEquivalence :=
    fun b =>
      { faithful := inferInstance
        full := (Pseudofunctor.full_ofPresheafMap_app_iff e.hom b).mpr (fun x y hxy => by
          have := congrArg (e.inv.app b.as) hxy
          simpa using this)
        essSurj := ⟨fun y => ⟨⟨⟨e.inv.app b.as y.down.as⟩⟩,
          ⟨eqToIso (ULift.ext (Discrete.ext (by
            have h := congrArg (fun φ : R.space ⟶ R.space => φ.app b.as y.down.as) e.inv_hom_id
            exact h)))⟩⟩⟩ }
  set E5 := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    (Pseudofunctor.ofPresheafMap.{u + 1} e.hom) with hE5
  have h6 := IsRepresentableWith.comp_equivalence E5 h5
  set c'' : (schemeStack S).toSchPseudofunctor ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (W.W.inclusionOver X).left p.left :=
    E5.hom.vcomp (E4.hom.vcomp (E3.hom.vcomp (E2.hom.vcomp (E1.hom.vcomp
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fstQ uw))))) with hc''
  set c : (schemeStack S).toSchPseudofunctor ⟶ (schemeStack J.subscheme).toSchPseudofunctor :=
    c'' ≫ EJ.inv with hcdef
  have hc : IsRepresentableWith (HoldsViaSome @Etale) c := by
    refine (isRepresentableWith_vcomp_equivalence_hom_iff _ EJ c).mpr ?_
    exact isRepresentableWith_of_iso
      ((ρ_ c'').symm ≪≫ Bicategory.whiskerLeftIso c'' EJ.counit.symm ≪≫ (α_ _ _ _).symm) h6
  refine ⟨J.subscheme, J.subschemeι, _, inferInstance, ?_,
    hgen c hc⟩
  set x0 : ULift.{u + 1} (Discrete (S ⟶ S)) := ⟨⟨𝟙 S⟩⟩ with hx0
  set y2 := (E4.hom.app ⟨op S⟩).toFunctor.obj ((E5.hom.app ⟨op S⟩).toFunctor.obj x0) with hy2
  set t' := ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p.left
    (uw ≫ (W.W.inclusionOver X).left)).app ⟨op S⟩).toFunctor.obj y2 with ht'
  set mm := (E2'.inv.app ⟨op S⟩).toFunctor.obj t' with hmm
  set q := ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fstQ uw).app ⟨op S⟩).toFunctor.obj
    (((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} uw fstQ).app ⟨op S⟩).toFunctor.obj mm)
    with hq
  set sndQ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (W.W.inclusionOver X).left p.left
    with hsndQ
  have m1 := (θJ.inv.as.app ⟨op S⟩).toNatTrans.app ((EJ.inv.app ⟨op S⟩).toFunctor.obj q)
  have m2 := (sndQ.app ⟨op S⟩).toFunctor.map ((EJ.counit.hom.as.app ⟨op S⟩).toNatTrans.app q)
  have m3 := ((E2'.counit.hom.as.app ⟨op S⟩).toNatTrans.app t').snd
  have hpt := hom_eq (yoneda.obj Z.left) (m1 ≫ m2 ≫ m3)
  have h := congrArg (fun φ : yoneda.obj S ⟶ yoneda.obj Z.left => φ.app (op S) (𝟙 S))
    (yoneda.map_preimage (e.hom ≫ R.toSource))
  simp only [yoneda_map_app] at h
  have h' : yoneda.preimage (e.hom ≫ R.toSource) =
      (e.hom ≫ R.toSource).app (op S) (𝟙 S) :=
    (Category.id_comp _).symm.trans h
  refine hpt.trans ?_
  rw [h']
  rfl

/-- The points map of the `Z`-side projection of the base change of a finite surjective scheme
cover along an etale atlas of an integral closed substack: it is continuous, its range is exactly
the preimage of the point support of `W` under the points map of `p`, and generalizations of its
images that stay in that preimage lift along it. -/
@[blueprint "finite_cover_base_change_points_surjective"]
theorem finite_cover_base_change_points_surjective {B : Scheme.{u}}
    (X : StackOver B)
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (Z : Over B)
    (p : StackOver.Hom (schemeOverAsStack Z) X)
    (hcover : IsFiniteSurjectiveSchemeCoverDMStack X Z p)
    (hZ : IsDeligneMumford (schemeOverAsStack Z).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (schemeOverAsStack Z) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (schemeOverAsStack Z))
    (W : IntegralClosedSubstack X)
    (UW : Scheme.{u})
    (uw : StackInGroupoids.Hom (schemeStack UW) W.W.toStack)
    (het : IsRepresentableWith (HoldsViaSome @Etale) uw)
    (hsj : IsRepresentableWith (HoldsViaSome @Surjective) uw)
    (S : Scheme.{u})
    (R : SpaceRep p.left
      (Pseudofunctor.StrongTrans.vcomp uw (W.W.inclusionOver X).left))
    (e : yoneda.obj S ≅ R.space) :
    let ψ : dmFiniteTypeProperStacks.points (schemeStack S) →
        dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X :=
      Classical.choose (exists_continuous_points_map_mk
        (HodgeAtoms.schemeStackMap (yoneda.preimage (e.hom ≫ R.toSource))))
    @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack S))
      (dmFiniteTypeProperStacks.pointsTopology (schemeOverAsStack Z).X) ψ ∧
    Set.range ψ =
      (Classical.choose (exists_continuous_points_map_mk p.left)) ⁻¹'
        Set.range (Classical.choose
          (exists_continuous_points_map_mk (W.W.inclusionOver X).left)) ∧
    (∀ (a : dmFiniteTypeProperStacks.points (schemeStack S))
        (b : dmFiniteTypeProperStacks.points (schemeOverAsStack Z).X),
      @Specializes _ (dmFiniteTypeProperStacks.pointsTopology (schemeOverAsStack Z).X)
        b (ψ a) →
      b ∈ (Classical.choose (exists_continuous_points_map_mk p.left)) ⁻¹'
        Set.range (Classical.choose
          (exists_continuous_points_map_mk (W.W.inclusionOver X).left)) →
      ∃ a' : dmFiniteTypeProperStacks.points (schemeStack S),
        @Specializes _ (dmFiniteTypeProperStacks.pointsTopology (schemeStack S))
          a' a ∧ ψ a' = b) := by
  intro ψ
  have hrange := finite_cover_base_change_points_surjective_range X Z p W UW uw het hsj S R e
  refine ⟨(Classical.choose_spec (exists_continuous_points_map_mk
    (HodgeAtoms.schemeStackMap (yoneda.preimage (e.hom ≫ R.toSource))))).1, hrange, ?_⟩
  intro a b hab hb
  rw [← hrange] at hb
  set f : S ⟶ Z.left := yoneda.preimage (e.hom ≫ R.toSource) with hfdef
  have hf : ∀ (s : S) (z : Z.left), z ⤳ f s → z ∈ Set.range f →
      ∃ s' : S, s' ⤳ s ∧ f s' = z := by
    -- `S ⟶ Z` factors through the closed subscheme of `Z` over `W`, with a generalizing
    -- (etale) first factor.
    obtain ⟨V, i, g, hi, hgi, hg⟩ :=
      finite_cover_base_change_points_surjective_factor X Z p W UW uw het S R e
    rw [← hfdef] at hgi
    intro s z hz hzr
    obtain ⟨s0, rfl⟩ := hzr
    have hcomp : ∀ x : S, f x = i (g x) := fun x => by rw [← hgi]; rfl
    rw [hcomp, hcomp] at hz
    have := hi
    have h2 : g s0 ⤳ g s := i.isClosedEmbedding.isInducing.specializes_iff.mp hz
    obtain ⟨s', hs', hgs'⟩ := hg h2
    exact ⟨s', hs', by rw [hcomp, hcomp, hgs']⟩
  exact finite_cover_base_change_points_surjective_lift_of_scheme f hf a b hab hb

end HodgeAtoms.Stack
