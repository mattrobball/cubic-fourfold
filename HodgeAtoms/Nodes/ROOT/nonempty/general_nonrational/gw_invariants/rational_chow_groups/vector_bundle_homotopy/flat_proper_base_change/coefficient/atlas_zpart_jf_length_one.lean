module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_push_coefficient
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component_eq_of_generic_in
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_cancel_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_reduced_of_integral_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cartesian_square_pullback_representable_etale
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_deg_equals_scheme_degree.cartesian_fiber_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_zpart_pasted_is_two_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_point_of_scheme_specializes
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient
import StacksFrontier.AlgebraicGeometry.Perfect.BaseChangeStalkCartesian
import StacksFrontier.AlgebraicGeometry.Variety.FindingAffineOpens.OpenImmersionCriterion
import TauCeti.RingTheory.TensorProduct.Quotient
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import Mathlib.RingTheory.SimpleModule.Basic
import StacksFrontier.AlgebraicGeometry.Perfect.BaseChangeStalk


public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u


open Classical in
/-- Every local length on the scheme-theoretic inverse image `Jf` of the closed
substack `Z` in the scheme fibre `f.fiber a` is `1`: the stalk of `Jf` at any of
its points is a field. Route: a point of `Jf` lies over a fibre point `x` whose
image `c = fiberι x` in `C` satisfies that `ψ c` is a generic point of `U_W`
(`hψgen`, generic for `W` by `hψW`) and `a` is a generic point of `A`
(`hagen`); the étale representability of the charts `pC` and `pA` (`hpC`, `hpA`)
then makes the stalks at these generic chart points fields, and base change to
the fibre over `a` (the closed immersion `Jf ⟶ f.fiber a` is the pullback of
the inverse image of `Z` in `C` along `fiberι`, by `hsqJf`) preserves this, so
the stalk of `Jf` is a field, of length `1` over itself. Step of
`atlas_zpart_jf_finrank_eq`. -/
@[blueprint "atlas_zpart_jf_length_one"]
theorem atlasZPartJfLengthOne {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (p : StackOver.Hom X Y) (g : StackOver.Hom Y' Y)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (W : IntegralClosedSubstack X) (V : IntegralClosedSubstack Y)
    (A C : Scheme.{u}) (a : A) (f : C ⟶ A) (hfA : IsFinite f) (hflA : Flat f)
    (branch : f.fiber a →
      {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W Z})
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (U_W : Scheme.{u}) (ψ : C ⟶ U_W)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.W.toStack)
    (pA : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
    (pC : (schemeStack C).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g'.left (W.W.inclusionOver X).left))
    (hpA : IsRepresentableWith (HoldsViaSome @Etale) pA)
    (hpC : IsRepresentableWith (HoldsViaSome @Etale) pC)
    (hrC : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      rC (pC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'.left
        (W.W.inclusionOver X).left))))
    (hagen : a ∈ genericPoints A)
    (hψgen : ∀ x : f.fiber a, ψ (f.fiberι a x) ∈ genericPoints U_W)
    (hψW : ∀ x : f.fiber a, IsSubstackGenericPointImage X.X W.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
        (aW.vcomp (W.W.inclusionOver X).left) (ψ (f.fiberι a x))))
    (hrCiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor)
      (G := X.X.toSchPseudofunctor))
      (rC.vcomp g'.left)
      ((HodgeAtoms.schemeStackMap ψ).vcomp
        (aW.vcomp (W.W.inclusionOver X).left))))
    (hbranch : ∀ x : f.fiber a, IsSubstackGenericPointImage
      (StackOver.twoFibreProduct p g).X (branch x).1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x)))
    (Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
      IsInverseImageComponent g' W Z})
    (fZ : StackInGroupoids.Hom Z.1.W.toStack W.W.toStack)
    (hfZ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Z.1.W.toStack.toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
      (fZ.vcomp (W.W.inclusionOver X).left)
      ((Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left.vcomp g'.left)))
    (Jf : Scheme.{u}) (ιJf : Jf ⟶ f.fiber a)
    (hjf : AlgebraicGeometry.IsClosedImmersion ιJf)
    (rJf : StackInGroupoids.Hom (schemeStack Jf) Z.1.W.toStack)
    (hsqJf : IsTwoCartesian rJf (HodgeAtoms.schemeStackMap ιJf)
      (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
      ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC))
    (z : Jf) :
    (Module.length (Jf.presheaf.stalk z) (Jf.presheaf.stalk z)).toNat = 1 := by
  classical
  set x := ιJf.base z with hx_def
  have hbranchZ : branch x = Z := by
    obtain ⟨cell⟩ := HodgeAtoms.Stack.IsTwoCartesian.twoCell hsqJf
    have hpt : dmFiniteTypeProperStacks.pointOfScheme
        (StackOver.twoFibreProduct p g).X C rC (f.fiberι a x)
        ∈ Set.range Z.1.W.pointsMap := by
      refine ⟨StackPoints.ofScheme rJf z, ?_⟩
      rw [ClosedSubstack.pointsMap_ofScheme, dmFiniteTypeProperStacks_pointOfScheme]
      refine (StackPoints.ofScheme_eq_of_modification cell.hom.as z).trans
        ((StackPoints.ofScheme_precomp _ _ _).trans
          ((StackPoints.ofScheme_precomp _ _ _).trans ?_))
      exact congrArg (StackPoints.ofScheme rC) (congrArg (⇑(f.fiberι a)) hx_def.symm)
    exact Subtype.ext (inverseImageComponent_eq_of_generic_in g' W (branch x).1 Z.1
      (branch x).2 Z.2 _ (hbranch x) hpt)
  obtain ⟨JC, ιJC, rJC, hJCclosed, hsqJC⟩ :=
    closedSubstackInverseImageSchemeRep Z.1.W C rC
  haveI : AlgebraicGeometry.IsClosedImmersion ιJC := hJCclosed
  have hgen := hbranch x
  rw [hbranchZ] at hgen
  obtain ⟨T, t, w, hgenw, hzeq⟩ := hgen
  rw [dmFiniteTypeProperStacks_pointOfScheme,
    dmFiniteTypeProperStacks_pointOfScheme] at hzeq
  obtain ⟨liftT, _hliftT, hsqP₁⟩ := atlasZPartPastedIsTwoCartesian
    (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left g'.left
    (W.W.inclusionOver X).left fZ hfZ.some.symm ιJC rJC rC pC hrC.some hsqJC
    (closedSubstack_inclusionOver_fullyFaithful X W.W)
  have hJCZ : IsRepresentableWith (HoldsViaSome @Etale) rJC :=
    cartesianSquare_pullback_representableEtale _ _ _ _ hsqP₁ hpC
  haveI : AlgebraicGeometry.IsReduced JC := etaleChartReducedOfIntegralSubstack Z.1 JC rJC hJCZ
  obtain ⟨cellJC⟩ := hsqJC.twoCell
  have key : ∀ u : JC, ιJC.base u = f.fiberι a x →
      StackPoints.ofScheme rJC u = StackPoints.ofScheme t w := by
    intro u hu
    apply Z.1.W.pointsMap_injective
    refine (ClosedSubstack.pointsMap_ofScheme _ _ _ _ _).trans ?_
    refine (StackPoints.ofScheme_eq_of_modification cellJC.hom.as u).trans ?_
    refine (StackPoints.ofScheme_precomp _ _ _).trans ?_
    refine (congrArg (StackPoints.ofScheme rC) hu).trans ?_
    exact hzeq.symm.trans (ClosedSubstack.pointsMap_ofScheme _ _ _ _ _).symm
  obtain ⟨cellJf, hLJf⟩ := hsqJf.exists_lift_isEquivalence
  let LJf := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
    ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC) rJf
    (HodgeAtoms.schemeStackMap ιJf) cellJf
  let R1 : SpaceRep (Z.1.W.inclusionOver (StackOver.twoFibreProduct p g)).left
      ((HodgeAtoms.schemeStackMap (f.fiberι a)).vcomp rC) :=
    { space := yoneda.obj Jf
      isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj Jf
      equiv := fun b => (LJf.app ⟨b⟩).toFunctor
      isEquivalence := hLJf
      naturality := fun u => Cat.Hom.toNatIso (LJf.naturality u.toLoc) }
  have hR1 : R1.toBase = yoneda.map ιJf := by
    ext b y
    change R1.toBase.app b y = (yoneda.map ιJf).app b y
    rw [SpaceRep.toBase_app]
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (f.fiber a)) b
        (((HodgeAtoms.schemeStackMap ιJf).app ⟨b⟩).toFunctor.obj
          (ULift.up (Discrete.mk y))) = _
    erw [HodgeAtoms.schemeStackMap_def ιJf,
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
  obtain ⟨R2, e2, he2⟩ := twoCartesian_schemePullback_rep hsqJC (f.fiberι a)
  obtain ⟨eIso, heIso⟩ := space_representation_iso_over_base R1 R2
  let Θ : yoneda.obj Jf ≅ yoneda.obj (Limits.pullback ιJC (f.fiberι a)) :=
    eIso ≪≫ e2.symm
  let E : Jf ≅ Limits.pullback ιJC (f.fiberι a) :=
    CategoryTheory.Yoneda.fullyFaithful.preimageIso Θ
  have hEhom : yoneda.map E.hom = Θ.hom :=
    CategoryTheory.Yoneda.fullyFaithful.map_preimage _
  have hsnd : yoneda.map (Limits.pullback.snd ιJC (f.fiberι a)) =
      e2.hom ≫ R2.toBase := by
    rw [← he2, yoneda.map_preimage]
  have hE2 : E.hom ≫ Limits.pullback.snd ιJC (f.fiberι a) = ιJf := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, hEhom, hsnd]
    show (eIso.hom ≫ e2.inv) ≫ (e2.hom ≫ R2.toBase) = yoneda.map ιJf
    rw [← Category.assoc (eIso.hom ≫ e2.inv) e2.hom R2.toBase,
      Category.assoc eIso.hom e2.inv e2.hom, Iso.inv_hom_id,
      Category.comp_id]
    exact heIso.trans hR1
  set p' := E.hom.base z with hp'_def
  set w₀ := (Limits.pullback.fst ιJC (f.fiberι a)).base p' with hw₀_def
  have hp2 : (Limits.pullback.snd ιJC (f.fiberι a)).base p' = x := by
    have h := congrArg (fun g : Jf ⟶ f.fiber a => g.base z) hE2
    simpa [hp'_def] using h
  have hw₀c : ιJC.base w₀ = f.fiberι a x := by
    have hcond := congrArg
      (fun g : Limits.pullback ιJC (f.fiberι a) ⟶ C => g.base p')
      (Limits.pullback.condition (f := ιJC) (g := f.fiberι a))
    simpa [hw₀_def, hp2] using hcond
  have hgenw₀ : w₀ ∈ genericPoints JC := by
    by_contra hw₀ng
    obtain ⟨η, hηgen, hηsp⟩ := Stacks.AlgebraicGeometry.exists_genericPoint_specializes w₀
    have hηne : η ≠ w₀ := fun h => hw₀ng (h ▸ hηgen)
    have himg : StackPoints.ofScheme rJC η = StackPoints.ofScheme rJC w₀ := by
      rw [key w₀ hw₀c]
      have hsp := stackPoint_ofScheme_specializes rJC hηsp
      rw [key w₀ hw₀c] at hsp
      rw [dmFiniteTypeProperStacks_pointOfScheme] at hgenw
      have hgenw2 : @IsGenericPoint _ (StackPoints.instTopologicalSpace _)
          (StackPoints.ofScheme t w) Set.univ := hgenw
      have hηgen' : IsGenericPoint (StackPoints.ofScheme rJC η) Set.univ := by
        rw [isGenericPoint_iff_specializes]
        intro y
        exact ⟨fun _ => trivial,
          fun _ => hsp.trans (((isGenericPoint_iff_specializes.mp hgenw2) y).mpr
            trivial)⟩
      haveI : T0Space (StackPoints Z.1.W.toStack) :=
        ⟨fun x y hxy => rationalCycleBasisT0
          (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
          (closedSubstack_inherits_stack_properties _ Z.1) y x
          (inseparable_iff_closure_eq.mp hxy)⟩
      exact hηgen'.eq hgenw2
    exact hηne (etaleAtlas_eq_of_specializes_of_map_eq
      (Z.1.W.toStackOver (StackOver.twoFibreProduct p g))
      (closedSubstack_inherits_stack_properties _ Z.1) rJC hJCZ η w₀ hηsp himg)
  have hfc : f (f.fiberι a x) = a := (f.fiberHomeo a x).2
  generalize hc₀ : f.fiberι a x = c₀ at hfc hw₀c
  subst hfc
  have hasf : f.asFiber c₀ = x :=
    (f.fiberι (f c₀)).isEmbedding.injective (by rw [f.fiberι_asFiber, hc₀])
  clear_value x
  subst hp2
  have hSfield : IsField (JC.presheaf.stalk w₀) :=
    AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents JC w₀
      hgenw₀
  set R := C.presheaf.stalk (ιJC.base w₀) with hR_def
  set S := JC.presheaf.stalk w₀ with hS_def
  set F := (f.fiber (f c₀)).presheaf.stalk
    ((Limits.pullback.snd ιJC (f.fiberι (f c₀))).base p') with hF_def
  letI : Algebra R S := (ιJC.stalkMap w₀).hom.toAlgebra
  letI : Algebra R F := (eqToHom (congrArg C.presheaf.stalk
    (hw₀c.trans hc₀.symm)) ≫
    (f.fiberι (f c₀)).stalkMap
      ((Limits.pullback.snd ιJC (f.fiberι (f c₀))).base p')).hom.toAlgebra
  obtain ⟨φ, hφl, hφr, M, hloc⟩ :=
    Stacks.AlgebraicGeometry.BaseChangeStalk.cartesian_stalk_isLocalization
      (Limits.pullback.fst ιJC (f.fiberι (f c₀)))
      (Limits.pullback.snd ιJC (f.fiberι (f c₀))) ιJC (f.fiberι (f c₀))
      (IsPullback.of_hasPullback ιJC (f.fiberι (f c₀))) p'
  set JA : Ideal (C.presheaf.stalk c₀) :=
    Ideal.map (f.stalkMap c₀).hom
      (IsLocalRing.maximalIdeal (A.presheaf.stalk (f c₀))) with hJA_def
  set eR : R ≅ C.presheaf.stalk c₀ :=
    eqToIso (congrArg C.presheaf.stalk hw₀c) with heR_def
  set J' : Ideal R := Ideal.map eR.inv.hom JA with hJ'_def
  obtain ⟨hker0, θ, hθ⟩ := fiber_stalk_quotient f c₀
  let θF : (C.presheaf.stalk c₀ ⧸ JA) ≃+* F :=
    θ.trans (eqToIso (congrArg (f.fiber (f c₀)).presheaf.stalk hasf)).commRingCatIsoToRingEquiv
  let ψF : C.presheaf.stalk c₀ →+* F :=
    θF.toRingHom.comp (Ideal.Quotient.mk JA)
  have hkerF : RingHom.ker ψF = JA := by
    ext x
    simp only [RingHom.mem_ker]
    show θF (Ideal.Quotient.mk JA x) = 0 ↔ x ∈ JA
    rw [← map_zero θF, θF.injective.eq_iff, Ideal.Quotient.eq_zero_iff_mem]
  have hψF_apply : ∀ b, ψF b =
      ((f.fiber (f c₀)).presheaf.stalkCongr (.of_eq hasf)).hom
        (((C.presheaf.stalkCongr (.of_eq (f.fiberι_asFiber c₀))).inv ≫
          (f.fiberι (f c₀)).stalkMap (f.asFiber c₀)).hom b) := by
    intro b
    show θF (Ideal.Quotient.mk JA b) = _
    rw [show θF (Ideal.Quotient.mk JA b) =
      ((f.fiber (f c₀)).presheaf.stalkCongr (.of_eq hasf)).hom
        (θ (Ideal.Quotient.mk JA b)) from
        by
        have h1 : ((eqToIso (congrArg (f.fiber (f c₀)).presheaf.stalk hasf)).commRingCatIsoToRingEquiv).toRingHom =
            (((f.fiber (f c₀)).presheaf.stalkCongr (.of_eq hasf)).hom).hom :=
          congrArg CommRingCat.Hom.hom
            (Stacks.AlgebraicGeometry.stalkCongr_of_eq _ hasf).symm
        exact congrFun (congrArg DFunLike.coe h1) _]
    rw [hθ b]
  have hsc : ∀ {X : TopCat} (F : X.Presheaf CommRingCat) {x y : X} (h : x = y),
      F.stalkCongr (.of_eq h) = eqToIso (congrArg F.stalk h) := by
    intro X F x y h
    subst h
    apply Iso.ext
    simp [TopCat.Presheaf.stalkCongr]
  have halg : algebraMap R F = ψF.comp eR.hom.hom := by
    ext r
    calc algebraMap R F r
        = ((f.fiberι (f c₀)).stalkMap
            ((Limits.pullback.snd ιJC (f.fiberι (f c₀))).base p')).hom
            ((eqToHom (congrArg C.presheaf.stalk (hw₀c.trans hc₀.symm))).hom r) :=
          rfl
      _ = ψF.comp eR.hom.hom r := by
          rw [RingHom.comp_apply, hψF_apply]
          show ((f.fiberι (f c₀)).stalkMap
              ((Limits.pullback.snd ιJC (f.fiberι (f c₀))).base p')).hom
              ((eqToHom (congrArg C.presheaf.stalk (hw₀c.trans hc₀.symm))).hom r) =
            (((f.fiber (f c₀)).presheaf.stalkCongr (.of_eq hasf)).hom).hom
              (((f.fiberι (f c₀)).stalkMap (f.asFiber c₀)).hom
                (((C.presheaf.stalkCongr (.of_eq (f.fiberι_asFiber c₀))).inv).hom
                  (eR.hom.hom r)))
          have hnat : ∀ y,
              (((f.fiber (f c₀)).presheaf.stalkCongr (.of_eq hasf)).hom).hom
                  (((f.fiberι (f c₀)).stalkMap (f.asFiber c₀)).hom y) =
                ((f.fiberι (f c₀)).stalkMap
                    ((Limits.pullback.snd ιJC (f.fiberι (f c₀))).base p')).hom
                  (((C.presheaf.stalkCongr (.of_eq (hasf ▸ rfl))).hom).hom y) :=
            fun y => congrFun (congrArg DFunLike.coe
              (congrArg CommRingCat.Hom.hom
                (Scheme.Hom.stalkMap_congr_point (f.fiberι (f c₀)) _ _ hasf))) y
          rw [hnat]
          apply congrArg
          rw [hsc, hsc]
          simp only [heR_def, eqToIso.hom, eqToIso.inv]
          show (eqToHom (congrArg C.presheaf.stalk (hw₀c.trans hc₀.symm))).hom r =
            ((eqToHom (congrArg C.presheaf.stalk hw₀c) ≫
              eqToHom (congrArg C.presheaf.stalk (f.fiberι_asFiber c₀)).symm ≫
              eqToHom (congrArg C.presheaf.stalk (hasf ▸ rfl))).hom) r
          rw [eqToHom_trans, eqToHom_trans]
          exact f.fiberι_asFiber c₀
          exact congrArg _ hasf
  have hker : RingHom.ker (algebraMap R F) = J' := by
    ext y
    simp only [RingHom.mem_ker]
    rw [halg]
    show ψF (eR.hom.hom y) = 0 ↔ y ∈ J'
    rw [← RingHom.mem_ker (f := ψF), hkerF]
    show eR.hom.hom y ∈ JA ↔ y ∈ J'
    have hsurj_inv : Function.Surjective eR.inv.hom :=
      (ConcreteCategory.bijective_of_isIso eR.inv).2
    rw [hJ'_def, Ideal.mem_map_iff_of_surjective (f := eR.inv.hom) hsurj_inv]
    constructor
    · intro hy
      exact ⟨eR.hom.hom y, hy, by
        show ((eR.hom ≫ eR.inv).hom) y = y
        rw [Iso.hom_inv_id]
        rfl⟩
    · rintro ⟨z, hz, rfl⟩
      show ((eR.inv ≫ eR.hom).hom) z ∈ JA
      rw [Iso.inv_hom_id]
      exact hz
  have hsurj : Function.Surjective (algebraMap R F) := by
    rw [halg]
    have hsurj_hom : Function.Surjective eR.hom.hom :=
      (ConcreteCategory.bijective_of_isIso eR.hom).2
    exact (θF.surjective.comp Ideal.Quotient.mk_surjective).comp hsurj_hom
  let eAlg : (R ⧸ J') ≃ₐ[R] F := by
    rw [← hker]
    exact Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId R F) hsurj
  have hJ'le : J' ≤ RingHom.ker
      (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := R)) := by
    have hcomp : ∀ t : A.presheaf.stalk (f c₀),
        algebraMap R S (eR.inv.hom ((f.stalkMap c₀).hom t)) =
          ((ιJC ≫ f).stalkMap w₀).hom
            ((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y))
              hw₀c.symm)).hom t) := by
      intro t
      have ht' : ((A.presheaf.stalkCongr (.of_eq (congrArg f.base hw₀c))).hom).hom
          ((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y))
            hw₀c.symm)).hom t) = t := by
        rw [Stacks.AlgebraicGeometry.stalkCongr_of_eq, ← RingHom.comp_apply]
        show ((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y)) hw₀c.symm) ≫
          eqToHom (congrArg A.presheaf.stalk (congrArg f.base hw₀c))).hom) t = t
        rw [eqToHom_trans]
        rfl
        exact congrArg _ hw₀c
      have hnat := congrFun (congrArg DFunLike.coe
        (congrArg CommRingCat.Hom.hom
          (Scheme.Hom.stalkMap_congr_point f _ _ hw₀c)))
        ((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y))
          hw₀c.symm)).hom t)
      have hnat' : ((C.presheaf.stalkCongr (.of_eq hw₀c)).hom).hom
            (((f.stalkMap (ιJC.base w₀)).hom)
              ((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y))
                hw₀c.symm)).hom t)) =
          ((f.stalkMap c₀).hom)
            (((A.presheaf.stalkCongr (.of_eq (congrArg f.base hw₀c))).hom).hom
              ((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y))
                hw₀c.symm)).hom t)) := hnat
      rw [ht'] at hnat'
      have hnat2 : ((C.presheaf.stalkCongr (.of_eq hw₀c)).hom).hom
            (((f.stalkMap (ιJC.base w₀)).hom)
              ((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y))
                hw₀c.symm)).hom t)) =
          ((f.stalkMap c₀).hom) t := hnat'
      calc algebraMap R S (eR.inv.hom ((f.stalkMap c₀).hom t))
          = (ιJC.stalkMap w₀).hom ((f.stalkMap (ιJC.base w₀)).hom
              ((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y))
                hw₀c.symm)).hom t)) := by
            congr 1
            rw [← hnat2, Stacks.AlgebraicGeometry.stalkCongr_of_eq]
            simp only [heR_def, eqToIso.inv, eqToIso.hom]
            rw [← RingHom.comp_apply]
            show ((eqToHom (congrArg C.presheaf.stalk hw₀c) ≫
              eqToHom (congrArg C.presheaf.stalk hw₀c.symm))).hom _ = _
            rw [eqToHom_trans]
            rfl
            exact hw₀c
        _ = ((ιJC ≫ f).stalkMap w₀).hom
              ((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y))
                hw₀c.symm)).hom t) :=
            (congrFun (congrArg DFunLike.coe
              (congrArg CommRingCat.Hom.hom
                (Scheme.Hom.stalkMap_comp ιJC f w₀))) _).symm
    rw [hJ'_def, Ideal.map_le_iff_le_comap, hJA_def, Ideal.map_le_iff_le_comap]
    intro t ht
    show (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := R))
      (eR.inv.hom ((f.stalkMap c₀).hom t)) = 0
    rw [Algebra.TensorProduct.includeRight_apply]
    have h0 : algebraMap R S (eR.inv.hom ((f.stalkMap c₀).hom t)) = 0 := by
        rw [hcomp t]
        by_contra hne
        have hunit : IsUnit (((ιJC ≫ f).stalkMap w₀).hom
            ((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y))
              hw₀c.symm)).hom t)) := by
          obtain ⟨u, hu⟩ := hSfield.mul_inv_cancel hne
          exact ⟨⟨_, u, hu, by rw [hSfield.mul_comm]; exact hu⟩, rfl⟩
        have hunit_t' := IsUnit.of_map ((ιJC ≫ f).stalkMap w₀).hom _ hunit
        have hunit_t := hunit_t'.map
          ((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y)) hw₀c)).hom)
        have hmap : ((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y))
            hw₀c)).hom)
            (((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y))
              hw₀c.symm)).hom t)) = t := by
          rw [← RingHom.comp_apply]
          show ((eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y)) hw₀c.symm) ≫
            eqToHom (congrArg (fun y => A.presheaf.stalk (f.base y)) hw₀c))).hom t = t
          rw [eqToHom_trans]
          rfl
        exact (mem_nonunits_iff.mp ((IsLocalRing.mem_maximalIdeal t).mp ht))
          (hmap ▸ hunit_t)
    rw [show (1 : S) ⊗ₜ[R] (eR.inv.hom ((f.stalkMap c₀).hom t)) =
        (algebraMap R S (eR.inv.hom ((f.stalkMap c₀).hom t))) ⊗ₜ[R] (1 : R) from by
          rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul,
            smul_eq_mul, mul_one], h0]
    simp
  have hTequiv : (TensorProduct R S F) ≃+* S :=
    ((Algebra.TensorProduct.congr AlgEquiv.refl eAlg.symm).trans
      (Algebra.TensorProduct.tensorQuotientEquivOfLeKer R hJ'le)).trans
      (Algebra.TensorProduct.rid R R S) |>.toRingEquiv
  have hTfield : IsField (TensorProduct R S F) :=
    MulEquiv.isField hSfield hTequiv.toMulEquiv
  haveI : IsField (TensorProduct R S F) := hTfield
  have hφbij : Function.Bijective φ := by
    letI : Algebra (TensorProduct R S F)
        ((Limits.pullback ιJC (f.fiberι (f c₀))).presheaf.stalk p') :=
      φ.toAlgebra
    haveI : IsLocalization M
        ((Limits.pullback ιJC (f.fiberι (f c₀))).presheaf.stalk p') := hloc
    constructor
    · intro a b hab
      by_contra hne
      have hunit : IsUnit (a - b) := by
        obtain ⟨u, hu⟩ := hTfield.mul_inv_cancel (sub_ne_zero.mpr hne)
        exact ⟨⟨a - b, u, hu, by rw [hTfield.mul_comm]; exact hu⟩, rfl⟩
      have h0 := hunit.map φ
      rw [map_sub, hab, sub_self] at h0
      exact not_isUnit_zero h0
    · intro z
      obtain ⟨⟨r, m⟩, hm⟩ := IsLocalization.surj M z
      have hmφ : z * φ m = φ r := hm
      have hu : IsUnit (φ m) := IsLocalization.map_units _ m
      have hm0 : (m : TensorProduct R S F) ≠ 0 := by
        intro hm0
        rw [hm0, map_zero] at hu
        exact not_isUnit_zero hu
      obtain ⟨b, hb⟩ := hTfield.mul_inv_cancel hm0
      refine ⟨r * b, ?_⟩
      symm
      calc z = z * (φ m * φ b) := by
            rw [← map_mul, hb, map_one, mul_one]
        _ = φ r * φ b := by
            rw [← mul_assoc, hmφ]
        _ = φ (r * b) := (map_mul φ r _).symm
  have hPfield : IsField
      ((Limits.pullback ιJC (f.fiberι (f c₀))).presheaf.stalk p') :=
    MulEquiv.isField hTfield
      (RingEquiv.ofBijective φ hφbij).symm.toMulEquiv
  have hJffield : IsField (Jf.presheaf.stalk z) :=
    MulEquiv.isField hPfield
      (asIso (E.hom.stalkMap z)).commRingCatIsoToRingEquiv.symm.toMulEquiv
  have hlen : Module.length (Jf.presheaf.stalk z) (Jf.presheaf.stalk z) = 1 :=
    Module.length_eq_one_iff.mpr
      (isSimpleModule_self_iff_isUnit.mpr
        ⟨inferInstance, fun x hx => by
          obtain ⟨y, hy⟩ := hJffield.mul_inv_cancel hx
          exact ⟨⟨x, y, hy, by rw [hJffield.mul_comm]; exact hy⟩, rfl⟩⟩)
  simpa using hlen

end HodgeAtoms.Stack
