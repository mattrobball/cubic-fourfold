module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Modules.RationalFunctions
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import HodgeAtoms.Nodes.«def».chow.generic_fibre_degree_zero
import HodgeAtoms.Nodes.«def».chow.presheaf_open_immersion_lift_generic
import HodgeAtoms.Nodes.«def».chow.coarse_space_point_generic_of_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_algebraic_space_points_closure_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_field_iso.isGenericPoint_map_of_denseRange
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClassPresheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.exists_isoClass_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.relative_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_chart_image

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory WithZero Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Scheme-level germ formula: for a dominant morphism `φ : W ⟶ V` of integral schemes inducing
an isomorphism on function fields and a ring isomorphism `α : K(W) ≃+* K(F)`, the morphism
`θ = Spec(α) ≫ (Spec K(W) ⟶ W) ≫ φ : Spec K(F) ⟶ V` pulls a global section `r` on `V` back to
the element `α(φ^*(germ_V r))` of `K(F)`, read through `ΓSpecIso`. -/
private theorem exists_specMap_fromSpecFunctionField_germ {W V F : Scheme.{u}} [AlgebraicGeometry.IsIntegral W]
    [AlgebraicGeometry.IsIntegral V] [AlgebraicGeometry.IsIntegral F] (φ : W ⟶ V) [IsDominant φ]
    [IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap φ)]
    (α : W.functionField ≃+* F.functionField) :
    ∃ θ : Spec F.functionField ⟶ V,
      (∀ r : Γ(V, ⊤), α (φ.functionFieldEquiv (V.germToFunctionField ⊤ r)) =
        (Scheme.ΓSpecIso F.functionField).hom (θ.appTop r)) ∧
      θ = Spec.map (CommRingCat.ofHom α.toRingHom) ≫
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField W ≫ φ := by
  refine ⟨Spec.map (CommRingCat.ofHom α.toRingHom) ≫
    TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField W ≫ φ, ?_, rfl⟩
  intro r
  have hφ : φ.functionFieldEquiv (V.germToFunctionField ⊤ r) =
      W.germToFunctionField ⊤ (φ.appTop r) := by
    rw [AlgebraicGeometry.Scheme.Hom.functionFieldEquiv_apply]
    have h := φ.germToFunctionField_functionFieldMap (⊤ : V.Opens)
    have hr := congr($h r)
    simp only [CommRingCat.comp_apply] at hr
    exact hr
  have hspec : ∀ s : Γ(W, ⊤),
      (Scheme.ΓSpecIso W.functionField).hom
          ((TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField W).appTop s) =
        W.germToFunctionField ⊤ s := by
    intro s
    simp only [Scheme.Hom.appTop,
      TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_app]
    simp
    rw [AlgebraicGeometry.Spec.map_appTop]
    simp only [CommRingCat.comp_apply]
    show (Scheme.ΓSpecIso W.functionField).hom
        ((Spec W.functionField).presheaf.map (𝟙 (⊤ : (Spec W.functionField).Opens)).op
          ((Scheme.ΓSpecIso W.functionField).inv (W.germToFunctionField ⊤
            ((Scheme.ΓSpecIso Γ(W, ⊤)).hom ((Scheme.ΓSpecIso Γ(W, ⊤)).inv s))))) =
      W.germToFunctionField ⊤ s
    simp
  have hmap : ∀ t : Γ(Spec W.functionField, ⊤),
      (Scheme.ΓSpecIso F.functionField).hom
          ((Spec.map (CommRingCat.ofHom α.toRingHom)).appTop t) =
        α ((Scheme.ΓSpecIso W.functionField).hom t) := by
    intro t
    have hnat := congr($(Scheme.ΓSpecIso_naturality (CommRingCat.ofHom α.toRingHom)) t)
    simp only [CommRingCat.comp_apply] at hnat
    exact hnat
  rw [hφ, ← hspec (φ.appTop r), ← hmap]
  rfl

/-- The composite `G ⟶ V_B ⟶ V` from the generic fibre `G` of a morphism `f : V_B ⟶ B` from a
dense open subscheme `V_B` of an integral scheme `V` induces an isomorphism on function fields:
the generic-fibre inclusion is an isomorphism on the stalk at the generic point of `G`, and the
dominant open immersion `V_B ⟶ V` is one at the generic point of `V_B`. -/
private theorem isIso_functionFieldMap_genericFibre_comp {V V_B B G : Scheme.{u}} [AlgebraicGeometry.IsIntegral V]
    [AlgebraicGeometry.IsIntegral V_B] [AlgebraicGeometry.IsIntegral B] [AlgebraicGeometry.IsIntegral G] (i : V_B ⟶ V) [IsOpenImmersion i]
    [IsDominant i] (f : V_B ⟶ B) (eG : G ≅ f.fiber (genericPoint B))
    [IsDominant (f.fiberι (genericPoint B))] :
    IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap
      (eG.hom ≫ f.fiberι (genericPoint B) ≫ i)) := by
  haveI : AlgebraicGeometry.IsIntegral (f.fiber (genericPoint B)) := IsIntegral.of_isIso eG.hom
  have hstalk : IsIso ((f.fiberι (genericPoint B)).stalkMap
      (genericPoint (f.fiber (genericPoint B)))) :=
    HodgeAtoms.AlgebraicCycle.isIso_stalkMap_fiberι_genericPoint f _
  haveI := hstalk
  infer_instance

/-- A transformation to a discrete target is determined by its value on the identity. -/
private theorem yonedaStrongAtId {T : Scheme.{u}} {M : SchemePresheaf.{u}}
    (q : (schemeStack T).toSchPseudofunctor.StrongTrans (Pseudofunctor.ofPresheaf.{u + 1} M)) :
    ofPresheafHom (yonedaEquiv.symm (pt M ((q.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))) = q := by
  have he : yonedaEquiv (homOfStrongTrans q) =
      pt M ((q.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) :=
    homOfStrongTrans_app q (op T) (𝟙 T)
  rw [← he, Equiv.symm_apply_apply]
  apply strongTrans_eq_of_pt
  rintro U ⟨⟨f⟩⟩
  exact (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
    (homOfStrongTrans q) _).trans (homOfStrongTrans_app q (op U) f)

private theorem residueObjectPoint {X : StackInGroupoids.{u}} {S : Scheme.{u}}
    (x : X.toSchPseudofunctor.obj (.mk (op S))) (s : S) :
    StackPoints.ofObj x s = StackPoints.mk ⟨Spec (S.residueField s),
      IsSpecOfField.ofSpec (S.residueField s) (Field.toIsField _),
      (X.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj x⟩ :=
  (StackPoints.ofObj_eq_quot_mk x s).trans
    (StackPoints.mk_eq_quot_mk (X := X) ⟨Spec (S.residueField s),
      IsSpecOfField.ofSpec (S.residueField s) (Field.toIsField _),
      (X.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj x⟩).symm

private theorem pointInSchemeRange {X : StackInGroupoids.{u}} {F : Scheme.{u}}
    (r : StackInGroupoids.Hom (schemeStack F) X) {S L : Scheme.{u}}
    (hS : IsSpecOfField S) (hL : IsSpecOfField L)
    (x : X.toSchPseudofunctor.obj (.mk (op S))) (i : L ⟶ S) (m : L ⟶ F)
    (e : (r.app (.mk (op L))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (L ⟶ F)) from ⟨⟨m⟩⟩) ≅
      (X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x) :
    StackPoints.mk ⟨S, hS, x⟩ ∈ Set.range (StackPoints.ofScheme r) := by
  obtain ⟨l⟩ := (isSpecOfField_subsingleton hL).2
  refine ⟨m l, ?_⟩
  rw [← StackPoints.ofObj_app_schemeMap, residueObjectPoint]
  let A := X.toSchPseudofunctor
  let k := L.fromSpecResidueField l
  have hd : IsSpecOfField (Spec (L.residueField l)) := ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩
  refine StackPoints.mk_eq_of_pullback_iso _ hS hd (𝟙 _) (k ≫ i) ?_
  exact (Cat.Hom.toNatIso (A.mapId (.mk (op (Spec (L.residueField l)))))).app _ ≪≫
    (A.map k.op.toLoc).toFunctor.mapIso e ≪≫
    (Cat.Hom.toNatIso (A.mapComp i.op.toLoc k.op.toLoc)).symm.app x

private theorem continuousToSpacePoints {X : StackInGroupoids.{u}} {M : AlgSpace.{u}}
    (β : StackInGroupoids.Hom X (ofAlgSpace M)) :
    Continuous (coarseOpenPointMap β) := by
  rw [continuous_def]
  intro O hO
  rw [StackPoints.isOpen_iff_ofScheme]
  intro U p
  let z := (p.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  let a : yoneda.obj U ⟶ M.obj :=
    yonedaEquiv.symm (pt M.obj ((β.app (.mk (op U))).toFunctor.obj z))
  have ha : Continuous (fun y : U => Points.map a (schemePoint U y)) :=
    continuous_iSup_rng (i := U) (continuous_iSup_rng (i := a) continuous_coinduced_rng)
  have he : coarseOpenPointMap β ∘ StackPoints.ofScheme p =
      fun y => Points.map a (schemePoint U y) := by
    funext y
    rw [Function.comp_apply, StackPoints.ofScheme_eq_ofObj, residueObjectPoint,
      schemePoint_eq, Points.map_mk]
    refine (coarseOpenPointMap_mk (F := X) (M := M.obj) β _).trans ?_
    have hnat := hom_eq M.obj
      ((Cat.Hom.toNatIso (β.naturality (U.fromSpecResidueField y).op.toLoc)).hom.app z)
    have h := hnat.trans (pt_map M.obj (U.fromSpecResidueField y) _)
    exact congrArg (fun w : M.obj.obj (op (Spec (U.residueField y))) =>
      Points.mk (F := M.obj) ⟨Spec (U.residueField y),
        IsSpecOfField.ofSpec (U.residueField y) (Field.toIsField _), w⟩) h
  rw [← Set.preimage_comp, he]
  exact hO.preimage ha

private theorem genericProjectionOfRange {X : StackInGroupoids.{u}}
    {F : Scheme.{u}} [AlgebraicGeometry.IsIntegral F] (r : StackInGroupoids.Hom (schemeStack F) X)
    {η : StackPoints X} (hη : IsGenericPoint η Set.univ)
    (h : η ∈ Set.range (StackPoints.ofScheme r)) (t : Spec F.functionField) :
    IsGenericPoint (StackPoints.ofScheme
      ((ofPresheafHom (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F))).vcomp r)
      t) Set.univ := by
  have hc : Continuous (StackPoints.ofScheme r) :=
    continuous_def.mpr fun _ hO => (StackPoints.isOpen_iff_ofScheme.mp hO) F r
  have hd : DenseRange (StackPoints.ofScheme r) := by
    intro y
    exact closure_mono (Set.singleton_subset_iff.mpr h)
      (show y ∈ closure ({η} : Set (StackPoints X)) by rw [isGenericPoint_def.mp hη]; trivial)
  have ht : (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F) t = genericPoint F := by
    apply Inseparable.eq
    refine Specializes.antisymm ?_ ((genericPoint_spec F).specializes (Set.mem_univ _))
    refine specializes_iff_forall_open.mpr fun U hU h => ?_
    let V : F.Opens := ⟨U, hU⟩
    have hV : Nonempty V := ⟨⟨_, h⟩⟩
    have hm : t ∈ (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F) ⁻¹ᵁ V := by
      rw [TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_preimage V]
      trivial
    exact hm
  rw [StackPoints.ofScheme_precomp, ht]
  exact isGenericPoint_map_of_denseRange hc hd (genericPoint_spec F)

/-- Lift a compatible pair over L using essential surjectivity of the fibre equivalence. -/
private theorem representedPairLift {Y : StackInGroupoids.{u}} {M : AlgSpace.{u}}
    {f : StackInGroupoids.Hom Y (ofAlgSpace M)} {T : Scheme.{u}}
    {a : yoneda.obj T ⟶ M.obj} (R : SpaceRep f (ofPresheafHom a))
    {F : Scheme.{u}} (e : yoneda.obj F ≅ R.space)
    {L : Scheme.{u}} (y : Y.toSchPseudofunctor.obj (.mk (op L))) (j : L ⟶ T)
    (h : pt M.obj ((f.app (.mk (op L))).toFunctor.obj y) = a.app (op L) j) :
    ∃ m : L ⟶ F, Nonempty
      ((((ofPresheafHom e.hom).vcomp
        (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst _ _))).app
          (.mk (op L))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (L ⟶ F)) from ⟨⟨m⟩⟩) ≅ y) := by
  let t := ofPresheafHom a
  let z : (schemeStack T).toSchPseudofunctor.obj (.mk (op L)) := ⟨⟨j⟩⟩
  have hz : pt M.obj ((t.app (.mk (op L))).toFunctor.obj z) = a.app (op L) j :=
    Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj a z
  let pair : (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t).obj (.mk (op L)) :=
    ⟨y, z, eqToIso ((Pseudofunctor.ofPresheaf.objEquiv (op L)).injective (h.trans hz.symm))⟩
  let E := R.equiv (op L)
  have hE : E.IsEquivalence := R.isEquivalence (op L)
  let w := E.objPreimage pair
  let m : L ⟶ F := e.inv.app (op L) (pt R.space w)
  have hm : e.hom.app (op L) m = pt R.space w := by
    exact ConcreteCategory.congr_hom (Iso.inv_hom_id_app e (op L)) (pt R.space w)
  let v : (schemeStack F).toSchPseudofunctor.obj (.mk (op L)) := ⟨⟨m⟩⟩
  have hv : ((ofPresheafHom e.hom).app (.mk (op L))).toFunctor.obj v = w := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (op L)).injective
    exact (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj e.hom v).trans hm
  have he : (R.bicategoricalEquivalence.hom.app (.mk (op L))).toFunctor.obj
      (((ofPresheafHom e.hom).app (.mk (op L))).toFunctor.obj v) ≅ pair := by
    rw [hv]
    exact eqToIso (R.bicategoricalEquivalence_hom_app_obj (op L) w) ≪≫
      E.objObjPreimageIso pair
  exact ⟨m, ⟨((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f t).app (.mk (op L))).toFunctor.mapIso he⟩⟩

/-- A point of F gives a witness over the generic point of the base. Decency then
identifies that base point with the image of any generic point of X. -/
private theorem genericBaseImage {X Y : StackInGroupoids.{u}} {M : AlgSpace.{u}}
    (hM : decentAlgebraicSpace M) (f : StackInGroupoids.Hom Y (ofAlgSpace M))
    (I : StackInGroupoids.Hom X Y) (l : StackInGroupoids.Hom Y X)
    (hil : ∀ (S : Scheme.{u}) (y : Y.toSchPseudofunctor.obj (.mk (op S))),
      (I.app (.mk (op S))).toFunctor.obj ((l.app (.mk (op S))).toFunctor.obj y) = y)
    {T : Scheme.{u}} (hT : IsSpecOfField T) (a : yoneda.obj T ⟶ M.obj)
    (ha : IsGenericPoint (Points.mk ⟨T, hT, a.app (op T) (𝟙 T)⟩) Set.univ)
    (R : SpaceRep f (ofPresheafHom a)) {F : Scheme.{u}} [AlgebraicGeometry.IsIntegral F]
    (e : yoneda.obj F ≅ R.space) (η : StackPoints X) (hη : IsGenericPoint η Set.univ) :
    coarseOpenPointMap (I.vcomp f) η = Points.mk ⟨T, hT, a.app (op T) (𝟙 T)⟩ := by
  let S := Spec F.functionField
  have hS : IsSpecOfField S := ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let w := e.hom.app (op S) (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F)
  let P := (R.equiv (op S)).obj ⟨⟨w⟩⟩
  let j : S ⟶ T := pt (yoneda.obj T) P.snd
  have hj : pt M.obj ((f.app (.mk (op S))).toFunctor.obj P.fst) =
      M.obj.map j.op (a.app (op T) (𝟙 T)) := by
    have h1 : pt M.obj (((ofPresheafHom a).app (.mk (op S))).toFunctor.obj P.snd) =
        a.app (op S) j :=
      Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj a P.snd
    refine (hom_eq M.obj P.iso.hom).trans (h1.trans ?_)
    simpa using a.naturality_apply j.op (𝟙 T)
  have hmem : Points.mk ⟨T, hT, a.app (op T) (𝟙 T)⟩ ∈
      Set.range (coarseOpenPointMap (I.vcomp f)) := by
    refine ⟨StackPoints.mk ⟨S, hS, (l.app (.mk (op S))).toFunctor.obj P.fst⟩, ?_⟩
    rw [coarseOpenPointMap_mk]
    apply Points.sound
    refine ⟨S, hS, 𝟙 _, j, ?_⟩
    have hpt : pt M.obj ((f.app (.mk (op S))).toFunctor.obj
        ((I.app (.mk (op S))).toFunctor.obj ((l.app (.mk (op S))).toFunctor.obj P.fst))) =
        M.obj.map j.op (a.app (op T) (𝟙 T)) := by rw [hil]; exact hj
    exact (M.obj.map_id_apply (op S) _).trans hpt
  have hd : DenseRange (coarseOpenPointMap (I.vcomp f)) := by
    intro p
    apply closure_mono (Set.singleton_subset_iff.mpr hmem)
    rw [isGenericPoint_def.mp ha]
    exact Set.mem_univ p
  have hg := isGenericPoint_map_of_denseRange (continuousToSpacePoints (M := M) (I.vcomp f)) hd hη
  exact decent_algebraic_space_points_closure_eq M hM
    ((isGenericPoint_def.mp hg).trans (isGenericPoint_def.mp ha).symm)

/-- Pass to a common field over which the images agree as sections. A pair over this
field lifts to F and still represents the original generic point of X. -/
private theorem genericInRepresentedRange {X Y : StackInGroupoids.{u}} {M : AlgSpace.{u}}
    (hM : decentAlgebraicSpace M) (f : StackInGroupoids.Hom Y (ofAlgSpace M))
    (I : StackInGroupoids.Hom X Y) (l : StackInGroupoids.Hom Y X)
    (hil : ∀ (S : Scheme.{u}) (y : Y.toSchPseudofunctor.obj (.mk (op S))),
      (I.app (.mk (op S))).toFunctor.obj ((l.app (.mk (op S))).toFunctor.obj y) = y)
    (hli : ∀ (S : Scheme.{u}) (x : X.toSchPseudofunctor.obj (.mk (op S))),
      (l.app (.mk (op S))).toFunctor.obj ((I.app (.mk (op S))).toFunctor.obj x) = x)
    {T : Scheme.{u}} (hT : IsSpecOfField T) (a : yoneda.obj T ⟶ M.obj)
    (ha : IsGenericPoint (Points.mk ⟨T, hT, a.app (op T) (𝟙 T)⟩) Set.univ)
    (R : SpaceRep f (ofPresheafHom a)) {F : Scheme.{u}} [AlgebraicGeometry.IsIntegral F]
    (e : yoneda.obj F ≅ R.space) (η : StackPoints X) (hη : IsGenericPoint η Set.univ) :
    η ∈ Set.range (StackPoints.ofScheme
      ((ofPresheafHom e.hom).vcomp
        ((R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst _ _)).vcomp l))) := by
  have h := genericBaseImage hM f I l hil hT a ha R e η hη
  obtain ⟨⟨S, hS, x⟩, rfl⟩ := StackPoints.exists_rep η
  rw [coarseOpenPointMap_mk] at h
  obtain ⟨L, hL, i, j, hij⟩ := points_mk_eq_iff.mp h
  let x' := (X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x
  let y := (I.app (.mk (op L))).toFunctor.obj x'
  let β := I.vcomp f
  have hp : pt M.obj ((f.app (.mk (op L))).toFunctor.obj y) = a.app (op L) j := by
    have hn := hom_eq M.obj ((Cat.Hom.toNatIso (β.naturality i.op.toLoc)).hom.app x)
    have hj : a.app (op L) j = M.obj.map j.op (a.app (op T) (𝟙 T)) := by
      simpa using a.naturality_apply j.op (𝟙 T)
    exact (hn.trans (pt_map M.obj i _)).trans (hij.trans hj.symm)
  obtain ⟨m, ⟨hm⟩⟩ := representedPairLift (M := M) (f := f) (a := a) R e y j hp
  refine pointInSchemeRange _ hS hL x i m ?_
  exact (l.app (.mk (op L))).toFunctor.mapIso hm ≪≫ eqToIso (hli L x')

/-- Apply the range argument to the inclusion of the whole substack and its inverse. -/
private theorem genericWholeProjection {Y : StackInGroupoids.{u}}
    (W : ClosedSubstack Y) (hw : W.objects.prop = ⊤)
    {M : AlgSpace.{u}} (hM : decentAlgebraicSpace M)
    (f : StackInGroupoids.Hom Y (ofAlgSpace M)) {B : Scheme.{u}} [AlgebraicGeometry.IsIntegral B]
    (j : yoneda.obj B ⟶ M.obj) (hd : DenseRange (Points.map j))
    (R : SpaceRep f (ofPresheafHom (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ j)))
    {F : Scheme.{u}} [AlgebraicGeometry.IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (η : StackPoints W.toStack) (hη : IsGenericPoint η Set.univ) :
    η ∈ Set.range (StackPoints.ofScheme
      ((ofPresheafHom e.hom).vcomp
        ((R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst _ _)).vcomp
          (W.lift (Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor)
            (fun _ _ => by rw [hw]; trivial))))) := by
  let _ : (W.objects : Y.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj := W.isClosedUnderMapObj
  let I : StackInGroupoids.Hom W.toStack Y := Pseudofunctor.ObjectProperty.ι W.objects
  let l := W.lift (Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor)
    (fun _ _ => by rw [hw]; trivial)
  have hil (S : Scheme.{u}) (y : Y.toSchPseudofunctor.obj (.mk (op S))) :
      (I.app (.mk (op S))).toFunctor.obj ((l.app (.mk (op S))).toFunctor.obj y) = y :=
    congrArg (fun q : StackInGroupoids.Hom Y Y => (q.app (.mk (op S))).toFunctor.obj y)
      (W.lift_comp_inclusion (Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor)
        (fun _ _ => by rw [hw]; trivial))
  have hli (S : Scheme.{u}) (x : W.toStack.toSchPseudofunctor.obj (.mk (op S))) :
      (l.app (.mk (op S))).toFunctor.obj ((I.app (.mk (op S))).toFunctor.obj x) = x :=
    CategoryTheory.ObjectProperty.FullSubcategory.ext (hil S ((I.app (.mk (op S))).toFunctor.obj x))
  let T := Spec (B.residueField (genericPoint B))
  have hT : IsSpecOfField T := ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let a := yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ j
  have ha : IsGenericPoint (Points.mk ⟨T, hT, a.app (op T) (𝟙 T)⟩) Set.univ := by
    have hg := genericChartImage j hd
    rw [schemePoint_eq, Points.map_mk] at hg
    have happ : a.app (op T) (𝟙 T) =
        j.app (op T) (B.fromSpecResidueField (genericPoint B)) :=
      congrArg (j.app (op T)) (Category.id_comp (B.fromSpecResidueField (genericPoint B)))
    rw [happ]
    exact hg
  exact genericInRepresentedRange hM f I l hil hli hT a ha R e η hη

/-- Reassociate before substituting the specific stack morphisms. -/
private theorem coarseCompositeAssoc {A B C D E : SchPseudofunctor.{u}}
    {M : SchemePresheaf.{u}} (a : A.StrongTrans B) (b : B.StrongTrans C)
    (c : C.StrongTrans D) (d : D.StrongTrans E)
    (π : E.StrongTrans (Pseudofunctor.ofPresheaf.{u + 1} M)) :
    (a.vcomp (b.vcomp (c.vcomp d))).vcomp π =
      a.vcomp (b.vcomp (c.vcomp (d.vcomp π))) := by
  apply strongTrans_eq_of_pt
  intro T x
  exact Eq.refl (pt M ((π.app (.mk (op T))).toFunctor.obj
    (((a.vcomp (b.vcomp (c.vcomp d))).app (.mk (op T))).toFunctor.obj x)))

/-- Lift the coarse section at the identity through the open chart and recover the
transformation by Yoneda. -/
private theorem liftGenericCoarsePoint {B : Scheme.{u}} (X : StackOver B)
    (hDM : IsDeligneMumford X.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X) (M : AlgSpace.{u})
    (π : StackInGroupoids.Hom X.X (ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack X hDM hSep hFT M π)
    {V T : Scheme.{u}} [AlgebraicGeometry.IsIntegral V] (j : yoneda.obj V ⟶ M.obj)
    (hj : (@IsOpenImmersion).presheaf j)
    (r : StackInGroupoids.Hom (schemeStack T) X.X)
    (hr : ∀ t : T, IsGenericPoint (StackPoints.ofScheme r t) Set.univ) :
    ∃ θ : T ⟶ V, (∀ t : T, θ t = genericPoint V) ∧
      ofPresheafHom (yoneda.map θ ≫ j) = r.vcomp π := by
  let x := (r.app (.mk (op T))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  let a := yonedaEquiv.symm (pt M.obj ((π.app (.mk (op T))).toFunctor.obj x))
  have ha (t : T) : IsGenericPoint (Points.map a (schemePoint T t)) Set.univ := by
    have ht := hr t
    rw [StackPoints.ofScheme_eq_ofObj] at ht
    exact coarseSpace_point_generic_of_obj X hDM hSep hFT M π hCoarse x t ht
  obtain ⟨θ, hfac, hgen⟩ := presheafOpenImmersion_lift_generic j hj a ha
  refine ⟨θ, hgen, ?_⟩
  rw [hfac]
  exact yonedaStrongAtId (M := M.obj) (r.vcomp π)

/-- Geometric theta: there is a dominant morphism `θ : Spec K(F) ⟶ V` satisfying the
strong-transformation equation `j_V ∘ θ = c ∘ h ∘ η_F` of the parent. -/
@[blueprint "canonical_field_iso.geometric_theta"]
theorem canonicalFieldIso_geometricTheta
    {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [AlgebraicGeometry.IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [AlgebraicGeometry.IsIntegral F] [IsLocallyNoetherian F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase))) :
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
    ∃ θ : Spec F.functionField ⟶
        (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1,
      (∀ t : Spec F.functionField,
        θ t = genericPoint (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1) ∧
      ((ofPresheafHom (yoneda.map θ ≫
          (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.2.1) :
        (schemeStack (Spec F.functionField)).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace
            (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).1).X.toSchPseudofunctor) =
      (ofPresheafHom
          (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F))).vcomp
        ((ofPresheafHom e.hom).vcomp
          ((R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst _ _)).vcomp
            ((νM₁.sourceWhole.W.lift
                (Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor)
                (fun _ _ => by rw [νM₁.source_is_whole]; trivial)).vcomp
              (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.1.left)))) := by
  let D := selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole
  have hV : AlgebraicGeometry.IsIntegral D.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
  let rF : StackInGroupoids.Hom (schemeStack F) νM₁.sourceWhole.W.toStack :=
    (ofPresheafHom e.hom).vcomp
      ((R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst _ _)).vcomp
        (νM₁.sourceWhole.W.lift
          (Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor)
          (fun _ _ => by rw [νM₁.source_is_whole]; trivial)))
  let r := (ofPresheafHom
    (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F))).vcomp rF
  have hr : ∀ t : Spec F.functionField, IsGenericPoint (StackPoints.ofScheme r t) Set.univ := by
    obtain ⟨η, hη⟩ := integral_points_generic νM₁.sourceWhole
    have hmem : η ∈ Set.range (StackPoints.ofScheme rF) := by
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      exact genericWholeProjection νM₁.sourceWhole.W νM₁.source_is_whole hM₂_int.1
        (iν.left.vcomp gStack.left) jB hjB_dense R e η hη
    exact genericProjectionOfRange rF hη hmem
  obtain ⟨θ, hθ, he⟩ := liftGenericCoarsePoint (νM₁.sourceWhole.W.toStackOver νM₁.source)
    D.2.2.2.2.1 D.2.2.2.2.2.1 D.2.2.2.2.2.2.1 D.1.left D.2.1.left D.2.2.2.2.2.2.2.1
    D.2.2.2.1 D.2.2.2.2.2.2.2.2.2.1 r hr
  refine ⟨θ, hθ, he.trans ?_⟩
  exact coarseCompositeAssoc (M := D.1.left.obj)
    (ofPresheafHom (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F)))
    (ofPresheafHom e.hom)
    (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst _ _))
    (νM₁.sourceWhole.W.lift (Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor)
      (fun _ _ => by rw [νM₁.source_is_whole]; trivial)) D.2.1.left

/-- A coarse moduli space map from a whole closed substack of a stack admitting a representable
morphism to a whole closed substack of an algebraic space is a fiberwise equivalence (surjective
on objects, reflects isomorphisms, and the source fibres are thin). -/
private theorem coarseMap_equiv_of_representable_over_algSpace
    {S : Scheme.{u}} {X : StackOver S} (W : ClosedSubstack X.X)
    (hW_top : W.objects.prop = ⊤)
    {M₁ : AlgSpace.{u}} (MW₁ : ClosedSubstack (ofAlgSpace M₁))
    (hMW₁_top : MW₁.objects.prop = ⊤)
    (ν : StackInGroupoids.Hom X.X MW₁.toStack)
    {P : BaseHomProperty.{u}} (hν : IsRepresentableWith P ν)
    {M : AlgSpace.{u}} (π_W : StackInGroupoids.Hom W.toStack (ofAlgSpace M))
    (hInit : ∀ (A : AlgSpace.{u}) (g : StackInGroupoids.Hom W.toStack (ofAlgSpace A)),
      ∃! f : M ⟶ A, Nonempty (Pseudofunctor.StrongTrans.Modification
        (π_W.vcomp (ofPresheafHom f.hom)) g)) :
    (∀ (Z : Scheme.{u}) (m : M.obj.obj (op Z)),
      ∃ w : W.toStack.toSchPseudofunctor.obj ⟨op Z⟩,
        pt M.obj ((π_W.app ⟨op Z⟩).toFunctor.obj w) = m) ∧
    (∀ (Z : Scheme.{u}) (w₁ w₂ : W.toStack.toSchPseudofunctor.obj ⟨op Z⟩),
      pt M.obj ((π_W.app ⟨op Z⟩).toFunctor.obj w₁) =
        pt M.obj ((π_W.app ⟨op Z⟩).toFunctor.obj w₂) →
      Nonempty (w₁ ≅ w₂)) ∧
    (∀ (Z : Scheme.{u}) (w₁ w₂ : W.toStack.toSchPseudofunctor.obj ⟨op Z⟩),
      Subsingleton (w₁ ⟶ w₂)) := by
  classical
  let _ : (W.objects : X.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    W.isClosedUnderMapObj
  let _ : (MW₁.objects : (ofAlgSpace M₁).toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    MW₁.isClosedUnderMapObj
  let ιW : StackInGroupoids.Hom W.toStack X.X := Pseudofunctor.ObjectProperty.ι W.objects
  let lW : StackInGroupoids.Hom X.X W.toStack :=
    W.lift (Pseudofunctor.StrongTrans.id X.X.toSchPseudofunctor) (fun _ _ => by rw [hW_top]; trivial)
  have hliW (Z : Scheme.{u}) (w : W.toStack.toSchPseudofunctor.obj ⟨op Z⟩) :
      (lW.app ⟨op Z⟩).toFunctor.obj ((ιW.app ⟨op Z⟩).toFunctor.obj w) = w :=
    CategoryTheory.ObjectProperty.FullSubcategory.ext (rfl)
  let ιMW : StackInGroupoids.Hom MW₁.toStack (ofAlgSpace M₁) :=
    Pseudofunctor.ObjectProperty.ι MW₁.objects
  let lMW : StackInGroupoids.Hom (ofAlgSpace M₁) MW₁.toStack :=
    MW₁.lift (Pseudofunctor.StrongTrans.id (ofAlgSpace M₁).toSchPseudofunctor)
      (fun _ _ => by rw [hMW₁_top]; trivial)
  have hThinMW (b : Scheme.{u}ᵒᵖ) (y₁ y₂ : MW₁.toStack.toSchPseudofunctor.obj ⟨b⟩) :
      Subsingleton (y₁ ⟶ y₂) :=
    ⟨fun α β => by
      apply InducedCategory.hom_ext
      exact (inferInstance : Subsingleton ((ιMW.app ⟨b⟩).toFunctor.obj y₁ ⟶
        (ιMW.app ⟨b⟩).toFunctor.obj y₂)).elim _ _⟩
  -- Every object of MW₁ over b determines a point of M₁(b), and vice versa.
  let toM₁ (b : Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj ⟨b⟩) : M₁.obj.obj b :=
    pt M₁.obj ((ιMW.app ⟨b⟩).toFunctor.obj ((ν.app ⟨b⟩).toFunctor.obj x))
  let tOf (Z : Scheme.{u}) (z : yoneda.obj Z ⟶ M₁.obj) :
      (schemeStack Z).toSchPseudofunctor.StrongTrans MW₁.toStack.toSchPseudofunctor :=
    (ofPresheafHom z).vcomp lMW
  -- Thinness of X.X(b).
  have hThinX (b : Scheme.{u}ᵒᵖ) (x₁ x₂ : X.X.toSchPseudofunctor.obj ⟨b⟩) :
      Subsingleton (x₁ ⟶ x₂) := by
    refine ⟨fun α β => ?_⟩
    let z : yoneda.obj b.unop ⟶ M₁.obj := yonedaEquiv.symm (toM₁ b x₁)
    obtain ⟨R, -⟩ := hν.2.2 b.unop (tOf b.unop z)
    have h₁ : ((ν.app ⟨b⟩).toFunctor.obj x₁) =
        ((tOf b.unop z).app ⟨b⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (b.unop ⟶ b.unop)) from ⟨⟨𝟙 b.unop⟩⟩) := by
      apply CategoryTheory.ObjectProperty.FullSubcategory.ext
      apply (Pseudofunctor.ofPresheaf.objEquiv b).injective
      change toM₁ b x₁ = z.app b (𝟙 b.unop)
      simp [z, yonedaEquiv]
    have h₂ : ((ν.app ⟨b⟩).toFunctor.obj x₂) =
        ((tOf b.unop z).app ⟨b⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (b.unop ⟶ b.unop)) from ⟨⟨𝟙 b.unop⟩⟩) := by
      have hm : toM₁ b x₁ = toM₁ b x₂ :=
        hom_eq M₁.obj ((ιMW.app ⟨b⟩).toFunctor.map ((ν.app ⟨b⟩).toFunctor.map α))
      apply CategoryTheory.ObjectProperty.FullSubcategory.ext
      apply (Pseudofunctor.ofPresheaf.objEquiv b).injective
      change toM₁ b x₂ = z.app b (𝟙 b.unop)
      rw [← hm]; simp [z, yonedaEquiv]
    let c₁ : Limits.CategoricalPullback (ν.app ⟨b⟩).toFunctor ((tOf b.unop z).app ⟨b⟩).toFunctor :=
      ⟨x₁, ⟨⟨𝟙 b.unop⟩⟩, eqToIso h₁⟩
    let c₂ : Limits.CategoricalPullback (ν.app ⟨b⟩).toFunctor ((tOf b.unop z).app ⟨b⟩).toFunctor :=
      ⟨x₂, ⟨⟨𝟙 b.unop⟩⟩, eqToIso h₂⟩
    let mα : c₁ ⟶ c₂ := ⟨α, 𝟙 _, (hThinMW b _ _).elim _ _⟩
    let mβ : c₁ ⟶ c₂ := ⟨β, 𝟙 _, (hThinMW b _ _).elim _ _⟩
    have hEq : mα = mβ := by
      have : (R.equiv b).IsEquivalence := R.isEquivalence b
      have hmap : (R.equiv b).inv.map mα = (R.equiv b).inv.map mβ := Discrete.hom_eq
      exact (R.equiv b).inv.map_injective hmap
    exact congrArg (fun m => m.fst) hEq
  -- Smallness of isomorphism classes of X.X(b).
  have hSmallX (b : Scheme.{u}ᵒᵖ) :
      Small.{u} (Quotient (isIsomorphicSetoid (X.X.toSchPseudofunctor.obj ⟨b⟩))) := by
    let repFor (m : M₁.obj.obj b) : SpaceRep ν (tOf b.unop (yonedaEquiv.symm m)) :=
      Classical.choose (hν.2.2 b.unop (tOf b.unop (yonedaEquiv.symm m)))
    let code : X.X.toSchPseudofunctor.obj ⟨b⟩ → Σ m : M₁.obj.obj b, (repFor m).space.obj b :=
      fun x =>
        let m := toM₁ b x
        have hm : (ν.app ⟨b⟩).toFunctor.obj x =
            ((tOf b.unop (yonedaEquiv.symm m)).app ⟨b⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (b.unop ⟶ b.unop)) from ⟨⟨𝟙 b.unop⟩⟩) := by
          apply CategoryTheory.ObjectProperty.FullSubcategory.ext
          apply (Pseudofunctor.ofPresheaf.objEquiv b).injective
          change m = (yonedaEquiv.symm m).app b (𝟙 b.unop)
          simp [yonedaEquiv]
        ⟨m, (repFor m).pointOf ⟨x, ⟨⟨𝟙 b.unop⟩⟩, eqToIso hm⟩⟩
    have hcode_iso : ∀ {x y : X.X.toSchPseudofunctor.obj ⟨b⟩},
        Nonempty (x ≅ y) → code x = code y := by
      intro x y ⟨e⟩
      have hm : toM₁ b x = toM₁ b y :=
        hom_eq M₁.obj ((ιMW.app ⟨b⟩).toFunctor.map ((ν.app ⟨b⟩).toFunctor.map e.hom))
      have hgen : ∀ (m₁ m₂ : M₁.obj.obj b) (hm' : m₁ = m₂)
          (h₁ : (ν.app ⟨b⟩).toFunctor.obj x =
            ((tOf b.unop (yonedaEquiv.symm m₁)).app ⟨b⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (b.unop ⟶ b.unop)) from ⟨⟨𝟙 b.unop⟩⟩))
          (h₂ : (ν.app ⟨b⟩).toFunctor.obj y =
            ((tOf b.unop (yonedaEquiv.symm m₂)).app ⟨b⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (b.unop ⟶ b.unop)) from ⟨⟨𝟙 b.unop⟩⟩)),
          (⟨m₁, (repFor m₁).pointOf ⟨x, ⟨⟨𝟙 b.unop⟩⟩, eqToIso h₁⟩⟩ :
            Σ m : M₁.obj.obj b, (repFor m).space.obj b) =
          ⟨m₂, (repFor m₂).pointOf ⟨y, ⟨⟨𝟙 b.unop⟩⟩, eqToIso h₂⟩⟩ := by
        rintro m₁ _ rfl h₁ h₂
        congr 1
        exact ((repFor m₁).pointOf_eq_iff).2
          ⟨{ hom := ⟨e.hom, 𝟙 _, (hThinMW b _ _).elim _ _⟩
             inv := ⟨e.inv, 𝟙 _, (hThinMW b _ _).elim _ _⟩
             hom_inv_id := Limits.CategoricalPullback.Hom.ext e.hom_inv_id Discrete.hom_eq
             inv_hom_id := Limits.CategoricalPullback.Hom.ext e.inv_hom_id Discrete.hom_eq }⟩
      exact hgen (toM₁ b x) (toM₁ b y) hm _ _
    have hcode_inj : ∀ {x y : X.X.toSchPseudofunctor.obj ⟨b⟩},
        code x = code y → Nonempty (x ≅ y) := by
      intro x y h
      have hgen : ∀ (m₁ m₂ : M₁.obj.obj b)
          (h₁ : (ν.app ⟨b⟩).toFunctor.obj x =
            ((tOf b.unop (yonedaEquiv.symm m₁)).app ⟨b⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (b.unop ⟶ b.unop)) from ⟨⟨𝟙 b.unop⟩⟩))
          (h₂ : (ν.app ⟨b⟩).toFunctor.obj y =
            ((tOf b.unop (yonedaEquiv.symm m₂)).app ⟨b⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (b.unop ⟶ b.unop)) from ⟨⟨𝟙 b.unop⟩⟩)),
          (⟨m₁, (repFor m₁).pointOf ⟨x, ⟨⟨𝟙 b.unop⟩⟩, eqToIso h₁⟩⟩ :
            Σ m : M₁.obj.obj b, (repFor m).space.obj b) =
          ⟨m₂, (repFor m₂).pointOf ⟨y, ⟨⟨𝟙 b.unop⟩⟩, eqToIso h₂⟩⟩ →
          Nonempty (x ≅ y) := by
        rintro m₁ m₂ h₁ h₂ heq
        have hm : m₁ = m₂ := congrArg Sigma.fst heq
        subst hm
        have hp : (repFor m₁).pointOf ⟨x, ⟨⟨𝟙 b.unop⟩⟩, eqToIso h₁⟩ =
            (repFor m₁).pointOf ⟨y, ⟨⟨𝟙 b.unop⟩⟩, eqToIso h₂⟩ :=
          eq_of_heq (Sigma.ext_iff.mp heq).2
        obtain ⟨e⟩ := ((repFor m₁).pointOf_eq_iff).1 hp
        exact ⟨{ hom := e.hom.fst, inv := e.inv.fst,
                 hom_inv_id := congrArg (fun m => m.fst) e.hom_inv_id,
                 inv_hom_id := congrArg (fun m => m.fst) e.inv_hom_id }⟩
      exact hgen (toM₁ b x) (toM₁ b y) _ _ h
    let qcode : Quotient (isIsomorphicSetoid (X.X.toSchPseudofunctor.obj ⟨b⟩)) →
        Σ m : M₁.obj.obj b, (repFor m).space.obj b :=
      Quotient.lift code (fun _ _ h => hcode_iso h)
    have hqinj : Function.Injective qcode := by
      intro a b hab
      induction a using Quotient.inductionOn with | _ x =>
      induction b using Quotient.inductionOn with | _ y =>
      exact Quotient.sound (hcode_inj hab)
    exact small_of_injective hqinj
  letI := hSmallX
  let D (b : Scheme.{u}ᵒᵖ) : Type (u + 1) := X.X.toSchPseudofunctor.obj ⟨b⟩
  let MF {b b' : Scheme.{u}ᵒᵖ} (v : b ⟶ b') : D b ⥤ D b' :=
    (X.X.toSchPseudofunctor.map v.toLoc).toFunctor
  let mId (b : Scheme.{u}ᵒᵖ) : MF (𝟙 b) ≅ 𝟭 (D b) :=
    Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId ⟨b⟩)
  let mComp {b₀ b₁ b₂ : Scheme.{u}ᵒᵖ} (v : b₀ ⟶ b₁) (w : b₁ ⟶ b₂) :
      MF (v ≫ w) ≅ MF v ⋙ MF w :=
    Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapComp v.toLoc w.toLoc)
  let A_pre : SchemePresheaf.{u} := isoClassPresheaf D MF mId mComp
  -- Projection p : A_pre ⟶ M₁.obj.
  let p : A_pre ⟶ M₁.obj :=
    { app := fun b => TypeCat.ofHom fun a =>
        Quotient.lift (s := isIsomorphicSetoid (D b)) (toM₁ b) (fun _ _ ⟨e⟩ =>
          hom_eq M₁.obj ((ιMW.app ⟨b⟩).toFunctor.map ((ν.app ⟨b⟩).toFunctor.map e.hom)))
          ((equivShrink.{u} _).symm a)
      naturality := fun b b' v => by
        apply ConcreteCategory.hom_ext
        intro a
        obtain ⟨x, rfl⟩ := exists_isoClass_eq (D := D) MF mId mComp a
        rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
        change Quotient.lift (s := isIsomorphicSetoid (D b')) (toM₁ b') _
            ((equivShrink.{u} _).symm (A_pre.map v (isoClass MF mId mComp x))) =
          M₁.obj.map v (Quotient.lift (s := isIsomorphicSetoid (D b)) (toM₁ b) _
            ((equivShrink.{u} _).symm (isoClass MF mId mComp x)))
        rw [map_isoClass]
        have h1 : (equivShrink.{u} (Quotient (isIsomorphicSetoid (D b')))).symm
            (isoClass MF mId mComp ((MF v).obj x)) = Quotient.mk _ ((MF v).obj x) :=
          Equiv.symm_apply_apply _ _
        have h2 : (equivShrink.{u} (Quotient (isIsomorphicSetoid (D b)))).symm
            (isoClass MF mId mComp x) = Quotient.mk _ x :=
          Equiv.symm_apply_apply _ _
        rw [h1, h2]
        change toM₁ b' ((MF v).obj x) = M₁.obj.map v (toM₁ b x)
        have hnat := hom_eq M₁.obj
          ((Cat.Hom.toNatIso ((ν.vcomp ιMW).naturality v.toLoc)).hom.app x)
        exact hnat.trans (pt_map M₁.obj v.unop _) }
  -- A_pre is an algebraic space by relative representability over M₁.
  have hAlg : IsAlgebraicSpace A_pre := by
    refine isAlgebraicSpace_of_relative p M₁.property fun Z z => ?_
    obtain ⟨R, -⟩ := hν.2.2 Z (tOf Z z)
    let k : R.space ⟶ A_pre :=
      { app := fun b => TypeCat.ofHom fun y => isoClass MF mId mComp (R.objOf y).fst
        naturality := fun b b' v => by
          apply ConcreteCategory.hom_ext
          intro y
          change isoClass MF mId mComp (R.objOf (R.space.map v y)).fst =
            A_pre.map v (isoClass MF mId mComp (R.objOf y).fst)
          rw [map_isoClass]
          refine (isoClass_eq_iff MF mId mComp).2 ?_
          exact ⟨((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν (tOf Z z)).app ⟨b'⟩).toFunctor.mapIso
            ((R.naturality v).app ⟨⟨y⟩⟩)⟩ }
    refine ⟨R.space, k, R.toBase, IsPullback.of_forall_isPullback_app fun b => ?_,
      R.isAlgebraicSpace⟩
    rw [Limits.Types.isPullback_iff]
    refine ⟨?_, ?_, ?_⟩
    · apply ConcreteCategory.hom_ext
      intro y
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
      change Quotient.lift (s := isIsomorphicSetoid (D b)) (toM₁ b) _
          ((equivShrink.{u} _).symm (isoClass MF mId mComp (R.objOf y).fst)) =
        z.app b (pt (yoneda.obj Z) (R.objOf y).snd)
      have heqS : (equivShrink.{u} (Quotient (isIsomorphicSetoid (D b)))).symm
          (isoClass MF mId mComp (R.objOf y).fst) = Quotient.mk _ (R.objOf y).fst :=
        Equiv.symm_apply_apply _ _
      rw [heqS]
      change toM₁ b (R.objOf y).fst = z.app b (pt (yoneda.obj Z) (R.objOf y).snd)
      have h1 := hom_eq M₁.obj ((ιMW.app ⟨b⟩).toFunctor.map (R.objOf y).iso.hom)
      refine h1.trans ?_
      change pt M₁.obj (((ofPresheafHom z).app ⟨b⟩).toFunctor.obj (R.objOf y).snd) = _
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj z (R.objOf y).snd
    · rintro y₁ y₂ ⟨h₁, h₂⟩
      obtain ⟨e⟩ := (isoClass_eq_iff MF mId mComp).1 h₁
      have hpair : Nonempty (R.objOf y₁ ≅ R.objOf y₂) :=
        ⟨{ hom := ⟨e.hom, homOfEq (yoneda.obj Z) h₂, (hThinMW b _ _).elim _ _⟩
           inv := ⟨e.inv, homOfEq (yoneda.obj Z) h₂.symm, (hThinMW b _ _).elim _ _⟩
           hom_inv_id := Limits.CategoricalPullback.Hom.ext e.hom_inv_id Discrete.hom_eq
           inv_hom_id := Limits.CategoricalPullback.Hom.ext e.inv_hom_id Discrete.hom_eq }⟩
      exact (R.pointOf_objOf y₁).symm.trans
        (((R.pointOf_eq_iff).2 hpair).trans (R.pointOf_objOf y₂))
    · intro a s has
      obtain ⟨x, rfl⟩ := exists_isoClass_eq (D := D) MF mId mComp a
      have hx : toM₁ b x = z.app b s := by
        refine Eq.trans ?_ has
        let hlift : ∀ x y : D b, isIsomorphicSetoid (D b) x y → toM₁ b x = toM₁ b y :=
          fun _ _ ⟨e⟩ => hom_eq M₁.obj ((ιMW.app ⟨b⟩).toFunctor.map
            ((ν.app ⟨b⟩).toFunctor.map e.hom))
        change Quotient.lift (s := isIsomorphicSetoid (D b)) (toM₁ b) hlift (Quotient.mk _ x) =
          Quotient.lift (s := isIsomorphicSetoid (D b)) (toM₁ b) hlift
            ((equivShrink.{u} _).symm (isoClass MF mId mComp x))
        exact congrArg (Quotient.lift (s := isIsomorphicSetoid (D b)) (toM₁ b) hlift)
          (Equiv.symm_apply_apply (equivShrink.{u} (Quotient (isIsomorphicSetoid (D b))))
            (Quotient.mk _ x)).symm
      have hm : (ν.app ⟨b⟩).toFunctor.obj x =
          ((tOf Z z).app ⟨b⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (b.unop ⟶ Z)) from ⟨⟨s⟩⟩) := by
        apply CategoryTheory.ObjectProperty.FullSubcategory.ext
        apply (Pseudofunctor.ofPresheaf.objEquiv b).injective
        exact hx
      let c : Limits.CategoricalPullback (ν.app ⟨b⟩).toFunctor ((tOf Z z).app ⟨b⟩).toFunctor :=
        ⟨x, ⟨⟨s⟩⟩, eqToIso hm⟩
      obtain ⟨e⟩ := (R.pointOf_eq_iff (c := R.objOf (R.pointOf c)) (d := c)).1
        (R.pointOf_objOf (R.pointOf c))
      refine ⟨R.pointOf c, ?_, ?_⟩
      · exact (isoClass_eq_iff MF mId mComp).2 ⟨⟨e.hom.fst, e.inv.fst,
          congrArg (fun m => m.fst) e.hom_inv_id, congrArg (fun m => m.fst) e.inv_hom_id⟩⟩
      · exact hom_eq (yoneda.obj Z) e.hom.snd
  let A : AlgSpace.{u} := ⟨A_pre, hAlg⟩
  -- Strong transformation g : W.toStack ⟶ ofAlgSpace A.
  let gX : X.X.toSchPseudofunctor.StrongTrans (ofAlgSpace A).toSchPseudofunctor :=
    { app := fun b =>
        ({ obj := fun x => (Pseudofunctor.ofPresheaf.objEquiv b.as).symm (isoClass MF mId mComp x)
           map := fun {x y} α => homOfEq A_pre ((isoClass_eq_iff MF mId mComp).2 ⟨asIso α⟩)
           map_id := fun _ => Discrete.hom_eq
           map_comp := fun _ _ => Discrete.hom_eq } : D b.as ⥤ (ofAlgSpace A).toSchPseudofunctor.obj b).toCatHom
      naturality := fun {b b'} v =>
        Iso.mk
          ⟨{ app := fun x => homOfEq A_pre (map_isoClass MF mId mComp v.as x).symm
             naturality := fun _ _ _ => Discrete.hom_eq }⟩
          ⟨{ app := fun x => homOfEq A_pre (map_isoClass MF mId mComp v.as x)
             naturality := fun _ _ _ => Discrete.hom_eq }⟩
          (by ext; exact Discrete.hom_eq) (by ext; exact Discrete.hom_eq)
      naturality_naturality := fun η => by
        cases η; ext; exact Discrete.hom_eq
      naturality_id := fun _ => by ext; exact Discrete.hom_eq
      naturality_comp := fun _ _ => by ext; exact Discrete.hom_eq }
  let g : StackInGroupoids.Hom W.toStack (ofAlgSpace A) := ιW.vcomp gX
  -- Inverse transformation g_inv : ofAlgSpace A ⟶ W.toStack.
  have hrep : ∀ (b : Scheme.{u}ᵒᵖ) (a : A_pre.obj b), ∃ x : D b, isoClass MF mId mComp x = a :=
    fun b a => exists_isoClass_eq (D := D) MF mId mComp a
  choose rep hrep_eq using hrep
  let gX_inv : (ofAlgSpace A).toSchPseudofunctor.StrongTrans X.X.toSchPseudofunctor :=
    { app := fun b =>
        ({ obj := fun a => rep b.as (pt A_pre a)
           map := fun {a₁ a₂} α =>
             (Classical.choice ((isoClass_eq_iff MF mId mComp).1
               ((hrep_eq b.as _).trans ((hom_eq A_pre α).trans (hrep_eq b.as _).symm)))).hom
           map_id := fun _ => (hThinX b.as _ _).elim _ _
           map_comp := fun _ _ => (hThinX b.as _ _).elim _ _ } : (ofAlgSpace A).toSchPseudofunctor.obj b ⥤ D b.as).toCatHom
      naturality := fun {b b'} v =>
        Iso.mk
          ⟨{ app := fun a => (Classical.choice ((isoClass_eq_iff MF mId mComp).1
               ((hrep_eq b'.as (A_pre.map v.as (pt A_pre a))).trans
                 ((congrArg (A_pre.map v.as) (hrep_eq b.as (pt A_pre a))).symm.trans
                   (map_isoClass MF mId mComp v.as (rep b.as (pt A_pre a))))))).hom
             naturality := fun _ _ _ => (hThinX b'.as _ _).elim _ _ }⟩
          ⟨{ app := fun a => (Classical.choice ((isoClass_eq_iff MF mId mComp).1
               ((map_isoClass MF mId mComp v.as (rep b.as (pt A_pre a))).symm.trans
                 ((congrArg (A_pre.map v.as) (hrep_eq b.as (pt A_pre a))).trans
                   (hrep_eq b'.as (A_pre.map v.as (pt A_pre a))).symm)))).hom
             naturality := fun _ _ _ => (hThinX b'.as _ _).elim _ _ }⟩
          (by ext; exact (hThinX b'.as _ _).elim _ _)
          (by ext; exact (hThinX b'.as _ _).elim _ _)
      naturality_naturality := fun η => by
        cases η; ext; exact (hThinX _ _ _).elim _ _
      naturality_id := fun _ => by ext; exact (hThinX _ _ _).elim _ _
      naturality_comp := fun _ _ => by ext; exact (hThinX _ _ _).elim _ _ }
  let g_inv : StackInGroupoids.Hom (ofAlgSpace A) W.toStack := gX_inv.vcomp lW
  -- Abstract step: any AlgSpace A equivalent to W.toStack makes π_W surjective on objects and iso-reflecting.
  have h_from_equiv :
      ∀ (A : AlgSpace.{u})
        (g : StackInGroupoids.Hom W.toStack (ofAlgSpace A))
        (g_inv : StackInGroupoids.Hom (ofAlgSpace A) W.toStack),
        (∀ (Z : Scheme.{u}) (a : A.obj.obj (op Z)),
          pt A.obj ((g.app ⟨op Z⟩).toFunctor.obj ((g_inv.app ⟨op Z⟩).toFunctor.obj ⟨⟨a⟩⟩)) = a) →
        (∀ (Z : Scheme.{u}) (w : W.toStack.toSchPseudofunctor.obj ⟨op Z⟩),
          Nonempty ((g_inv.app ⟨op Z⟩).toFunctor.obj
            ⟨⟨pt A.obj ((g.app ⟨op Z⟩).toFunctor.obj w)⟩⟩ ≅ w)) →
        (∀ (Z : Scheme.{u}) (w₁ w₂ : W.toStack.toSchPseudofunctor.obj ⟨op Z⟩),
          pt A.obj ((g.app ⟨op Z⟩).toFunctor.obj w₁) =
            pt A.obj ((g.app ⟨op Z⟩).toFunctor.obj w₂) →
          Nonempty (w₁ ≅ w₂)) →
        (∀ (Z : Scheme.{u}) (m : M.obj.obj (op Z)),
          ∃ w : W.toStack.toSchPseudofunctor.obj ⟨op Z⟩,
            pt M.obj ((π_W.app ⟨op Z⟩).toFunctor.obj w) = m) ∧
        (∀ (Z : Scheme.{u}) (w₁ w₂ : W.toStack.toSchPseudofunctor.obj ⟨op Z⟩),
          pt M.obj ((π_W.app ⟨op Z⟩).toFunctor.obj w₁) =
            pt M.obj ((π_W.app ⟨op Z⟩).toFunctor.obj w₂) →
          Nonempty (w₁ ≅ w₂)) := by
    intro A g g_inv hgg hgw hrefl
    obtain ⟨σ, ⟨modσ⟩, -⟩ := hInit A g
    let τ_pre : A.obj ⟶ M.obj := homOfStrongTrans (g_inv.vcomp π_W)
    have hστ : σ.hom ≫ τ_pre = 𝟙 M.obj := by
      obtain ⟨_, _, huniq⟩ := hInit M π_W
      have h1 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (π_W.vcomp (ofPresheafHom (σ.hom ≫ τ_pre))) π_W) := by
        have heq : π_W.vcomp (ofPresheafHom (σ.hom ≫ τ_pre)) = π_W := by
          apply strongTrans_eq_of_pt
          intro b w
          have hmodw : σ.hom.app (op b) (pt M.obj ((π_W.app ⟨op b⟩).toFunctor.obj w)) =
              pt A.obj ((g.app ⟨op b⟩).toFunctor.obj w) :=
            hom_eq A.obj ((modσ.app ⟨op b⟩).toNatTrans.app w)
          change τ_pre.app (op b) (σ.hom.app (op b) (pt M.obj ((π_W.app ⟨op b⟩).toFunctor.obj w))) =
            pt M.obj ((π_W.app ⟨op b⟩).toFunctor.obj w)
          rw [hmodw]
          have hτ := homOfStrongTrans_app (g_inv.vcomp π_W) (op b)
            (pt A.obj ((g.app ⟨op b⟩).toFunctor.obj w))
          change τ_pre.app (op b) _ = _
          rw [hτ]
          obtain ⟨e⟩ := hgw b w
          exact hom_eq M.obj ((π_W.app ⟨op b⟩).toFunctor.map e.hom)
        rw [heq]
        exact ⟨{ app := fun _ => ⟨𝟙 _⟩, naturality := fun _ => by ext; exact Discrete.hom_eq }⟩
      have h2 : Nonempty (Pseudofunctor.StrongTrans.Modification
          (π_W.vcomp (ofPresheafHom (𝟙 M.obj))) π_W) := by
        have heq : π_W.vcomp (ofPresheafHom (𝟙 M.obj)) = π_W := by
          apply strongTrans_eq_of_pt
          intro b w; rfl
        rw [heq]
        exact ⟨{ app := fun _ => ⟨𝟙 _⟩, naturality := fun _ => by ext; exact Discrete.hom_eq }⟩
      exact congrArg (fun f : M ⟶ M => f.hom)
        ((huniq (ObjectProperty.homMk (σ.hom ≫ τ_pre)) h1).trans
          (huniq (ObjectProperty.homMk (𝟙 M.obj)) h2).symm)
    refine ⟨?_, ?_⟩
    · intro Z m
      refine ⟨(g_inv.app ⟨op Z⟩).toFunctor.obj ⟨⟨σ.hom.app (op Z) m⟩⟩, ?_⟩
      have hτ := homOfStrongTrans_app (g_inv.vcomp π_W) (op Z) (σ.hom.app (op Z) m)
      exact hτ.symm.trans (congrArg (fun f : M.obj ⟶ M.obj => f.app (op Z) m) hστ)
    · intro Z w₁ w₂ hw
      have h1 := hom_eq A.obj ((modσ.app ⟨op Z⟩).toNatTrans.app w₁)
      have h2 := hom_eq A.obj ((modσ.app ⟨op Z⟩).toNatTrans.app w₂)
      exact hrefl Z w₁ w₂ (h1.symm.trans ((congrArg (σ.hom.app (op Z)) hw).trans h2))
  -- Apply h_from_equiv to A, g, g_inv.
  obtain ⟨hsurj, hrefl⟩ := h_from_equiv A g g_inv
    (fun Z a => hrep_eq (op Z) a)
    (fun Z w => by
      obtain ⟨e⟩ := (isoClass_eq_iff MF mId mComp).1 (hrep_eq (op Z)
        (isoClass MF mId mComp ((ιW.app ⟨op Z⟩).toFunctor.obj w)))
      exact ⟨(lW.app ⟨op Z⟩).toFunctor.mapIso e⟩)
    (fun Z w₁ w₂ hw => by
      obtain ⟨e⟩ := (isoClass_eq_iff MF mId mComp).1 hw
      exact ⟨(lW.app ⟨op Z⟩).toFunctor.mapIso e⟩)
  exact ⟨hsurj, hrefl, fun Z w₁ w₂ => ⟨fun α β => by
    apply InducedCategory.hom_ext
    exact (hThinX (op Z) _ _).elim _ _⟩⟩

private theorem fromSpecFunctionField_isDominant_and_isIso (F : Scheme.{u})
    [AlgebraicGeometry.IsIntegral F] :
    (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F)
        (genericPoint (Spec F.functionField)) = genericPoint F ∧
      ∃ (_ : IsDominant (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F)),
        IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap
          (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F)) := by
  let ηF : Spec F.functionField ⟶ F := TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F
  have hηF_gen : ηF (genericPoint (Spec F.functionField)) = genericPoint F := by
    apply Inseparable.eq
    refine Specializes.antisymm ?_ ((genericPoint_spec F).specializes (Set.mem_univ _))
    refine specializes_iff_forall_open.mpr fun W hW h => ?_
    let WO : F.Opens := ⟨W, hW⟩
    haveI : Nonempty WO := ⟨⟨_, h⟩⟩
    have hm : genericPoint (Spec F.functionField) ∈ ηF ⁻¹ᵁ WO := by
      rw [TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_preimage WO]
      trivial
    exact hm
  haveI hηF_dom : IsDominant ηF :=
    ⟨(dense_iff_closure_eq.mpr (isGenericPoint_def.mp (genericPoint_spec F))).mono
      (Set.singleton_subset_iff.mpr ⟨genericPoint (Spec F.functionField), hηF_gen⟩)⟩
  have hηF_iso : IsIso ηF.functionFieldMap := by
    have hEq : ηF.functionFieldMap =
        (IsLocalization.algEquiv (nonZeroDivisors F.functionField)
          (Spec F.functionField).functionField F.functionField).symm.toRingEquiv.toCommRingCatIso.hom := by
      apply TopCat.Presheaf.stalk_hom_ext
      intro U hU
      haveI : Nonempty U := ⟨⟨genericPoint F, hU⟩⟩
      change F.germToFunctionField U ≫ ηF.functionFieldMap =
        F.germToFunctionField U ≫
          (IsLocalization.algEquiv (nonZeroDivisors F.functionField)
            (Spec F.functionField).functionField F.functionField).symm.toRingEquiv.toCommRingCatIso.hom
      rw [ηF.germToFunctionField_functionFieldMap U]
      rw [show ηF.app U = F.germToFunctionField U ≫ (Scheme.ΓSpecIso F.functionField).inv ≫
          (Spec F.functionField).presheaf.map (homOfLE le_top).op from
        TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_app U]
      ext r
      simp only [CommRingCat.comp_apply]
      have hmemU : genericPoint (Spec F.functionField) ∈ ηF ⁻¹ᵁ U := by
        rw [TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField_preimage U]
        trivial
      have hres := congr($(TopCat.Presheaf.germ_res (Spec F.functionField).presheaf
          (homOfLE (le_top : ηF ⁻¹ᵁ U ≤ ⊤)) (genericPoint (Spec F.functionField)) hmemU)
          ((Scheme.ΓSpecIso F.functionField).inv (F.germToFunctionField U r)))
      simp only [CommRingCat.comp_apply] at hres
      rw [show (Spec F.functionField).germToFunctionField (ηF ⁻¹ᵁ U) =
          (Spec F.functionField).presheaf.germ (ηF ⁻¹ᵁ U)
            (genericPoint (Spec F.functionField)) hmemU from rfl]
      rw [hres]
      have h2 := TauCeti.germToFunctionField_ΓSpecIso_inv F.functionField (F.germToFunctionField U r)
      change (Spec F.functionField).germToFunctionField ⊤
          ((Scheme.ΓSpecIso F.functionField).inv (F.germToFunctionField U r)) =
        (IsLocalization.algEquiv (nonZeroDivisors F.functionField)
          (Spec F.functionField).functionField F.functionField).symm (F.germToFunctionField U r)
      refine h2.trans ?_
      exact ((IsLocalization.algEquiv (nonZeroDivisors F.functionField)
        (Spec F.functionField).functionField F.functionField).symm.commutes _).symm
    rw [hEq]
    infer_instance
  exact ⟨hηF_gen, hηF_dom, hηF_iso⟩

private theorem pullback_generic_fibre_iso
    {M₀ M₂₀ : SchemePresheaf.{u}} {V₀ V_B₀ U₀ B₀ F₀ : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral V₀] [AlgebraicGeometry.IsIntegral U₀]
    [AlgebraicGeometry.IsIntegral B₀]
    (jV₀ : yoneda.obj V₀ ⟶ M₀) (ψ₀ : M₀ ⟶ M₂₀)
    (ηB₀ : Spec (B₀.residueField (genericPoint B₀)) ⟶ B₀)
    (jB₀ : yoneda.obj B₀ ⟶ M₂₀)
    (hηB₀ : ηB₀ = B₀.fromSpecResidueField (genericPoint B₀))
    (cF₀ : yoneda.obj F₀ ⟶ M₀) (toB₀ : F₀ ⟶ Spec (B₀.residueField (genericPoint B₀)))
    (p₁₀ : U₀ ⟶ V₀) [IsDominant p₁₀] (u₀ : U₀ ⟶ F₀)
    (i₀ : V_B₀ ⟶ V₀) [IsOpenImmersion i₀] (f₀ : V_B₀ ⟶ B₀)
    (hU₀ : IsPullback (yoneda.map p₁₀) (yoneda.map u₀) jV₀ cF₀)
    (hF₀ : IsPullback cF₀ (yoneda.map toB₀) ψ₀ (yoneda.map ηB₀ ≫ jB₀))
    (hB₀ : IsPullback (yoneda.map f₀) (yoneda.map i₀) jB₀ (jV₀ ≫ ψ₀)) :
    IsIso p₁₀.functionFieldMap := by
  subst hηB₀
  have hpb_left : IsPullback (yoneda.map p₁₀) (yoneda.map (u₀ ≫ toB₀))
      (jV₀ ≫ ψ₀) (yoneda.map (B₀.fromSpecResidueField (genericPoint B₀)) ≫ jB₀) := by
    rw [Functor.map_comp]
    exact hU₀.paste_vert hF₀
  have hpb_right : IsPullback (yoneda.map (f₀.fiberι (genericPoint B₀) ≫ i₀))
      (yoneda.map (f₀.fiberToSpecResidueField (genericPoint B₀)))
      (jV₀ ≫ ψ₀) (yoneda.map (B₀.fromSpecResidueField (genericPoint B₀)) ≫ jB₀) := by
    have hf_pb : IsPullback (yoneda.map (f₀.fiberι (genericPoint B₀)))
        (yoneda.map (f₀.fiberToSpecResidueField (genericPoint B₀)))
        (yoneda.map f₀) (yoneda.map (B₀.fromSpecResidueField (genericPoint B₀))) :=
      (IsPullback.of_hasPullback f₀ (B₀.fromSpecResidueField (genericPoint B₀))).map yoneda
    rw [Functor.map_comp]
    exact hf_pb.paste_horiz hB₀.flip
  let eU_Y : yoneda.obj U₀ ≅ yoneda.obj (f₀.fiber (genericPoint B₀)) :=
    hpb_left.isoIsPullback _ _ hpb_right
  let eU : U₀ ≅ f₀.fiber (genericPoint B₀) := yoneda.preimageIso eU_Y
  have heU_comp : eU.hom ≫ f₀.fiberι (genericPoint B₀) ≫ i₀ = p₁₀ :=
    yoneda.map_injective (by
      rw [Functor.map_comp, show yoneda.map eU.hom = eU_Y.hom from yoneda.map_preimage eU_Y.hom]
      exact hpb_left.isoIsPullback_hom_fst _ _ hpb_right)
  haveI : Nonempty V_B₀ := ⟨f₀.fiberι (genericPoint B₀) (eU.hom (genericPoint U₀))⟩
  haveI : AlgebraicGeometry.IsIntegral V_B₀ := isIntegral_of_isOpenImmersion i₀
  haveI : IsDominant i₀ := by
    refine ⟨(dense_iff_closure_eq.mpr (isGenericPoint_def.mp (genericPoint_spec V₀))).mono ?_⟩
    refine Set.singleton_subset_iff.mpr ⟨f₀.fiberι (genericPoint B₀) (eU.hom (genericPoint U₀)), ?_⟩
    have h := congrArg (fun m : U₀ ⟶ V₀ => m (genericPoint U₀)) heU_comp
    simpa using h.trans (isDominant_iff_genericPoint_eq.mp (inferInstance : IsDominant p₁₀))
  have hstalk : IsIso (p₁₀.stalkMap (genericPoint U₀)) := by
    haveI h1 : IsIso ((f₀.fiberι (genericPoint B₀)).stalkMap (eU.hom (genericPoint U₀))) :=
      HodgeAtoms.AlgebraicCycle.isIso_stalkMap_fiberι_genericPoint f₀ _
    haveI h2 : IsIso (i₀.stalkMap (f₀.fiberι (genericPoint B₀) (eU.hom (genericPoint U₀)))) :=
      inferInstance
    haveI h3 : IsIso (eU.hom.stalkMap (genericPoint U₀)) := inferInstance
    haveI : IsIso ((f₀.fiberι (genericPoint B₀) ≫ i₀).stalkMap (eU.hom (genericPoint U₀))) := by
      rw [Scheme.Hom.stalkMap_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h2 h1
    haveI : IsIso ((eU.hom ≫ f₀.fiberι (genericPoint B₀) ≫ i₀).stalkMap (genericPoint U₀)) := by
      rw [Scheme.Hom.stalkMap_comp]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ this h3
    rw [heU_comp] at this
    exact this
  haveI := hstalk
  exact inferInstance

private theorem isPullback_coarse_generic_fibre
    {X Y : StackInGroupoids.{u}} {M₂ : AlgSpace.{u}}
    (W : ClosedSubstack X) (hW_top : W.objects.prop = ⊤)
    (iν : StackInGroupoids.Hom X Y)
    (g : StackInGroupoids.Hom Y (ofAlgSpace M₂))
    {T : Scheme.{u}} (a : yoneda.obj T ⟶ M₂.obj)
    (R : SpaceRep (iν.vcomp g) (ofPresheafHom a))
    {F : Scheme.{u}} (e : yoneda.obj F ≅ R.space)
    {M : AlgSpace.{u}} (π_W : StackInGroupoids.Hom W.toStack (ofAlgSpace M))
    (hπ_surj : ∀ (Z : Scheme.{u}) (m : M.obj.obj (op Z)),
      ∃ w : W.toStack.toSchPseudofunctor.obj ⟨op Z⟩,
        pt M.obj ((π_W.app ⟨op Z⟩).toFunctor.obj w) = m)
    (hπ_refl : ∀ (Z : Scheme.{u}) (w₁ w₂ : W.toStack.toSchPseudofunctor.obj ⟨op Z⟩),
      pt M.obj ((π_W.app ⟨op Z⟩).toFunctor.obj w₁) =
        pt M.obj ((π_W.app ⟨op Z⟩).toFunctor.obj w₂) →
      Nonempty (w₁ ≅ w₂))
    (ψ : M.obj ⟶ M₂.obj)
    (hmodψ_pt :
      letI : (W.objects : X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
        W.isClosedUnderMapObj
      ∀ (Z : Scheme.{u}) (w : W.toStack.toSchPseudofunctor.obj ⟨op Z⟩),
        ψ.app (op Z) (pt M.obj ((π_W.app ⟨op Z⟩).toFunctor.obj w)) =
          pt M₂.obj (((iν.vcomp g).app ⟨op Z⟩).toFunctor.obj
            (((Pseudofunctor.ObjectProperty.ι W.objects).app ⟨op Z⟩).toFunctor.obj w)))
    (cF : yoneda.obj F ⟶ M.obj)
    (hcF :
      letI : (W.objects : X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
        W.isClosedUnderMapObj
      ∀ (b : Scheme.{u}ᵒᵖ) (y : (yoneda.obj F).obj b),
        cF.app b y = pt M.obj ((π_W.app ⟨b⟩).toFunctor.obj
          ((W.lift (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
            (fun _ _ => by rw [hW_top]; trivial)).app ⟨b⟩ |>.toFunctor.obj
            (R.objOf (e.hom.app b y)).fst)))
    (toB_F : F ⟶ T)
    (htoB : ∀ (b : Scheme.{u}ᵒᵖ) (y : (yoneda.obj F).obj b),
      (yoneda.map toB_F).app b y = pt (yoneda.obj T) (R.objOf (e.hom.app b y)).snd) :
    IsPullback cF (yoneda.map toB_F) ψ a := by
  let _ : (W.objects : X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    W.isClosedUnderMapObj
  let lW : StackInGroupoids.Hom X W.toStack :=
    W.lift (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
      (fun _ _ => by rw [hW_top]; trivial)
  let ιW : StackInGroupoids.Hom W.toStack X := Pseudofunctor.ObjectProperty.ι W.objects
  refine IsPullback.of_forall_isPullback_app fun b => ?_
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro y
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hcF b y]
    have hR := (R.objOf (e.hom.app b y)).iso.hom
    have h1 := hmodψ_pt b.unop ((lW.app ⟨b⟩).toFunctor.obj (R.objOf (e.hom.app b y)).fst)
    have h2 := hom_eq M₂.obj hR
    refine h1.trans (h2.trans ?_)
    rw [htoB b y]
    exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      a (R.objOf (e.hom.app b y)).snd
  · rintro y₁ y₂ ⟨h₂, h₁⟩
    rw [hcF b y₁, hcF b y₂] at h₂
    let w₁ := (lW.app ⟨b⟩).toFunctor.obj (R.objOf (e.hom.app b y₁)).fst
    let w₂ := (lW.app ⟨b⟩).toFunctor.obj (R.objOf (e.hom.app b y₂)).fst
    obtain ⟨ew⟩ := hπ_refl b.unop w₁ w₂ h₂
    let e1 : (R.objOf (e.hom.app b y₁)).fst ≅ (R.objOf (e.hom.app b y₂)).fst :=
      (ιW.app ⟨b⟩).toFunctor.mapIso ew
    have h1' : pt (yoneda.obj T) (R.objOf (e.hom.app b y₁)).snd =
        pt (yoneda.obj T) (R.objOf (e.hom.app b y₂)).snd :=
      (htoB b y₁).symm.trans (h₁.trans (htoB b y₂))
    have hpair : Nonempty (R.objOf (e.hom.app b y₁) ≅ R.objOf (e.hom.app b y₂)) :=
      ⟨{ hom := ⟨e1.hom, homOfEq (yoneda.obj T) h1', Discrete.hom_eq⟩
         inv := ⟨e1.inv, homOfEq (yoneda.obj T) h1'.symm, Discrete.hom_eq⟩
         hom_inv_id := Limits.CategoricalPullback.Hom.ext e1.hom_inv_id Discrete.hom_eq
         inv_hom_id := Limits.CategoricalPullback.Hom.ext e1.inv_hom_id Discrete.hom_eq }⟩
    have he : e.hom.app b y₁ = e.hom.app b y₂ :=
      (R.pointOf_objOf _).symm.trans (((R.pointOf_eq_iff).2 hpair).trans (R.pointOf_objOf _))
    exact (ConcreteCategory.congr_hom (Iso.hom_inv_id_app e b) y₁).symm.trans
      ((congrArg (e.inv.app b) he).trans (ConcreteCategory.congr_hom (Iso.hom_inv_id_app e b) y₂))
  · intro m k hmk
    obtain ⟨w, hw⟩ := hπ_surj b.unop m
    have hiso : ((iν.vcomp g).app ⟨b⟩).toFunctor.obj ((ιW.app ⟨b⟩).toFunctor.obj w) ≅
        ((ofPresheafHom a).app ⟨b⟩).toFunctor.obj ⟨⟨k⟩⟩ := by
      apply eqToIso
      apply (Pseudofunctor.ofPresheaf.objEquiv b).injective
      exact (hmodψ_pt b.unop w).symm.trans ((congrArg (ψ.app b) hw).trans hmk)
    let c : Limits.CategoricalPullback ((iν.vcomp g).app ⟨b⟩).toFunctor
        ((ofPresheafHom a).app ⟨b⟩).toFunctor :=
      ⟨(ιW.app ⟨b⟩).toFunctor.obj w, ⟨⟨k⟩⟩, hiso⟩
    let y : (yoneda.obj F).obj b := e.inv.app b (R.pointOf c)
    have hey : e.hom.app b y = R.pointOf c :=
      ConcreteCategory.congr_hom (Iso.inv_hom_id_app e b) (R.pointOf c)
    obtain ⟨ec⟩ := (R.pointOf_eq_iff (c := R.objOf (e.hom.app b y)) (d := c)).1
      ((R.pointOf_objOf _).trans hey)
    refine ⟨y, ?_, ?_⟩
    · rw [hcF b y]
      exact (hom_eq M.obj ((π_W.app ⟨b⟩).toFunctor.map
        ((lW.app ⟨b⟩).toFunctor.map ec.hom.fst))).trans hw
    · rw [htoB b y]
      exact hom_eq (yoneda.obj T) ec.hom.snd

private theorem thetaBirational_of_coarse
    {S : Scheme.{u}} [S.IsSeparated] [CompactSpace S] [IsLocallyNoetherian S]
    {M₁ M₂ : Over (AlgSpace.ofScheme.obj S)}
    {B : Scheme.{u}} [AlgebraicGeometry.IsIntegral B]
    {jB : yoneda.obj B ⟶ M₂.left.obj} (hjB_open : (@IsOpenImmersion).presheaf jB)
    {MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁)}
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [AlgebraicGeometry.IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (M : AlgSpace.{u})
    (π_W : StackInGroupoids.Hom νM₁.sourceWhole.W.toStack (ofAlgSpace M))
    (V : Scheme.{u}) [AlgebraicGeometry.IsIntegral V]
    (jV : yoneda.obj V ⟶ M.obj)
    (hInit : ∀ (A : AlgSpace.{u}) (gA : StackInGroupoids.Hom νM₁.sourceWhole.W.toStack (ofAlgSpace A)),
      ∃! f : M ⟶ A, Nonempty (Pseudofunctor.StrongTrans.Modification
        (π_W.vcomp (ofPresheafHom f.hom)) gA))
    (hjV_open : (@IsOpenImmersion).presheaf jV)
    (θ₀ : Spec F.functionField ⟶ V) [hθ₀dom : IsDominant θ₀]
    (hgeom₀ :
      (ofPresheafHom (yoneda.map θ₀ ≫ jV) :
        (schemeStack (Spec F.functionField)).toSchPseudofunctor.StrongTrans
          (ofAlgSpace M).toSchPseudofunctor) =
      (ofPresheafHom (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F))).vcomp
        ((ofPresheafHom e.hom).vcomp
          ((R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst _ _)).vcomp
            ((νM₁.sourceWhole.W.lift
                (Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor)
                (fun _ _ => by rw [νM₁.source_is_whole]; trivial)).vcomp π_W)))) :
    IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap θ₀) := by
  let _ : (νM₁.sourceWhole.W.objects : νM₁.source.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    νM₁.sourceWhole.W.isClosedUnderMapObj
  let _ : (MW₁.W.objects : (StackOver.ofAlgSpace M₁).X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    MW₁.W.isClosedUnderMapObj
  let lW := νM₁.sourceWhole.W.lift
    (Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor)
    (fun _ _ => by rw [νM₁.source_is_whole]; trivial)
  let ιW : StackInGroupoids.Hom νM₁.sourceWhole.W.toStack νM₁.source.X :=
    Pseudofunctor.ObjectProperty.ι νM₁.sourceWhole.W.objects
  let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
  let β : StackInGroupoids.Hom νM₁.sourceWhole.W.toStack (ofAlgSpace M₂.left) :=
    (ιW.vcomp iν.left).vcomp gStack.left
  let ηB := B.fromSpecResidueField (genericPoint B)
  let ηF : Spec F.functionField ⟶ F := TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F
  obtain ⟨hηF_gen, hηF_dom, hηF_iso⟩ := fromSpecFunctionField_isDominant_and_isIso F
  letI := hηF_dom
  obtain ⟨hπ_surj, hπ_refl, _⟩ :=
    coarseMap_equiv_of_representable_over_algSpace νM₁.sourceWhole.W νM₁.source_is_whole
      MW₁.W hMW₁_top νM₁.nu.left νM₁.finite π_W hInit
  obtain ⟨ψAlg, ⟨modψ⟩, -⟩ := hInit M₂.left β
  let ψ : M.obj ⟶ M₂.left.obj := ψAlg.hom
  have hmodψ_pt (Z : Scheme.{u}) (w : νM₁.sourceWhole.W.toStack.toSchPseudofunctor.obj ⟨op Z⟩) :
      ψ.app (op Z) (pt M.obj ((π_W.app ⟨op Z⟩).toFunctor.obj w)) =
        pt M₂.left.obj (((iν.left.vcomp gStack.left).app ⟨op Z⟩).toFunctor.obj
          ((ιW.app ⟨op Z⟩).toFunctor.obj w)) :=
    hom_eq M₂.left.obj ((modψ.app ⟨op Z⟩).toNatTrans.app w)
  let hrepB := hjB_open.rep
  let V_B : Scheme.{u} := hrepB.pullback (jV ≫ ψ)
  let i : V_B ⟶ V := hrepB.snd (jV ≫ ψ)
  let f : V_B ⟶ B := yoneda.preimage (hrepB.fst (jV ≫ ψ))
  have hi_open : IsOpenImmersion i := hjB_open.property_snd (jV ≫ ψ)
  have hpbB : IsPullback (yoneda.map f) (yoneda.map i) jB (jV ≫ ψ) := by
    rw [yoneda.map_preimage]; exact hrepB.isPullback (jV ≫ ψ)
  let hW : (Pseudofunctor.ofPresheaf.{u + 1} R.space).StrongTrans νM₁.sourceWhole.W.toStack.toSchPseudofunctor :=
    (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst _ _)).vcomp lW
  let cF : yoneda.obj F ⟶ M.obj := homOfStrongTrans ((ofPresheafHom e.hom).vcomp (hW.vcomp π_W))
  let toB_F : F ⟶ Spec (B.residueField (genericPoint B)) := yoneda.preimage (e.hom ≫ R.toBase)
  let hrepV := hjV_open.rep
  let U : Scheme.{u} := hrepV.pullback cF
  let p₁ : U ⟶ V := yoneda.preimage (hrepV.fst cF)
  let u : U ⟶ F := hrepV.snd cF
  have hu_open : IsOpenImmersion u := hjV_open.property_snd cF
  have hpbU : IsPullback (yoneda.map p₁) (yoneda.map u) jV cF := by
    rw [yoneda.map_preimage]; exact hrepV.isPullback cF
  have hθ_cF : yoneda.map θ₀ ≫ jV = yoneda.map ηF ≫ cF := by
    have hL : homOfStrongTrans (ofPresheafHom (yoneda.map θ₀ ≫ jV)) = yoneda.map θ₀ ≫ jV := by
      ext b z; exact homOfStrongTrans_app _ b z
    have hR : homOfStrongTrans
        ((ofPresheafHom (yoneda.map ηF)).vcomp ((ofPresheafHom e.hom).vcomp (hW.vcomp π_W))) =
        yoneda.map ηF ≫ cF := by
      ext b z
      have h1 := homOfStrongTrans_app
        ((ofPresheafHom (yoneda.map ηF)).vcomp ((ofPresheafHom e.hom).vcomp (hW.vcomp π_W))) b z
      have h2 := homOfStrongTrans_app ((ofPresheafHom e.hom).vcomp (hW.vcomp π_W)) b ((yoneda.map ηF).app b z)
      exact h1.trans h2.symm
    rw [← hL, ← hR]
    apply congrArg homOfStrongTrans
    refine hgeom₀.trans ?_
    apply strongTrans_eq_of_pt
    intro T x
    rfl
  let sY : yoneda.obj (Spec F.functionField) ⟶ yoneda.obj U :=
    hpbU.lift (yoneda.map θ₀) (yoneda.map ηF) hθ_cF
  have hsY1 : sY ≫ yoneda.map p₁ = yoneda.map θ₀ := hpbU.lift_fst _ _ hθ_cF
  have hsY2 : sY ≫ yoneda.map u = yoneda.map ηF := hpbU.lift_snd _ _ hθ_cF
  let s : Spec F.functionField ⟶ U := yoneda.preimage sY
  have hs_p₁ : s ≫ p₁ = θ₀ := yoneda.map_injective (by rw [Functor.map_comp, yoneda.map_preimage]; exact hsY1)
  have hs_u : s ≫ u = ηF := yoneda.map_injective (by rw [Functor.map_comp, yoneda.map_preimage]; exact hsY2)
  haveI : Nonempty U := ⟨s (genericPoint (Spec F.functionField))⟩
  haveI : IsOpenImmersion u := hu_open
  haveI : AlgebraicGeometry.IsIntegral U := isIntegral_of_isOpenImmersion u
  have hsu : u (s (genericPoint (Spec F.functionField))) = genericPoint F := by
    have h := congrArg (fun m : Spec F.functionField ⟶ F => m (genericPoint (Spec F.functionField))) hs_u
    exact h.trans hηF_gen
  haveI : IsDominant u :=
    ⟨(dense_iff_closure_eq.mpr (isGenericPoint_def.mp (genericPoint_spec F))).mono
      (Set.singleton_subset_iff.mpr ⟨s (genericPoint (Spec F.functionField)), hsu⟩)⟩
  haveI : IsDominant s := by
    refine ⟨dense_iff_inter_open.mpr fun W hW hWne => ?_⟩
    obtain ⟨w, hw⟩ := hWne
    have hW' : IsOpen (u '' W) := u.isOpenEmbedding.isOpenMap W hW
    have hgen : genericPoint F ∈ u '' W :=
      (genericPoint_spec F).mem_open_set_iff hW' |>.mpr ⟨u w, Set.mem_univ _, ⟨w, hw, rfl⟩⟩
    obtain ⟨w', hw', hww'⟩ := hgen
    have hsw : s (genericPoint (Spec F.functionField)) = w' :=
      u.isOpenEmbedding.injective (hsu.trans hww'.symm)
    exact ⟨s (genericPoint (Spec F.functionField)), hsw ▸ hw', ⟨genericPoint _, rfl⟩⟩
  haveI : IsDominant p₁ := by
    refine ⟨(dense_iff_closure_eq.mpr (isGenericPoint_def.mp (genericPoint_spec V))).mono ?_⟩
    refine Set.singleton_subset_iff.mpr ⟨s (genericPoint (Spec F.functionField)), ?_⟩
    have h := congrArg (fun m : Spec F.functionField ⟶ V => m (genericPoint (Spec F.functionField))) hs_p₁
    exact h.trans (isDominant_iff_genericPoint_eq.mp hθ₀dom)
  haveI : IsIso u.functionFieldMap := inferInstance
  have hs_iso : IsIso s.functionFieldMap := by
    have hsu_iso : IsIso (s ≫ u).functionFieldMap := by
      have : ∀ (m : Spec F.functionField ⟶ F) [IsDominant m],
          m = ηF → IsIso m.functionFieldMap := by
        rintro _ _ rfl; exact hηF_iso
      exact this (s ≫ u) hs_u
    rw [Scheme.Hom.functionFieldMap_comp] at hsu_iso
    exact IsIso.of_isIso_comp_left u.functionFieldMap s.functionFieldMap
  have hcF_app (b : Scheme.{u}ᵒᵖ) (y : (yoneda.obj F).obj b) :
      cF.app b y = pt M.obj ((π_W.app ⟨b⟩).toFunctor.obj
        ((lW.app ⟨b⟩).toFunctor.obj (R.objOf (e.hom.app b y)).fst)) :=
    homOfStrongTrans_app ((ofPresheafHom e.hom).vcomp (hW.vcomp π_W)) b y
  have htoB_app (b : Scheme.{u}ᵒᵖ) (y : (yoneda.obj F).obj b) :
      (yoneda.map toB_F).app b y = pt (yoneda.obj _) (R.objOf (e.hom.app b y)).snd := by
    have h : (yoneda.map toB_F).app b y = R.toBase.app b (e.hom.app b y) :=
      congrArg (fun φ => φ.app b y) (yoneda.map_preimage (e.hom ≫ R.toBase))
    rw [h]
    nth_rewrite 1 [← R.pointOf_objOf (e.hom.app b y)]
    exact R.toBase_pointOf (R.objOf (e.hom.app b y))
  have hpbF : IsPullback cF (yoneda.map toB_F) ψ (yoneda.map ηB ≫ jB) :=
    isPullback_coarse_generic_fibre νM₁.sourceWhole.W νM₁.source_is_whole
      iν.left gStack.left (yoneda.map ηB ≫ jB) R e π_W hπ_surj hπ_refl ψ hmodψ_pt
      cF hcF_app toB_F htoB_app
  haveI : IsOpenImmersion i := hi_open
  have hp₁_iso : IsIso p₁.functionFieldMap :=
    pullback_generic_fibre_iso jV ψ ηB jB rfl cF toB_F p₁ u i f hpbU hpbF hpbB
  have hθ_eq : ∀ (θ' : Spec F.functionField ⟶ V) [IsDominant θ'],
      θ' = s ≫ p₁ → IsIso θ'.functionFieldMap := by
    rintro _ _ rfl
    rw [Scheme.Hom.functionFieldMap_comp]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hp₁_iso hs_iso
  exact hθ_eq θ₀ hs_p₁.symm

/-- Map-specific birationality: any `θ : Spec K(F) ⟶ V` satisfying the parent's
strong-transformation equation induces an isomorphism on function fields. -/
@[blueprint "canonical_field_iso.theta_birational"]
theorem canonicalFieldIso_thetaBirational
    {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [AlgebraicGeometry.IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [AlgebraicGeometry.IsIntegral F] [IsLocallyNoetherian F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (θ : Spec F.functionField ⟶
      (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1)
    [hθdom : IsDominant θ]
    (hgeom :
      letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 :=
        (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
      (ofPresheafHom (yoneda.map θ ≫
          (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.2.1) :
        (schemeStack (Spec F.functionField)).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace
            (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).1).X.toSchPseudofunctor) =
      (ofPresheafHom
          (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F))).vcomp
        ((ofPresheafHom e.hom).vcomp
          ((R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst _ _)).vcomp
            ((νM₁.sourceWhole.W.lift
                (Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor)
                (fun _ _ => by rw [νM₁.source_is_whole]; trivial)).vcomp
              (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.1.left)))) :
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
    IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap θ) := by
  let D := selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole
  letI : AlgebraicGeometry.IsIntegral D.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
  exact thetaBirational_of_coarse hjB_open hMW₁_top νM₁ gStack R F e
    D.1.left D.2.1.left D.2.2.1 D.2.2.2.1
    D.2.2.2.2.2.2.2.1.1 D.2.2.2.2.2.2.2.2.2.1 θ hgeom

/-- The function-field identification of the whole normalization source with the function field
of the generic-fibre scheme `F` can be chosen germ-induced from the selected coarse dense affine
open `V` by the geometric generic-fibre morphism: there is a morphism `θ : Spec K(F) ⟶ V` such
that `ψS` sends the germ at the generic point of `V` of every regular function on `V` to the
pullback of that function along `θ`, and `j_V ∘ θ = c ∘ h ∘ η_F` to the selected coarse space
(`h` the represented first projection, `c` its coarse map, `η_F` the generic-point morphism
of `F`). -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_field_iso"]
theorem genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder_canonicalFieldIso
    {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [AlgebraicGeometry.IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [AlgebraicGeometry.IsIntegral F] [IsLocallyNoetherian F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase))) :
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
    ∃ ψS : substackFunctionField νM₁.source νM₁.sourceWhole ≃+* F.functionField,
      ∃ θ : Spec F.functionField ⟶
          (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1,
        (∀ r : Γ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1, ⊤),
          ψS ((eqToIso (substackFunctionField_def νM₁.source νM₁.sourceWhole)).commRingCatIsoToRingEquiv.symm
            ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1.germToFunctionField
              ⊤ r)) =
            (Scheme.ΓSpecIso F.functionField).hom (θ.appTop r)) ∧
        ((ofPresheafHom (yoneda.map θ ≫
            (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.2.1) :
          (schemeStack (Spec F.functionField)).toSchPseudofunctor.StrongTrans
            (StackOver.ofAlgSpace
              (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).1).X.toSchPseudofunctor) =
        (ofPresheafHom
            (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F))).vcomp
          ((ofPresheafHom e.hom).vcomp
            ((R.bicategoricalEquivalence.hom.vcomp
                (TauCeti.Stack.twoFiberProduct.fst _ _)).vcomp
              ((νM₁.sourceWhole.W.lift
                  (Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor)
                  (fun _ _ => by rw [νM₁.source_is_whole]; trivial)).vcomp
                (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.1.left)))) := by
  have hVint : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
  obtain ⟨θ, hθgen, hgeom⟩ :=
    canonicalFieldIso_geometricTheta k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense
      hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq hg_proper hg_dense R F e hF_proper
  letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 := hVint
  have hθdom : IsDominant θ :=
    ⟨(dense_iff_closure_eq.mpr
        (isGenericPoint_def.mp
          (genericPoint_spec
            (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1))).mono
      (Set.singleton_subset_iff.mpr ⟨genericPoint (Spec F.functionField), hθgen _⟩)⟩
  letI := hθdom
  have hθiso : IsIso (AlgebraicGeometry.Scheme.Hom.functionFieldMap θ) :=
    canonicalFieldIso_thetaBirational k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense
      hB_dim MW₁ hMW₁_top hMW₁_dim νM₁ g gStack hg_eq hg_proper hg_dense R F e hF_proper θ hgeom
  letI := hθiso
  let ψV : (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1.functionField ≃+*
      F.functionField :=
    θ.functionFieldEquiv.trans
      (IsLocalization.algEquiv (nonZeroDivisors F.functionField)
        (Spec F.functionField).functionField F.functionField).toRingEquiv
  let ψS : substackFunctionField νM₁.source νM₁.sourceWhole ≃+* F.functionField :=
    (eqToIso (substackFunctionField_def νM₁.source νM₁.sourceWhole)).commRingCatIsoToRingEquiv.trans
      ψV
  refine ⟨ψS, θ, ?_, hgeom⟩
  intro r
  have hg1 : (AlgebraicGeometry.Scheme.Hom.functionFieldMap θ)
      ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1.germToFunctionField ⊤ r) =
      (Spec F.functionField).germToFunctionField ⊤ (θ.appTop r) := by
    have h := θ.germToFunctionField_functionFieldMap
      (⊤ : (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1.Opens)
    have hr := congr($h r)
    simp only [CommRingCat.comp_apply] at hr
    exact hr
  have hg2 : (Spec F.functionField).germToFunctionField ⊤ (θ.appTop r) =
      algebraMap F.functionField (Spec F.functionField).functionField
        ((Scheme.ΓSpecIso F.functionField).hom (θ.appTop r)) := by
    have h2 : (Scheme.ΓSpecIso F.functionField).inv
        ((Scheme.ΓSpecIso F.functionField).hom (θ.appTop r)) = θ.appTop r := by simp
    nth_rewrite 1 [← h2]
    exact TauCeti.germToFunctionField_ΓSpecIso_inv F.functionField _
  change ψV ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1.germToFunctionField
      ⊤ r) =
    (Scheme.ΓSpecIso F.functionField).hom (θ.appTop r)
  simp only [ψV, RingEquiv.trans_apply, AlgebraicGeometry.Scheme.Hom.functionFieldEquiv_apply]
  rw [hg1, hg2]
  simp [AlgEquiv.commutes]

end HodgeAtoms.Stack
