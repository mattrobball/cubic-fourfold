module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_substack_atlas_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.separated_stack_scheme_pair_qc.scheme_to_stack_fibre_projection_quasi_compact
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_locally_of_finite_type

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Coordinated atlas and generic points: for a dense-image morphism
`q : W ⟶ V` of integral closed substacks over a field, with `W` Deligne–
Mumford separated of finite type over the field, there are a field `F`, a
generic field-valued point `rV` of `V`, an integral scheme `U` with a
representable étale atlas `aU : U ⟶ W`, and a generic point `η` of `U`
mapping to the generic point of `W`, such that the image of `η` under
`aU` followed by `q` is the point of `rV` (take `F` the residue field of
`η`), and every scheme representing the fibre of the composite over `rV`
is locally of finite type and quasi-compact over `F` (take `U` an affine
finite-type atlas shrunk around a point over the generic point of `W`).
Step of `stack_flat_proper_generic_fibre_finite`. -/
@[blueprint "flat_proper_generic_atlas_points"]
theorem flatProperGenericAtlasPoints {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hW : IsDeligneMumford (W.W.toStackOver S).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver S) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver S))
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)}) :
    ∃ (F : Type u) (_ : Field F)
      (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
      (U : Scheme.{u}) (_ : IsIntegral U)
      (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack) (η : U),
      closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ ∧
      IsRepresentableWith (HoldsViaSome @Etale) aU ∧
      η ∈ genericPoints U ∧
      IsSubstackGenericPointImage S.X W.W
        (dmFiniteTypeProperStacks.pointOfScheme S.X U
          (aU.vcomp (W.W.inclusionOver S).left) η) ∧
      StackPoints.ofScheme (aU.vcomp q.left) η =
        StackPoints.ofScheme rV (IsLocalRing.closedPoint F) ∧
      ∀ (R : SpaceRep (aU.vcomp q.left) rV) (T : Scheme.{u})
        (e : yoneda.obj T ≅ R.space),
        LocallyOfFiniteType (yoneda.preimage (e.hom ≫ R.toBase)) ∧
          QuasiCompact (yoneda.preimage (e.hom ≫ R.toBase)) := by
  classical
  -- The scheme point of a composite with a scheme-stack map is the scheme point at the image.
  have hofComp : ∀ {Z : StackInGroupoids.{u}} {S T : Scheme.{u}} (g : S ⟶ T)
      (t : StackInGroupoids.Hom (schemeStack T) Z) (s : S),
      StackPoints.ofScheme ((HodgeAtoms.schemeStackMap g).vcomp t) s =
        StackPoints.ofScheme t (g.base s) := by
    intro Z S T g t s
    let Ks : Scheme.{u} := Spec (S.residueField s)
    let cs : Ks ⟶ S := S.fromSpecResidueField s
    let r : Ks ⟶ Spec (T.residueField (g.base s)) := Spec.map (g.residueFieldMap s)
    have hr : r ≫ T.fromSpecResidueField (g.base s) = cs ≫ g :=
      g.SpecMap_residueFieldMap_fromSpecResidueField s
    refine Quot.sound ⟨Ks, ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 Ks, r, ⟨?_⟩⟩
    let ZF := Z.toSchPseudofunctor
    have i1 : (ZF.map (𝟙 Ks).op.toLoc).toFunctor.obj
          ((ZF.map cs.op.toLoc).toFunctor.obj
            ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S ≫ g))))) ≅
        (ZF.map cs.op.toLoc).toFunctor.obj
          ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g))) :=
      (Cat.Hom.toNatIso (ZF.mapId ⟨op Ks⟩)).app _ ≪≫
        (ZF.map cs.op.toLoc).toFunctor.mapIso
          (eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj
            (congrArg (fun m => ULift.up (Discrete.mk m)) (Category.id_comp g))))
    have htNat : (t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g)) ≅
        (ZF.map g.op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) := by
      have hcid : ((schemeStack T).toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 T))) = ULift.up (Discrete.mk g) := by
        change ULift.up (Discrete.mk (g ≫ 𝟙 T)) = ULift.up (Discrete.mk g)
        rw [Category.comp_id]
      exact eqToIso (congrArg (t.app ⟨op S⟩).toFunctor.obj hcid.symm) ≪≫
        (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).app _
    have i2 : (ZF.map cs.op.toLoc).toFunctor.obj
          ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g))) ≅
        (ZF.map (cs ≫ g).op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
      (ZF.map cs.op.toLoc).toFunctor.mapIso htNat ≪≫
        ((Cat.Hom.toNatIso (ZF.mapComp g.op.toLoc cs.op.toLoc)).app _).symm
    have i3 : (ZF.map (cs ≫ g).op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
        (ZF.map r.op.toLoc).toFunctor.obj
          ((ZF.map (T.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
            ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) :=
      eqToIso (congrArg (fun m : Ks ⟶ T =>
        (ZF.map m.op.toLoc).toFunctor.obj
          ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) hr.symm) ≪≫
        (Cat.Hom.toNatIso (ZF.mapComp (T.fromSpecResidueField (g.base s)).op.toLoc r.op.toLoc)).app _
    exact i1 ≪≫ i2 ≪≫ i3
  -- An affine étale atlas of `W`, shrunk to the component open of a point over its generic point.
  obtain ⟨U₀, p₀, hU₀aff, hU₀lft, hp₀et, hp₀surj⟩ :=
    exists_affine_etale_atlas (W.W.toStackOver S) hW.1 hW.2.2
  haveI : IsAffine U₀.left := hU₀aff
  haveI : LocallyOfFiniteType U₀.hom := hU₀lft
  have hNoeth : IsLocallyNoetherian U₀.left :=
    LocallyOfFiniteType.isLocallyNoetherian U₀.hom
  haveI := hNoeth
  haveI hred : IsReduced U₀.left :=
    W.etaleAtlases_reduced U₀.left p₀.left hp₀et hp₀surj
  obtain ⟨z, C, hCcomp, hzgen, hzimg⟩ :=
    integralClosedSubstack_atlas_genericPoint W U₀.left p₀.left hp₀et hp₀surj
  haveI : IsNoetherianRing Γ(U₀.left, ⊤) := hNoeth.component_noetherian ⟨⊤, isAffineOpen_top _⟩
  haveI : IsNoetherian U₀.left :=
    (isNoetherian_iff_of_finite_iSup_eq_top
      (S := fun _ : Unit => (⟨⊤, isAffineOpen_top _⟩ : U₀.left.affineOpens))
      (by simp)).mpr (fun _ => inferInstance)
  set Ω := U₀.left.irreducibleComponentOpen C with hΩdef
  have hintΩ : IsIntegral Ω.toScheme :=
    Hironaka.Resolution.isIntegral_irreducibleComponentOpen_of_isReduced _ hCcomp
  haveI := hintΩ
  let η : Ω.toScheme := genericPoint Ω.toScheme
  have hηz : Ω.ι.base η = z := by
    have h := (genericPoint_spec Ω.toScheme).image Ω.ι.continuous
    rw [Set.image_univ, Scheme.Opens.range_ι,
      Hironaka.Resolution.closure_irreducibleComponentOpen C hCcomp] at h
    exact h.eq hzgen
  let aU : StackInGroupoids.Hom (schemeStack Ω.toScheme) W.W.toStack :=
    (HodgeAtoms.schemeStackMap Ω.ι).vcomp p₀.left
  have haUet : IsRepresentableWith (HoldsViaSome @Etale) aU := by
    have h1 : IsRepresentableWith (HoldsViaSome @Etale) (HodgeAtoms.schemeStackMap Ω.ι) :=
      schemeMap_isRepresentableWith Ω.ι (P := @Etale) (by infer_instance)
    exact compositionRepresentableEtale _ _ h1 hp₀et
  -- Structure maps of the scheme-stack objects involved, computed at an object `⟨h⟩`.
  let bU : Ω.toScheme ⟶ Spec (CommRingCat.of K) := Ω.ι ≫ U₀.hom
  have hstrU₀ : ∀ (T : Scheme.{u}) (h : T ⟶ U₀.left),
      (⟨schemeStack U₀.left, HodgeAtoms.schemeStackMap U₀.hom⟩ :
        StackOver (Spec (CommRingCat.of K))).str ⟨⟨h⟩⟩ = h ≫ U₀.hom := by
    intro T h
    rfl
  have hstrΩ : ∀ (T : Scheme.{u}) (h : T ⟶ Ω.toScheme),
      (⟨schemeStack Ω.toScheme, HodgeAtoms.schemeStackMap bU⟩ :
        StackOver (Spec (CommRingCat.of K))).str ⟨⟨h⟩⟩ = h ≫ bU := by
    intro T h
    rfl
  let haUov : StackOver.Hom ⟨schemeStack Ω.toScheme, HodgeAtoms.schemeStackMap bU⟩
      (W.W.toStackOver S) :=
    StackOver.Hom.mk' aU (by
      intro T x
      obtain ⟨⟨g⟩⟩ := x
      have h1 := StackOver.Hom.str_app p₀ T
        (show ULift.{u + 1} (Discrete (T ⟶ U₀.left)) from ⟨⟨g ≫ Ω.ι⟩⟩)
      rw [show (aU.app (.mk (op T))).toFunctor.obj ⟨⟨g⟩⟩ =
            (p₀.left.app (.mk (op T))).toFunctor.obj ⟨⟨g ≫ Ω.ι⟩⟩ from rfl, h1,
        hstrU₀ T (g ≫ Ω.ι), hstrΩ T g]
      exact Category.assoc g Ω.ι U₀.hom)
  let f : StackInGroupoids.Hom (schemeStack Ω.toScheme) V.W.toStack := aU.vcomp q.left
  let hfov : StackOver.Hom ⟨schemeStack Ω.toScheme, HodgeAtoms.schemeStackMap bU⟩
      (V.W.toStackOver X) :=
    StackOver.Hom.mk' f (by
      intro T x
      exact (StackOver.Hom.str_app q T ((aU.app (.mk (op T))).toFunctor.obj x)).trans
        (StackOver.Hom.str_app haUov T x))
  have hbUqc : QuasiCompact bU := by
    have h1 : QuasiCompact U₀.hom := by
      rw [AlgebraicGeometry.quasiCompact_iff_compactSpace]
      infer_instance
    haveI : CompactSpace Ω.toScheme :=
      isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact _)
    have h2 : QuasiCompact Ω.ι := by
      rw [AlgebraicGeometry.quasiCompact_iff_compactSpace]
      infer_instance
    haveI : QuasiCompact Ω.ι := h2
    haveI : QuasiCompact U₀.hom := h1
    show QuasiCompact (Ω.ι ≫ U₀.hom)
    infer_instance
  have hbUlft : LocallyOfFiniteType bU :=
    MorphismProperty.comp_mem _ Ω.ι U₀.hom (by infer_instance) hU₀lft
  have hXlft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (⟨schemeStack Ω.toScheme, HodgeAtoms.schemeStackMap bU⟩ :
        StackOver (Spec (CommRingCat.of K))) := by
    rw [dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff]
    refine ⟨(schemeStack_isDeligneMumford Ω.toScheme).isAlgebraicStack,
      ⟨⟨Ω.toScheme, HodgeAtoms.schemeStackMap (𝟙 Ω.toScheme),
        schemeMap_isRepresentableWith (𝟙 Ω.toScheme) (by infer_instance),
        schemeMap_isRepresentableWith (𝟙 Ω.toScheme) (P := @Surjective) (by infer_instance)⟩, ?_⟩⟩
    convert hbUlft using 1
    exact (hstrΩ Ω.toScheme ((𝟙 Ω.toScheme) ≫ (𝟙 Ω.toScheme))).trans (by simp)
  -- The residue field at `η` and the induced field-valued point of `V`.
  let rV : StackInGroupoids.Hom
      (schemeStack (Spec (CommRingCat.of (Ω.toScheme.residueField η)))) V.W.toStack :=
    (HodgeAtoms.schemeStackMap (Ω.toScheme.fromSpecResidueField η)).vcomp f
  have hVtrip := closedSubstack_inherits_stack_properties X V
  have hValg : IsAlgebraicStack (V.W.toStackOver X).X := hVtrip.1.isAlgebraicStack
  have hYsep : dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver X) := hVtrip.2.1
  -- Every smooth atlas of the fibre product has locally-finite-type composite to `Spec F`.
  have hAtlas' : ∀ (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} f rV)),
      LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans
        (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f rV)))) := by
    intro A
    have hYb : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
        (⟨twoFibreProductStack f rV, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f rV⟩ :
          StackOver (Spec (CommRingCat.of (Ω.toScheme.residueField η)))) :=
      stackBaseChange_locallyOfFiniteType hfov hXlft hValg rV
    have hcrit := (finite_type_atlas_criterion _
      hYb.1).1.mpr hYb A
    have heq : (⟨twoFibreProductStack f rV,
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f rV⟩ :
        StackOver (Spec (CommRingCat.of (Ω.toScheme.residueField η)))).atlasStr A =
        yoneda.preimage (homOfStrongTrans
          (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f rV))) := by
      have hpre := yoneda.map_preimage (homOfStrongTrans
        (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f rV)))
      have h2 : yoneda.preimage (homOfStrongTrans
            (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f rV))) =
          (homOfStrongTrans (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f rV))).app
            (op A.U) (𝟙 A.U) :=
        (Category.id_comp _).symm.trans
          (congrArg (fun φ : yoneda.obj A.U ⟶
            yoneda.obj (Spec (CommRingCat.of (Ω.toScheme.residueField η))) =>
            φ.app (op A.U) (𝟙 A.U)) hpre)
      rw [h2]
      rfl
    rw [← heq]
    exact hcrit
  -- Quasi-compactness of the fibre projection, from separatedness of `V`.
  have hdiag : ∀ (S : Scheme.{u}) (x y : StackInGroupoids.Hom (schemeStack S) (V.W.toStackOver X).X),
      (V.W.toStackOver X).str ((x.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) =
      (V.W.toStackOver X).str ((y.app (.mk (op S))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) →
      ∀ R' : SpaceRep x y, IsQuasiCompactHom R'.isomToBase := by
    intro S x y hxy R'
    exact (hYsep.2 S x y hxy R').2.1.1
  have haqc : QuasiCompact ((V.W.toStackOver X).str
      ((f.app (.mk (op Ω.toScheme))).toFunctor.obj ⟨⟨𝟙 Ω.toScheme⟩⟩)) := by
    have h1 : (V.W.toStackOver X).str
        ((f.app (.mk (op Ω.toScheme))).toFunctor.obj ⟨⟨𝟙 Ω.toScheme⟩⟩) =
        (⟨schemeStack Ω.toScheme, HodgeAtoms.schemeStackMap bU⟩ :
          StackOver (Spec (CommRingCat.of K))).str ⟨⟨𝟙 Ω.toScheme⟩⟩ :=
      StackOver.Hom.str_app hfov Ω.toScheme ⟨⟨𝟙 Ω.toScheme⟩⟩
    rw [h1]
    exact (hstrΩ Ω.toScheme (𝟙 Ω.toScheme)).trans (Category.id_comp bU) ▸ hbUqc
  have hQCiso : ∀ {A B : SchemePresheaf.{u}}
      {q : A ⟶ yoneda.obj (Spec (CommRingCat.of (Ω.toScheme.residueField η)))}
      {q' : B ⟶ yoneda.obj (Spec (CommRingCat.of (Ω.toScheme.residueField η)))} (e : A ≅ B),
      e.hom ≫ q' = q → IsQuasiCompactHom q' → IsQuasiCompactHom q := by
    intro A B q q' e he hq'
    have pcomp : ∀ {A₁ B₁ C₁ : SchemePresheaf.{u}} (φ : A₁ ⟶ B₁) (ψ : B₁ ⟶ C₁)
        (x : Points A₁), Points.map (φ ≫ ψ) x = Points.map ψ (Points.map φ x) :=
      fun φ ψ x => pointsMap_comp φ ψ x
    have pid : ∀ (A₁ : SchemePresheaf.{u}) (x : Points A₁), Points.map (𝟙 A₁) x = x :=
      fun A₁ x => pointsMap_id A₁ x
    have pcont : ∀ {A₁ B₁ : SchemePresheaf.{u}} (φ : A₁ ⟶ B₁), Continuous (Points.map φ) := by
      intro A₁ B₁ φ
      refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun u => ?_
      rw [continuous_coinduced_dom]
      have hcomp : (Points.map φ ∘ fun y => Points.map u (schemePoint U y)) =
          fun y => Points.map (u ≫ φ) (schemePoint U y) :=
        funext fun y => (pcomp u φ _).symm
      rw [hcomp]
      exact continuous_iSup_rng (i := U)
        (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)
    have compactIso : ∀ {A₁ B₁ : SchemePresheaf.{u}} (d : A₁ ≅ B₁),
        CompactSpace (Points A₁) ↔ CompactSpace (Points B₁) := by
      intro A₁ B₁ d
      let H : Points A₁ ≃ₜ Points B₁ :=
        Homeomorph.mk
          ⟨Points.map d.hom, Points.map d.inv,
            fun x => by rw [← pcomp, d.hom_inv_id, pid],
            fun x => by rw [← pcomp, d.inv_hom_id, pid]⟩
          (pcont d.hom) (pcont d.inv)
      exact ⟨fun hA => @Homeomorph.compactSpace _ _ _ _ hA H,
        fun hB => @Homeomorph.compactSpace _ _ _ _ hB H.symm⟩
    change ∀ (Vv : Scheme.{u}) (_ : IsAffine Vv) (s : Vv ⟶ Spec (CommRingCat.of (Ω.toScheme.residueField η))),
      CompactSpace (Points (Limits.pullback q' (yoneda.map s))) at hq'
    change ∀ (Vv : Scheme.{u}) (_ : IsAffine Vv) (s : Vv ⟶ Spec (CommRingCat.of (Ω.toScheme.residueField η))),
      CompactSpace (Points (Limits.pullback q (yoneda.map s)))
    intro Vv hV s
    have D : Limits.pullback q (yoneda.map s) ≅ Limits.pullback q' (yoneda.map s) := asIso
      (Limits.pullback.map q (yoneda.map s) q' (yoneda.map s) e.hom (𝟙 _)
        (𝟙 _) (by simpa using he.symm) (by simp))
    exact (compactIso D).mpr (hq' Vv hV s)
  -- The point of `η` in `W` is generic, and its image in `V` is generic by density.
  have hgwgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack Ω.toScheme aU η) Set.univ := by
    have e : dmFiniteTypeProperStacks.pointOfScheme W.W.toStack Ω.toScheme aU η =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack U₀.left p₀.left z :=
      (dmFiniteTypeProperStacks_pointOfScheme aU η).trans
        ((hofComp Ω.ι p₀.left η).trans
          ((congrArg (StackPoints.ofScheme p₀.left) hηz).trans
            (dmFiniteTypeProperStacks_pointOfScheme p₀.left z).symm))
    rw [e]
    exact hzimg
  have hcont : @Continuous (StackPoints W.W.toStack) (StackPoints (V.W.toStackOver X).X)
      (StackPoints.instTopologicalSpace W.W.toStack)
      (StackPoints.instTopologicalSpace (V.W.toStackOver X).X) (stackPointsMap q.left) := by
    refine continuous_iSup_dom.2 fun U => continuous_iSup_dom.2 fun p => ?_
    refine continuous_coinduced_dom.mpr ?_
    exact (continuous_iSup_rng (i := U) (continuous_iSup_rng
      (i := Pseudofunctor.StrongTrans.vcomp p q.left) continuous_coinduced_rng)).congr
      (fun s => (stackPointsMap_ofScheme_comp p q.left s).symm)
  have hmain : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      (stackPointsMap q.left
        (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack Ω.toScheme aU η)) Set.univ := by
    have hpre : ∀ w : dmFiniteTypeProperStacks.points W.W.toStack,
        stackPointsMap q.left w ∈ @closure _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
          {(stackPointsMap q.left
            (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack Ω.toScheme aU η))} := by
      intro w
      have hsub : @closure _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack)
            {(dmFiniteTypeProperStacks.pointOfScheme W.W.toStack Ω.toScheme aU η)} ⊆
          stackPointsMap q.left ⁻¹' @closure _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
            {(stackPointsMap q.left
              (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack Ω.toScheme aU η))} :=
        @closure_minimal _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) _ _
          (Set.singleton_subset_iff.mpr
            (@subset_closure _ (dmFiniteTypeProperStacks.pointsTopology
                (V.W.toStackOver X).X) _ _
              (Set.mem_singleton_iff.mpr rfl)))
          ((@isClosed_closure _ (dmFiniteTypeProperStacks.pointsTopology
              (V.W.toStackOver X).X) _).preimage hcont)
      exact hsub (by
        rw [@IsGenericPoint.def _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) _ _
          hgwgen]
        exact Set.mem_univ w)
    have hdenseSub : {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ⊆
        @closure _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
          {(stackPointsMap q.left
            (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack Ω.toScheme aU η))} := by
      rintro y ⟨a, rfl⟩
      exact (stackPointsMap_mk q.left a.S a.isSpecOfField a.x).symm ▸ hpre _
    show @closure _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {(stackPointsMap q.left
        (dmFiniteTypeProperStacks.pointOfScheme W.W.toStack Ω.toScheme aU η))} = Set.univ
    apply Set.eq_univ_of_univ_subset
    have hcl := @Dense.closure_eq _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) _ hdense
    rw [← hcl]
    exact @closure_minimal _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) _ _
      hdenseSub (@isClosed_closure _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) _)
  have hrVeq : StackPoints.ofScheme rV (IsLocalRing.closedPoint (Ω.toScheme.residueField η)) =
      (stackPointsMap q.left (StackPoints.ofScheme aU η) : StackPoints V.W.toStack) :=
    ((hofComp (Ω.toScheme.fromSpecResidueField η) f
      (IsLocalRing.closedPoint (Ω.toScheme.residueField η))).trans
      (congrArg (StackPoints.ofScheme f)
        (Scheme.fromSpecResidueField_apply η
          (IsLocalRing.closedPoint (Ω.toScheme.residueField η))))).trans
      (stackPointsMap_ofScheme_comp aU q.left η).symm
  have hgenV : closure {(StackPoints.ofScheme rV (IsLocalRing.closedPoint (Ω.toScheme.residueField η)))} = Set.univ := by
    have h1 : @IsGenericPoint (StackPoints V.W.toStack)
        (StackPoints.instTopologicalSpace V.W.toStack)
        (stackPointsMap q.left (StackPoints.ofScheme aU η)) Set.univ := hmain
    rw [hrVeq]
    exact h1.def
  refine ⟨Ω.toScheme.residueField η, inferInstance, rV, Ω.toScheme, hintΩ, aU, η, hgenV, haUet, ?_, ?_, ?_, ?_⟩
  · exact Stacks.Chow.genericPoint_mem_genericPoints Ω.toScheme
  · refine ⟨Ω.toScheme, aU, η, hgwgen, ?_⟩
    rfl
  · exact (stackPointsMap_ofScheme_comp aU q.left η).symm.trans hrVeq.symm
  · intro R T e
    have hqcR : IsQuasiCompactHom R.toBase :=
      scheme_to_stack_fibre_projection_quasi_compact hdiag f rV haqc R
    have hqcT : IsQuasiCompactHom
        (yoneda.map (yoneda.preimage (e.hom ≫ R.toBase))) := by
      rw [yoneda.map_preimage]
      exact hQCiso e rfl hqcR
    have hLFTrep : LocallyOfFiniteType (yoneda.preimage (e.hom ≫ R.toBase)) :=
      spaceRep_locallyOfFiniteType f rV R e hAtlas'
    exact ⟨hLFTrep,
      (scheme_agreement (yoneda.preimage (e.hom ≫ R.toBase))).2.2.2.2.2.2.1.mp hqcT⟩

end HodgeAtoms.Stack
