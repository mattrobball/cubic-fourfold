module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.strict_transform_ideal
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.strict_transform_ideal.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.strict_transform_closed_substack
import HodgeAtoms.Nodes.def.chow.stack_deformation_space.geometry.complement_product
import HodgeAtoms.Nodes.def.chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts.atlas_lifts
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.scheme_fibre
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import Hironaka.Scheme.BlowUp.Transform.StrictTransform
import Hironaka.Scheme.BlowUpSequence.PullbackEraseEmpty
import Hironaka.Resolution.Algebraic.MaximalContact.Existence
import StacksFrontier.AlgebraicGeometry.RelativeSpecRepresentability.Basic
import StacksFrontier.AlgebraicGeometry.Descent.ClosedSubschemeLocalRepresentatives
import StacksFrontier.AlgebraicGeometry.Descent.IdealSheafFpqcDescent
import TauCeti.AlgebraicGeometry.Stack.Yoneda

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed substack of a deformation space cut out on a Rees chart atlas by the strict transform
ideal of a closed substack `CE` restricts on the open complement of the zero fibre to the inverse
image of `CE` along the open projection. -/
theorem strictTransform_closedSubstack_openComplement_eq
    {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w)
    (T : Over B)
    (t : StackOver.Hom (schemeOverStack T) Z)
    (U : Scheme.{u}) (i : U ⟶ T.left) [AlgebraicGeometry.IsClosedImmersion i]
    (a : StackInGroupoids.Hom
      (schemeStack (Scheme.IdealSheafData.deformationSpace i.ker).left) D.total.X)
    (haE : IsRepresentableWith (HoldsViaSome @Etale) a)
    (haS : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (hchart : IsTwoCartesian a
      (schemeStackMap ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
        (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)))
      D.projection.left t.left)
    (hpar : a.vcomp D.parameter = schemeStackMap
      ((Scheme.IdealSheafData.deformationSpace i.ker).hom ≫
        AffineSpace.map PUnit.{u + 1} T.hom))
    (CE : ClosedSubstack Z.X)
    (q : T.left.IdealSheafData)
    (hq : letI : CE.objects.IsClosedUnderMapObj := CE.isClosedUnderMapObj
      ∃ toD : StackInGroupoids.Hom (schemeStack q.subscheme) CE.toStack,
        IsTwoCartesian toD (schemeStackMap q.subschemeι) CE.objects.ι t.left)
    (L : ClosedSubstack D.total.X)
    (hL : ∀ (S : Scheme.{u}) (x : D.total.X.toSchPseudofunctor.obj ⟨op S⟩)
        (V' : Scheme.{u}) (p : V' ⟶ S)
        (v : V' ⟶ (Scheme.IdealSheafData.deformationSpace i.ker).left),
        Etale p → Surjective p →
        Nonempty (((a.app ⟨op V'⟩).toFunctor.obj (schemePt v)) ≅
          (D.total.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x) →
        (L.objects.prop ⟨op S⟩ x ↔
          (strictTransformIdeal i.ker q).comap v = ⊥)) :
    L.inverseImage (D.zero.openComplement D.total).2.left =
      CE.inverseImage D.openProjection.left := by
  classical
  let d := Scheme.IdealSheafData.deformationSpace i.ker
  let πA : d.left ⟶ T.left := d.hom ≫ (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)
  let hfA : d.left ⟶ 𝔸(PUnit.{u + 1}; B) := d.hom ≫ AffineSpace.map PUnit.{u + 1} T.hom
  let tL : StackInGroupoids.Hom (schemeStack T.left) Z.X := t.left
  let j : StackInGroupoids.Hom (D.zero.openComplement D.total).1.X D.total.X :=
    (D.zero.openComplement D.total).2.left
  let opProj : StackInGroupoids.Hom (D.zero.openComplement D.total).1.X Z.X :=
    D.openProjection.left
  have hiff : ∀ (S₀ : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x : (D.zero.openComplement D.total).1.X.toSchPseudofunctor.obj S₀),
      (L.inverseImage j).objects.prop S₀ x ↔
        (CE.inverseImage opProj).objects.prop S₀ x := by
    intro S₀ x
    rcases S₀ with ⟨⟨S⟩⟩
    let xD : D.total.X.toSchPseudofunctor.obj ⟨op S⟩ := (j.app ⟨op S⟩).toFunctor.obj x
    rw [ClosedSubstack.mem_inverseImage_iff L j ⟨op S⟩ x,
      ClosedSubstack.mem_inverseImage_iff CE opProj ⟨op S⟩ x]
    -- Lift `xD` along the étale surjective Rees chart `a`.
    let tx : StackInGroupoids.Hom (schemeStack S) D.total.X :=
      Pseudofunctor.yonedaPullbackObj D.total.X.toSchPseudofunctor S xD
    obtain ⟨R, πE, hEt⟩ := haE.2.2 S tx
    obtain ⟨R', πE', hSurj'⟩ := haS.2.2 S tx
    have hpSurj : Surjective (yoneda.preimage (πE.a ≫ R.toBase)) :=
      etalePresentation_surjective_of_spaceRep R R' πE πE' hSurj'
    let p : πE.U ⟶ S := yoneda.preimage (πE.a ≫ R.toBase)
    let v : πE.U ⟶ d.left := yoneda.preimage (πE.a ≫ R.toSource)
    have hvbase : πE.a ≫ R.toBase = yoneda.map p := (Functor.map_preimage yoneda _).symm
    have hvsrc : πE.a ≫ R.toSource = yoneda.map v := (Functor.map_preimage yoneda _).symm
    have eLift : ((a.app ⟨op πE.U⟩).toFunctor.obj (schemePt v)) ≅
        (D.total.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj xD := by
      let y : R.space.obj (op πE.U) := (πE.a.app (op πE.U)) (𝟙 πE.U)
      have hsrc : (ConcreteCategory.hom (R.toSource.app (op πE.U))) y = v := by
        have h := congrArg (fun φ : yoneda.obj πE.U ⟶ yoneda.obj d.left =>
          (φ.app (op πE.U)) (𝟙 πE.U)) hvsrc
        simpa [y] using h
      have hbase : (ConcreteCategory.hom (R.toBase.app (op πE.U))) y = p := by
        have h := congrArg (fun φ : yoneda.obj πE.U ⟶ yoneda.obj S =>
          (φ.app (op πE.U)) (𝟙 πE.U)) hvbase
        simpa [y] using h
      have hfst : (R.objOf y).fst = schemePt v :=
        (SpaceRep.objOf_fst R (d := op πE.U) y).trans (schemePt_ext hsrc)
      have hsnd : (R.objOf y).snd = schemePt p :=
        (SpaceRep.objOf_snd R (d := op πE.U) y).trans (schemePt_ext hbase)
      have hiso : ((a.app ⟨op πE.U⟩).toFunctor.obj (schemePt v)) ≅
          ((tx.app ⟨op πE.U⟩).toFunctor.obj (schemePt p)) := by
        rw [← hfst, ← hsnd]
        exact (R.objOf y).iso
      have htx : (tx.app ⟨op πE.U⟩).toFunctor.obj (schemePt p) =
          (D.total.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj xD := by
        have hrec : Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj S) (op πE.U)
            (schemePt p) = p := objEquiv_schemePt (T := S) (d := op πE.U) p
        have h := Pseudofunctor.yonedaPullbackApp_toFunctor_obj
          D.total.X.toSchPseudofunctor S xD ⟨op πE.U⟩ (schemePt p)
        simpa [tx, Pseudofunctor.yonedaPullbackObj_app, hrec] using h
      exact hiso.trans (eqToIso htx)
    -- Step 1: LHS via `hL`.
    have hLHS : L.objects.prop ⟨op S⟩ xD ↔ (strictTransformIdeal i.ker q).comap v = ⊥ :=
      hL S xD πE.U p v hEt hpSurj ⟨eLift⟩
    -- Step 2: `(deformationSpaceParamIdeal i.ker).comap v = ⊤` because `x` avoids `D.zero`.
    have hparamTop : (deformationSpaceParamIdeal i.ker).comap v = ⊤ := by
      have hxOpen : Set.range (((D.parameter.app ⟨op S⟩).toFunctor.obj xD).down.as).base ⊆
          ((𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit) :
            Set (𝔸(PUnit.{u + 1}; B))) :=
        (mem_openComplement_iff_parameter_public D S xD).1 x.property
      have hparam_eq : v ≫ hfA = p ≫ ((D.parameter.app ⟨op S⟩).toFunctor.obj xD).down.as := by
        have h1 : (D.parameter.app ⟨op πE.U⟩).toFunctor.obj
              ((a.app ⟨op πE.U⟩).toFunctor.obj (schemePt v)) =
            (⟨⟨v ≫ hfA⟩⟩ : ULift.{u + 1} (Discrete (πE.U ⟶ 𝔸(PUnit.{u + 1}; B)))) := by
          have h := congrArg (fun η :
              (schemeStack d.left).toSchPseudofunctor ⟶
                (schemeStack (𝔸(PUnit.{u + 1}; B))).toSchPseudofunctor =>
              (η.app ⟨op πE.U⟩).toFunctor.obj (schemePt v)) hpar
          have hvcomp : ((a.vcomp D.parameter).app ⟨op πE.U⟩).toFunctor.obj (schemePt v) =
              (D.parameter.app ⟨op πE.U⟩).toFunctor.obj
                ((a.app ⟨op πE.U⟩).toFunctor.obj (schemePt v)) := rfl
          rw [hvcomp, strictTransform_schemeStackMap_schemePt] at h
          exact h.trans (schemePt_eq_mk _)
        have h2 : (((D.parameter.app ⟨op πE.U⟩).toFunctor.obj
              ((D.total.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj xD)).down.as) =
            p ≫ ((D.parameter.app ⟨op S⟩).toFunctor.obj xD).down.as :=
          schemeStackHom_pt_map D.parameter p.op.toLoc xD
        have eP := (D.parameter.app ⟨op πE.U⟩).toFunctor.mapIso eLift
        have h3 : (v ≫ hfA : πE.U ⟶ 𝔸(PUnit.{u + 1}; B)) =
            ((D.parameter.app ⟨op πE.U⟩).toFunctor.obj
              ((D.total.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj xD)).down.as :=
          Discrete.eq_of_hom ((eqToIso h1.symm ≪≫ eP).hom)
        exact h3.trans h2
      have hrange : Set.range (v ≫ hfA).base ⊆
          ((𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit) :
            Set (𝔸(PUnit.{u + 1}; B))) := by
        rw [hparam_eq]
        rintro _ ⟨u, rfl⟩
        exact hxOpen ⟨p.base u, rfl⟩
      have hpre : (v ≫ hfA) ⁻¹ᵁ (𝔸(PUnit.{u + 1}; B)).basicOpen
          (AffineSpace.coord B PUnit.unit) = ⊤ := by
        ext u
        exact ⟨fun _ => trivial, fun _ => hrange ⟨u, rfl⟩⟩
      have hbasic : πE.U.basicOpen ((v ≫ hfA).appTop (AffineSpace.coord B PUnit.unit)) = ⊤ :=
        (Scheme.preimage_basicOpen_top (v ≫ hfA) (AffineSpace.coord B PUnit.unit)).symm.trans hpre
      have happ : v.appTop (deformationSpaceParam i.ker) =
          (v ≫ hfA).appTop (AffineSpace.coord B PUnit.unit) := by
        dsimp only [hfA]
        rw [deformationSpaceParam_eq, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
        simp only [CommRingCat.comp_apply, AffineSpace.map_appTop_coord]
        rfl
      rw [← happ] at hbasic
      rw [deformationSpaceParamIdeal_eq, Scheme.IdealSheafData.comap_principal]
      apply Scheme.IdealSheafData.ext
      funext U₀
      rw [Scheme.IdealSheafData.principal_ideal]
      have hUle : U₀.1 ≤ πE.U.basicOpen (v.appTop (deformationSpaceParam i.ker)) := by
        rw [hbasic]; exact le_top
      have hunit : IsUnit (πE.U.presheaf.map (homOfLE (le_top : U₀.1 ≤ ⊤)).op
          (v.appTop (deformationSpaceParam i.ker))) :=
        Stacks.RelativeSpec.isUnit_res_of_le_basicOpen πE.U
          (v.appTop (deformationSpaceParam i.ker)) hUle
      exact Ideal.span_singleton_eq_top.mpr hunit
    -- Step 3: Strict transform ideal pulls back to `q.comap (v ≫ πA)` on `πE.U`.
    have hideal : (strictTransformIdeal i.ker q).comap v = q.comap (v ≫ πA) := by
      apply le_antisymm
      · rw [strictTransformIdeal_eq]
        refine (Scheme.IdealSheafData.comap_saturate_le (q.comap πA)
          (deformationSpaceParamIdeal i.ker) v).trans ?_
        rw [hparamTop, AlgebraicGeometry.saturate_top, ← Scheme.IdealSheafData.comap_comp]
      · rw [strictTransformIdeal_eq, Scheme.IdealSheafData.comap_comp]
        exact (Scheme.IdealSheafData.map_gc (f := v)).monotone_l
          (Scheme.IdealSheafData.le_saturate (q.comap πA) (deformationSpaceParamIdeal i.ker))
    -- Step 4: RHS equals `q.comap (v ≫ πA) = ⊥` via fppf descent and `closedSubstack_comap_cuts`.
    have hopenObj : (opProj.app ⟨op S⟩).toFunctor.obj x =
        (D.projection.left.app ⟨op S⟩).toFunctor.obj xD := by
      have h := congrArg (fun η : (D.zero.openComplement D.total).1.X.toSchPseudofunctor ⟶
          Z.X.toSchPseudofunctor => (η.app ⟨op S⟩).toFunctor.obj x) D.openProjection_left
      exact h
    let yZ : Z.X.toSchPseudofunctor.obj ⟨op S⟩ := (D.projection.left.app ⟨op S⟩).toFunctor.obj xD
    have hRHS_descent : CE.objects.prop ⟨op S⟩ yZ ↔
        CE.objects.prop ⟨op πE.U⟩ ((Z.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj yZ) := by
      let P : Z.X.toSchPseudofunctor.ObjectProperty := CE.objects
      let _ : P.IsClosedUnderIsomorphisms := CE.isClosedUnderIsomorphisms
      let _ : P.IsClosedUnderMapObj := CE.isClosedUnderMapObj
      constructor
      · intro hy
        exact P.map_obj hy p.op.toLoc
      · intro hpy
        have : Etale p := hEt
        have : Surjective p := hpSurj
        have hS : Sieve.generate (Presieve.singleton p) ∈ Scheme.fppfTopology S :=
          Precoverage.generate_mem_toGrothendieck (Scheme.Hom.singleton_mem_fppfPrecoverage p)
        let _ := Z.X.isStack
        have hloc := (HodgeAtoms.SmoothArtin.fullsubcategory_isStack_iff Scheme.fppfTopology
          (fun T' => Z.X.isGroupoid T'.unop) P).mp CE.isStack
        refine hloc yZ (Sieve.generate (Presieve.singleton p)) hS ?_
        intro T' k hk
        rcases hk with ⟨_, l, _, hm, rfl⟩
        cases hm
        let _ := CE.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T'⟩
        have hpull : P.prop ⟨op T'⟩ ((Z.X.toSchPseudofunctor.map l.op.toLoc).toFunctor.obj
            ((Z.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj yZ)) :=
          P.map_obj hpy l.op.toLoc
        exact (P.prop ⟨op T'⟩).prop_of_iso
          ((Cat.Hom.toNatIso (Z.X.toSchPseudofunctor.mapComp p.op.toLoc l.op.toLoc)).app _).symm
          hpull
    have eProj : (tL.app ⟨op πE.U⟩).toFunctor.obj (schemePt (v ≫ πA)) ≅
        (Z.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj yZ := by
      have htwo : @Iso (Pseudofunctor.StrongTrans (schemeStack d.left).toSchPseudofunctor
          Z.X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
          (a.vcomp D.projection.left) ((schemeStackMap πA).vcomp tL) :=
        (hchart.twoCell).some
      have h1 : (D.projection.left.app ⟨op πE.U⟩).toFunctor.obj
            ((a.app ⟨op πE.U⟩).toFunctor.obj (schemePt v)) ≅
          (tL.app ⟨op πE.U⟩).toFunctor.obj (schemePt (v ≫ πA)) := by
        have h := (Cat.Hom.toNatIso
          (@Pseudofunctor.StrongTrans.isoApp _ _ _ _ _ _ _ _ htwo ⟨op πE.U⟩)).app (schemePt v)
        refine eqToIso rfl ≪≫ h ≪≫ eqToIso ?_
        change (tL.app ⟨op πE.U⟩).toFunctor.obj
            (((schemeStackMap πA).app ⟨op πE.U⟩).toFunctor.obj (schemePt v)) = _
        rw [strictTransform_schemeStackMap_schemePt]
      have h2 : (D.projection.left.app ⟨op πE.U⟩).toFunctor.obj
            ((a.app ⟨op πE.U⟩).toFunctor.obj (schemePt v)) ≅
          (Z.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj yZ :=
        (D.projection.left.app ⟨op πE.U⟩).toFunctor.mapIso eLift ≪≫
          (Cat.Hom.toNatIso (D.projection.left.naturality p.op.toLoc)).app xD
      exact h1.symm ≪≫ h2
    have hRHS_chart : CE.objects.prop ⟨op πE.U⟩
          ((tL.app ⟨op πE.U⟩).toFunctor.obj (schemePt (v ≫ πA))) ↔
        q.comap (v ≫ πA) = ⊥ := by
      let _ : CE.objects.IsClosedUnderMapObj := CE.isClosedUnderMapObj
      obtain ⟨toD, hcart_v⟩ := closedSubstack_comap_cuts CE tL q hq (v ≫ πA)
      let J := q.comap (v ≫ πA)
      have hfac := chartFactors hcart_v (𝟙 πE.U)
      have hobj : (((schemeStackMap (v ≫ πA)).vcomp tL).app ⟨op πE.U⟩).toFunctor.obj
            (⟨⟨𝟙 πE.U⟩⟩ : ULift.{u + 1} (Discrete (πE.U ⟶ πE.U))) =
          (tL.app ⟨op πE.U⟩).toFunctor.obj (schemePt (v ≫ πA)) := by
        refine congrArg ((tL.app ⟨op πE.U⟩).toFunctor.obj) ?_
        refine (congrArg (((schemeStackMap (v ≫ πA)).app ⟨op πE.U⟩).toFunctor.obj)
          (schemePt_eq_mk (𝟙 πE.U)).symm).trans ?_
        rw [strictTransform_schemeStackMap_schemePt, Category.id_comp]
      have hbot : (∃ f : πE.U ⟶ J.subscheme, f ≫ J.subschemeι = 𝟙 πE.U) ↔ J = ⊥ := by
        have h := Stacks.AlgebraicGeometry.Scheme.IdealSheafData.comap_eq_bot_iff_exists J (𝟙 πE.U)
        rw [Scheme.IdealSheafData.comap_id] at h
        exact h.symm
      rw [← hbot, hfac, hobj]
      let _ := CE.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op πE.U⟩
      constructor
      · intro hCE
        exact ⟨⟨_, hCE⟩, ⟨Iso.refl _⟩⟩
      · rintro ⟨b, ⟨e⟩⟩
        exact (CE.objects.prop ⟨op πE.U⟩).prop_of_iso e b.property
    rw [hopenObj, hLHS, hideal, hRHS_descent]
    let _ := CE.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op πE.U⟩
    rw [← (CE.objects.prop ⟨op πE.U⟩).prop_iff_of_iso eProj]
    exact hRHS_chart.symm
  exact le_antisymm
    (ClosedSubstack.le_iff.mpr fun S₀ x hx => (hiff S₀ x).mp hx)
    (ClosedSubstack.le_iff.mpr fun S₀ x hx => (hiff S₀ x).mpr hx)

end HodgeAtoms.Stack
