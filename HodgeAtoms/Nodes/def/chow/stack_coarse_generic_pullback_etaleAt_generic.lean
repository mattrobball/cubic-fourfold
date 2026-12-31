module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.AtPointCriteria
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_pullback_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.def.stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.etale_object_factor_open_immersion_base_change_equivalence
import TauCeti.Topology.Sober
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_finite
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.RingTheory.Finiteness.Basic
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_pullback_residue_separable

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- The morphism `ψ : Q ⟶ V` obtained by pulling the atlas `t` back over the
coarse space along the selected dense affine open `e : V ⟶ M` is étale at
every point over the generic point `η` of `V`: over `Spec κ(η)` the generic
gerbe `W ×_M Spec κ(η)` is étale over `Spec κ(η)` (Stacks Project Tags 06QK,
0DUT, 06QI, 06QJ, 0CJ1), and `ψ` pulled back to `Spec κ(η)` is its pullback
along the representable étale atlas `t`. This is a step of
`coarseGenericPullbackEtale_of_generic`. -/
@[blueprint "stack_coarse_generic_pullback_etaleAt_generic"]
theorem coarseGenericPullbackEtaleAt_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let α : yoneda.obj U ⟶ c.1.left.obj :=
      homOfStrongTrans (t.vcomp c.2.1.left)
    ∀ (Q : Scheme.{u}) (aQ : Q ⟶ U) (ψ : Q ⟶ V),
      IsPullback (yoneda.map ψ) (yoneda.map aQ) c.2.2.2.1 α →
      ∀ q : Q, ψ q = genericPoint V → Stacks.AlgebraicGeometry.EtaleAt ψ q := by
  classical
  dsimp only
  intro Q aQ ψ hpb q hqψ
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : AlgebraicGeometry.IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let e : yoneda.obj V ⟶ c.1.left.obj := c.2.2.2.1
  let α : yoneda.obj U ⟶ c.1.left.obj := homOfStrongTrans (t.vcomp c.2.1.left)
  -- The pullback projection `aQ` is an open immersion, since `e` is.
  have haQopen : IsOpenImmersion aQ := by
    obtain ⟨Q₀, aQ₀, ψ₀, haQ₀open, hpb₀, -, -⟩ :=
      coarseGenericPullbackScheme_of_generic X W U t
    haveI : IsOpenImmersion aQ₀ := haQ₀open
    let ε : yoneda.obj Q ≅ yoneda.obj Q₀ := hpb.isoIsPullback _ _ hpb₀
    let f : Q ⟶ Q₀ := yoneda.preimage ε.hom
    have hf : yoneda.map f = ε.hom := yoneda.map_preimage _
    haveI : IsIso (yoneda.map f) := by
      rw [hf]
      infer_instance
    haveI : IsIso f := isIso_of_reflects_iso f yoneda
    have haQeq : aQ = f ≫ aQ₀ := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, hf]
      exact (CategoryTheory.IsPullback.isoIsPullback_hom_snd _ _ hpb hpb₀).symm
    rw [haQeq]
    infer_instance
  haveI : IsOpenImmersion aQ := haQopen
  -- `ψ` is locally of finite presentation: it lies over the locally
  -- Noetherian base `B`, both sides are locally of finite type over `B`.
  haveI hlfp : LocallyOfFinitePresentation ψ := by
    obtain ⟨hDM, hSep, hFT⟩ := closedSubstack_inherits_stack_properties X W
    let w : W.W.toStack.toSchPseudofunctor.obj (.mk (op U)) :=
      (t.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    let bU : U ⟶ B := (W.W.toStackOver X).str w
    haveI hlftU : LocallyOfFiniteType bU :=
      chart_locallyOfFiniteType (W.W.toStackOver X) hFT U t hEtale
    let bV : V ⟶ B := yoneda.preimage (e ≫ c.1.hom.hom)
    have hbV : yoneda.map bV = e ≫ c.1.hom.hom := yoneda.map_preimage _
    have he : (@IsOpenImmersion).presheaf e := c.2.2.2.2.2.2.2.2.2.1
    -- The structure morphism `bV : V → B` is locally of finite type: pull an
    -- étale presentation of the coarse space back along `e`.
    have hlftV : LocallyOfFiniteType bV := by
      let M : Over (AlgSpace.ofScheme.obj B) := c.1
      have hFT_M : dmFiniteTypeProperStacks.IsFiniteTypeStack
          (StackOver.ofAlgSpace M) :=
        selectedCoarseDenseAffineOpen_isFiniteTypeStack_fst X W
      have hHolds : HoldsViaSome @LocallyOfFiniteType M.hom.hom :=
        ((algebraic_space_agreement_finite_type M inferInstance
          inferInstance).mp hFT_M).2
      obtain ⟨π, hπFT⟩ := hHolds
      let hr := π.isEtaleAtlas.relativelyRepresentable
      let P : Scheme.{u} := hr.pullback e
      let pT : P ⟶ V := hr.snd e
      let pU : P ⟶ π.U := hr.fst' e
      have hpT_etale : Etale pT := π.isEtaleAtlas.etale_snd e
      have hpT_surj : Surjective pT := π.isEtaleAtlas.surjective_snd e
      have hpU_open : IsOpenImmersion pU :=
        he.2 π.a (yoneda.map pT) pU (hr.isPullback' e).flip
      have hsq : yoneda.map pU ≫ π.a = yoneda.map pT ≫ e := (hr.isPullback' e).w
      have hcomm : pT ≫ bV = pU ≫ yoneda.preimage (π.a ≫ M.hom.hom) := by
        apply yoneda.map_injective
        simp only [bV, Functor.map_comp, Functor.map_preimage]
        show yoneda.map pT ≫ e ≫ M.hom.hom = yoneda.map pU ≫ π.a ≫ M.hom.hom
        rw [← Category.assoc, ← hsq, Category.assoc]
      have hcomp : LocallyOfFiniteType (pT ≫ bV) := by
        rw [hcomm]
        have : LocallyOfFiniteType (yoneda.preimage (π.a ≫ M.hom.hom)) := hπFT
        infer_instance
      exact locallyOfFiniteType_of_etale_surjective_comp P V B pT bV hpT_etale
        hpT_surj hcomp
    haveI : LocallyOfFiniteType bV := hlftV
    -- The coarse presheaf map at `f : S → U` is the coarse point of the
    -- pulled-back atlas object.
    have hkey : ∀ {S : Scheme.{u}} (f : S ⟶ U),
        α.app (op S) f = pt c.1.left.obj
          ((c.2.1.left.app (.mk (op S))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w)) := by
      intro S f
      have hz : ((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩) =
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩) := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) _).injective
        exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
          (P := yoneda.obj U) f.op.toLoc _).trans (Category.comp_id f)
      have hiso : ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) ≅
          ((t.app (.mk (op S))).toFunctor.obj
            (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩)) :=
        ((Cat.Hom.toNatIso (t.naturality f.op.toLoc)).app ⟨⟨𝟙 U⟩⟩).symm ≪≫
          (t.app (.mk (op S))).toFunctor.mapIso (eqToIso hz)
      have hpt1 : pt c.1.left.obj
            ((c.2.1.left.app (.mk (op S))).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w)) =
          pt c.1.left.obj
            ((c.2.1.left.app (.mk (op S))).toFunctor.obj
              ((t.app (.mk (op S))).toFunctor.obj
                (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩))) :=
        hom_eq c.1.left.obj ((c.2.1.left.app (.mk (op S))).toFunctor.mapIso hiso).hom
      have hpt2 : pt c.1.left.obj
            ((c.2.1.left.app (.mk (op S))).toFunctor.obj
              ((t.app (.mk (op S))).toFunctor.obj
                (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩))) =
          α.app (op S) f :=
        (homOfStrongTrans_app (t.vcomp c.2.1.left) (op S) f).symm
      exact (hpt1.trans hpt2).symm
    have hαU : α ≫ c.1.hom.hom = yoneda.map bU := by
      ext S x
      show c.1.hom.hom.app S (α.app S x) = x ≫ bU
      rw [hkey x,
        ← StackOver.ofAlgSpace_str c.1
          ((c.2.1.left.app (.mk (op S.unop))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj w))]
      exact (c.2.1.str_app _ _).trans (StacksBridge.str_pullback _ _ _)
    have hcompψ : ψ ≫ bV = aQ ≫ bU := by
      apply yoneda.map_injective
      have step1 : yoneda.map (ψ ≫ bV) = (yoneda.map ψ ≫ e) ≫ c.1.hom.hom := by
        rw [yoneda.map_comp, hbV]
        exact (Category.assoc _ _ _).symm
      have step2 : (yoneda.map ψ ≫ e) ≫ c.1.hom.hom =
          (yoneda.map aQ ≫ α) ≫ c.1.hom.hom :=
        congrArg (· ≫ c.1.hom.hom) hpb.w
      have step3 : (yoneda.map aQ ≫ α) ≫ c.1.hom.hom =
          yoneda.map aQ ≫ yoneda.map bU :=
        (Category.assoc _ _ _).trans (congrArg (yoneda.map aQ ≫ ·) hαU)
      exact step1.trans (step2.trans (step3.trans (yoneda.map_comp _ _).symm))
    haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian bV
    have hlftψ : LocallyOfFiniteType ψ := by
      have hcomp : LocallyOfFiniteType (ψ ≫ bV) := hcompψ.symm ▸ inferInstance
      exact locallyOfFiniteType_of_comp ψ bV
    exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr hlftψ
  obtain ⟨hDM, hSep, hFT⟩ := closedSubstack_inherits_stack_properties X W
  have hZW : IsDeligneMumford (W.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X) :=
    ⟨hDM, hSep, hFT⟩
  have hdj : DenseRange (Points.map e) := c.2.2.2.2.2.2.2.2.2.2
  obtain ⟨eh, heh⟩ := coarseMap_pointsHomeomorph_overBase
    (W.W.toStackOver X) c.2.2.2.2.1 c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.1.left
    c.2.1.left c.2.2.2.2.2.2.2.1
  let eh : StackPoints W.W.toStack ≃ₜ StackPoints (ofAlgSpace c.1.left) := eh
  have heh : ∀ b : StackFieldPoint W.W.toStack.toSchPseudofunctor,
      eh (Quot.mk _ b) = (Quot.mk _ ⟨b.S, b.isSpecOfField,
        (c.2.1.left.app ⟨op b.S⟩).toFunctor.obj b.x⟩ :
          StackPoints (ofAlgSpace c.1.left)) := heh
  obtain ⟨qh, hqh⟩ := points_space_agreement_homeomorph c.1.left
  let qh : Points c.1.left.obj ≃ₜ StackPoints (ofAlgSpace c.1.left) := qh
  have hqh : ∀ b : FieldPoint c.1.left.obj,
      qh (Points.mk b) = (Quot.mk _ ⟨b.S, b.isSpecOfField,
        ULift.up (Discrete.mk b.x)⟩ : StackPoints (ofAlgSpace c.1.left)) := hqh
  -- The modification comparing the coarse image of the restricted atlas
  -- `aQ ≫ t` with `ψ ≫ e`.
  have hco : Nonempty (Pseudofunctor.StrongTrans.Modification
      (((schemeStackMap aQ).vcomp t).vcomp c.2.1.left)
      (ofPresheafHom (yoneda.map ψ ≫ e))) := by
    obtain ⟨βp, hβp⟩ := Pseudofunctor.exists_eq_ofPresheafMap (t.vcomp c.2.1.left)
    have hβα : βp = α := by
      ext S x
      have h1 := homOfStrongTrans_app (t.vcomp c.2.1.left) S x
      have h2 := Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        βp (show (Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj
          (.mk S) from ⟨⟨x⟩⟩)
      have h3 : (Pseudofunctor.ofPresheaf.objEquiv S)
            (((t.vcomp c.2.1.left).app (.mk S)).toFunctor.obj ⟨⟨x⟩⟩) =
          (Pseudofunctor.ofPresheaf.objEquiv S)
            ((((Pseudofunctor.ofPresheafMap βp).app (.mk S)).toFunctor.obj
              ⟨⟨x⟩⟩)) :=
        congrArg _ (congrArg (fun η => (η.app (.mk S)).toFunctor.obj ⟨⟨x⟩⟩) hβp)
      exact (h1.trans (h3.trans h2)).symm
    have heq : ((schemeStackMap aQ).vcomp t).vcomp c.2.1.left =
        ofPresheafHom (yoneda.map ψ ≫ e) := by
      have e1 : ((schemeStackMap aQ).vcomp t).vcomp c.2.1.left =
          (schemeStackMap aQ).vcomp (t.vcomp c.2.1.left) :=
        strongTrans_vcomp_assoc_algSpace _ _ _
      have e2 : (schemeStackMap aQ).vcomp (t.vcomp c.2.1.left) =
          (ofPresheafHom (yoneda.map aQ)).vcomp (ofPresheafHom βp) := by
        rw [schemeStackMap_def]
        exact congrArg
          ((Pseudofunctor.ofPresheafMap (yoneda.map aQ)).vcomp ·) hβp
      have e3 : (ofPresheafHom (yoneda.map aQ)).vcomp (ofPresheafHom βp) =
          ofPresheafHom (yoneda.map aQ ≫ βp) :=
        (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj Q)
          (B := AlgSpace.ofScheme.obj U) (C := c.1.left)
          (yoneda.map aQ) βp).symm
      have e4 : ofPresheafHom (yoneda.map aQ ≫ βp) =
          ofPresheafHom (yoneda.map ψ ≫ e) := by
        rw [hβα]
        exact congrArg ofPresheafHom hpb.w.symm
      exact e1.trans (e2.trans (e3.trans e4))
    exact nonempty_modification_of_eq heq
  have hpoint : ∀ y : Q, eh (StackPoints.ofScheme ((schemeStackMap aQ).vcomp t) y) =
      qh (Points.map e (schemePoint V (ψ y))) := by
    intro y
    obtain ⟨m⟩ := hco
    rw [StackPoints.ofScheme_eq_ofObj _ y, StackPoints.ofObj_eq_quot_mk, heh]
    rw [← schemePoint_map ψ y, ← pointsMap_comp, schemePoint_eq,
      Points.map_mk, hqh]
    apply Quot.sound
    refine ⟨Spec (Q.residueField y),
      ⟨Q.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    apply ((ofAlgSpace c.1.left).toSchPseudofunctor.map
      (𝟙 _).op.toLoc).toFunctor.mapIso
    let idQ : (schemeStack Q).toSchPseudofunctor.obj (.mk (op Q)) := ⟨⟨𝟙 Q⟩⟩
    let cq := Q.fromSpecResidueField y
    let z : (schemeStack Q).toSchPseudofunctor.obj
        (.mk (op (Spec (Q.residueField y)))) := ⟨⟨cq⟩⟩
    have hz : ((schemeStack Q).toSchPseudofunctor.map cq.op.toLoc).toFunctor.obj
          idQ = z := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj Q) _).injective
      exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
        (P := yoneda.obj Q) cq.op.toLoc idQ).trans (Category.comp_id cq)
    let en := (Cat.Hom.toNatIso
      (((schemeStackMap aQ).vcomp t).naturality cq.op.toLoc)).app idQ
    let em := asIso ((m.app (.mk (op (Spec (Q.residueField y))))).toNatTrans.app z)
    exact (c.2.1.left.app _).toFunctor.mapIso (en.symm ≪≫
      (((schemeStackMap aQ).vcomp t).app _).toFunctor.mapIso (eqToIso hz)) ≪≫ em
  have hgenV : IsGenericPoint (schemePoint V (genericPoint V)) Set.univ := by
    rw [isGenericPoint_iff_specializes]
    intro p
    refine ⟨fun _ => Set.mem_univ _, fun _ => ?_⟩
    obtain ⟨b, rfl⟩ := Points.exists_rep p
    obtain ⟨l⟩ := (isSpecOfField_subsingleton b.isSpecOfField).2
    let f : b.S ⟶ V := b.x
    have hb : Points.mk b = schemePoint V (f l) := by
      rw [← schemePoint_map f l, schemePoint_eq, Points.map_mk]
      exact Points.sound ⟨Spec (b.S.residueField l),
        ⟨b.S.residueField l, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        b.S.fromSpecResidueField l, 𝟙 _, by simp [f]⟩
    rw [hb]
    rw [specializes_iff_forall_open]
    intro O hO hx
    have hopen : IsOpen (schemePoint V ⁻¹' O) := by
      have h := isOpen_iSup_iff.mp (isOpen_iSup_iff.mp hO V) (𝟙 (yoneda.obj V))
      rw [isOpen_coinduced] at h
      have hid : (fun y => Points.map (𝟙 (yoneda.obj V)) (schemePoint V y)) =
          schemePoint V := funext fun y => pointsMap_id _ _
      rwa [hid] at h
    exact ((genericPoint_spec V).specializes (Set.mem_univ (f l))).mem_open hopen hx
  have hgenM : IsGenericPoint (Points.map e (schemePoint V (genericPoint V)))
      Set.univ := by
    have hg := hgenV.image (pointsMap_continuous e)
    rwa [Set.image_univ, hdj.closure_eq] at hg
  -- Hence the image of `aQ q` in `|W|` is the generic point of `W`.
  have hgenW : ∀ y : Q, ψ y = genericPoint V →
      IsGenericPoint (StackPoints.ofScheme t (aQ y)) Set.univ := by
    intro y hy
    have hqgen := hgenM.image qh.continuous
    rw [Set.image_univ, qh.surjective.range_eq, closure_univ] at hqgen
    have hegen := hqgen.image eh.symm.continuous
    rw [Set.image_univ, eh.symm.surjective.range_eq, closure_univ] at hegen
    have hp : eh.symm (qh (Points.map e (schemePoint V (genericPoint V)))) =
        StackPoints.ofScheme t (aQ y) := by
      apply eh.injective
      rw [eh.apply_symm_apply, ← StackPoints.ofScheme_precomp t aQ y,
        ← schemeStackMap_def]
      exact (congrArg qh (congrArg (Points.map e)
        (congrArg (schemePoint V) hy))).symm.trans (hpoint y).symm
    exact hp ▸ hegen
  -- The stalk of `Q` at `q` is a field: `q` is a generic point of `Q`.
  have hstalk : IsField ↥(Q.presheaf.stalk q) := by
    have hcont : Continuous (StackPoints.ofScheme t) := by
      rw [continuous_def]
      intro s hs
      exact StackPoints.isOpen_iff_ofScheme.mp hs U t
    have hgenU : aQ q ∈ genericPoints U := by
      rw [TauCeti.mem_genericPoints_iff]
      intro y hy
      have hspec : StackPoints.ofScheme t y ⤳ StackPoints.ofScheme t (aQ q) :=
        hy.map hcont
      have hgeny : IsGenericPoint (StackPoints.ofScheme t y) Set.univ := by
        rw [isGenericPoint_def]
        apply Set.Subset.antisymm (Set.subset_univ _)
        rw [← (hgenW q hqψ).def]
        exact closure_minimal (Set.singleton_subset_iff.mpr hspec.mem_closure)
          isClosed_closure
      have heq_image : StackPoints.ofScheme t y =
          StackPoints.ofScheme t (aQ q) :=
        stackPoints_generic_eq_qs_base (W.W.toStackOver X) hZW _ _ hgeny
          (hgenW q hqψ)
      exact etaleAtlas_eq_of_specializes_of_map_eq (W.W.toStackOver X) hZW t
        hEtale y (aQ q) hy heq_image
    -- The atlas scheme `U` is reduced: every point is the image of a point of
    -- a pointed common refinement with a reduced surjective atlas.
    have hredU : AlgebraicGeometry.IsReduced U := by
      obtain ⟨A, p, hpE, hpS⟩ := W.etaleAtlas_exists
      haveI hredA : AlgebraicGeometry.IsReduced A := W.etaleAtlases_reduced A p hpE hpS
      have hsmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
        refine ⟨hpE.1, hpE.2.1, fun T a => ?_⟩
        obtain ⟨R, πR, hπR⟩ := hpE.2.2 T a
        exact ⟨R, πR, by have := hπR; infer_instance⟩
      have hsurj : Function.Surjective (StackPoints.ofScheme p) :=
        smoothAtlas_pointOfScheme_surjective _ ⟨A, p, hsmooth, hpS⟩
      apply Stacks.AlgebraicGeometry.isReduced_of_forall_exists_flat
      intro x
      obtain ⟨a, ha⟩ := hsurj (StackPoints.ofScheme t x)
      obtain ⟨S₀, α₀, β₀, s₀, -, hαE, hβE, hαs, -, -, -⟩ :=
        pointedEtaleChartRefinement t p hEtale hpE x a ha.symm
      refine ⟨S₀, α₀, ?_, ?_, ⟨s₀, hαs⟩⟩
      · haveI : Etale α₀ := hαE
        infer_instance
      · haveI : Etale β₀ := hβE
        exact Stacks.AlgebraicGeometry.isReduced_of_etale β₀
    haveI : AlgebraicGeometry.IsReduced U := hredU
    have hfieldU : IsField ↥(U.presheaf.stalk (aQ q)) :=
      AlgebraicGeometry.isField_stalk_of_closure_mem_irreducibleComponents U
        (aQ q) hgenU
    exact (asIso (aQ.stalkMap q)).commRingCatIsoToRingEquiv.symm.isField hfieldU
  -- The residue field extension at `q` is finite separable.
  letI : Algebra ↥(V.residueField (ψ q)) ↥(Q.residueField q) :=
    (ψ.residueFieldMap q).hom.toAlgebra
  obtain ⟨hfin, hsep⟩ :
      Module.Finite ↥(V.residueField (ψ q)) ↥(Q.residueField q) ∧
        Algebra.IsSeparable ↥(V.residueField (ψ q)) ↥(Q.residueField q) := by
    -- `ψ` is locally quasi-finite: its fibres are finite by finiteness of the
    -- atlas fibres and injectivity of the coarse point map.
    have hlqf : LocallyQuasiFinite ψ := by
      have : IsZariskiLocalAtSource @LocallyQuasiFinite :=
        HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyQuasiFinite)
      apply (IsZariskiLocalAtSource.iff_of_openCover
        (P := @LocallyQuasiFinite) Q.affineCover).mpr
      intro i
      let c := Q.affineCover.f i
      apply LocallyQuasiFinite.of_finite_preimage_singleton (c ≫ ψ)
      intro z
      by_cases hn : ((c ≫ ψ) ⁻¹' {z}).Nonempty
      · obtain ⟨x, hx⟩ := hn
        have hc : IsOpenImmersion c := Q.affineCover.map_prop i
        haveI : IsOpenImmersion (c ≫ aQ) := by
          haveI : IsOpenImmersion c := hc
          infer_instance
        let φ : Q.affineCover.X i ⟶ U := c ≫ aQ
        let Wop := φ.opensRange
        have hW : IsCompact (Wop : Set U) := (isAffineOpen_opensRange φ).isCompact
        have hfinite : {u : U | u ∈ Wop ∧ StackPoints.ofScheme t u =
            StackPoints.ofScheme t (aQ (c x))}.Finite :=
          etaleAtlas_fibre_inter_finite (W.W.toStackOver X) hZW t hEtale Wop hW
            (StackPoints.ofScheme t (aQ (c x)))
        apply (hfinite.preimage φ.isOpenEmbedding.injective.injOn).subset
        intro v hv
        refine ⟨⟨v, rfl⟩, ?_⟩
        have hv' : ψ (c v) = z := hv
        have hx' : ψ (c x) = z := hx
        apply eh.injective
        have h1 := hpoint (c v)
        have h2 := hpoint (c x)
        show eh (StackPoints.ofScheme t (aQ (c v))) =
          eh (StackPoints.ofScheme t (aQ (c x)))
        rw [← StackPoints.ofScheme_precomp t aQ (c v), ← schemeStackMap_def,
          ← StackPoints.ofScheme_precomp t aQ (c x), ← schemeStackMap_def]
        exact h1.trans ((congrArg qh (congrArg (Points.map e)
          (congrArg (schemePoint V) hv'))).trans
          ((congrArg qh (congrArg (Points.map e)
            (congrArg (schemePoint V) hx'))).symm.trans h2.symm))
      · exact Set.not_nonempty_iff_eq_empty.mp hn ▸ Set.finite_empty
    haveI : LocallyQuasiFinite ψ := hlqf
    have hfin : Module.Finite ↥(V.residueField (ψ q)) ↥(Q.residueField q) :=
      Scheme.Hom.finite_residueField ψ q
    letI : Algebra ↥(V.residueField (genericPoint V)) ↥(Q.residueField q) :=
      ((ψ.residueFieldMap q).hom.comp (V.residueFieldCongr hqψ).inv.hom).toAlgebra
    have hfin' : Module.Finite ↥(V.residueField (genericPoint V))
        ↥(Q.residueField q) :=
      (Module.Finite.compHom_iff_of_surjective
        (f := (V.residueFieldCongr hqψ).symm.commRingCatIsoToRingEquiv.toRingHom)
        (V.residueFieldCongr hqψ).symm.commRingCatIsoToRingEquiv.surjective).mpr
        hfin
    have hsep' : Algebra.IsSeparable ↥(V.residueField (genericPoint V))
        ↥(Q.residueField q) :=
      coarseGenericPullbackResidueSeparable_of_generic X W U t hEtale Q aQ ψ hpb
        q hqψ hfin'
    refine ⟨hfin, ?_⟩
    haveI := hsep'
    exact Algebra.IsSeparable.of_equiv_equiv
      (V.residueFieldCongr hqψ).symm.commRingCatIsoToRingEquiv (RingEquiv.refl _)
      (RingHom.ext fun a => rfl)
  have hsrcField : IsField ↥(V.presheaf.stalk (ψ q)) := by
    rw [hqψ]
    exact Stacks.AlgebraicGeometry.isField_stalk_genericPoint V
  have h7 : (ψ.stalkMap q).hom.Flat ∧
      Ideal.map (ψ.stalkMap q).hom
        (IsLocalRing.maximalIdeal ↥(V.presheaf.stalk (ψ q))) =
        IsLocalRing.maximalIdeal ↥(Q.presheaf.stalk q) ∧
        Module.Finite ↥(V.residueField (ψ q)) ↥(Q.residueField q) ∧
        Algebra.IsSeparable ↥(V.residueField (ψ q)) ↥(Q.residueField q) := by
    refine ⟨?_, ?_, hfin, hsep⟩
    · exact RingHom.Flat.of_isField hsrcField _
    · rw [IsLocalRing.isField_iff_maximalIdeal_eq.mp hsrcField,
        IsLocalRing.isField_iff_maximalIdeal_eq.mp hstalk, Ideal.map_bot]
  exact ((Stacks.AlgebraicGeometry.etaleAt_tfae ψ q).out 7 1 (by rfl) (by rfl)).mp h7

end HodgeAtoms.Stack
