module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import StacksFrontier.AlgebraicGeometry.Morphisms.Etale.Defs
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_pullback_scheme
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import HodgeAtoms.Nodes.def.stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import TauCeti.Topology.Sober
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import StacksFrontier.AlgebraicGeometry.ComponentDegrees.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Opening geometry for the coarse generic pullback descent: in the setting of
`stack_coarse_generic_pullback_purely_inseparable_descent`, the pullback projection
`aQ : Q ⟶ U` is an open immersion, `Q` is reduced, and `q` is a maximal point of `Q`
for the specialization order. The point `aQ q` is the generic point of the étale atlas
`U` over the integral substack `W`: its coarse image is the generic point of the coarse
open, the coarse map is a homeomorphism on points, and étale atlases over the generic
point have only generic points above it. Reducedness of `U`, hence of `Q`, comes from a
pointed étale common refinement with a reduced surjective atlas. This is the opening
geometry of the earlier tensor-product draft (commit dbdd2f13a573), reused verbatim. -/
@[blueprint "coarse_generic_pullback_opening"]
theorem coarseGenericPullback_opening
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
      ∀ (q : Q) (hqψ : ψ q = genericPoint V),
        IsOpenImmersion aQ ∧ AlgebraicGeometry.IsReduced Q ∧ IsMax q := by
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
  have hredQ : AlgebraicGeometry.IsReduced Q := isReduced_of_isOpenImmersion aQ

  -- Hence `q` is a generic point of `Q`, in particular maximal.
  have hgenQ : q ∈ genericPoints Q := by
    rw [TauCeti.mem_genericPoints_iff]
    intro y hy
    have h1 : aQ y = aQ q := by
      rw [TauCeti.mem_genericPoints_iff] at hgenU
      exact hgenU (aQ y) (hy.map aQ.continuous)
    exact haQopen.base_open.injective h1
  have hmaxq : IsMax q :=
    Stacks.AlgebraicGeometry.ComponentDegrees.isMax_of_mem_genericPoints q hgenQ
  exact ⟨haQopen, hredQ, hmaxq⟩

end HodgeAtoms.Stack
