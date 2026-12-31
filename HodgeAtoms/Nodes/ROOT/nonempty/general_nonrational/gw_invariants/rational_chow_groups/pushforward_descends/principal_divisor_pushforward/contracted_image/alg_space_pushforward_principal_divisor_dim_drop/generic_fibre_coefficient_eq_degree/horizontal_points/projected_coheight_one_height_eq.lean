module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor

public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.Topology.Sober

public import Mathlib.Topology.Sober

import HodgeAtoms.Nodes.«def».stack_layer.openImmersion_presheaf_cancel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_points.projected_coheight_one_catenary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_closure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_specializingMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.local_smallness_two_yoneda
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.points_maps_choose_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import TauCeti.AlgebraicGeometry.Morphisms.ResidueFieldFactorization
import TauCeti.Topology.KrullDimension.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

private theorem height_le_of_specializing_continuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hcont : Continuous f) (hspec : SpecializingMap f) (a : X) :
    @Order.height Y (specializationPreorder Y) (f a) ≤
      @Order.height X (specializationPreorder X) a := by
  let : Preorder X := specializationPreorder X
  let : Preorder Y := specializationPreorder Y
  refine Order.height_le fun p hp => ?_
  induction p using RelSeries.inductionOn' generalizing a with
  | singleton y => simp
  | snoc p y hy ih =>
    simp only [RelSeries.last_snoc] at hp
    have hlt : p.last < f a := hp ▸ hy
    obtain ⟨a', haa', ha'⟩ := hspec hlt.le
    have ha'a : a' < a :=
      lt_of_le_not_ge haa' fun hrev => hlt.not_ge (ha' ▸ hrev.map hcont)
    grw [RelSeries.snoc_length, Nat.cast_add, Nat.cast_one, ih a' ha'.symm]
    exact Order.height_add_one_le ha'a

private theorem strictMono_of_continuous_isOpenMap_injective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
    (hcont : Continuous f) (hopen : IsOpenMap f) (hinj : Function.Injective f) :
    @StrictMono X Y (specializationPreorder X) (specializationPreorder Y) f := by
  let : Preorder X := specializationPreorder X
  let : Preorder Y := specializationPreorder Y
  intro a b hab
  have hle : f a ≤ f b := hab.le.map hcont
  refine lt_of_le_not_ge hle fun hba => hab.not_ge ?_
  have hba_spec : a ⤳ b := by
    rw [specializes_iff_mem_closure, mem_closure_iff]
    intro V hV hbV
    have hopenV : IsOpen (f '' V) := hopen V hV
    have hmem : f b ∈ f '' V := ⟨b, hbV, rfl⟩
    have hcl : f b ∈ closure {f a} := specializes_iff_mem_closure.mp hba
    obtain ⟨z, hzV, hza⟩ := (mem_closure_iff.mp hcl) (f '' V) hopenV hmem
    obtain ⟨c, hcV, rfl⟩ := hzV
    exact ⟨c, hcV, hinj hza⟩
  exact specializes_iff_nhds.mp hba_spec

private theorem stackPointsMap_ofObj_eq {X Y : StackInGroupoids.{u}}
    (ψ : StackInGroupoids.Hom X Y) {T : Scheme.{u}}
    (y : X.toSchPseudofunctor.obj (.mk (op T))) (t : T) :
    stackPointsMap ψ (StackPoints.ofObj y t) =
      StackPoints.ofObj ((ψ.app ⟨op T⟩).toFunctor.obj y) t := by
  have e2 : stackPointsMap ψ (StackPoints.ofObj y t) =
      (Quot.mk _ (⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (ψ.app ⟨op (Spec (T.residueField t))⟩).toFunctor.obj
          ((X.toSchPseudofunctor.map (T.fromSpecResidueField t).op.toLoc).toFunctor.obj y)⟩ :
        StackFieldPoint Y.toSchPseudofunctor) : StackPoints Y) := by
    rw [StackPoints.ofObj_eq_quot_mk]
    exact stackPointsMap_mk ψ _ _ _
  refine e2.trans ?_
  rw [StackPoints.ofObj_eq_quot_mk]
  apply Quot.sound
  exact ⟨Spec (T.residueField t), ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    𝟙 _, 𝟙 _, ⟨(Y.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (ψ.naturality (T.fromSpecResidueField t).op.toLoc)).app y)⟩⟩

private theorem genericFibre_ofObj_injective {K : Type u} [Field K]
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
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
    (F : Scheme.{u}) (e : yoneda.obj F ≅ R.space) :
    Function.Injective (StackPoints.ofObj (X := νM₁.source.X)
      (R.objOf (e.hom.app (op F) (𝟙 F))).fst) := by
  classical
  let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
  let φ0 : Spec (B.residueField (genericPoint B)) ⟶ B :=
    B.fromSpecResidueField (genericPoint B)
  let ttr : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ0 ≫ jB)
  let fcomp : StackInGroupoids.Hom νM₁.source.X (StackOver.ofAlgSpace M₂).X :=
    Pseudofunctor.StrongTrans.vcomp iν.left gStack.left
  let ξR : R.space.obj (op F) := e.hom.app (op F) (𝟙 F)
  let O := R.objOf ξR
  intro a b hab
  have h1 := StackPoints.ofObj_eq_quot_mk O.fst a
  have h2 := StackPoints.ofObj_eq_quot_mk O.fst b
  have hxy' := h1.symm.trans (hab.trans h2)
  obtain ⟨L, hL, i, j, ⟨efst⟩⟩ := stackPoints_exact.mp hxy'
  let φa : L ⟶ F := i ≫ F.fromSpecResidueField a
  let φb : L ⟶ F := j ≫ F.fromSpecResidueField b
  have efst' : ((νM₁.source.X.toSchPseudofunctor.map φa.op.toLoc).toFunctor.obj O.fst) ≅
      ((νM₁.source.X.toSchPseudofunctor.map φb.op.toLoc).toFunctor.obj O.fst) :=
    (Cat.Hom.toNatIso (νM₁.source.X.toSchPseudofunctor.mapComp
        (F.fromSpecResidueField a).op.toLoc i.op.toLoc)).app O.fst ≪≫ efst ≪≫
      ((Cat.Hom.toNatIso (νM₁.source.X.toSchPseudofunctor.mapComp
        (F.fromSpecResidueField b).op.toLoc j.op.toLoc)).app O.fst).symm
  let Ca := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ φa.op).obj O
  let Cb := (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} _ _ φb.op).obj O
  let sndmap : F ⟶ Spec (B.residueField (genericPoint B)) := R.toBase.app (op F) ξR
  let α : L ⟶ Spec (B.residueField (genericPoint B)) := φa ≫ sndmap
  let β : L ⟶ Spec (B.residueField (genericPoint B)) := φb ≫ sndmap
  have hptCa : pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) Ca.snd = α := rfl
  have hptCb : pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) Cb.snd = β := rfl
  have hptM2 := hom_eq M₂.left.obj
    (Ca.iso.inv ≫ (fcomp.app ⟨op L⟩).toFunctor.map efst'.hom ≫ Cb.iso.hom)
  have hptB : ∀ s : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.obj
        ⟨op L⟩,
      pt M₂.left.obj ((ttr.app ⟨op L⟩).toFunctor.obj s) =
        (yoneda.map φ0 ≫ jB).app (op L)
          (pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) s) :=
    fun _ => rfl
  have hjBpt : jB.app (op L) (α ≫ φ0) = jB.app (op L) (β ≫ φ0) := by
    have e1 := hptB Ca.snd
    have e2 := hptB Cb.snd
    rw [hptCa] at e1
    rw [hptCb] at e2
    exact e1.symm.trans (hptM2.trans e2)
  have hmor : yoneda.map (α ≫ φ0) ≫ jB = yoneda.map (β ≫ φ0) ≫ jB := by
    apply yonedaEquiv.injective
    simp only [yonedaEquiv_apply, NatTrans.comp_app]
    simpa using hjBpt
  have hαφ : α ≫ φ0 = β ≫ φ0 := openImmersion_presheaf_cancel hjB_open hmor
  have : IsReduced L := by
    obtain ⟨Kc, hKc, ⟨eL⟩⟩ := hL
    let : Field Kc := hKc.toField
    exact isReduced_of_isOpenImmersion eL.hom
  have hfα : ∀ t : L, (α ≫ φ0) t = genericPoint B := by
    intro t
    show (α ≫ B.fromSpecResidueField (genericPoint B)) t = genericPoint B
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hαβ : α = β :=
    (Scheme.Hom.eq_toSpecResidueField (α ≫ φ0) hfα rfl).trans
      (Scheme.Hom.eq_toSpecResidueField (α ≫ φ0) hfα hαφ.symm).symm
  have hsnd_eq : Ca.snd = Cb.snd := by
    apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op L)).injective
    exact hptCa.trans (hαβ.trans hptCb.symm)
  have hesnd : Ca.snd ≅ Cb.snd := eqToIso hsnd_eq
  have : CategoryTheory.IsDiscrete
      ↑((StackOver.ofAlgSpace M₂).toOver.left.toSchPseudofunctor.obj ⟨op L⟩) :=
    TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ _
  have hCP : Ca ≅ Cb :=
    Limits.CategoricalPullback.mkIso efst' hesnd (by
      exact @Subsingleton.elim _ (CategoryTheory.IsDiscrete.subsingleton _ _) _ _)
  have hpt : R.pointOf Ca = R.pointOf Cb := (R.pointOf_eq_iff).2 ⟨hCP⟩
  have hra : R.pointOf Ca = R.space.map φa.op ξR :=
    (R.pointOf_restrict φa.op O).trans (congrArg (R.space.map φa.op) (R.pointOf_objOf ξR))
  have hrb : R.pointOf Cb = R.space.map φb.op ξR :=
    (R.pointOf_restrict φb.op O).trans (congrArg (R.space.map φb.op) (R.pointOf_objOf ξR))
  have hptL : R.space.map φa.op ξR = R.space.map φb.op ξR := hra.symm.trans (hpt.trans hrb)
  have hnat : ∀ ψ : L ⟶ F, R.space.map ψ.op ξR = e.hom.app (op L) ψ := by
    intro ψ
    show R.space.map ψ.op (e.hom.app (op F) (𝟙 F)) = e.hom.app (op L) ψ
    have h := e.hom.naturality_apply ψ.op (𝟙 F)
    simpa using h.symm
  have happeq : e.hom.app (op L) φa = e.hom.app (op L) φb := by
    rw [← hnat φa, ← hnat φb]
    exact hptL
  have hφ : φa = φb := by
    have h2 := congrArg (e.inv.app (op L)) happeq
    simpa using h2
  obtain ⟨ptL⟩ := (isSpecOfField_subsingleton hL).2
  have hpta : φa ptL = a := by
    show (i ≫ F.fromSpecResidueField a) ptL = a
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hptb : φb ptL = b := by
    show (j ≫ F.fromSpecResidueField b) ptL = b
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  rw [← hpta, ← hptb, hφ]

private theorem genericFibre_height_upper {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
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
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (x : {x : F // Order.coheight x = 1}) :
    @Order.height (StackPoints νM₁.source.X)
      (specializationPreorder (StackPoints νM₁.source.X))
      (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1) ≤
      (k.toNat : ℕ∞) := by
  classical
  let O := R.objOf (e.hom.app (op F) (𝟙 F))
  let pF : F → StackPoints νM₁.source.X := StackPoints.ofObj (X := νM₁.source.X) O.fst
  let ξ : StackPoints νM₁.source.X := pF x.1
  let : Preorder (StackPoints νM₁.source.X) := specializationPreorder (StackPoints νM₁.source.X)
  let : Preorder F := specializationPreorder F
  have hcat : Order.coheight ξ + Order.height ξ = ((k.toNat + 1 : ℕ) : ℕ∞) :=
    genericFibre_projectedCoheightOne_catenary k hk
      (StackOver.ofAlgSpace M₁) hM₁ MW₁ hMW₁_dim νM₁ ξ
  have hpF_inj : Function.Injective pF :=
    genericFibre_ofObj_injective M₁ M₂ B jB hjB_open MW₁ νM₁ gStack R F e
  have hpF_cont : Continuous pF := ofObj_continuous O.fst
  let η : StackPoints νM₁.source.X := pF (genericPoint F)
  have hx_ne : x.1 ≠ genericPoint F := by
    intro h
    have h0 : Order.coheight (genericPoint F) = 0 := by
      rw [Order.coheight_eq_zero]
      intro y _
      exact (genericPoint_spec F).specializes (Set.mem_univ y)
    have hx1 : Order.coheight x.1 = 1 := x.2
    rw [h, h0] at hx1
    exact zero_ne_one hx1
  have hη_ne_ξ : η ≠ ξ := fun h => hx_ne (hpF_inj h.symm)
  have hη_spec_ξ : η ⤳ ξ :=
    ((genericPoint_spec F).specializes (Set.mem_univ x.1)).map hpF_cont
  have hS : IsDeligneMumford νM₁.source.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack νM₁.source ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack νM₁.source :=
    ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
      νM₁.sourceWhole.isFiniteType⟩
  obtain ⟨U, a, haE, haS⟩ := νM₁.sourceWhole.etaleAtlas_exists
  let α : StackInGroupoids.Hom (schemeStack U) νM₁.source.X :=
    a.vcomp (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left
  have hαiff (Q : BaseHomProperty.{u}) :
      IsRepresentableWith Q α ↔ IsRepresentableWith Q a := by
    let : (νM₁.sourceWhole.W.objects :
        νM₁.source.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
      νM₁.sourceWhole.W.isClosedUnderMapObj
    exact IntegralSubstack.closedSubstackTop_repIff
      (f := a.vcomp (Pseudofunctor.ObjectProperty.ι νM₁.sourceWhole.W.objects))
      νM₁.sourceWhole.W.isClosedUnderMapObj νM₁.source_is_whole rfl Q
  have hαE : IsRepresentableWith (HoldsViaSome @Etale) α := (hαiff _).mpr haE
  have hαS : IsRepresentableWith (HoldsViaSome @Surjective) α := (hαiff _).mpr haS
  have hαSmooth : IsRepresentableWith (HoldsViaSome @Smooth) α := by
    refine ⟨hαE.1, hαE.2.1, fun T t => ?_⟩
    obtain ⟨R', π', hπ'⟩ := hαE.2.2 T t
    have hEt : Etale (yoneda.preimage (π'.a ≫ R'.toBase)) := hπ'
    exact ⟨R', π', inferInstance⟩
  obtain ⟨u, hu⟩ : ∃ u : U, StackPoints.ofScheme α u = ξ :=
    smoothAtlas_pointOfScheme_surjective νM₁.source.X
      { U := U, map := α, isSmooth := hαSmooth, isSurjective := hαS } ξ
  obtain ⟨v, hvu, hv⟩ := etaleChart_lift_generization νM₁.source hS α hαE u η
    (hu.symm ▸ hη_spec_ξ)
  have hvu_ne : u ≠ v := fun h => hη_ne_ξ (by rw [← hv, ← hu, h])
  let : Preorder U := specializationPreorder U
  have huv_lt : u < v :=
    lt_of_le_not_ge hvu fun huv => hvu_ne (Inseparable.eq (le_antisymm huv hvu))
  have hcoh_u : (1 : ℕ∞) ≤ Order.coheight u := by
    have hstep := Order.coheight_add_one_le huv_lt
    calc (1 : ℕ∞) = 0 + 1 := by simp
      _ ≤ Order.coheight v + 1 := by gcongr; exact bot_le
      _ ≤ Order.coheight u := hstep
  have hcoh_ξ : (1 : ℕ∞) ≤ Order.coheight ξ := by
    rw [← hu, ← etaleChart_coheight νM₁.source hS α hαE u]
    exact hcoh_u
  have hsum_le : 1 + Order.height ξ ≤ (k.toNat : ℕ∞) + 1 := by
    calc 1 + Order.height ξ ≤ Order.coheight ξ + Order.height ξ := by gcongr
      _ = ((k.toNat + 1 : ℕ) : ℕ∞) := hcat
      _ = (k.toNat : ℕ∞) + 1 := by push_cast; rfl
  rw [add_comm (k.toNat : ℕ∞) 1] at hsum_le
  exact (ENat.add_le_add_iff_left (by simp)).mp hsum_le

private theorem ofPresheafHom_openImmersion_points_injective {M : AlgSpace.{u}} {B : Scheme.{u}}
    {jB : yoneda.obj B ⟶ M.obj} (hjB_open : (@IsOpenImmersion).presheaf jB) :
    Function.Injective (StackPoints.ofScheme (X := HodgeAtoms.Stack.ofAlgSpace M)
      (show StackInGroupoids.Hom (schemeStack B) (HodgeAtoms.Stack.ofAlgSpace M) from
        HodgeAtoms.Stack.ofPresheafHom jB)) := by
  let jB_hom : StackInGroupoids.Hom (schemeStack B) (HodgeAtoms.Stack.ofAlgSpace M) :=
    HodgeAtoms.Stack.ofPresheafHom jB
  intro a b hab
  have hab' : StackPoints.ofScheme jB_hom a = StackPoints.ofScheme jB_hom b := hab
  rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj,
    StackPoints.ofObj_eq_quot_mk, StackPoints.ofObj_eq_quot_mk] at hab'
  obtain ⟨L, hL, i, j, ⟨eij⟩⟩ := stackPoints_exact.mp hab'
  let ψa : L ⟶ B := i ≫ B.fromSpecResidueField a
  let ψb : L ⟶ B := j ≫ B.fromSpecResidueField b
  have heij' : (((HodgeAtoms.Stack.ofAlgSpace M).toSchPseudofunctor.map ψa.op.toLoc).toFunctor.obj
        ((jB_hom.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩)) ≅
      (((HodgeAtoms.Stack.ofAlgSpace M).toSchPseudofunctor.map ψb.op.toLoc).toFunctor.obj
        ((jB_hom.app ⟨op B⟩).toFunctor.obj ⟨⟨𝟙 B⟩⟩)) :=
    (Cat.Hom.toNatIso ((HodgeAtoms.Stack.ofAlgSpace M).toSchPseudofunctor.mapComp
        (B.fromSpecResidueField a).op.toLoc i.op.toLoc)).app _ ≪≫ eij ≪≫
      ((Cat.Hom.toNatIso ((HodgeAtoms.Stack.ofAlgSpace M).toSchPseudofunctor.mapComp
        (B.fromSpecResidueField b).op.toLoc j.op.toLoc)).app _).symm
  have hpteq : jB.app (op L) ψa = jB.app (op L) ψb := by
    have h := hom_eq M.obj heij'.hom
    have hnatB : ∀ ψ : L ⟶ B,
        M.obj.map ψ.op (jB.app (op B) (𝟙 B)) = jB.app (op L) ψ := by
      intro ψ
      have hn := jB.naturality_apply ψ.op (𝟙 B)
      simpa using hn.symm
    exact (hnatB ψa).symm.trans (h.trans (hnatB ψb))
  have hmor : yoneda.map ψa ≫ jB = yoneda.map ψb ≫ jB := by
    apply yonedaEquiv.injective
    simp only [yonedaEquiv_apply, NatTrans.comp_app]
    simpa using hpteq
  have hψ := openImmersion_presheaf_cancel hjB_open hmor
  obtain ⟨ptL⟩ := (isSpecOfField_subsingleton hL).2
  have hpta : ψa ptL = a := by
    show (i ≫ B.fromSpecResidueField a) ptL = a
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  have hptb : ψb ptL = b := by
    show (j ≫ B.fromSpecResidueField b) ptL = b
    rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
  rw [← hpta, ← hptb, hψ]

private theorem stackPointsMap_continuous' {A C : StackInGroupoids.{u}}
    (ψ : StackInGroupoids.Hom A C) :
    @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology A)
      (dmFiniteTypeProperStacks.pointsTopology C) (stackPointsMap ψ) := by
  have hchoose : Classical.choose (stackPoints_map_continuous ψ) = stackPointsMap ψ := by
    funext y
    induction y using Quot.ind with
    | _ q =>
      rw [stackPointsMap_mk]
      exact (Classical.choose_spec (stackPoints_map_continuous ψ)).2 q
  have h := (Classical.choose_spec (stackPoints_map_continuous ψ)).1
  rwa [hchoose] at h

private theorem height_ge_of_specializing_genericPoint {K : Type u} [Field K]
    (k : ℤ)
    (S : StackOver (Spec (CommRingCat.of K)))
    (M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (fcomp : StackInGroupoids.Hom S.X (StackOver.ofAlgSpace M₂).X)
    (hf_spec : @SpecializingMap _ _ (dmFiniteTypeProperStacks.pointsTopology S.X)
      (dmFiniteTypeProperStacks.pointsTopology (StackOver.ofAlgSpace M₂).X)
      (stackPointsMap fcomp))
    (ξ : StackPoints S.X)
    (hfξ : stackPointsMap fcomp ξ =
      StackPoints.ofScheme (X := (StackOver.ofAlgSpace M₂).X)
        (show StackInGroupoids.Hom (schemeStack B) (StackOver.ofAlgSpace M₂).X from
          HodgeAtoms.Stack.ofPresheafHom jB)
        (genericPoint B)) :
    (k.toNat : ℕ∞) ≤
      @Order.height (StackPoints S.X) (specializationPreorder (StackPoints S.X)) ξ := by
  let : ∀ M : StackInGroupoids.{u},
      TopologicalSpace (dmFiniteTypeProperStacks.points M) :=
    dmFiniteTypeProperStacks.pointsTopology
  let : Preorder (StackPoints S.X) := specializationPreorder (StackPoints S.X)
  let : Preorder (StackPoints (StackOver.ofAlgSpace M₂).X) :=
    specializationPreorder (StackPoints (StackOver.ofAlgSpace M₂).X)
  let : Preorder B := specializationPreorder B
  let jB_hom : StackInGroupoids.Hom (schemeStack B) (StackOver.ofAlgSpace M₂).X :=
    HodgeAtoms.Stack.ofPresheafHom jB
  let jB_pts : B → StackPoints (StackOver.ofAlgSpace M₂).X := StackPoints.ofScheme jB_hom
  have hjB_cont : Continuous jB_pts := by
    rw [continuous_def]
    intro s hs
    exact (StackPoints.isOpen_iff_ofScheme.mp hs) B jB_hom
  have hjB_etale : MorphismProperty.presheaf @Etale jB :=
    MorphismProperty.relative_monotone (P := @IsOpenImmersion) (P' := @Etale)
      (fun _ _ _ hf => by have := hf; infer_instance) jB hjB_open
  have hjB_repE : IsRepresentableWith (HoldsViaSome @Etale) jB_hom :=
    HodgeAtoms.Stack.isRepresentableEtale_of_presheaf (W := M₂.left) jB hjB_etale
  have hjB_openMap : IsOpenMap jB_pts := etaleChart_isOpenMap jB_hom hjB_repE
  have hjB_inj : Function.Injective jB_pts :=
    ofPresheafHom_openImmersion_points_injective (M := M₂.left) hjB_open
  have hjB_strict : StrictMono jB_pts :=
    strictMono_of_continuous_isOpenMap_injective hjB_cont hjB_openMap hjB_inj
  have hB_height : Order.height (genericPoint B) = (k.toNat : ℕ∞) := by
    have h : (Order.height (genericPoint B) : WithBot ℕ∞) = topologicalKrullDim B :=
      IsGenericPoint.height_eq_topologicalKrullDim (genericPoint_spec B)
    rw [hB_dim] at h
    exact_mod_cast h
  have hf_cont : Continuous (stackPointsMap fcomp) := stackPointsMap_continuous' fcomp
  have h_eq_h :
      @Order.height (StackPoints (StackOver.ofAlgSpace M₂).X)
        (specializationPreorder (StackPoints (StackOver.ofAlgSpace M₂).X))
        (jB_pts (genericPoint B)) =
      @Order.height (StackPoints (StackOver.ofAlgSpace M₂).X)
        (specializationPreorder (StackPoints (StackOver.ofAlgSpace M₂).X))
        (stackPointsMap fcomp ξ) :=
    congrArg (@Order.height (StackPoints (StackOver.ofAlgSpace M₂).X)
      (specializationPreorder (StackPoints (StackOver.ofAlgSpace M₂).X))) hfξ.symm
  calc (k.toNat : ℕ∞) = Order.height (genericPoint B) := hB_height.symm
    _ ≤ @Order.height (StackPoints (StackOver.ofAlgSpace M₂).X)
          (specializationPreorder (StackPoints (StackOver.ofAlgSpace M₂).X))
          (jB_pts (genericPoint B)) :=
        Order.height_le_height_apply_of_strictMono jB_pts hjB_strict (genericPoint B)
    _ = @Order.height (StackPoints (StackOver.ofAlgSpace M₂).X)
          (specializationPreorder (StackPoints (StackOver.ofAlgSpace M₂).X))
          (stackPointsMap fcomp ξ) := h_eq_h
    _ ≤ @Order.height (StackPoints S.X)
          (specializationPreorder (StackPoints S.X)) ξ :=
        height_le_of_specializing_continuous hf_cont hf_spec ξ

private theorem genericFibre_image_genericPoint {K : Type u} [Field K]
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    [IsIntegral B]
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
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
    (F : Scheme.{u}) (e : yoneda.obj F ≅ R.space)
    (x : {x : F // Order.coheight x = 1}) :
    let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
      show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
        νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
    stackPointsMap (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left)
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1) =
      StackPoints.ofScheme (X := (StackOver.ofAlgSpace M₂).X)
        (show StackInGroupoids.Hom (schemeStack B) (StackOver.ofAlgSpace M₂).X from
          HodgeAtoms.Stack.ofPresheafHom jB)
        (genericPoint B) := by
  let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
  let φ0 : Spec (B.residueField (genericPoint B)) ⟶ B :=
    B.fromSpecResidueField (genericPoint B)
  let ttr : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ0 ≫ jB)
  let fcomp : StackInGroupoids.Hom νM₁.source.X (StackOver.ofAlgSpace M₂).X :=
    Pseudofunctor.StrongTrans.vcomp iν.left gStack.left
  let jB_hom : StackInGroupoids.Hom (schemeStack B) (StackOver.ofAlgSpace M₂).X :=
    HodgeAtoms.Stack.ofPresheafHom jB
  let ξR : R.space.obj (op F) := e.hom.app (op F) (𝟙 F)
  let O := R.objOf ξR
  let sF : F ⟶ Spec (B.residueField (genericPoint B)) := R.toBase.app (op F) ξR
  have hsnd : O.snd = (show ULift.{u + 1} (Discrete (F ⟶ Spec (B.residueField (genericPoint B))))
      from ⟨⟨sF⟩⟩) := by
    apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op F)).injective
    exact (R.toBase_app (op F) ξR).symm
  have h1 : stackPointsMap fcomp (StackPoints.ofObj O.fst x.1) =
      StackPoints.ofObj ((fcomp.app ⟨op F⟩).toFunctor.obj O.fst) x.1 :=
    stackPointsMap_ofObj_eq fcomp O.fst x.1
  have h2 : StackPoints.ofObj ((fcomp.app ⟨op F⟩).toFunctor.obj O.fst) x.1 =
      StackPoints.ofObj ((ttr.app ⟨op F⟩).toFunctor.obj O.snd) x.1 :=
    coarseGenericPoint_eq_of_iso _ _ O.iso x.1
  have h3 : StackPoints.ofObj ((ttr.app ⟨op F⟩).toFunctor.obj O.snd) x.1 =
      StackPoints.ofScheme ttr (sF x.1) := by
    rw [hsnd]
    exact StackPoints.ofObj_app_schemeMap ttr sF x.1
  have h4 : StackPoints.ofScheme ttr (sF x.1) =
      StackPoints.ofScheme jB_hom (φ0 (sF x.1)) := by
    have httr : (ttr : StackInGroupoids.Hom
        (schemeStack (Spec (B.residueField (genericPoint B)))) (StackOver.ofAlgSpace M₂).X) =
        (CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map φ0)).vcomp jB_hom :=
      ofPresheafHom_comp_algSpace
        (A := AlgSpace.ofScheme.obj (Spec (B.residueField (genericPoint B))))
        (B := AlgSpace.ofScheme.obj B) (C := M₂.left) (yoneda.map φ0) jB
    rw [httr]
    exact StackPoints.ofScheme_precomp jB_hom φ0 (sF x.1)
  have h5 : StackPoints.ofScheme jB_hom (φ0 (sF x.1)) =
      StackPoints.ofScheme jB_hom (genericPoint B) :=
    congrArg (StackPoints.ofScheme jB_hom) (Scheme.fromSpecResidueField_apply (genericPoint B) _)
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

private theorem genericFibre_height_lower {K : Type u} [Field K]
    (k : ℤ)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) (e : yoneda.obj F ≅ R.space)
    (x : {x : F // Order.coheight x = 1}) :
    (k.toNat : ℕ∞) ≤
      @Order.height (StackPoints νM₁.source.X)
        (specializationPreorder (StackPoints νM₁.source.X))
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1) := by
  let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
  let φ0 : Spec (B.residueField (genericPoint B)) ⟶ B :=
    B.fromSpecResidueField (genericPoint B)
  let ttr : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ0 ≫ jB)
  let fcomp : StackInGroupoids.Hom νM₁.source.X (StackOver.ofAlgSpace M₂).X :=
    Pseudofunctor.StrongTrans.vcomp iν.left gStack.left
  let jB_hom : StackInGroupoids.Hom (schemeStack B) (StackOver.ofAlgSpace M₂).X :=
    HodgeAtoms.Stack.ofPresheafHom jB
  let ξR : R.space.obj (op F) := e.hom.app (op F) (𝟙 F)
  let O := R.objOf ξR
  have hiν_proper : IsProperMorphismDMStacks
      ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
        νM₁.sourceWhole.isFiniteType⟩ hM₁ iν :=
    normalization_pushforward_proper (StackOver.ofAlgSpace M₁) MW₁ νM₁
  let : ∀ M : StackInGroupoids.{u},
      TopologicalSpace (dmFiniteTypeProperStacks.points M) :=
    dmFiniteTypeProperStacks.pointsTopology
  have hiν_spec : SpecializingMap (stackPointsMap iν.left) :=
    specializingMap_stackPointsMap_of_isProper
      ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
        νM₁.sourceWhole.isFiniteType⟩ hM₁ iν hiν_proper
  have hg_spec : SpecializingMap (stackPointsMap gStack.left) :=
    specializingMap_stackPointsMap_of_isProper hM₁ hM₂ gStack hg_proper
  have hf_eq_comp : stackPointsMap fcomp = stackPointsMap gStack.left ∘ stackPointsMap iν.left :=
    (stackPointsMap_comp_of_iso iν.left gStack.left fcomp
      (@Iso.refl (Pseudofunctor.StrongTrans νM₁.source.X.toSchPseudofunctor
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory fcomp)).symm
  have hf_spec : SpecializingMap (stackPointsMap fcomp) := by
    rw [hf_eq_comp]
    exact hiν_spec.comp hg_spec
  have hfξ := genericFibre_image_genericPoint M₁ M₂ B jB MW₁ νM₁ gStack R F e x
  exact height_ge_of_specializing_genericPoint k νM₁.source M₂ B jB hjB_open hB_dim
    fcomp hf_spec (StackPoints.ofObj (X := νM₁.source.X) O.fst x.1) hfξ

/-- The projection of a codimension-one point of the generic fibre has height `k`
in the normalization: its reduced closure is a horizontal divisor, dominating the
`k`-dimensional base `B` with zero-dimensional generic fibre. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.horizontal_points.projected_coheight_one.height_eq"]
theorem genericFibre_projectedCoheightOne_height_eq {K : Type u} [Field K]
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
    (hB_ne : Nonempty B) [IsIntegral B]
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
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase))) :
    ∀ x : {x : F // Order.coheight x = 1},
      @Order.height (StackPoints νM₁.source.X)
        (specializationPreorder (StackPoints νM₁.source.X))
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1) =
        (k.toNat : ℕ∞) := fun x =>
  le_antisymm
    (genericFibre_height_upper k hk M₁ M₂ hM₁ B jB hjB_open MW₁ hMW₁_dim νM₁ gStack R F e x)
    (genericFibre_height_lower k M₁ M₂ hM₁ hM₂ B jB hjB_open hB_dim MW₁ νM₁ gStack hg_proper R F e x)

end HodgeAtoms.Stack
