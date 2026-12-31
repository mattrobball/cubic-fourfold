module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_canonical_chart_arrow
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.inStack
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.schemeMap
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import Mathlib.CategoryTheory.Category.ULift
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.pullback_preservation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.covering_sieve_epimorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.conormalSheaf_isQuasicoherent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.dmChartMap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.space_rep_modification
import Hironaka.AnalyticSpace.KSpace
import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.RCLike.Basic
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.Data.FunLike.Fintype
import Mathlib.GroupTheory.Complement
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.PicardGroup
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Flat
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.RingTheory.Ideal.AssociatedGraded

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms


/-- The comparison of the two iterated pullbacks of a module around a commutative square. -/
def schemeModulePullbackSquare {A B C D : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ D) (c : A ⟶ C)
    (d : C ⟶ D) (w : a ≫ b = c ≫ d) (M : D.Modules) :
    (Scheme.Modules.pullback a).obj ((Scheme.Modules.pullback b).obj M) ⟶
      (Scheme.Modules.pullback c).obj ((Scheme.Modules.pullback d).obj M) :=
  (Scheme.Modules.pullbackCompIsoOfCommSq ⟨w⟩).hom.app M


/-- The section of the inverse image of the sheaf represented by an étale object `W` of `X`
given by a section pair: a map of étale objects from `V` to `W` over `i` with its 2-cell. -/
def dmSectionPairPoint {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    {W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (a : ((sectionPairFunctor i hX hF).obj W).obj.obj (op V)) :
    ((inducedEtaleRingedToposMorphism i hX hF).geometric.L.obj
      ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
        (yoneda.obj W))).obj.obj (op V) :=
  letI : HasWeakSheafify (etaleTopology F.toSchPseudofunctor) (Type (u + 1)) :=
    (instHasSheafifyType (J := etaleTopology F.toSchPseudofunctor)).isRightAdjoint
  letI : HasColimitsOfSize.{u + 1, u + 1}
      (Sheaf (etaleTopology F.toSchPseudofunctor) (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  letI : HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  letI : PreservesLimitsOfShape WalkingCospan (sectionPairFunctor i hX hF) :=
    sectionPairFunctor_preservesPullbacks i hX hF
  let h_sieve : ∀ (c : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S : Sieve c),
      S ∈ etaleTopology X.toSchPseudofunctor c →
        Epi (Sigma.desc fun (j : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { a : d ⟶ c // S.arrows a }) => (sectionPairFunctor i hX hF).map j.2.1) := by
    intro c S hS
    have := sectionPair_coveringSieve_epi i hX hF c S hS
    let reindex := Sigma.desc (fun (j : (S.arrows.uncurry : Type _)) =>
      Sigma.ι (fun (k : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { a : d ⟶ c // S.arrows a }) => (sectionPairFunctor i hX hF).obj k.1)
        ⟨j.1.1, ⟨j.1.2, j.2⟩⟩)
    apply epi_of_epi_fac (f := reindex) (h := Sigma.desc (fun (j : (S.arrows.uncurry : Type _)) =>
        (sectionPairFunctor i hX hF).map j.1.2))
    apply Sigma.hom_ext
    intro j
    simp [reindex]
  ((inverse_image_sheafified_representable (etaleTopology X.toSchPseudofunctor)
    (etaleTopology F.toSchPseudofunctor) (sectionPairFunctor i hX hF) h_sieve W).inv).hom.app
    (op V) a

section Charts

variable {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}

local notation "Chart" => RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)

/-- A chart of `i` is Cartesian when its source is the base change of `F` along its target, an
étale scheme chart `U ⟶ X`: the specified 2-cell makes a 2-Cartesian square. -/
def IsDmCartesianChart (c : Chart) : Prop :=
  IsTwoCartesianWithCell (F' := ofAlgSpace c.source.object.V)
    (X' := ofAlgSpace c.target.object.V) i c.target.object.v c.source.object.v
    (ofPresheafHom c.square.1.hom)
    c.square.2.symm


/-- Restriction of the chart square to an étale scheme over the source chart. -/
def dmChartRestrictedSquare (c : Chart) (T : c.site) :
    ((sectionPairFunctor i hX hF).obj c.target.object).obj.obj (op (c.inStack T)) :=
  ((sectionPairFunctor i hX hF).obj c.target.object).obj.map
    (sliceChartArrow hF c.source.object T.object).op c.square

/-- A global function on the scheme of a chart, as a section of the structure sheaf. -/
def dmChartFunction {Z : StackInGroupoids.{u}}
    (W : SchemeChartEtaleObjectData Z.toSchPseudofunctor) (b : Γ(W.U, ⊤)) :
    (structureSheafCommRing Z.toSchPseudofunctor).obj.obj (op W.object) :=
  (toSheafify _ (structurePresheaf Z.toSchPseudofunctor)).app (op W.object)
    (globalFunctionsMap W.chart.hom.hom ((representedGlobalSectionsEvaluation W.U).symm b))

/-- The map of chart schemes induced by a section pair from an étale scheme `T` over the source
chart of `c` to a scheme chart `W` of the target. -/
def dmChartPairMap {Y : StackInGroupoids.{u}} {j : StackInGroupoids.Hom F Y}
    {hY : IsDeligneMumford Y} (c : Chart) (T : c.site)
    (W : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
    (a : ((sectionPairFunctor j hY hF).obj W.object).obj.obj (op (c.inStack T))) :
    T.U ⟶ W.U :=
  relativeChartMap j hF hY ⟨c.inStack T, T.U, T.chart⟩ W a

set_option backward.isDefEq.respectTransparency false in
/-- An identification of the restriction of `C_{F/X}` to the étale site of a Cartesian chart
`i_U : U_F ⟶ U` with the étale realization of the conormal sheaf `I_U/I_U²` is the canonical one
when the class of a section `x` of `K`, pulled back from a section `s` of the ideal of `U_F` on an
étale scheme over `U`, goes to the class of `s`. -/
def IsDmConormalChartComparison (c : Chart) [IsClosedImmersion c.schemeMap]
    (e : (relativeChartRestriction c.source.object).obj (dmConormalModule i hX hF) ≅
      etaleModuleRealization c.source.object.V c.source.U c.source.chart.hom
        c.schemeMap.conormal.obj (conormalSheaf_isQuasicoherent c.schemeMap)) : Prop :=
  let I := c.schemeMap.ker.sheaf
  ∀ (T : c.site) (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
    (π : W.object ⟶ c.target.object)
    (a : ((sectionPairFunctor i hX hF).obj W.object).obj.obj (op (c.inStack T)))
    (_ : ((sectionPairFunctor i hX hF).map π).hom.app (op (c.inStack T)) a =
      dmChartRestrictedSquare c T)
    (w : dmChartPairMap c T W a ≫ dmEtaleChartMap π = dmChartMap c T ≫ c.schemeMap)
    (s : Γ((Scheme.Modules.pullback (dmEtaleChartMap π)).obj I, ⊤))
    (x : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op (c.inStack T))),
    let b : Γ(W.U, ⊤) :=
      ((Scheme.Modules.pullback (dmEtaleChartMap π)).map c.schemeMap.ker.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso (dmEtaleChartMap π)).hom).app ⊤ s
    dmConormalKernelInclusion i hX hF _ x =
        dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF a)
          (dmChartFunction W b) →
      e.hom.val.app (op T) (dmConormalClass i hX hF _ x) =
        ULift.up (((Scheme.Modules.pullback (dmChartMap c T)).map
          c.schemeMap.conormalObjIsoPullbackKer.inv).app ⊤
          ((schemeModulePullbackSquare _ _ _ _ w I).app ⊤
            (Scheme.Hom.pullbackSections (dmChartPairMap c T W a) _ ⊤ s)))


attribute [local instance] CategoryTheory.uliftCategory

private theorem ulift_discrete_eq_smps {α : Type u} (x : ULift.{u + 1} (Discrete α)) :
    x = ULift.up (Discrete.mk x.down.as) := by
  cases x with | up x => cases x with | mk x => rfl

private theorem isEtaleSpaceHom_of_iso {U : Scheme.{u}} {B : AlgSpace.{u}}
    (e : AlgSpace.ofScheme.obj U ≅ B) :
    IsEtaleSpaceHom e.hom := by
  have hrr : yoneda.relativelyRepresentable e.hom.hom :=
    fun S f => ⟨S, 𝟙 S, f ≫ e.inv.hom, IsPullback.of_vert_isIso ⟨by
      have h : e.inv.hom ≫ e.hom.hom = 𝟙 B.obj := congrArg (fun k => k.hom) e.inv_hom_id
      rw [Category.assoc, h, Category.comp_id, CategoryTheory.Functor.map_id, Category.id_comp]⟩⟩
  have hpb_iso : ∀ {S S' : Scheme.{u}} (g : yoneda.obj S ⟶ B.obj)
      (fst : yoneda.obj S' ⟶ (AlgSpace.ofScheme.obj U).obj) (snd : S' ⟶ S),
      IsPullback fst (yoneda.map snd) e.hom.hom g → IsIso snd := by
    intro S S' g fst snd hpb
    have hinv_e : e.inv.hom ≫ e.hom.hom = 𝟙 B.obj := congrArg (fun k => k.hom) e.inv_hom_id
    have hhom_e : e.hom.hom ≫ e.inv.hom = 𝟙 (AlgSpace.ofScheme.obj U).obj := congrArg (fun k => k.hom) e.hom_inv_id
    have hinv : IsIso (yoneda.map snd) :=
      ⟨⟨hpb.lift (g ≫ e.inv.hom) (𝟙 (yoneda.obj S)) (by rw [Category.assoc, hinv_e, Category.comp_id, Category.id_comp]),
        hpb.hom_ext
          (by rw [Category.assoc, hpb.lift_fst, Category.id_comp, ← hpb.w_assoc, hhom_e, Category.comp_id])
          (by rw [Category.assoc, hpb.lift_snd, Category.comp_id, Category.id_comp]),
        hpb.lift_snd _ _ _⟩⟩
    exact isIso_of_fully_faithful yoneda snd
  exact isEtaleSpaceHom_of_etaleAtlas e.hom
    ⟨⟨hrr, fun S S' g fst snd hpb => by have := hpb_iso g fst snd hpb; infer_instance⟩,
     ⟨hrr, fun S S' g fst snd hpb => by have := hpb_iso g fst snd hpb; infer_instance⟩⟩


private def ofPresheafHom_comp_iso_smps {P Q R : Scheme.{u}ᵒᵖ ⥤ Type u} (a : P ⟶ Q) (b : Q ⟶ R) :
    @Iso ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P) ⟶
          (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R))
      (Pseudofunctor.StrongTrans.homCategory)
      (ofPresheafHom (a ≫ b))
      (ofPresheafHom a ≫ ofPresheafHom b) :=
  Pseudofunctor.StrongTrans.isoMk
    (fun _ => Cat.Hom.isoMk (NatIso.ofComponents (fun _ => Iso.refl _) (fun {x y} f => by
      cases x with | up x => cases y with | up y =>
      cases x with | mk x => cases y with | mk y =>
      have h : x = y := Discrete.eq_of_hom f; subst h
      rfl)))
    (fun {_ _} _ => by
      apply Cat.Hom₂.ext; ext x
      cases x with | up x => cases x with | mk x =>
      exact Subsingleton.elim _ _)

private theorem isTwoCartesianWithCell_lift_isEquivalence_smps
    {A B C D : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom B D} {f : StackInGroupoids.Hom C D}
    {g : StackInGroupoids.Hom A B} {i' : StackInGroupoids.Hom A C}
    {cell : @Iso (A.toSchPseudofunctor ⟶ D.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp i) (i'.vcomp f)}
    (h : IsTwoCartesianWithCell i f g i' cell) (T : Scheme.{u}ᵒᵖ) :
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i f g i' cell).app ⟨T⟩).toFunctor.IsEquivalence := by
  have hextract : ∀ (P : SchPseudofunctor.{u})
      (k : P ⟶ B.toSchPseudofunctor) (l : P ⟶ C.toSchPseudofunctor)
      (cl : @Iso (P ⟶ D.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory (k ≫ i) (l ≫ f))
      (sq : TwoCartesianSquare i f)
      (ha : sq.apex = P) (hf : HEq sq.fst k) (hs : HEq sq.snd l) (hc : HEq sq.comm cl),
      ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i f k l cl).app ⟨T⟩).toFunctor.IsEquivalence := by
    intro P k l cl sq ha hf hs hc
    subst P
    cases eq_of_heq hf
    cases eq_of_heq hs
    cases eq_of_heq hc
    have hEq := sq.isEquivalence T
    have hi : Pseudofunctor.StrongTrans.isoApp sq.comm ⟨T⟩ =
        Iso.mk (sq.comm.hom.as.app ⟨T⟩) (sq.comm.inv.as.app ⟨T⟩)
          (congrArg (fun m => m.as.app ⟨T⟩) sq.comm.hom_inv_id)
          (congrArg (fun m => m.as.app ⟨T⟩) sq.comm.inv_hom_id) := by
      apply Iso.ext
      exact Pseudofunctor.StrongTrans.isoApp_hom _ _
    rw [hi] at hEq
    exact hEq
  obtain ⟨sq, ha, hf, hs, hc⟩ := h.exists_square
  exact hextract _ g i' cell sq ha hf hs hc

set_option backward.isDefEq.respectTransparency false in
/-- For a closed immersion `i : F ⟶ X` and an étale scheme chart `U ⟶ X`, the base change
`i_U : U_F ⟶ U` exists and is a closed immersion of schemes. -/
@[blueprint "dm_closed_immersion_chart"]
theorem isClosedImmersion_dmCartesianChart (hi : Stack.IsClosedImmersion i) :
    (∀ W : SchemeChartEtaleObjectData X.toSchPseudofunctor,
      ∃ c : Chart, c.target = W ∧ IsDmCartesianChart c) ∧
    ∀ c : Chart, IsDmCartesianChart c → IsClosedImmersion c.schemeMap := by
  have hexists : ∀ W : SchemeChartEtaleObjectData X.toSchPseudofunctor,
      ∃ c : Chart, c.target = W ∧ IsDmCartesianChart c ∧ IsClosedImmersion c.schemeMap := by
    intro W
    let w : StackInGroupoids.Hom (schemeStack W.U) X :=
      (ofPresheafHom W.chart.inv.hom).vcomp W.object.v
    have hWchart_et : IsEtaleSpaceHom W.chart.inv := isEtaleSpaceHom_of_iso W.chart.symm
    have hwEt : IsRepresentableWith (HoldsViaSome @Etale) w :=
      compositionRepresentableEtale _ W.object.v ((isEtaleSpaceHom_iff _).1 hWchart_et) W.object.isEtale
    obtain ⟨R, hR_ci⟩ := hi.2.2 W.U w
    let Z : Scheme.{u} := hR_ci.1.pullback (𝟙 (yoneda.obj W.U))
    let j : Z ⟶ W.U := hR_ci.1.snd (𝟙 (yoneda.obj W.U))
    let eZ_pb : IsPullback (hR_ci.1.fst (𝟙 (yoneda.obj W.U))) (yoneda.map j)
        R.toBase (𝟙 (yoneda.obj W.U)) := hR_ci.1.isPullback (𝟙 (yoneda.obj W.U))
    have hj_ci : IsClosedImmersion j := hR_ci.2 _ _ _ eZ_pb
    let eZ_inv : R.space ⟶ yoneda.obj Z := eZ_pb.lift (𝟙 R.space) R.toBase (by simp)
    let eZ : yoneda.obj Z ≅ R.space :=
      { hom := hR_ci.1.fst (𝟙 (yoneda.obj W.U))
        inv := eZ_inv
        hom_inv_id := eZ_pb.hom_ext
          (by rw [Category.assoc, eZ_pb.lift_fst, Category.comp_id, Category.id_comp])
          (by rw [Category.assoc, eZ_pb.lift_snd, eZ_pb.w, Category.comp_id, Category.id_comp])
        inv_hom_id := eZ_pb.lift_fst _ _ _ }
    have hj_map : yoneda.map j = eZ.hom ≫ R.toBase := by
      have hw := eZ_pb.w
      rw [Category.comp_id] at hw
      exact hw.symm
    let Rspace : AlgSpace.{u} := ⟨R.space, R.isAlgebraicSpace⟩
    let pr₁ : (ofAlgSpace Rspace).toSchPseudofunctor.StrongTrans F.toSchPseudofunctor :=
      R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i w)
    have hpr₁Et : IsRepresentableWith (HoldsViaSome @Etale) pr₁ :=
      SpaceRep.firstProjection_isRepresentableWith R F.isGroupoid hwEt
    let eZ_alg : AlgSpace.ofScheme.obj Z ≅ Rspace :=
      { hom := ObjectProperty.homMk eZ.hom
        inv := ObjectProperty.homMk eZ.inv
        hom_inv_id := ObjectProperty.hom_ext _ eZ.hom_inv_id
        inv_hom_id := ObjectProperty.hom_ext _ eZ.inv_hom_id }
    have heZ_et : IsEtaleSpaceHom eZ_alg.hom := isEtaleSpaceHom_of_iso eZ_alg
    let z : StackInGroupoids.Hom (schemeStack Z) F := (ofPresheafHom eZ.hom).vcomp pr₁
    have hzEt : IsRepresentableWith (HoldsViaSome @Etale) z :=
      compositionRepresentableEtale _ pr₁ ((isEtaleSpaceHom_iff _).1 heZ_et) hpr₁Et
    let srcObj : AlgebraicSpaceEtaleObject F.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj Z, z, hzEt⟩
    let src : SchemeChartEtaleObjectData F.toSchPseudofunctor := ⟨srcObj, Z, Iso.refl _⟩
    let φ : AlgSpace.ofScheme.obj Z ⟶ W.object.V := AlgSpace.ofScheme.map j ≫ W.chart.inv
    let η_Z := spaceRep_modification R eZ.hom j hj_map
    let a1 : (ofPresheafHom φ.hom : (schemeStack Z).toSchPseudofunctor ⟶
          (ofAlgSpace W.object.V).toSchPseudofunctor) ≅
        ofPresheafHom (yoneda.map j) ≫ ofPresheafHom W.chart.inv.hom :=
      ofPresheafHom_comp_iso_smps (yoneda.map j) W.chart.inv.hom
    let sqCell : @Iso ((schemeStack Z).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        ((ofPresheafHom φ.hom).vcomp W.object.v) (z.vcomp i) :=
      (a1 ▷ᵢ W.object.v) ≪≫ α_ (ofPresheafHom (yoneda.map j)) (ofPresheafHom W.chart.inv.hom) W.object.v ≪≫ η_Z
    let c₀ : Chart := ⟨src, W, ⟨φ, sqCell⟩⟩
    have hc₀_map : c₀.schemeMap = j := by
      apply yoneda.map_injective
      rw [RelativeDifferentialChart.schemeMap, relativeChartMap_yonedaMap]
      have hW : W.chart.inv.hom ≫ W.chart.hom.hom = 𝟙 _ := congrArg (fun f => f.hom) W.chart.inv_hom_id
      change 𝟙 _ ≫ (yoneda.map j ≫ W.chart.inv.hom) ≫ W.chart.hom.hom = yoneda.map j
      rw [Category.id_comp, Category.assoc, hW]; erw [Category.comp_id]
    have hc₀_cart : IsDmCartesianChart c₀ := by
      -- Build the TwoCartesianSquare i W.object.v for c₀
      have hEq : ∀ T : Scheme.{u}ᵒᵖ,
          ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
            (i.app ⟨T⟩).toFunctor (W.object.v.app ⟨T⟩).toFunctor
            ((ofAlgSpace src.object.V).toSchPseudofunctor.obj ⟨T⟩)).obj
            ({ fst := (z.app ⟨T⟩).toFunctor
               snd := ((ofPresheafHom φ.hom).app ⟨T⟩).toFunctor
               iso := Cat.Hom.toNatIso
                 (Pseudofunctor.StrongTrans.isoApp sqCell.symm ⟨T⟩) } :
              CategoricalPullback.CatCommSqOver (i.app ⟨T⟩).toFunctor (W.object.v.app ⟨T⟩).toFunctor
                ((ofAlgSpace src.object.V).toSchPseudofunctor.obj ⟨T⟩))).IsEquivalence := by
        intro T
        -- Compare directly with the equivalence eZ_fun ⋙ R.equiv T ⋙ pb_equiv
        have hReq : (R.equiv T).IsEquivalence := R.isEquivalence T
        let L := (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback
          (i.app ⟨T⟩).toFunctor (W.object.v.app ⟨T⟩).toFunctor
          ((ofAlgSpace src.object.V).toSchPseudofunctor.obj ⟨T⟩)).obj
          ({ fst := (z.app ⟨T⟩).toFunctor
             snd := ((ofPresheafHom φ.hom).app ⟨T⟩).toFunctor
             iso := Cat.Hom.toNatIso
               (Pseudofunctor.StrongTrans.isoApp sqCell.symm ⟨T⟩) } :
            CategoricalPullback.CatCommSqOver (i.app ⟨T⟩).toFunctor (W.object.v.app ⟨T⟩).toFunctor
              ((ofAlgSpace src.object.V).toSchPseudofunctor.obj ⟨T⟩))
        have hL_iso : ∀ h : T.unop ⟶ Z,
            (L.obj (ULift.up (Discrete.mk h))).iso.hom =
              (sqCell.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk h)) := fun h => by
          dsimp [L]
          exact congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk h)))
            (Pseudofunctor.StrongTrans.isoApp_hom sqCell.symm ⟨T⟩)
        have hq_snd_all : ∀ h : T.unop ⟶ Z,
            ((R.equiv T).obj (ULift.up (Discrete.mk (eZ.hom.app T h)))).snd =
              ULift.up (Discrete.mk (h ≫ j)) := fun h => by
          have h1 : pt (yoneda.obj W.U) ((R.equiv T).obj (ULift.up (Discrete.mk (eZ.hom.app T h)))).snd =
              (eZ.hom ≫ R.toBase).app T h := rfl
          have h2 : (eZ.hom ≫ R.toBase).app T h = h ≫ j := by rw [← hj_map]; rfl
          exact (ulift_discrete_eq_smps _).trans (congrArg (fun u => ULift.up (Discrete.mk u)) (h1.trans h2))
        have hsq_inv : ∀ h : T.unop ⟶ Z,
            (sqCell.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk h)) =
            ((R.equiv T).obj (ULift.up (Discrete.mk (eZ.hom.app T h)))).iso.hom ≫
            (w.app ⟨T⟩).toFunctor.map (eqToHom (hq_snd_all h)) := by
          intro h
          change ((((((spaceRep_modification R eZ.hom j hj_map).inv).as.app ⟨T⟩).toNatTrans.app
              (ULift.up (Discrete.mk h))) ≫ 𝟙 _) ≫
            (W.object.v.app ⟨T⟩).toFunctor.map (𝟙 _)) = _
          rw [spaceRep_modification_inv_app R eZ.hom j hj_map h (hq_snd_all h)]
          erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
        -- Show L is essentially surjective and fully faithful!
        have hFull : L.Full := ⟨fun {h₁ h₂} m => by
          cases h₁ with | up h₁ => cases h₂ with | up h₂ =>
          cases h₁ with | mk h₁ => cases h₂ with | mk h₂ =>
          have hsnd : W.chart.inv.hom.app T (h₁ ≫ j) = W.chart.inv.hom.app T (h₂ ≫ j) :=
            Discrete.eq_of_hom m.snd
          have hjj : h₁ ≫ j = h₂ ≫ j := by
            have := congrArg (W.chart.hom.hom.app T) hsnd
            have hinv : ∀ u : T.unop ⟶ W.U, W.chart.hom.hom.app T (W.chart.inv.hom.app T u) = u :=
              fun u => ConcreteCategory.congr_hom (CC := fun Z => Z)
                (congrArg (fun k => k.hom.app T) W.chart.inv_hom_id) u
            rwa [hinv, hinv] at this
          -- Lift m to a morphism in CategoricalPullback (i T) (w T) between (R.equiv T)(eZ h₁) and (R.equiv T)(eZ h₂)
          let mR : (R.equiv T).obj (ULift.up (Discrete.mk (eZ.hom.app T h₁))) ⟶
              (R.equiv T).obj (ULift.up (Discrete.mk (eZ.hom.app T h₂))) :=
            { fst := m.fst
              snd := eqToHom ((hq_snd_all h₁).trans (congrArg (fun u => ULift.up (Discrete.mk u)) hjj) |>.trans (hq_snd_all h₂).symm)
              w := by
                have hw := m.w
                rw [hL_iso h₁, hL_iso h₂, hsq_inv h₁, hsq_inv h₂] at hw
                have he_eq : (w.app ⟨T⟩).toFunctor.map (eqToHom (hq_snd_all h₁)) ≫ (W.object.v.app ⟨T⟩).toFunctor.map m.snd =
                    (w.app ⟨T⟩).toFunctor.map (eqToHom ((hq_snd_all h₁).trans (congrArg (fun u => ULift.up (Discrete.mk u)) hjj) |>.trans (hq_snd_all h₂).symm)) ≫
                    (w.app ⟨T⟩).toFunctor.map (eqToHom (hq_snd_all h₂)) := by
                  change (W.object.v.app ⟨T⟩).toFunctor.map _ ≫ (W.object.v.app ⟨T⟩).toFunctor.map _ =
                    (W.object.v.app ⟨T⟩).toFunctor.map _ ≫ (W.object.v.app ⟨T⟩).toFunctor.map _
                  rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
                  congr 1; exact Subsingleton.elim _ _
                rw [Category.assoc, he_eq, ← Category.assoc, ← Category.assoc] at hw
                exact (cancel_mono ((w.app ⟨T⟩).toFunctor.map (eqToHom (hq_snd_all h₂)))).mp hw }
          have heZ_eq : eZ.hom.app T h₁ = eZ.hom.app T h₂ :=
            Discrete.eq_of_hom ((R.equiv T).preimage mR)
          have hh_eq : h₁ = h₂ := by
            have := congrArg (eZ.inv.app T) heZ_eq
            have hinv : ∀ h : T.unop ⟶ Z, eZ.inv.app T (eZ.hom.app T h) = h :=
              fun h => ConcreteCategory.congr_hom (CC := fun Z => Z)
                (congrArg (fun η => η.app T) eZ.hom_inv_id) h
            rwa [hinv, hinv] at this
          subst hh_eq
          refine ⟨𝟙 _, ?_⟩
          apply Limits.CategoricalPullback.Hom.ext
          · have hpre : (R.equiv T).preimage mR = 𝟙 _ := rfl
            have hmap := congrArg (R.equiv T).map hpre
            rw [Functor.map_preimage, CategoryTheory.Functor.map_id] at hmap
            have hfst : m.fst = 𝟙 _ := congrArg Limits.CategoricalPullback.Hom.fst hmap
            rw [hfst, CategoryTheory.Functor.map_id]; rfl
          · exact Subsingleton.elim _ _⟩
        have hFaith : L.Faithful := ⟨fun {h₁ h₂} _ _ _ => Subsingleton.elim _ _⟩
        have hEssSurj : L.EssSurj := ⟨fun P => by
          let u : T.unop ⟶ W.U := W.chart.hom.hom.app T P.snd.down.as
          have hu_eq : W.chart.inv.hom.app T u = P.snd.down.as :=
            ConcreteCategory.congr_hom (CC := fun Z => Z)
              (congrArg (fun k => k.hom.app T) W.chart.hom_inv_id) P.snd.down.as
          let P_R : CategoricalPullback (i.app ⟨T⟩).toFunctor (w.app ⟨T⟩).toFunctor :=
            ⟨P.fst, ULift.up (Discrete.mk u),
              P.iso ≪≫ (W.object.v.app ⟨T⟩).toFunctor.mapIso
                (eqToIso ((ulift_discrete_eq_smps P.snd).trans
                  (congrArg (fun z => ULift.up (Discrete.mk z)) hu_eq.symm)))⟩
          let ξ := ((R.equiv T).objPreimage P_R).down.as
          let eξ := (R.equiv T).mapIso (eqToIso (ulift_discrete_eq_smps ((R.equiv T).objPreimage P_R)).symm) ≪≫
            (R.equiv T).objObjPreimageIso P_R
          let h : T.unop ⟶ Z := eZ.inv.app T ξ
          have hh_eZ : eZ.hom.app T h = ξ :=
            ConcreteCategory.congr_hom (CC := fun Z => Z)
              (congrArg (fun η => η.app T) eZ.inv_hom_id) ξ
          have hq_snd : ((R.equiv T).obj (ULift.up (Discrete.mk (eZ.hom.app T h)))).snd =
              ULift.up (Discrete.mk (h ≫ j)) := by
            have h1 : pt (yoneda.obj W.U) ((R.equiv T).obj (ULift.up (Discrete.mk (eZ.hom.app T h)))).snd =
                (eZ.hom ≫ R.toBase).app T h := rfl
            have h2 : (eZ.hom ≫ R.toBase).app T h = h ≫ j := by rw [← hj_map]; rfl
            exact (ulift_discrete_eq_smps _).trans (congrArg (fun u => ULift.up (Discrete.mk u)) (h1.trans h2))
          have hhj_u : h ≫ j = u := by
            have h1 : ULift.up (Discrete.mk (h ≫ j)) = ((R.equiv T).obj (ULift.up (Discrete.mk ξ))).snd := by
              rw [← hh_eZ]; exact hq_snd.symm
            have h2 : ((R.equiv T).obj (ULift.up (Discrete.mk ξ))).snd.down.as = u :=
              Discrete.eq_of_hom eξ.hom.snd
            exact (congrArg (fun z => z.down.as) h1).trans h2
          let eFst : (L.obj (ULift.up (Discrete.mk h))).fst ≅ P.fst :=
            eqToIso (congrArg (fun z => ((R.equiv T).obj (ULift.up (Discrete.mk z))).fst) hh_eZ) ≪≫
            { hom := eξ.hom.fst
              inv := eξ.inv.fst
              hom_inv_id := congrArg Limits.CategoricalPullback.Hom.fst eξ.hom_inv_id
              inv_hom_id := congrArg Limits.CategoricalPullback.Hom.fst eξ.inv_hom_id }
          let eSnd : (L.obj (ULift.up (Discrete.mk h))).snd ≅ P.snd :=
            eqToIso ((congrArg (fun z => ULift.up (Discrete.mk (W.chart.inv.hom.app T z))) hhj_u).trans
              ((congrArg (fun z => ULift.up (Discrete.mk z)) hu_eq).trans (ulift_discrete_eq_smps P.snd).symm))
          refine ⟨ULift.up (Discrete.mk h), ⟨Limits.CategoricalPullback.mkIso eFst eSnd ?_⟩⟩
          have hw := eξ.hom.w
          rw [hL_iso h, hsq_inv h]
          dsimp [eFst]
          have htr : (i.app ⟨T⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv T).obj (ULift.up (Discrete.mk z))).fst) hh_eZ)) ≫
              (i.app ⟨T⟩).toFunctor.map eξ.hom.fst ≫ P_R.iso.hom =
              ((R.equiv T).obj (ULift.up (Discrete.mk (eZ.hom.app T h)))).iso.hom ≫
                (w.app ⟨T⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv T).obj (ULift.up (Discrete.mk z))).snd) hh_eZ) ≫ eξ.hom.snd) := by
            rw [← CategoryTheory.Functor.map_comp_assoc]
            have hgen : ∀ {x y : R.space.obj T} (hxy : x = y),
                (i.app ⟨T⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv T).obj (ULift.up (Discrete.mk z))).fst) hxy)) ≫
                ((R.equiv T).obj (ULift.up (Discrete.mk y))).iso.hom =
                ((R.equiv T).obj (ULift.up (Discrete.mk x))).iso.hom ≫
                (w.app ⟨T⟩).toFunctor.map (eqToHom (congrArg (fun z => ((R.equiv T).obj (ULift.up (Discrete.mk z))).snd) hxy)) := by
              rintro x _ rfl; simp
            rw [CategoryTheory.Functor.map_comp, Category.assoc, hw, ← Category.assoc, hgen hh_eZ, Category.assoc,
              ← CategoryTheory.Functor.map_comp]
          have hstep := congrArg (fun k => k ≫ (W.object.v.app ⟨T⟩).toFunctor.map
            (eqToIso ((ulift_discrete_eq_smps P.snd).trans
              (congrArg (fun z => ULift.up (Discrete.mk z)) hu_eq.symm))).inv) htr
          simp only [P_R, Iso.trans_hom, Functor.mapIso_hom, Category.assoc] at hstep
          rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id] at hstep
          rw [CategoryTheory.Functor.map_comp, Category.assoc, hstep, Category.assoc]
          congr 1
          change (W.object.v.app ⟨T⟩).toFunctor.map _ ≫ (W.object.v.app ⟨T⟩).toFunctor.map _ =
            (W.object.v.app ⟨T⟩).toFunctor.map _ ≫ (W.object.v.app ⟨T⟩).toFunctor.map _
          rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp]
          congr 1; exact Subsingleton.elim _ _⟩
        have : L.Full := hFull
        have : L.Faithful := hFaith
        have : L.EssSurj := hEssSurj
        exact {}
      let sq : TwoCartesianSquare i W.object.v :=
        { isGroupoidValued_source := F.isGroupoid
          isGroupoidValued_target := X.isGroupoid
          isGroupoidValued_base := (ofAlgSpace W.object.V).isGroupoid
          apex := (ofAlgSpace src.object.V).toSchPseudofunctor
          fst := z
          snd := ofPresheafHom φ.hom
          comm := sqCell.symm
          isEquivalence := hEq }
      exact IsTwoCartesianWithCell.of_square sq rfl HEq.rfl HEq.rfl HEq.rfl
    exact ⟨c₀, rfl, hc₀_cart, hc₀_map ▸ hj_ci⟩
  refine ⟨fun W => ?_, fun c hc => ?_⟩
  · obtain ⟨c, rfl, hc, _⟩ := hexists W
    exact ⟨c, rfl, hc⟩
  · -- Part 2: compare c with c₀ over c.target to get an iso c.source.U ≅ c₀.source.U over c.target.U
    obtain ⟨c₀, hc₀_tgt, hc₀_cart, hc₀_ci⟩ := hexists c.target
    -- Transport c₀ along hc₀_tgt so both live over c.target
    let Lc := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i c.target.object.v c.source.object.v
      (ofPresheafHom c.square.1.hom) c.square.2.symm
    let Ec := fun T : Scheme.{u}ᵒᵖ => (Lc.app ⟨T⟩).toFunctor
    have hEc : ∀ T : Scheme.{u}ᵒᵖ, (Ec T).IsEquivalence :=
      isTwoCartesianWithCell_lift_isEquivalence_smps hc
    let Lc₀ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i c₀.target.object.v c₀.source.object.v
      (ofPresheafHom c₀.square.1.hom) c₀.square.2.symm
    let Ec₀ := fun T : Scheme.{u}ᵒᵖ => (Lc₀.app ⟨T⟩).toFunctor
    have hEc₀ : ∀ T : Scheme.{u}ᵒᵖ, (Ec₀ T).IsEquivalence :=
      isTwoCartesianWithCell_lift_isEquivalence_smps hc₀_cart
    -- Actually generalize c.target = c₀.target by cases hc₀_tgt!
    have hmain : ∀ (c₁ c₂ : Chart), c₁.target = c₂.target →
        IsDmCartesianChart c₁ → IsDmCartesianChart c₂ → IsClosedImmersion c₂.schemeMap →
        IsClosedImmersion c₁.schemeMap := by
      intro c₁ c₂ htgt hc₁ hc₂ hci₂
      rcases c₁ with ⟨src₁, tgt₁, sq₁⟩
      rcases c₂ with ⟨src₂, tgt₂, sq₂⟩
      dsimp only at htgt
      subst htgt
      let L₁ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i tgt₁.object.v src₁.object.v
        (ofPresheafHom sq₁.1.hom) sq₁.2.symm
      let E₁ := fun T : Scheme.{u}ᵒᵖ => (L₁.app ⟨T⟩).toFunctor
      have hE₁ : ∀ T : Scheme.{u}ᵒᵖ, (E₁ T).IsEquivalence :=
        isTwoCartesianWithCell_lift_isEquivalence_smps hc₁
      let L₂ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} i tgt₁.object.v src₂.object.v
        (ofPresheafHom sq₂.1.hom) sq₂.2.symm
      let E₂ := fun T : Scheme.{u}ᵒᵖ => (L₂.app ⟨T⟩).toFunctor
      have hE₂ : ∀ T : Scheme.{u}ᵒᵖ, (E₂ T).IsEquivalence :=
        isTwoCartesianWithCell_lift_isEquivalence_smps hc₂
      have hUniq₂ : ∀ (T : Scheme.{u}ᵒᵖ) {y₁ y₂ : src₂.object.V.obj.obj T}
          {P : CategoricalPullback (i.app ⟨T⟩).toFunctor (tgt₁.object.v.app ⟨T⟩).toFunctor},
          Nonempty ((E₂ T).obj (ULift.up (Discrete.mk y₁)) ≅ P) →
          Nonempty ((E₂ T).obj (ULift.up (Discrete.mk y₂)) ≅ P) → y₁ = y₂ := by
        intro T y₁ y₂ P ⟨e₁⟩ ⟨e₂⟩
        have := hE₂ T
        exact Discrete.eq_of_hom ((E₂ T).preimageIso (e₁ ≪≫ e₂.symm)).hom
      have hUniq₁ : ∀ (T : Scheme.{u}ᵒᵖ) {x₁ x₂ : src₁.object.V.obj.obj T}
          {P : CategoricalPullback (i.app ⟨T⟩).toFunctor (tgt₁.object.v.app ⟨T⟩).toFunctor},
          Nonempty ((E₁ T).obj (ULift.up (Discrete.mk x₁)) ≅ P) →
          Nonempty ((E₁ T).obj (ULift.up (Discrete.mk x₂)) ≅ P) → x₁ = x₂ := by
        intro T x₁ x₂ P ⟨e₁⟩ ⟨e₂⟩
        have := hE₁ T
        exact Discrete.eq_of_hom ((E₁ T).preimageIso (e₁ ≪≫ e₂.symm)).hom
      let fObj : ∀ (T : Scheme.{u}ᵒᵖ), src₁.object.V.obj.obj T → src₂.object.V.obj.obj T :=
        fun T x =>
          letI := hE₂ T
          ((E₂ T).objPreimage ((E₁ T).obj (ULift.up (Discrete.mk x)))).down.as
      let fIso : ∀ (T : Scheme.{u}ᵒᵖ) (x : src₁.object.V.obj.obj T),
          (E₂ T).obj (ULift.up (Discrete.mk (fObj T x))) ≅ (E₁ T).obj (ULift.up (Discrete.mk x)) :=
        fun T x =>
          letI := hE₂ T
          (E₂ T).mapIso (eqToIso (ulift_discrete_eq_smps ((E₂ T).objPreimage ((E₁ T).obj (ULift.up (Discrete.mk x))))).symm) ≪≫
            (E₂ T).objObjPreimageIso ((E₁ T).obj (ULift.up (Discrete.mk x)))
      let gObj : ∀ (T : Scheme.{u}ᵒᵖ), src₂.object.V.obj.obj T → src₁.object.V.obj.obj T :=
        fun T y =>
          letI := hE₁ T
          ((E₁ T).objPreimage ((E₂ T).obj (ULift.up (Discrete.mk y)))).down.as
      let gIso : ∀ (T : Scheme.{u}ᵒᵖ) (y : src₂.object.V.obj.obj T),
          (E₁ T).obj (ULift.up (Discrete.mk (gObj T y))) ≅ (E₂ T).obj (ULift.up (Discrete.mk y)) :=
        fun T y =>
          letI := hE₁ T
          (E₁ T).mapIso (eqToIso (ulift_discrete_eq_smps ((E₁ T).objPreimage ((E₂ T).obj (ULift.up (Discrete.mk y))))).symm) ≪≫
            (E₁ T).objObjPreimageIso ((E₂ T).obj (ULift.up (Discrete.mk y)))
      let mkNat : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (x : src₁.object.V.obj.obj T),
          (E₂ T').obj (ULift.up (Discrete.mk (src₂.object.V.obj.map u (fObj T x)))) ≅
            (E₁ T').obj (ULift.up (Discrete.mk (src₁.object.V.obj.map u x))) :=
        fun {T T'} u x =>
          let e₂ : (E₂ T').obj (ULift.up (Discrete.mk (src₂.object.V.obj.map u (fObj T x)))) ≅
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i tgt₁.object.v u).obj
                ((E₂ T).obj (ULift.up (Discrete.mk (fObj T x)))) :=
            { hom := (L₂.naturality ⟨u⟩).hom.toNatTrans.app (ULift.up (Discrete.mk (fObj T x)))
              inv := (L₂.naturality ⟨u⟩).inv.toNatTrans.app (ULift.up (Discrete.mk (fObj T x)))
              hom_inv_id := by
                have h := congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk (fObj T x))))
                  (L₂.naturality ⟨u⟩).hom_inv_id
                exact h
              inv_hom_id := by
                have h := congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk (fObj T x))))
                  (L₂.naturality ⟨u⟩).inv_hom_id
                exact h }
          let e₁ : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i tgt₁.object.v u).obj
                ((E₁ T).obj (ULift.up (Discrete.mk x))) ≅
              (E₁ T').obj (ULift.up (Discrete.mk (src₁.object.V.obj.map u x))) :=
            { hom := (L₁.naturality ⟨u⟩).inv.toNatTrans.app (ULift.up (Discrete.mk x))
              inv := (L₁.naturality ⟨u⟩).hom.toNatTrans.app (ULift.up (Discrete.mk x))
              hom_inv_id := by
                have h := congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk x)))
                  (L₁.naturality ⟨u⟩).inv_hom_id
                exact h
              inv_hom_id := by
                have h := congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk x)))
                  (L₁.naturality ⟨u⟩).hom_inv_id
                exact h }
          e₂ ≪≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i tgt₁.object.v u).mapIso (fIso T x) ≪≫ e₁
      let mkNatG : ∀ {T T' : Scheme.{u}ᵒᵖ} (u : T ⟶ T') (y : src₂.object.V.obj.obj T),
          (E₁ T').obj (ULift.up (Discrete.mk (src₁.object.V.obj.map u (gObj T y)))) ≅
            (E₂ T').obj (ULift.up (Discrete.mk (src₂.object.V.obj.map u y))) :=
        fun {T T'} u y =>
          let e₁ : (E₁ T').obj (ULift.up (Discrete.mk (src₁.object.V.obj.map u (gObj T y)))) ≅
              (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i tgt₁.object.v u).obj
                ((E₁ T).obj (ULift.up (Discrete.mk (gObj T y)))) :=
            { hom := (L₁.naturality ⟨u⟩).hom.toNatTrans.app (ULift.up (Discrete.mk (gObj T y)))
              inv := (L₁.naturality ⟨u⟩).inv.toNatTrans.app (ULift.up (Discrete.mk (gObj T y)))
              hom_inv_id := by
                have h := congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk (gObj T y))))
                  (L₁.naturality ⟨u⟩).hom_inv_id
                exact h
              inv_hom_id := by
                have h := congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk (gObj T y))))
                  (L₁.naturality ⟨u⟩).inv_hom_id
                exact h }
          let e₂ : (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i tgt₁.object.v u).obj
                ((E₂ T).obj (ULift.up (Discrete.mk y))) ≅
              (E₂ T').obj (ULift.up (Discrete.mk (src₂.object.V.obj.map u y))) :=
            { hom := (L₂.naturality ⟨u⟩).inv.toNatTrans.app (ULift.up (Discrete.mk y))
              inv := (L₂.naturality ⟨u⟩).hom.toNatTrans.app (ULift.up (Discrete.mk y))
              hom_inv_id := by
                have h := congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk y)))
                  (L₂.naturality ⟨u⟩).inv_hom_id
                exact h
              inv_hom_id := by
                have h := congrArg (fun η => η.toNatTrans.app (ULift.up (Discrete.mk y)))
                  (L₂.naturality ⟨u⟩).hom_inv_id
                exact h }
          e₁ ≪≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} i tgt₁.object.v u).mapIso (gIso T y) ≪≫ e₂
      let isoV : src₁.object.V ≅ src₂.object.V :=
        { hom := ObjectProperty.homMk
            { app := fun T => TypeCat.ofHom (fObj T)
              naturality := fun {T T'} u => by
                ext x
                exact (hUniq₂ T' ⟨mkNat u x⟩ ⟨fIso T' _⟩).symm }
          inv := ObjectProperty.homMk
            { app := fun T => TypeCat.ofHom (gObj T)
              naturality := fun {T T'} u => by
                ext y
                exact (hUniq₁ T' ⟨mkNatG u y⟩ ⟨gIso T' _⟩).symm }
          hom_inv_id := by
            apply ObjectProperty.hom_ext; apply NatTrans.ext; funext T; ext x
            exact hUniq₁ T ⟨gIso T (fObj T x) ≪≫ fIso T x⟩ ⟨Iso.refl _⟩
          inv_hom_id := by
            apply ObjectProperty.hom_ext; apply NatTrans.ext; funext T; ext y
            exact hUniq₂ T ⟨fIso T (gObj T y) ≪≫ gIso T y⟩ ⟨Iso.refl _⟩ }
      have hisoV_sq : isoV.hom ≫ sq₂.1 = sq₁.1 := by
        apply ObjectProperty.hom_ext; apply NatTrans.ext; funext T; ext x
        exact Discrete.eq_of_hom (fIso T x).hom.snd
      let eU : src₁.U ≅ src₂.U :=
        AlgSpace.ofScheme.preimageIso (src₁.chart.symm ≪≫ isoV ≪≫ src₂.chart)
      have heU_comm : eU.hom ≫ (RelativeDifferentialChart.mk src₂ tgt₁ sq₂).schemeMap =
          (RelativeDifferentialChart.mk src₁ tgt₁ sq₁).schemeMap := by
        apply yoneda.map_injective
        simp only [CategoryTheory.Functor.map_comp, RelativeDifferentialChart.schemeMap,
          relativeChartMap_yonedaMap]
        have heU_hom : yoneda.map eU.hom = src₁.chart.inv.hom ≫ isoV.hom.hom ≫ src₂.chart.hom.hom :=
          congrArg (fun f => f.hom) (AlgSpace.ofScheme.map_preimage (src₁.chart.inv ≫ isoV.hom ≫ src₂.chart.hom))
        have h1 : src₂.chart.hom.hom ≫ src₂.chart.inv.hom = 𝟙 _ :=
          congrArg (fun f => f.hom) src₂.chart.hom_inv_id
        have h2 : isoV.hom.hom ≫ sq₂.1.hom = sq₁.1.hom :=
          congrArg (fun f => f.hom) hisoV_sq
        rw [heU_hom]
        simp only [Category.assoc]
        rw [reassoc_of% h1, reassoc_of% h2]
      rw [← heU_comm]
      exact MorphismProperty.comp_mem _ _ _ inferInstance hci₂
    exact hmain c c₀ hc₀_tgt.symm hc hc₀_cart hc₀_ci

end Charts

end HodgeAtoms
