module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import Mathlib.AlgebraicGeometry.Artinian
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_integral_nbhd
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_open_restriction.scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.quasiCompact_dominant_hits_genericPoint
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Chart existence step for `chartRegularRep_substack_genericChart`: the dense open substack
`V` receives a map from an integral scheme `T` dominating the selected coarse affine open
`V_S`, compatibly with `q`. -/
private theorem exists_integral_dominant_chart_of_coarse {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W) :
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    letI : IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    letI : Nonempty AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
    let ASBase : AS.2.2.1 ⟶ B :=
      yoneda.preimage (AS.2.2.2.1 ≫ AS.1.hom.hom)
    let ASStack : StackOver B :=
      StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map ASBase))
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology N.source.X
    ∀ (V : StackOver B) (jV : StackOver.Hom V N.source)
      (_hjV : dmStackOpenImmersion N.source V jV)
      (fV : dmFiniteTypeProperStacks.points V.X → dmFiniteTypeProperStacks.points N.source.X)
      (_hfV : (letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.X) :=
          dmFiniteTypeProperStacks.pointsTopology V.X
        Continuous fV) ∧
        (∀ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) V.X) (s : U),
          fV (dmFiniteTypeProperStacks.pointOfScheme V.X U t s) =
            dmFiniteTypeProperStacks.pointOfScheme N.source.X U (t.vcomp jV.left) s) ∧
        DenseRange fV)
      (q : StackOver.Hom V ASStack)
      (tS : StackInGroupoids.Hom V.X N.sourceWhole.W.toStack),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left)
        jV.left) →
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp AS.2.1.left)
        (q.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom
            AS.2.2.2.1))) →
      ∃ (T : Scheme.{u}) (i : T ⟶ AS.2.2.1) (_hT : IsIntegral T)
        (_hiDom : IsDominant i)
        (tV : StackInGroupoids.Hom (schemeStack T) V.X),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (tV.vcomp q.left)
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map i))) := by
  classical
  intro AS ASBase ASStack V jV hjV fV hfV q tS h1 h2
  obtain ⟨Γ1⟩ := h1
  obtain ⟨Γ2⟩ := h2
  haveI : IsIntegral AS.2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.sourceWhole.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology N.sourceWhole.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology N.source.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.X) :=
    dmFiniteTypeProperStacks.pointsTopology V.X
  obtain ⟨Uover, pOver, hUaff, -, hpEt, hpSurj⟩ :=
    HodgeAtoms.Stack.exists_affine_etale_atlas V hjV.2.1 hjV.2.2.2.2.2.1
  have hjRep := hjV.2.2.2.2.2.2
  have hjEt : IsRepresentableWith (HoldsViaSome @Etale) jV.left := by
    refine ⟨hjRep.1, hjRep.2.1, fun T t => ?_⟩
    obtain ⟨R, U', e, hOpen⟩ := hjRep.2.2 T t
    refine ⟨R, ⟨⟨U', e.inv, TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso e.inv⟩, ?_⟩⟩
    haveI := hOpen
    show Etale (yoneda.preimage (e.inv ≫ R.toBase))
    infer_instance
  have hpSEt : IsRepresentableWith (HoldsViaSome @Etale) (pOver.left.vcomp jV.left) :=
    HodgeAtoms.Stack.compositionRepresentableEtale pOver.left jV.left hpEt hjEt
  obtain ⟨φ, modQ⟩ :=
    chartRegularRep_openRestriction_schemeMap (pOver.left.vcomp q.left)
  obtain ⟨Γq⟩ := modQ
  have hpSmooth : IsRepresentableWith (HoldsViaSome @Smooth) pOver.left := by
    refine ⟨hpEt.1, hpEt.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hpEt.2.2 T t
    exact ⟨R, π, inferInstance⟩
  have hpSurjPt : Function.Surjective (StackPoints.ofScheme pOver.left) :=
    HodgeAtoms.Stack.smoothAtlas_pointOfScheme_surjective V.X
      ⟨Uover.left, pOver.left, hpSmooth, hpSurj⟩
  have ofScheme_eq_of_mod : ∀ {X : StackInGroupoids.{u}} {U : Scheme.{u}}
      {α β : StackInGroupoids.Hom (schemeStack U) X}
      (Γ : Pseudofunctor.StrongTrans.Modification α β) (s : U),
      StackPoints.ofScheme α s = StackPoints.ofScheme β s := by
    intro X U α β Γ s
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
    apply Quot.sound
    exact ⟨Spec (U.residueField s), ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _,
      ⟨(X.toSchPseudofunctor.map (𝟙 (Spec (U.residueField s))).op.toLoc).toFunctor.mapIso
        ((X.toSchPseudofunctor.map (U.fromSpecResidueField s).op.toLoc).toFunctor.mapIso
          (asIso ((Γ.app ⟨op U⟩).toNatTrans.app
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))))⟩⟩
  have ofScheme_vcomp : ∀ {X Y : StackInGroupoids.{u}} {U : Scheme.{u}}
      (α : StackInGroupoids.Hom (schemeStack U) X) (β : StackInGroupoids.Hom X Y) (s : U),
      StackPoints.ofScheme (α.vcomp β) s =
        stackPointsMap β (StackPoints.ofScheme α s) := by
    intro X Y U α β s
    have h1 : StackPoints.ofScheme (α.vcomp β) s =
        (Quot.mk _ ⟨Spec (U.residueField s), ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (Y.toSchPseudofunctor.map (U.fromSpecResidueField s).op.toLoc).toFunctor.obj
            (((α.vcomp β).app ⟨op U⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))⟩ : StackPoints Y) :=
      StackPoints.ofObj_eq_quot_mk _ s
    have h2 : stackPointsMap β (StackPoints.ofScheme α s) =
        (Quot.mk _ ⟨Spec (U.residueField s), ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (β.app ⟨op (Spec (U.residueField s))⟩).toFunctor.obj
            ((X.toSchPseudofunctor.map (U.fromSpecResidueField s).op.toLoc).toFunctor.obj
              ((α.app ⟨op U⟩).toFunctor.obj
                (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))⟩ : StackPoints Y) :=
      stackPointsMap_mk β (Spec (U.residueField s)) _ _
    rw [h1, h2]
    refine Quot.sound ⟨Spec (U.residueField s),
      ⟨U.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact ((Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField s)))))).app _ ≪≫
      (Cat.Hom.toNatIso (β.naturality (U.fromSpecResidueField s).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId
        (.mk (op (Spec (U.residueField s)))))).symm.app _).symm
  let F : StackPoints N.sourceWhole.W.toStack → Points AS.1.left.obj :=
    Quot.lift (fun a => Points.mk ⟨a.S, a.isSpecOfField,
      pt AS.1.left.obj ((AS.2.1.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩) (by
      rintro a b ⟨L, hL, i, j, ⟨e⟩⟩
      refine Points.sound ⟨L, hL, i, j, ?_⟩
      have h1 : AS.1.left.obj.map i.op
            (pt AS.1.left.obj ((AS.2.1.left.app ⟨op a.S⟩).toFunctor.obj a.x)) =
          pt AS.1.left.obj
            (((HodgeAtoms.Stack.ofAlgSpace AS.1.left).toSchPseudofunctor.map
              i.op.toLoc).toFunctor.obj ((AS.2.1.left.app ⟨op a.S⟩).toFunctor.obj a.x)) :=
        (pt_map AS.1.left.obj i _).symm
      have h2 : AS.1.left.obj.map j.op
            (pt AS.1.left.obj ((AS.2.1.left.app ⟨op b.S⟩).toFunctor.obj b.x)) =
          pt AS.1.left.obj
            (((HodgeAtoms.Stack.ofAlgSpace AS.1.left).toSchPseudofunctor.map
              j.op.toLoc).toFunctor.obj ((AS.2.1.left.app ⟨op b.S⟩).toFunctor.obj b.x)) :=
        (pt_map AS.1.left.obj j _).symm
      rw [h1, h2]
      exact hom_eq AS.1.left.obj
        (((Cat.Hom.toNatIso (AS.2.1.left.naturality i.op.toLoc)).inv.app a.x) ≫
          (AS.2.1.left.app ⟨op L⟩).toFunctor.map e.hom ≫
          ((Cat.Hom.toNatIso (AS.2.1.left.naturality j.op.toLoc)).hom.app b.x)))
  have hFof : ∀ {U' : Scheme.{u}}
      (α' : StackInGroupoids.Hom (schemeStack U') N.sourceWhole.W.toStack) (y : U'),
      F (StackPoints.ofScheme α' y) =
        Points.map (homOfStrongTrans (α'.vcomp AS.2.1.left)) (schemePoint U' y) := by
    intro U' α' y
    have discSub : ∀ (P : SchemePresheaf.{u}) (S : Scheme.{u})
        (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨op S⟩)
        (f g : x ⟶ y), f = g := by
      intro P S x y f g
      cases f; cases g; congr
    let c := U'.fromSpecResidueField y
    simp only [schemePoint_eq, Points.map_mk]
    show Points.mk _ = Points.mk _
    congr 1
    refine congrArg (FieldPoint.mk (Spec (U'.residueField y)) _) ?_
    let idObj : (schemeStack U').toSchPseudofunctor.obj ⟨op U'⟩ :=
      ULift.up (Discrete.mk (𝟙 U'))
    let cObj : (schemeStack U').toSchPseudofunctor.obj ⟨op (Spec (U'.residueField y))⟩ :=
      ULift.up (Discrete.mk c)
    have hcomp_id : ((schemeStack U').toSchPseudofunctor.map c.op.toLoc).toFunctor.obj
        idObj ≅ cObj :=
      ⟨homOfEq (yoneda.obj U') (Category.comp_id c),
       homOfEq (yoneda.obj U') (Category.comp_id c).symm,
       discSub _ _ _ _ _ _, discSub _ _ _ _ _ _⟩
    have hnat := (Cat.Hom.toNatIso (α'.naturality c.op.toLoc)).inv.app idObj
    exact hom_eq AS.1.left.obj ((AS.2.1.left.app ⟨op (Spec (U'.residueField y))⟩).toFunctor.map
      (hnat ≫ (α'.app ⟨op (Spec (U'.residueField y))⟩).toFunctor.map hcomp_id.hom))
  have hFcont : @Continuous _ _ (StackPoints.instTopologicalSpace N.sourceWhole.W.toStack)
      (Points.instTopologicalSpace AS.1.left.obj) F := by
    refine continuous_iSup_dom.2 fun U' => continuous_iSup_dom.2 fun p' => ?_
    rw [continuous_coinduced_dom]
    have hfun : F ∘ StackPoints.ofScheme p' =
        fun y : U' => Points.map (homOfStrongTrans (p'.vcomp AS.2.1.left)) (schemePoint U' y) :=
      funext (hFof p')
    rw [hfun]
    exact continuous_iSup_rng (i := U')
      (continuous_iSup_rng (i := homOfStrongTrans (p'.vcomp AS.2.1.left))
        continuous_coinduced_rng)
  have hFsurj : Function.Surjective F := by
    intro z
    induction z using Points.ind with
    | mk a =>
      rcases a with ⟨S, ⟨R, hR, ⟨e⟩⟩, m⟩
      let : Field R := hR.toField
      let K := AlgebraicClosure R
      let i : Spec (.of K) ⟶ S := Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ e.inv
      let m' : AS.1.left.obj.obj (op (Spec (.of K))) := AS.1.left.obj.map i.op m
      obtain ⟨x, hq⟩ := (AS.2.2.2.2.2.2.2.1).2.exists_obj K m'
      let w : StackPoints N.sourceWhole.W.toStack :=
        Quot.mk _ ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, x⟩
      refine ⟨w, ?_⟩
      have hpm : pt AS.1.left.obj ((AS.2.1.left.app ⟨op (Spec (.of K))⟩).toFunctor.obj x) =
          m' := hq
      show Points.mk _ = Points.mk _
      refine Points.sound ⟨Spec (.of K), ⟨.of K, Field.toIsField K, ⟨Iso.refl _⟩⟩, 𝟙 _, i, ?_⟩
      simp [m', hpm]
  have hincl : ∃ e : StackPoints N.sourceWhole.W.toStack ≃ₜ StackPoints N.source.X,
      ∀ z, e z = stackPointsMap (ClosedSubstack.inclusionOver N.source
        N.sourceWhole.W).left z := by
    have hsurj : Function.Surjective N.sourceWhole.W.pointsMap := by
      intro s
      induction s using Quot.ind with
      | _ a =>
        obtain ⟨S, hS, z⟩ := a
        refine ⟨Quot.mk _ ⟨S, hS, ⟨z, by rw [N.source_is_whole]; trivial⟩⟩, ?_⟩
        rfl
    refine ⟨N.sourceWhole.W.pointsMap_embedding.toHomeomorphOfSurjective hsurj, fun z => ?_⟩
    induction z using Quot.ind with
    | _ a =>
      obtain ⟨S, hS, x⟩ := a
      show N.sourceWhole.W.pointsMap (Quot.mk _ ⟨S, hS, x⟩) =
        stackPointsMap _ (Quot.mk _ ⟨S, hS, x⟩)
      have h2 : stackPointsMap (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left
          (Quot.mk _ ⟨S, hS, x⟩) =
          (Quot.mk _ ⟨S, hS, x.obj⟩ : StackPoints N.source.X) :=
        stackPointsMap_mk _ S hS x
      exact h2.symm
  obtain ⟨e, he⟩ := hincl
  have hschemeSurj : ∀ {U : Scheme.{u}}, Function.Surjective (schemePoint U) := by
    intro U z
    induction z using Points.ind with
    | mk fp =>
      rcases fp with ⟨T, ⟨R, hR, ⟨eT⟩⟩, t⟩
      let t' : T ⟶ U := t
      let : Field R := hR.toField
      have : Nonempty (Spec (CommRingCat.of R)) := inferInstance
      obtain ⟨x0'⟩ := ‹Nonempty (Spec (CommRingCat.of R))›
      let x0 : T := eT.inv x0'
      refine ⟨t' x0, ?_⟩
      rw [schemePoint_eq]
      refine Points.sound ⟨Spec (T.residueField x0),
        ⟨T.residueField x0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        Spec.map (t'.residueFieldMap x0), T.fromSpecResidueField x0, ?_⟩
      change Spec.map (t'.residueFieldMap x0) ≫ U.fromSpecResidueField (t' x0) =
        T.fromSpecResidueField x0 ≫ t'
      exact t'.SpecMap_residueFieldMap_fromSpecResidueField x0
  have hschemeInj : Function.Injective (schemePoint AS.2.2.1) := by
    intro a b hab
    simp only [schemePoint_eq] at hab
    obtain ⟨L, hL, i, jL, heq⟩ := points_mk_eq_iff.mp hab
    have heq2 : i ≫ AS.2.2.1.fromSpecResidueField a =
        jL ≫ AS.2.2.1.fromSpecResidueField b := heq
    obtain ⟨l⟩ := (isSpecOfField_subsingleton hL).2
    have hpt := congrArg (fun f : L ⟶ AS.2.2.1 => f l) heq2
    simp only [Scheme.Hom.comp_apply] at hpt
    haveI := (isSpecOfField_subsingleton (S := Spec (AS.2.2.1.residueField a))
      ⟨AS.2.2.1.residueField a, Field.toIsField _, ⟨Iso.refl _⟩⟩).1
    haveI := (isSpecOfField_subsingleton (S := Spec (AS.2.2.1.residueField b))
      ⟨AS.2.2.1.residueField b, Field.toIsField _, ⟨Iso.refl _⟩⟩).1
    have hi1 : i l = IsLocalRing.closedPoint _ := Subsingleton.elim _ _
    have hj1 : jL l = IsLocalRing.closedPoint _ := Subsingleton.elim _ _
    calc a = AS.2.2.1.fromSpecResidueField a (i l) := by
            rw [hi1]; exact (Scheme.fromSpecResidueField_apply a _).symm
      _ = AS.2.2.1.fromSpecResidueField b (jL l) :=
            congrArg (fun f : L ⟶ AS.2.2.1 => f l) heq2
      _ = b := by rw [hj1]; exact Scheme.fromSpecResidueField_apply b _
  have hjPresheaf : (@IsOpenImmersion).presheaf AS.2.2.2.1 :=
    (AS.2.2.2.2.2.2.2.2).2.1
  have hjMono : ∀ {T : Scheme.{u}} {x y : T ⟶ AS.2.2.1},
      AS.2.2.2.1.app (op T) x = AS.2.2.2.1.app (op T) y → x = y := by
    intro T x y hxy
    have hg : yoneda.map x ≫ AS.2.2.2.1 = yoneda.map y ≫ AS.2.2.2.1 := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      exact hxy
    have hnatx : yoneda.map x ≫ AS.2.2.2.1 =
        yoneda.map (𝟙 T) ≫ (yoneda.map x ≫ AS.2.2.2.1) := by simp
    have hnaty : yoneda.map y ≫ AS.2.2.2.1 =
        yoneda.map (𝟙 T) ≫ (yoneda.map x ≫ AS.2.2.2.1) := by simp [hg]
    have hopen : IsOpenImmersion (hjPresheaf.rep.snd (yoneda.map x ≫ AS.2.2.2.1)) :=
      hjPresheaf.property_snd _
    haveI := hopen
    let ℓx : T ⟶ hjPresheaf.rep.pullback (yoneda.map x ≫ AS.2.2.2.1) :=
      hjPresheaf.rep.lift' x (𝟙 T) hnatx
    let ℓy : T ⟶ hjPresheaf.rep.pullback (yoneda.map x ≫ AS.2.2.2.1) :=
      hjPresheaf.rep.lift' y (𝟙 T) hnaty
    have hfstx : ℓx ≫ hjPresheaf.rep.fst' (yoneda.map x ≫ AS.2.2.2.1) = x :=
      hjPresheaf.rep.lift'_fst x (𝟙 T) hnatx
    have hfsty : ℓy ≫ hjPresheaf.rep.fst' (yoneda.map x ≫ AS.2.2.2.1) = y :=
      hjPresheaf.rep.lift'_fst y (𝟙 T) hnaty
    have hsndx : ℓx ≫ hjPresheaf.rep.snd (yoneda.map x ≫ AS.2.2.2.1) = 𝟙 T :=
      hjPresheaf.rep.lift'_snd x (𝟙 T) hnatx
    have hsndy : ℓy ≫ hjPresheaf.rep.snd (yoneda.map x ≫ AS.2.2.2.1) = 𝟙 T :=
      hjPresheaf.rep.lift'_snd y (𝟙 T) hnaty
    have hℓ : ℓx = ℓy := by
      apply (cancel_mono (hjPresheaf.rep.snd (yoneda.map x ≫ AS.2.2.2.1))).mp
      rw [hsndx, hsndy]
    calc x = ℓx ≫ hjPresheaf.rep.fst' (yoneda.map x ≫ AS.2.2.2.1) := hfstx.symm
      _ = ℓy ≫ hjPresheaf.rep.fst' (yoneda.map x ≫ AS.2.2.2.1) := by rw [hℓ]
      _ = y := hfsty
  have hjInj : Function.Injective (Points.map AS.2.2.2.1) := by
    intro x y hxy
    obtain ⟨a, rfl⟩ := hschemeSurj x
    obtain ⟨b, rfl⟩ := hschemeSurj y
    simp only [schemePoint_eq, Points.map_mk] at hxy ⊢
    obtain ⟨L, hL, i, jL, heq⟩ := points_mk_eq_iff.mp hxy
    rw [← AS.2.2.2.1.naturality_apply, ← AS.2.2.2.1.naturality_apply] at heq
    have heq2 : i ≫ AS.2.2.1.fromSpecResidueField a =
        jL ≫ AS.2.2.1.fromSpecResidueField b := hjMono heq
    exact Points.sound ⟨L, hL, i, jL, heq2⟩
  have hψeq : homOfStrongTrans ((pOver.left.vcomp tS).vcomp AS.2.1.left) =
      yoneda.map φ ≫ AS.2.2.2.1 := by
    have ΓΞ : Pseudofunctor.StrongTrans.Modification
        ((pOver.left.vcomp tS).vcomp AS.2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ AS.2.2.2.1)) :=
      ((Pseudofunctor.StrongTrans.associator pOver.left tS AS.2.1.left).hom.as).vcomp
        ((Pseudofunctor.StrongTrans.whiskerLeft pOver.left ⟨Γ2⟩).as.vcomp
          ((Pseudofunctor.StrongTrans.associator pOver.left q.left
            (HodgeAtoms.Stack.ofPresheafHom AS.2.2.2.1)).inv.as.vcomp
            ((Pseudofunctor.StrongTrans.whiskerRight ⟨Γq⟩
              (HodgeAtoms.Stack.ofPresheafHom AS.2.2.2.1)).as.vcomp
              (Pseudofunctor.ofPresheafMapComp (yoneda.map φ) AS.2.2.2.1).inv.as)))
    exact Pseudofunctor.eq_of_ofPresheafMap_modification
      ((mapNatTransHomOfStrongTransIso ((pOver.left.vcomp tS).vcomp AS.2.1.left)).hom.as.vcomp ΓΞ)
  have hφdom : IsDominant φ := by
    refine ⟨dense_iff_inter_open.mpr ?_⟩
    intro O hOopen hOne
    let O' : AS.2.2.1.Opens := ⟨O, hOopen⟩
    have h1comp : (@IsOpenImmersion).presheaf (yoneda.map O'.ι) :=
      MorphismProperty.relative_map inferInstance
    have hcomp : (@IsOpenImmersion).presheaf (yoneda.map O'.ι ≫ AS.2.2.2.1) :=
      MorphismProperty.comp_mem _ _ _ h1comp hjPresheaf
    have hOjOpen : IsOpen (Set.range (Points.map (yoneda.map O'.ι ≫ AS.2.2.2.1))) :=
      HodgeAtoms.Stack.presheafOpen_range_isOpen _ hcomp
    have hOjNonempty : (Set.range (Points.map (yoneda.map O'.ι ≫ AS.2.2.2.1))).Nonempty := by
      obtain ⟨x, hx⟩ := hOne
      exact ⟨Points.map (yoneda.map O'.ι ≫ AS.2.2.2.1) (schemePoint O'.toScheme ⟨x, hx⟩),
        ⟨_, rfl⟩⟩
    have hWopen : IsOpen (F ⁻¹' Set.range (Points.map (yoneda.map O'.ι ≫ AS.2.2.2.1))) :=
      hFcont.isOpen_preimage _ hOjOpen
    have hWnonempty : (F ⁻¹' Set.range (Points.map (yoneda.map O'.ι ≫ AS.2.2.2.1))).Nonempty := by
      obtain ⟨m, hm⟩ := hOjNonempty
      obtain ⟨w, hw⟩ := hFsurj m
      exact ⟨w, by rw [Set.mem_preimage, hw]; exact hm⟩
    have hOSopen : IsOpen (e '' (F ⁻¹' Set.range (Points.map (yoneda.map O'.ι ≫ AS.2.2.2.1)))) :=
      e.isOpen_image.mpr hWopen
    have hOSnonempty :
        (e '' (F ⁻¹' Set.range (Points.map (yoneda.map O'.ι ≫ AS.2.2.2.1)))).Nonempty :=
      hWnonempty.image e
    obtain ⟨s, hsO⟩ :=
      hfV.2.2.inter_open_nonempty _ hOSopen hOSnonempty
    obtain ⟨v, hv_eq⟩ := hsO.2
    subst hv_eq
    obtain ⟨u, hu⟩ := hpSurjPt v
    have hinclw : e (StackPoints.ofScheme (pOver.left.vcomp tS) u) = fV v := by
      have step1 : StackPoints.ofScheme
            ((pOver.left.vcomp tS).vcomp
              (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left) u =
          StackPoints.ofScheme
            (pOver.left.vcomp (tS.vcomp
              (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left)) u :=
        ofScheme_eq_of_mod ((Pseudofunctor.StrongTrans.associator pOver.left tS
          (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left).hom.as) u
      have step2 : StackPoints.ofScheme
            (pOver.left.vcomp (tS.vcomp
              (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left)) u =
          StackPoints.ofScheme (pOver.left.vcomp jV.left) u :=
        ofScheme_eq_of_mod (Pseudofunctor.StrongTrans.whiskerLeft pOver.left ⟨Γ1⟩).as u
      have h1 : e (StackPoints.ofScheme (pOver.left.vcomp tS) u) =
          StackPoints.ofScheme (pOver.left.vcomp jV.left) u :=
        (he _).trans ((ofScheme_vcomp (pOver.left.vcomp tS) _ u).symm.trans (step1.trans step2))
      exact h1.trans ((hfV.2.1 Uover.left pOver.left u).symm.trans (congrArg fV hu))
    have hw' : F (StackPoints.ofScheme (pOver.left.vcomp tS) u) ∈
        Set.range (Points.map (yoneda.map O'.ι ≫ AS.2.2.2.1)) := by
      obtain ⟨w₀, hw₀, hww₀⟩ := hsO.1
      have hweq : StackPoints.ofScheme (pOver.left.vcomp tS) u = w₀ :=
        e.injective (hinclw.trans hww₀.symm)
      rw [hweq]
      exact hw₀
    have hFw' : F (StackPoints.ofScheme (pOver.left.vcomp tS) u) =
        Points.map AS.2.2.2.1 (schemePoint AS.2.2.1 (φ u)) :=
      (hFof (pOver.left.vcomp tS) u).trans
        ((congrArg (fun ψ => Points.map ψ (schemePoint Uover.left u)) hψeq).trans
          (by rw [pointsMap_comp, schemePoint_map]))
    obtain ⟨z, hz⟩ := hw'
    obtain ⟨o₀, rfl⟩ := hschemeSurj z
    rw [pointsMap_comp, schemePoint_map, hFw'] at hz
    have hEq : O'.ι o₀ = φ u := hschemeInj (hjInj hz)
    refine ⟨φ u, ?_, ⟨u, rfl⟩⟩
    rw [← hEq]
    exact o₀.2
  haveI : IsAffine Uover.left := hUaff
  haveI : IsAffine AS.2.2.1 := (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).1
  haveI : QuasiCompact φ := by
    rw [quasiCompact_iff_forall_isAffineOpen]
    intro Wo hWo
    haveI : IsAffine Wo.toScheme := hWo
    haveI : IsAffine (Limits.pullback φ Wo.ι) := by infer_instance
    have hcomp : CompactSpace (Limits.pullback φ Wo.ι : Scheme.{u}) := by infer_instance
    have hrange : (φ ⁻¹ᵁ Wo : Set Uover.left) = Set.range (Limits.pullback.fst φ Wo.ι) := by
      ext x
      constructor
      · intro hx
        have hrange2 : Set.range (Uover.left.fromSpecResidueField x ≫ φ) ⊆ Set.range Wo.ι := by
          intro y hy
          obtain ⟨z, hz⟩ := hy
          rw [← hz, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]
          exact ⟨⟨φ x, hx⟩, rfl⟩
        refine ⟨(Limits.pullback.lift (Uover.left.fromSpecResidueField x)
          (IsOpenImmersion.lift Wo.ι (Uover.left.fromSpecResidueField x ≫ φ) hrange2)
          (IsOpenImmersion.lift_fac Wo.ι (Uover.left.fromSpecResidueField x ≫ φ) hrange2).symm)
          (IsLocalRing.closedPoint _), ?_⟩
        have h2 : ((Limits.pullback.lift (Uover.left.fromSpecResidueField x)
            (IsOpenImmersion.lift Wo.ι (Uover.left.fromSpecResidueField x ≫ φ) hrange2)
            (IsOpenImmersion.lift_fac Wo.ι (Uover.left.fromSpecResidueField x ≫ φ) hrange2).symm) ≫
          Limits.pullback.fst φ Wo.ι) (IsLocalRing.closedPoint _) = x := by
          rw [Limits.pullback.lift_fst]
          exact Scheme.fromSpecResidueField_apply x _
        exact h2
      · rintro ⟨y, rfl⟩
        have hcond : φ (Limits.pullback.fst φ Wo.ι y) =
            Wo.ι (Limits.pullback.snd φ Wo.ι y) := by
          rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply,
            Limits.pullback.condition]
        show φ (Limits.pullback.fst φ Wo.ι y) ∈ Wo
        rw [hcond]
        exact (Limits.pullback.snd φ Wo.ι y).2
    rw [hrange, ← Set.image_univ]
    exact isCompact_univ.image (Scheme.Hom.continuous (Limits.pullback.fst φ Wo.ι))
  haveI : IsDominant φ := hφdom
  obtain ⟨u, hu⟩ := HodgeAtoms.Stack.quasiCompact_dominant_hits_genericPoint φ
  obtain ⟨Ω, hΩaff, hΩint, huΩ⟩ :=
    chartRegularRep_integralNbhd X W N Uover.left (pOver.left.vcomp jV.left) hpSEt u
  have hiDom : IsDominant (Ω.ι ≫ φ) := by
    refine ⟨(dense_iff_closure_eq.mpr (genericPoint_closure _)).mono ?_⟩
    rw [Set.singleton_subset_iff]
    have hu' : (Ω.ι ≫ φ) ⟨u, huΩ⟩ = genericPoint AS.2.2.1 := hu
    exact ⟨⟨u, huΩ⟩, hu'⟩
  refine ⟨Ω.toScheme, Ω.ι ≫ φ, hΩint, hiDom,
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map Ω.ι)).vcomp pOver.left, ⟨?_⟩⟩
  exact ((Pseudofunctor.StrongTrans.associator _ pOver.left q.left).hom.as).vcomp
    ((Pseudofunctor.StrongTrans.whiskerLeft _ ⟨Γq⟩).as.vcomp
      (Pseudofunctor.ofPresheafMapComp (yoneda.map (Scheme.Opens.ι Ω)) (yoneda.map φ)).inv.as)

/-- A dense open substack lying over the selected coarse affine open has an integral scheme chart
that dominates the affine open and is compatible with both maps to the coarse space. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_substack.generic_chart"]
theorem chartRegularRep_substack_genericChart {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B] [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W) :
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    letI : IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    letI : Nonempty AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
    let ASBase : AS.2.2.1 ⟶ B :=
      yoneda.preimage (AS.2.2.2.1 ≫ AS.1.hom.hom)
    let ASStack : StackOver B :=
      StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map ASBase))
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology N.source.X
    ∀ (V : StackOver B) (jV : StackOver.Hom V N.source)
      (_hjV : dmStackOpenImmersion N.source V jV)
      (fV : dmFiniteTypeProperStacks.points V.X → dmFiniteTypeProperStacks.points N.source.X)
      (_hfV : (letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.X) :=
          dmFiniteTypeProperStacks.pointsTopology V.X
        Continuous fV) ∧
        (∀ (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) V.X) (s : U),
          fV (dmFiniteTypeProperStacks.pointOfScheme V.X U t s) =
            dmFiniteTypeProperStacks.pointOfScheme N.source.X U (t.vcomp jV.left) s) ∧
        DenseRange fV)
      (q : StackOver.Hom V ASStack)
      (tS : StackInGroupoids.Hom V.X N.sourceWhole.W.toStack),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left)
        jV.left) →
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (tS.vcomp AS.2.1.left)
        (q.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom
            AS.2.2.2.1))) →
      ∃ (T : Scheme.{u}) (i : T ⟶ AS.2.2.1) (_hT : IsIntegral T)
        (_hiDom : IsDominant i)
        (tV : StackInGroupoids.Hom (schemeStack T) V.X)
        (tST : StackInGroupoids.Hom (schemeStack T) N.sourceWhole.W.toStack),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (tST.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left)
          (tV.vcomp jV.left)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (tV.vcomp q.left)
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map i))) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (tST.vcomp AS.2.1.left)
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map i ≫ AS.2.2.2.1)) ) := by
  classical
  intro AS ASBase ASStack V jV hjV fV hfV q tS h1 h2
  obtain ⟨Γ1⟩ := h1
  obtain ⟨Γ2⟩ := h2
  obtain ⟨T, i, hT, hiDom, tV, mod2⟩ :=
    exists_integral_dominant_chart_of_coarse X W N V jV hjV fV hfV q tS ⟨Γ1⟩ ⟨Γ2⟩
  obtain ⟨Γq⟩ := mod2
  have mod1 : Pseudofunctor.StrongTrans.Modification
      ((tV.vcomp tS).vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left)
      (tV.vcomp jV.left) :=
    ((Pseudofunctor.StrongTrans.associator tV tS
      (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left).hom.as).vcomp
      (Pseudofunctor.StrongTrans.whiskerLeft tV ⟨Γ1⟩).as
  have mod3 : Pseudofunctor.StrongTrans.Modification
      ((tV.vcomp tS).vcomp AS.2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map i ≫ AS.2.2.2.1)) :=
    ((Pseudofunctor.StrongTrans.associator tV tS AS.2.1.left).hom.as).vcomp
      ((Pseudofunctor.StrongTrans.whiskerLeft tV ⟨Γ2⟩).as.vcomp
        ((Pseudofunctor.StrongTrans.associator tV q.left
          (HodgeAtoms.Stack.ofPresheafHom AS.2.2.2.1)).inv.as.vcomp
          ((Pseudofunctor.StrongTrans.whiskerRight ⟨Γq⟩
            (HodgeAtoms.Stack.ofPresheafHom AS.2.2.2.1)).as.vcomp
            (Pseudofunctor.ofPresheafMapComp (yoneda.map i) AS.2.2.2.1).inv.as)))
  exact ⟨T, i, hT, hiDom, tV, tV.vcomp tS, ⟨mod1⟩, ⟨Γq⟩, ⟨mod3⟩⟩

end HodgeAtoms.Stack.IntegralSubstack
