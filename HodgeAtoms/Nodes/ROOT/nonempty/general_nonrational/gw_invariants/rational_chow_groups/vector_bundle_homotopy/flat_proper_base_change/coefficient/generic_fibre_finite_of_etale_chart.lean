module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_glue_strong_trans
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_smooth_rep_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_surj_rep_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.def.stack_layer.scheme_point.api.schemePoint_map
import Hironaka.Scheme.Smooth.LocalBlowUpStalk
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_agreement_coarse_open_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.coarse_open_point_map_scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.coarse_map_points_homeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- A representable smooth scheme chart into a stack locally of finite type
over the base is itself locally of finite type over that base. Add the chart
as a summand of a smooth surjective atlas and restrict its structure map. -/
private theorem chartStr_locallyOfFiniteType {B : Scheme.{u}} (Z : StackOver B)
    (hZ : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack Z) {U : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) Z.X)
    (ha : IsRepresentableWith (HoldsViaSome @Smooth) a) :
    LocallyOfFiniteType (Z.str ((a.app ⟨op U⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) := by
  obtain ⟨A₀, _⟩ := hZ.2
  let U' : Bool → Scheme.{u} := fun
    | false => A₀.U
    | true => U
  let a' : ∀ i : Bool, StackInGroupoids.Hom (schemeStack (U' i)) Z.X := fun
    | false => A₀.map
    | true => a
  have hSm : ∀ i, IsRepresentableWith (HoldsViaSome @Smooth) (a' i) := by
    intro i
    cases i
    · exact A₀.isSmooth
    · exact ha
  have hRep : ∀ i, IsRepresentableWith
      (HoldsViaSome (fun {S T : Scheme.{u}} (_ : S ⟶ T) => True)) (a' i) := by
    intro i
    refine ⟨(hSm i).1, (hSm i).2.1, fun T t => ?_⟩
    obtain ⟨R, π, _⟩ := (hSm i).2.2 T t
    exact ⟨R, π, trivial⟩
  obtain ⟨f, hf⟩ := coproduct_glueStrongTrans_of_summands Z.X U' a'
  let A : SmoothAtlas Z.X.toSchPseudofunctor :=
    ⟨∐ U', f, coproduct_smoothRep_of_summands Z.X U' a' f hf hSm,
      coproduct_surjRep_of_summands Z.X U' a' f hf hRep (fun k _ _ x => by
        obtain ⟨v, hv⟩ := A₀.lift_geometricPoint k x
        exact ⟨false, v, hv⟩)⟩
  let i : U ⟶ A.U := Limits.Sigma.ι U' true
  haveI : LocallyOfFiniteType (Z.atlasStr A) :=
    (finite_type_atlas_criterion Z hZ.1).1.mpr hZ A
  haveI : IsOpenImmersion i := inferInstanceAs (IsOpenImmersion (Limits.Sigma.ι U' true))
  let z := ((A.map.app ⟨op A.U⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
  let v : (schemeStack U).toSchPseudofunctor.obj ⟨op U⟩ := ⟨⟨𝟙 U⟩⟩
  let w : (schemeStack A.U).toSchPseudofunctor.obj ⟨op U⟩ := ⟨⟨i⟩⟩
  have hincl : ((HodgeAtoms.schemeStackMap i).app ⟨op U⟩).toFunctor.obj v = w := by
    refine (schemeStackMap_app_obj_point i (b := op U) (𝟙 U)).trans ?_
    exact congrArg (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj A.U) (op U)).symm
      (Category.id_comp i)
  obtain ⟨e⟩ := hf true
  have hcompare := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e ⟨op U⟩)).app v
  have hcompare' : Nonempty (((A.map.app ⟨op U⟩).toFunctor.obj w) ≅
      ((a.app ⟨op U⟩).toFunctor.obj v)) := by
    rw [← hincl]
    exact ⟨hcompare⟩
  have heq {T : Scheme.{u}} {s t : Z.X.toSchPseudofunctor.obj ⟨op T⟩} (e : s ≅ t) :
      Z.str s = Z.str t :=
    Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj B)
      ((Z.toBase.app ⟨op T⟩).toFunctor.map e.hom)
  have hw : w = ((schemeStack A.U).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩) :=
    congrArg (fun f : U ⟶ A.U => (show ULift.{u + 1} (Discrete (U ⟶ A.U)) from ⟨⟨f⟩⟩))
      (Category.comp_id i).symm
  obtain ⟨e'⟩ := hcompare'
  have hnat := (Cat.Hom.toNatIso (A.map.naturality i.op.toLoc)).app
    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
  have hz : Z.str ((Z.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj z) =
      i ≫ Z.atlasStr A :=
    Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj B)
      ((Cat.Hom.toNatIso (Z.toBase.naturality i.op.toLoc)).hom.app z)
  have h : Z.str ((a.app ⟨op U⟩).toFunctor.obj v) = i ≫ Z.atlasStr A := by
    rw [← heq e', hw]
    exact (heq hnat).trans hz
  change LocallyOfFiniteType (Z.str ((a.app ⟨op U⟩).toFunctor.obj v))
  rw [h]
  infer_instance

/-- For the coarse factorization of a representable étale chart, its scheme
generic fibre is finite. The chart is locally of finite type over the field
and étale-chart incomparability makes the generic scheme fibre have at most
one point. -/
@[blueprint "generic_fibre_finite_of_etale_chart"]
theorem genericFibreFiniteOfEtaleChart {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack X)
    (B : Scheme.{u}) (hB : IsIntegral B)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjB : (@IsOpenImmersion).presheaf jB)
    (U_V : Scheme.{u}) (hUV : IsIntegral U_V)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (sV : U_V ⟶ B)
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (hcoarseV : Nonempty (Pseudofunctor.StrongTrans.Modification
      (aV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map sV ≫ jB)))) :
    IsFinite (Limits.pullback.snd sV (B.fromSpecStalk (genericPoint B))) := by
  classical
  let Z := V.W.toStackOver X
  let M := (selectedCoarseDenseAffineOpen X V).1
  let π : StackOver.Hom Z (StackOver.ofAlgSpace M) :=
    (selectedCoarseDenseAffineOpen X V).2.1
  let t : StackInGroupoids.Hom (schemeStack U_V) Z.X := aV
  let v : (schemeStack U_V).toSchPseudofunctor.obj ⟨op U_V⟩ := ⟨⟨𝟙 U_V⟩⟩
  let y := (t.app ⟨op U_V⟩).toFunctor.obj v
  let sB : B ⟶ Spec (CommRingCat.of K) := yoneda.preimage (jB ≫ M.hom.hom)
  have haS : IsRepresentableWith (HoldsViaSome @Smooth) t := by
    obtain ⟨hsrc, hdst, hrep⟩ := haV
    refine ⟨hsrc, hdst, fun T p => ?_⟩
    obtain ⟨R, A, he⟩ := hrep T p
    letI : Etale (yoneda.preimage (A.a ≫ R.toBase)) := he
    exact ⟨R, A, inferInstanceAs (Smooth (yoneda.preimage (A.a ≫ R.toBase)))⟩
  have hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack Z :=
    (selectedCoarseDenseAffineOpen X V).2.2.2.2.2.2.1
  have hLFT : LocallyOfFiniteType (Z.str y) := chartStr_locallyOfFiniteType Z
    ⟨hFT.1, by obtain ⟨A, _, hA⟩ := hFT.2; exact ⟨A, hA⟩⟩ t haS
  have hsB : sV ≫ sB = Z.str y := by
    let z := (π.left.app ⟨op U_V⟩).toFunctor.obj y
    have hπ : (StackOver.ofAlgSpace M).str z = Z.str y :=
      congrArg (fun m : StackInGroupoids.Hom Z.X (schemeStack (Spec (CommRingCat.of K))) =>
        pt (yoneda.obj (Spec (CommRingCat.of K))) ((m.app ⟨op U_V⟩).toFunctor.obj y)) π.w
    obtain ⟨m⟩ := hcoarseV
    have hz : pt M.left.obj z = jB.app (op U_V) sV := by
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := M.left.obj)
        ((m.app ⟨op U_V⟩).toNatTrans.app v)
      exact h.trans (by
        change Pseudofunctor.ofPresheaf.objEquiv (P := M.left.obj) (op U_V)
          (((Pseudofunctor.ofPresheafMap (yoneda.map sV ≫ jB)).app ⟨op U_V⟩).toFunctor.obj v) = _
        refine (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
          (yoneda.map sV ≫ jB) (X := op U_V) v).trans ?_
        exact congrArg (fun g : U_V ⟶ B => jB.app (op U_V) g) (Category.id_comp sV))
    have hb : M.hom.hom.app (op U_V) (jB.app (op U_V) sV) = sV ≫ sB := by
      have h := congrArg (fun n : yoneda.obj B ⟶ yoneda.obj (Spec (CommRingCat.of K)) =>
        n.app (op U_V) sV) (yoneda.map_preimage (jB ≫ M.hom.hom))
      exact h.symm
    have heval : (StackOver.ofAlgSpace M).str z = M.hom.hom.app (op U_V) (pt M.left.obj z) := rfl
    exact hb.symm.trans (((congrArg (fun x => M.hom.hom.app (op U_V) x) hz).symm).trans
      (heval.symm.trans hπ))
  haveI : LocallyOfFiniteType (sV ≫ sB) := hsB.symm ▸ hLFT
  haveI : LocallyOfFiniteType sV := locallyOfFiniteType_of_comp sV sB
  let i := B.fromSpecStalk (genericPoint B)
  let P : Scheme.{u} := Limits.pullback sV i
  let f : P ⟶ Spec B.functionField := Limits.pullback.snd sV i
  haveI : LocallyOfFiniteType f :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd sV i))
  have hbase (x : Spec B.functionField) : i x = genericPoint B := by
    have hsub : Subsingleton ↥(Spec B.functionField) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum B.functionField))
    rw [show x = IsLocalRing.closedPoint B.functionField from hsub.elim _ _]
    exact Scheme.fromSpecStalk_closedPoint
  have hpoint (x : P) : sV ((Limits.pullback.fst sV i) x) = genericPoint B := by
    calc
      _ = i (f x) := by
        rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, Limits.pullback.condition]
      _ = _ := hbase _
  let Mcoarse := (selectedCoarseDenseAffineOpen X V).1.left
  let πcoarse : StackInGroupoids.Hom V.W.toStack (ofAlgSpace Mcoarse) :=
    (selectedCoarseDenseAffineOpen X V).2.1.left
  let hV : IsDeligneMumford (V.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver X) := ⟨
    (selectedCoarseDenseAffineOpen X V).2.2.2.2.1,
    (selectedCoarseDenseAffineOpen X V).2.2.2.2.2.1,
    (selectedCoarseDenseAffineOpen X V).2.2.2.2.2.2.1⟩
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (ofAlgSpace Mcoarse)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (V.W.toStackOver X).X) :=
    dmFiniteTypeProperStacks.pointsTopology _
  obtain ⟨e, he⟩ := pointsAgreement_coarseOpenPointMap Mcoarse
  obtain ⟨ec, hec⟩ := coarseMap_pointsHomeomorph_overBase (V.W.toStackOver X)
    hV.1 hV.2.1 hV.2.2 Mcoarse πcoarse (selectedCoarseDenseAffineOpen X V).2.2.2.2.2.2.2.1
  have hstk (x : StackPoints V.W.toStack) : ec x = stackPointsMap πcoarse x := by
    refine StackPoints.ind (fun r => ?_) x
    change ec (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩) =
      stackPointsMap πcoarse (Quot.mk _ ⟨r.S, r.isSpecOfField, r.x⟩)
    rw [stackPointsMap_mk, hec r]
  obtain ⟨hmod⟩ := hcoarseV
  let k : StackInGroupoids.Hom (schemeStack B) (ofAlgSpace Mcoarse) := ofPresheafHom jB
  let g : StackInGroupoids.Hom (schemeStack U_V) (ofAlgSpace Mcoarse) :=
    ofPresheafHom (yoneda.map sV ≫ jB)
  let sk : StackInGroupoids.Hom (schemeStack U_V) (ofAlgSpace Mcoarse) :=
    (HodgeAtoms.schemeStackMap sV).vcomp k
  have hcompose : Pseudofunctor.StrongTrans.Modification g sk :=
    (Pseudofunctor.ofPresheafMapComp (yoneda.map sV) jB).hom.as
  have key (x : U_V) : ec (StackPoints.ofScheme aV x) =
      e (Points.map jB (schemePoint B (sV x))) := by
    refine (hstk (StackPoints.ofScheme aV x)).trans ?_
    refine (stackPointsMap_ofScheme_comp aV πcoarse x).trans ?_
    have hpoint₁ : StackPoints.ofScheme (aV.vcomp πcoarse) x = StackPoints.ofScheme g x :=
      StackPoints.ofScheme_eq_of_modification hmod x
    have hpoint₂ : StackPoints.ofScheme g x = StackPoints.ofScheme sk x :=
      StackPoints.ofScheme_eq_of_modification hcompose x
    refine hpoint₁.trans (hpoint₂.trans ?_)
    refine (stackPointsMap_ofScheme_comp (HodgeAtoms.schemeStackMap sV) k x).symm.trans ?_
    exact (he k _).symm.trans
      (congrArg e (coarseOpenPointMap_schemeStackMap_ofPresheafHom jB sV x))
  haveI : Subsingleton ↥P := by
    by_cases hne : Nonempty P
    · obtain ⟨x₀⟩ := hne
      let f₁ : P ⟶ U_V := pullback.fst sV i
      let ξ := genericPoint U_V
      have hη : sV ξ = genericPoint B := by
        have hsp := (genericPoint_specializes (f₁ x₀)).map sV.continuous
        have hs : sV (f₁ x₀) = genericPoint B := hpoint x₀
        rw [hs] at hsp
        exact (hsp.antisymm (genericPoint_specializes _)).eq
      have hproj (x : P) : f₁ x = ξ := by
        have hpx : sV (f₁ x) = genericPoint B := hpoint x
        have himage : StackPoints.ofScheme aV ξ = StackPoints.ofScheme aV (f₁ x) := by
          apply ec.injective
          exact (key ξ).trans
            ((congrArg (fun b : B => e (Points.map jB (schemePoint B b)))
              (hη.trans hpx.symm)).trans (key (f₁ x)).symm)
        exact (etaleChart_eq_of_specializes_of_map_eq (V.W.toStackOver X) hV aV haV
          ξ (f₁ x) (genericPoint_specializes _) himage).symm
      haveI : IsPreimmersion f₁ :=
        isPreimmersion_of_isPullback_fromSpecStalk (IsPullback.of_hasPullback sV i)
      exact ⟨fun x y => f₁.isEmbedding.injective ((hproj x).trans (hproj y).symm)⟩
    · exact ⟨fun x _ => False.elim (hne ⟨x⟩)⟩
  haveI : LocallyQuasiFinite f := LocallyQuasiFinite.of_injective
    (fun _ _ _ => Subsingleton.elim _ _)
  haveI : QuasiCompact f := ⟨fun U _ _ =>
    (Set.Subsingleton.finite (s := f ⁻¹' U) (fun _ _ _ _ => Subsingleton.elim _ _)).isCompact⟩
  exact IsFinite.of_locallyQuasiFinite f

end HodgeAtoms.Stack
