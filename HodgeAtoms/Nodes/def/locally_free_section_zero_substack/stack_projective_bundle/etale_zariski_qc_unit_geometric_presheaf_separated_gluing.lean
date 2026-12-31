module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
import Mathlib.CategoryTheory.Adjunction.Opposites
import Mathlib.CategoryTheory.Functor.KanExtension.Basic
import TauCeti.CategoryTheory.Functor.Derived.RightDerived
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Opposite
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- The open-inclusion functor from the lifted Zariski site to the small étale site
of a scheme, as it appears in the statement below: a pure renaming. -/
private abbrev qdF (P : Scheme.{u}) :
    (AsSmall.{u + 1} P.Opens) ⥤ AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor :=
  AsSmall.equiv.inverse ⋙ zariskiRestrictionSiteFunctor (schemeStack P).toSchPseudofunctor P
    (((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object).v
    (((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object).isEtale

/-- The underlying presheaf of sets of a sheaf of modules on the lifted Zariski
site of a scheme: a pure renaming. -/
private abbrev qdPresheaf (P : Scheme.{u})
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1)) :
    (AsSmall.{u + 1} P.Opens)ᵒᵖ ⥤ Type (u + 1) :=
  ((SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) ⋙
    sheafCompose (AsSmall.equiv.inverse.inducedTopology
      (Opens.grothendieckTopology P)) (forget AddCommGrpCat.{u + 1})).obj M).obj

/-- The left Kan extension of the underlying presheaf of a Zariski sheaf of
modules along the open-inclusion functor: a pure renaming. -/
private abbrev qdQ (P : Scheme.{u})
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1)) :
    (AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1) :=
  (qdF P).op.leftKanExtension (qdPresheaf P M)

/-- The underlying presheaf of modules of a sheaf of modules, as a presheaf of
types on the Zariski site: a pure renaming. -/
private abbrev qdModPresheaf (P : Scheme.{u})
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1)) :
    (AsSmall.{u + 1} P.Opens)ᵒᵖ ⥤ Type (u + 1) :=
  (PresheafOfModules.toPresheaf _).obj M.val ⋙ forget AddCommGrpCat.{u + 1}

/-- The underlying presheaf of modules of a sheaf of modules transported to the
unlifted Zariski site of opens: a pure renaming. -/
private abbrev qdModOpens (P : Scheme.{u})
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1)) :
    P.Opensᵒᵖ ⥤ Type (u + 1) :=
  AsSmall.equiv.functor.op ⋙ qdModPresheaf P M

/-- The chart morphism of an étale object over a scheme stack, as a morphism of
presheaves of sets from its algebraic space to the scheme. -/
private theorem exists_imagePresheafMap (P : Scheme.{u})
    (W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor) :
    ∃ α : W.V.obj ⟶ yoneda.obj P, ∀ (T : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj T),
      α.app T x = Pseudofunctor.ofPresheaf.objEquiv T
        (((W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) := by
  obtain ⟨α, hα⟩ := Pseudofunctor.exists_eq_ofPresheafMap W.v
  refine ⟨α, fun T x => ?_⟩
  rw [hα]
  rfl

/-- The chart morphism of an étale object over a scheme stack, as a morphism of
presheaves of sets from its algebraic space to the scheme. -/
private noncomputable def imagePresheafMap (P : Scheme.{u})
    (W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor) :
    W.V.obj ⟶ yoneda.obj P :=
  HodgeAtoms.Stack.homOfStrongTrans W.v

/-- The chart presheaf map of an étale object applies the chart strong
transformation on points. -/
private theorem imagePresheafMap_spec (P : Scheme.{u})
    (W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
    (T : Scheme.{u}ᵒᵖ) (x : W.V.obj.obj T) :
    (imagePresheafMap P W).app T x = Pseudofunctor.ofPresheaf.objEquiv T
      (((W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x)))) :=
  HodgeAtoms.Stack.homOfStrongTrans_app W.v T x

/-- The chart presheaf map of a source étale object is the composite of the
underlying algebraic-space map of a morphism with the target chart map. -/
private theorem imagePresheafMap_comp (P : Scheme.{u})
    {W' W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
    (g : W' ⟶ W) :
    imagePresheafMap P W' = g.φ.hom ≫ imagePresheafMap P W := by
  ext T x
  show (imagePresheafMap P W').app T x =
    (imagePresheafMap P W).app T (g.φ.hom.app T x)
  rw [imagePresheafMap_spec, imagePresheafMap_spec]
  exact Pseudofunctor.ofPresheaf.eq_of_hom (g.α T x).hom

/-- Every point of the functor of points of a scheme is a scheme point. -/
private theorem schemePointSurjective (S : Scheme.{u}) :
    Function.Surjective (schemePoint S) := by
  intro w
  obtain ⟨s, hs⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective (𝟙 (yoneda.obj S))
    (TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.of_isIso _) w
  exact ⟨s, by rw [← hs]; exact (pointsMap_id _ _).symm⟩

/-- The image of an étale object over a scheme in the scheme is open: an étale
morphism of algebraic spaces to a scheme is an open map on points. -/
private theorem imageOpenIsOpen (P : Scheme.{u})
    (W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor) :
    IsOpen {p : P | ∃ w : Points W.V.obj,
      Points.map (imagePresheafMap P W) w = schemePoint P p} := by
  let t : (schemeStack P).toSchPseudofunctor.StrongTrans
      (schemeStack P).toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 P))
  obtain ⟨R, hR⟩ := W.isEtale.2.2 P t
  obtain ⟨π, hπ⟩ := hR
  set f : π.U ⟶ P := yoneda.preimage (π.a ≫ R.toBase) with hf
  have hcomp : π.a ≫ R.toBase = yoneda.map f := (yoneda.map_preimage _).symm
  have hfst : ∀ (S : Scheme.{u}) (y : R.space.obj (op S)),
      (imagePresheafMap P W).app (op S)
        (Pseudofunctor.ofPresheaf.objEquiv (op S)
          (((R.equiv (op S)).obj (ULift.up (Discrete.mk y))).fst)) =
        R.toBase.app (op S) y := by
    intro S y
    show (imagePresheafMap P W).app (op S)
        (Pseudofunctor.ofPresheaf.objEquiv (op S)
          (((R.equiv (op S)).obj (ULift.up (Discrete.mk y))).fst)) =
      R.toBase.app (op S) y
    rw [imagePresheafMap_spec, SpaceRep.toBase_app, SpaceRep.objOf_eq]
    refine (Pseudofunctor.ofPresheaf.eq_of_hom
      (((R.equiv (op S)).obj (ULift.up (Discrete.mk y))).iso.hom)).trans ?_
    exact Category.comp_id (Pseudofunctor.ofPresheaf.objEquiv (op S)
      (((R.equiv (op S)).obj (ULift.up (Discrete.mk y))).snd))
  have hset : {p : P | ∃ w : Points W.V.obj,
      Points.map (imagePresheafMap P W) w = schemePoint P p} = f '' Set.univ := by
    ext p
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨a, rfl⟩ := Points.exists_rep w
      have isoEq : (W.v.app ⟨op a.S⟩).toFunctor.obj (ULift.up (Discrete.mk a.x)) =
          (t.app ⟨op a.S⟩).toFunctor.obj
            (ULift.up (Discrete.mk ((imagePresheafMap P W).app (op a.S) a.x))) := by
        apply (Pseudofunctor.ofPresheaf.objEquiv (op a.S)).injective
        rw [← imagePresheafMap_spec]
        exact (Category.comp_id _).symm
      let pair : CategoryTheory.Limits.CategoricalPullback (W.v.app ⟨op a.S⟩).toFunctor
          (t.app ⟨op a.S⟩).toFunctor :=
        ⟨ULift.up (Discrete.mk a.x),
          ULift.up (Discrete.mk ((imagePresheafMap P W).app (op a.S) a.x)), eqToIso isoEq⟩
      letI := R.isEquivalence (op a.S)
      let yobj := ((R.equiv (op a.S)).asEquivalence.inverse).obj pair
      let y : R.space.obj (op a.S) := yobj.down.as
      have hyfst : Pseudofunctor.ofPresheaf.objEquiv (op a.S)
          (((R.equiv (op a.S)).obj (ULift.up (Discrete.mk y))).fst) = a.x :=
        Pseudofunctor.ofPresheaf.eq_of_hom
          (((R.equiv (op a.S)).asEquivalence.counitIso.app pair).hom.fst)
      obtain ⟨s, hs⟩ := HodgeAtoms.Stack.etaleAtlas_points_surjective π.a
        π.isEtaleAtlas (Points.mk ⟨a.S, a.isSpecOfField, y⟩)
      have hcalc : schemePoint P p = schemePoint P (f s) := by
        calc schemePoint P p = Points.map (imagePresheafMap P W) (Points.mk a) := hw.symm
          _ = Points.mk ⟨a.S, a.isSpecOfField,
              (imagePresheafMap P W).app (op a.S) a.x⟩ :=
              Points.map_mk (imagePresheafMap P W) a
          _ = Points.mk ⟨a.S, a.isSpecOfField, R.toBase.app (op a.S) y⟩ := by
              rw [← hyfst]
              exact congrArg (fun z => Points.mk ⟨a.S, a.isSpecOfField, z⟩) (hfst a.S y)
          _ = Points.map R.toBase (Points.mk ⟨a.S, a.isSpecOfField, y⟩) :=
              (Points.map_mk R.toBase ⟨a.S, a.isSpecOfField, y⟩).symm
          _ = Points.map (π.a ≫ R.toBase) (schemePoint π.U s) := by
              rw [pointsMap_comp]; exact congrArg _ hs.symm
          _ = schemePoint P (f s) := by rw [hcomp]; exact schemePoint_map f s
      exact ⟨s, Set.mem_univ s, (by
        rw [schemePoint_eq, schemePoint_eq] at hcalc
        obtain ⟨L, hL, i, j, he⟩ := points_mk_eq_iff.1 hcalc
        obtain ⟨t₀⟩ := (isSpecOfField_subsingleton hL).2
        have heq : i ≫ P.fromSpecResidueField p = j ≫ P.fromSpecResidueField (f s) := he
        exact ((Scheme.fromSpecResidueField_apply p (i t₀)).symm.trans
          ((congrArg (fun g : L ⟶ P => g t₀) heq).trans
            (Scheme.fromSpecResidueField_apply (f s) (j t₀)))).symm)⟩
    · rintro ⟨s, -, rfl⟩
      obtain ⟨aR, haR⟩ := Points.exists_rep (Points.map π.a (schemePoint π.U s))
      refine ⟨Points.mk ⟨aR.S, aR.isSpecOfField,
        Pseudofunctor.ofPresheaf.objEquiv (op aR.S)
          (((R.equiv (op aR.S)).obj (ULift.up (Discrete.mk aR.x))).fst)⟩, ?_⟩
      calc Points.map (imagePresheafMap P W)
            (Points.mk ⟨aR.S, aR.isSpecOfField,
              Pseudofunctor.ofPresheaf.objEquiv (op aR.S)
                (((R.equiv (op aR.S)).obj (ULift.up (Discrete.mk aR.x))).fst)⟩)
          = Points.mk ⟨aR.S, aR.isSpecOfField, R.toBase.app (op aR.S) aR.x⟩ := by
            rw [Points.map_mk]
            exact congrArg (fun z => Points.mk ⟨aR.S, aR.isSpecOfField, z⟩)
              (hfst aR.S aR.x)
        _ = Points.map R.toBase (Points.mk aR) := (Points.map_mk R.toBase aR).symm
        _ = Points.map (π.a ≫ R.toBase) (schemePoint π.U s) := by
            rw [pointsMap_comp, haR]
        _ = schemePoint P (f s) := by rw [hcomp]; exact schemePoint_map f s
  rw [hset]
  haveI : Etale f := hπ
  exact f.isOpenMap _ isOpen_univ

/-- The image open of an étale object over a scheme in the scheme: the points of
the scheme below a point of the algebraic space of the object. -/
private def imageOpen (P : Scheme.{u})
    (W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor) : P.Opens :=
  ⟨{p : P | ∃ w : Points W.V.obj,
    Points.map (imagePresheafMap P W) w = schemePoint P p}, imageOpenIsOpen P W⟩

/-- A morphism of étale objects over a scheme shrinks the image open. -/
private theorem imageOpen_mono (P : Scheme.{u})
    {W' W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
    (g : W' ⟶ W) : imageOpen P W' ≤ imageOpen P W := by
  intro p hp
  obtain ⟨w, hw⟩ := hp
  exact ⟨Points.map g.φ.hom w, by
    rw [← pointsMap_comp, ← imagePresheafMap_comp P g]; exact hw⟩

/-- The chart presheaf map of the étale object of an open subscheme is the
open inclusion. -/
private theorem imagePresheafMap_qdF (P : Scheme.{u}) (U : P.Opens) :
    imagePresheafMap P ((qdF P).obj (AsSmall.equiv.functor.obj U)) =
      yoneda.map U.ι := by
  ext T x
  show (imagePresheafMap P ((qdF P).obj (AsSmall.equiv.functor.obj U))).app T x =
    (yoneda.map U.ι).app T x
  rw [imagePresheafMap_spec]
  rw [show ((qdF P).obj (AsSmall.equiv.functor.obj U)).v =
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map U.ι)).vcomp
        (((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object).v from
    HodgeAtoms.Stack.zariskiRestrictionObj_comparison_id_v P U]
  rw [HodgeAtoms.Stack.schemeEtaleComparisonFunctor_id_obj_v]
  rfl

/-- The image open of the étale object of an open subscheme is the open itself. -/
private theorem imageOpen_restriction (P : Scheme.{u}) (U : P.Opens) :
    imageOpen P ((qdF P).obj (AsSmall.equiv.functor.obj U)) = U := by
  have hα := imagePresheafMap_qdF P U
  ext p
  constructor
  · intro hp
    obtain ⟨w, hw⟩ := hp
    obtain ⟨q, hq⟩ := schemePointSurjective _ w
    rw [← hq, hα] at hw
    have hι : U.ι q = p := by
      have hsp := (schemePoint_map U.ι q).symm.trans hw
      rw [schemePoint_eq, schemePoint_eq] at hsp
      obtain ⟨L, hL, i, j, he⟩ := points_mk_eq_iff.1 hsp
      obtain ⟨t₀⟩ := (isSpecOfField_subsingleton hL).2
      have heq : i ≫ P.fromSpecResidueField (U.ι q) = j ≫ P.fromSpecResidueField p := he
      exact (Scheme.fromSpecResidueField_apply (U.ι q) (i t₀)).symm.trans
        ((congrArg (fun g : L ⟶ P => g t₀) heq).trans (Scheme.fromSpecResidueField_apply p (j t₀)))
    rw [← hι]
    exact q.2
  · intro hp
    refine ⟨schemePoint _ ⟨p, hp⟩, ?_⟩
    rw [hα]
    exact schemePoint_map U.ι ⟨p, hp⟩

/-- Sections of the lifted underlying presheaf over a lifted open are the
sections of the sheaf of modules over that open. -/
private theorem qdPresheaf_obj_eq (P : Scheme.{u})
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1))
    (U : P.Opens) :
    (qdPresheaf P M).obj (op (AsSmall.equiv.functor.obj U)) =
      (qdModOpens P M).obj (op U) := by
  rfl

/-- The left Kan extension along the open inclusion is sections over the image
open, compatibly with restriction and with the unit at lifted opens. -/
private theorem lanEquivImage (P : Scheme.{u})
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1)) :
    ∃ e : ∀ W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor,
        (qdQ P M).obj (op W) ≃ (qdModOpens P M).obj (op (imageOpen P W)),
      (∀ {W' W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
        (g : W' ⟶ W) (x : (qdQ P M).obj (op W)),
        e W' ((qdQ P M).map g.op x) =
          (qdModOpens P M).map (homOfLE (imageOpen_mono P g)).op (e W x)) ∧
      (∀ (U : P.Opens) (x : (qdPresheaf P M).obj (op (AsSmall.equiv.functor.obj U))),
        Equiv.cast (congrArg (fun V : P.Opens => (qdModOpens P M).obj (op V))
          (imageOpen_restriction P U))
            (e _ (((qdF P).op.leftKanExtensionUnit (qdPresheaf P M)).app
              (op (AsSmall.equiv.functor.obj U)) x)) =
          Equiv.cast (qdPresheaf_obj_eq P M U) x) := by
  let imFun : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor ⥤
      AsSmall.{u + 1} P.Opens :=
    { obj := fun W => AsSmall.equiv.{u, u, u + 1}.functor.obj (imageOpen P W)
      map := fun g => AsSmall.equiv.{u, u, u + 1}.functor.map (homOfLE (imageOpen_mono P g))
      map_id := fun W => AsSmall.equiv.{u, u, u + 1}.functor.map_id (imageOpen P W)
      map_comp := fun f g => AsSmall.equiv.{u, u, u + 1}.functor.map_comp
        (homOfLE (imageOpen_mono P f)) (homOfLE (imageOpen_mono P g)) }
  have hβ : ∀ W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor,
      ∃ b : W.V.obj ⟶ yoneda.obj (↑(imageOpen P W) : Scheme.{u}),
        b ≫ yoneda.map (imageOpen P W).ι = imagePresheafMap P W := fun W => by
    refine ⟨{
      app := fun T => TypeCat.ofHom fun x =>
        AlgebraicGeometry.IsOpenImmersion.lift (imageOpen P W).ι
          ((imagePresheafMap P W).app T x) (by
            rintro _ ⟨t, rfl⟩
            let g : T.unop ⟶ P := (imagePresheafMap P W).app T x
            refine ⟨⟨g t, ?_⟩, rfl⟩
            refine ⟨Points.mk ⟨Spec (T.unop.residueField t),
              IsSpecOfField.ofSpec (T.unop.residueField t) (Field.toIsField _),
              W.V.obj.map (T.unop.fromSpecResidueField t).op x⟩, ?_⟩
            rw [Points.map_mk, ← schemePoint_map g t, schemePoint_eq, Points.map_mk]
            exact congrArg (fun z => Points.mk ⟨Spec (T.unop.residueField t),
              IsSpecOfField.ofSpec (T.unop.residueField t) (Field.toIsField _), z⟩)
              ((imagePresheafMap P W).naturality_apply (T.unop.fromSpecResidueField t).op x))
      naturality := fun T T' u => by
        ext x
        apply (cancel_mono (imageOpen P W).ι).mp
        change AlgebraicGeometry.IsOpenImmersion.lift (imageOpen P W).ι
              ((imagePresheafMap P W).app T' (W.V.obj.map u x)) _ ≫ (imageOpen P W).ι =
            (u.unop ≫ AlgebraicGeometry.IsOpenImmersion.lift (imageOpen P W).ι
              ((imagePresheafMap P W).app T x) _) ≫ (imageOpen P W).ι
        refine (AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _).trans ?_
        refine ((imagePresheafMap P W).naturality_apply u x).trans ?_
        exact (congrArg (u.unop ≫ ·)
          (AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _).symm).trans
          (Category.assoc _ _ _).symm }, ?_⟩
    ext T x
    exact AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  have hβu : ∀ W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor,
      Nonempty (W ⟶ (qdF P).obj (imFun.obj W)) := fun W => by
    obtain ⟨b, hb⟩ := hβ W
    let W₀ := (qdF P).obj (imFun.obj W)
    have hqd := imagePresheafMap_qdF P (imageOpen P W)
    refine ⟨EtaleSiteHom.ofComponents (ObjectProperty.homMk b) (fun T x =>
      eqToIso ((Pseudofunctor.ofPresheaf.objEquiv T).injective (by
        have h1 : Pseudofunctor.ofPresheaf.objEquiv T
            ((W.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
            (imagePresheafMap P W).app T x := (imagePresheafMap_spec P W T x).symm
        have h2 : (imagePresheafMap P W).app T x =
            (yoneda.map (imageOpen P W).ι).app T (b.app T x) :=
          (congrArg (fun (f : W.V.obj ⟶ yoneda.obj P) => f.app T x) hb).symm
        have h3 : (yoneda.map (imageOpen P W).ι).app T (b.app T x) =
            (imagePresheafMap P W₀).app T (b.app T x) :=
          congrArg (fun (f : _ ⟶ yoneda.obj P) => f.app T (b.app T x)) hqd.symm
        exact h1.trans (h2.trans (h3.trans (imagePresheafMap_spec P W₀ T (b.app T x)))))))
      (fun {T T'} u x => by
        have : ∀ (a c : (schemeStack P).toSchPseudofunctor.obj ⟨T'⟩),
            Subsingleton (a ⟶ c) := fun a c =>
          inferInstanceAs (Subsingleton (a.down ⟶ c.down))
        exact Subsingleton.elim _ _)⟩
  have hom_eq : ∀ (W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
      (U : AsSmall.{u + 1} P.Opens) (f₁ f₂ : W ⟶ (qdF P).obj U), f₁ = f₂ := fun W U f₁ f₂ => by
    let U₀ : P.Opens := AsSmall.equiv.{u, u, u + 1}.inverse.obj U
    have hU : imagePresheafMap P ((qdF P).obj U) = yoneda.map U₀.ι :=
      imagePresheafMap_qdF P U₀
    have hφ : f₁.φ.hom = f₂.φ.hom := by
      have heq : (f₁.φ.hom : W.V.obj ⟶ yoneda.obj _) ≫ yoneda.map U₀.ι =
          (f₂.φ.hom : W.V.obj ⟶ yoneda.obj _) ≫ yoneda.map U₀.ι :=
        (congrArg (fun (m : yoneda.obj _ ⟶ yoneda.obj P) =>
            (f₁.φ.hom : W.V.obj ⟶ yoneda.obj _) ≫ m) hU.symm).trans
          ((imagePresheafMap_comp P f₁).symm.trans
            ((imagePresheafMap_comp P f₂).trans
              (congrArg (fun (m : yoneda.obj _ ⟶ yoneda.obj P) =>
                (f₂.φ.hom : W.V.obj ⟶ yoneda.obj _) ≫ m) hU)))
      exact (cancel_mono (yoneda.map U₀.ι)).mp heq
    refine EtaleSiteHom.ext_α (ObjectProperty.hom_ext _ hφ) fun T x => ?_
    have helem : f₁.φ.hom.app T x = f₂.φ.hom.app T x :=
      congrArg (fun (m : W.V.obj ⟶ _) => m.app T x) hφ
    have htgt : (((qdF P).obj U).v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk (f₁.φ.hom.app T x))) =
        (((qdF P).obj U).v.app ⟨T⟩).toFunctor.obj
          (ULift.up (Discrete.mk (f₂.φ.hom.app T x))) := by
      rw [helem]
    have : ∀ (a c : (schemeStack P).toSchPseudofunctor.obj ⟨T⟩),
        Subsingleton (a ⟶ c) := fun a c =>
      inferInstanceAs (Subsingleton (a.down ⟶ c.down))
    refine HEq.trans (b := cast (congrArg (fun Tt => ((W.v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk x))) ⟶ Tt) htgt.symm) (f₂.α T x).hom) ?_ ?_
    · exact heq_of_eq (Subsingleton.elim _ _)
    · exact cast_heq _ _
  have mkAdj : ∀ {F : AsSmall.{u + 1} P.Opens ⥤
        AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
      {L : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor ⥤
        AsSmall.{u + 1} P.Opens}
      (η : ∀ W, W ⟶ F.obj (L.obj W))
      (ε : ∀ U, L.obj (F.obj U) ⟶ U)
      (hF : ∀ W U (f₁ f₂ : W ⟶ F.obj U), f₁ = f₂)
      (hL : ∀ (U V : AsSmall.{u + 1} P.Opens) (f₁ f₂ : U ⟶ V), f₁ = f₂),
      ∃ adj : Adjunction L F, ∀ U, adj.counit.app U = ε U := by
    intro F L η ε hF hL
    refine ⟨Adjunction.mkOfUnitCounit
      { unit :=
          { app := η
            naturality := fun _ _ _ => hF _ _ _ _ }
        counit :=
          { app := ε
            naturality := fun _ _ _ => hL _ _ _ _ }
        left_triangle := by ext W; exact hL _ _ _ _
        right_triangle := by ext U; exact hF _ _ _ _ }, fun _ => rfl⟩
  have hadj : ∃ adj : imFun ⊣ qdF P, ∀ U : P.Opens,
      adj.counit.app (AsSmall.equiv.{u, u, u + 1}.functor.obj U) =
        AsSmall.equiv.{u, u, u + 1}.functor.map (eqToHom (imageOpen_restriction P U)) := by
    obtain ⟨adj, hc⟩ := mkAdj
      (fun W => Classical.choice (hβu W))
      (fun U => AsSmall.equiv.{u, u, u + 1}.functor.map
        (eqToHom (imageOpen_restriction P (AsSmall.equiv.{u, u, u + 1}.inverse.obj U))))
      hom_eq
      (fun _ _ _ _ => AsSmall.equiv.{u, u, u + 1}.inverse.map_injective (Subsingleton.elim _ _))
    exact ⟨adj, fun U => hc (AsSmall.equiv.{u, u, u + 1}.functor.obj U)⟩
  obtain ⟨adj, hcounit⟩ := hadj
  have hlan_abs : ∀ {F : AsSmall.{u + 1} P.Opens ⥤
        AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
      {L : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor ⥤
        AsSmall.{u + 1} P.Opens}
      (a : L ⊣ F) (G : (AsSmall.{u + 1} P.Opens)ᵒᵖ ⥤ Type (u + 1))
      [F.op.HasLeftKanExtension G],
      ∃ i : F.op.leftKanExtension G ≅ L.op ⋙ G,
        ∀ (X : AsSmall.{u + 1} P.Opens) (x : G.obj (op X)),
          (i.app (op (F.obj X))).toEquiv ((F.op.leftKanExtensionUnit G).app (op X) x) =
            G.map (a.counit.app X).op x := by
    intro F L a G _
    have : (L.op ⋙ G).IsLeftKanExtension (a.op.whiskerRightUnit G) :=
      a.op.isLeftKanExtension_whiskerRightUnit G
    let iso := (F.op.leftKanExtension G).leftKanExtensionUnique
      (F.op.leftKanExtensionUnit G) (L.op ⋙ G) (a.op.whiskerRightUnit G)
    refine ⟨iso, fun X x => ?_⟩
    have hfac := ConcreteCategory.congr_hom
      ((F.op.leftKanExtension G).descOfIsLeftKanExtension_fac_app
        (F.op.leftKanExtensionUnit G) (L.op ⋙ G) (a.op.whiskerRightUnit G) (op X)) x
    simp only [ConcreteCategory.comp_apply, Adjunction.whiskerRightUnit_app,
      Adjunction.op_unit_app, unop_op] at hfac
    exact hfac
  obtain ⟨iso, hiso⟩ := hlan_abs adj (qdPresheaf P M)
  refine ⟨fun W => (iso.app (op W)).toEquiv, fun g x => ?_, fun U x => ?_⟩
  · exact ConcreteCategory.congr_hom (iso.hom.naturality g.op) x
  · have hval : (iso.app (op ((qdF P).obj (AsSmall.equiv.{u, u, u + 1}.functor.obj U)))).toEquiv
          (((qdF P).op.leftKanExtensionUnit (qdPresheaf P M)).app
            (op (AsSmall.equiv.{u, u, u + 1}.functor.obj U)) x) =
        (qdModOpens P M).map (eqToHom (imageOpen_restriction P U)).op x :=
      (hiso (AsSmall.equiv.{u, u, u + 1}.functor.obj U) x).trans (by rw [hcounit U]; rfl)
    have hcast : ∀ {V₁ V₂ : P.Opens} (h : V₁ = V₂) (y : (qdModOpens P M).obj (op V₂)),
        Equiv.cast (congrArg (fun V : P.Opens => (qdModOpens P M).obj (op V)) h)
          ((qdModOpens P M).map (eqToHom h).op y) = y := by
      rintro V _ rfl y
      simp only [Equiv.cast_refl, Equiv.refl_apply, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
      rfl
    exact (congrArg (Equiv.cast (congrArg (fun V : P.Opens => (qdModOpens P M).obj (op V))
      (imageOpen_restriction P U))) hval).trans (hcast (imageOpen_restriction P U) x)

/-- The images of the objects of a covering sieve cover the image open. -/
private theorem coverImage (P : Scheme.{u})
    {W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor} {S : Sieve W}
    (hS : S ∈ etaleTopology (schemeStack P).toSchPseudofunctor W)
    (p : P) (hp : p ∈ imageOpen P W) :
    ∃ (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor) (g : W' ⟶ W),
      S g ∧ p ∈ imageOpen P W' := by
  obtain ⟨w, hw⟩ := hp
  obtain ⟨Z, f, hfS, y, hy⟩ := HodgeAtoms.Stack.etaleTopology_pointSurj_of_mem
    (schemeStack P) (HodgeAtoms.Stack.schemeStack_isDeligneMumford P) hS w
  refine ⟨Z, f, hfS, y, ?_⟩
  rw [imagePresheafMap_comp P f, pointsMap_comp, hy]
  exact hw

/-- A point in the images of two objects over a common open-immersion chart
lies in the image of a common refinement of the two objects over that chart. -/
private theorem interCoverImage (P : Scheme.{u}) (U₀ : P.Opens)
    {W₁ W₂ : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
    (g₁ : W₁ ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U₀))
    (g₂ : W₂ ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U₀)) (p : P)
    (hp₁ : p ∈ imageOpen P W₁) (hp₂ : p ∈ imageOpen P W₂) :
    ∃ (Z : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
      (k₁ : Z ⟶ W₁) (k₂ : Z ⟶ W₂), k₁ ≫ g₁ = k₂ ≫ g₂ ∧ p ∈ imageOpen P Z := by
  obtain ⟨w₁, hw₁⟩ := hp₁
  obtain ⟨w₂, hw₂⟩ := hp₂
  have hu : Points.map g₁.φ.hom w₁ = Points.map g₂.φ.hom w₂ := by
    have hspi : Function.Injective (schemePoint P) := by
      intro x y hxy
      rw [schemePoint_eq, schemePoint_eq] at hxy
      obtain ⟨L, hL, i, j, he⟩ := points_mk_eq_iff.1 hxy
      obtain ⟨t₀⟩ := (isSpecOfField_subsingleton hL).2
      have heq : i ≫ P.fromSpecResidueField x = j ≫ P.fromSpecResidueField y := he
      exact (Scheme.fromSpecResidueField_apply x (i t₀)).symm.trans
        ((congrArg (fun g : L ⟶ P => g t₀) heq).trans (Scheme.fromSpecResidueField_apply y (j t₀)))
    obtain ⟨q₁, hq₁⟩ := schemePointSurjective
      ((P.restrictFunctor ⋙ Over.forget P).obj U₀) (Points.map g₁.φ.hom w₁)
    obtain ⟨q₂, hq₂⟩ := schemePointSurjective
      ((P.restrictFunctor ⋙ Over.forget P).obj U₀) (Points.map g₂.φ.hom w₂)
    have h₁ : U₀.ι q₁ = p := by
      apply hspi
      calc schemePoint P (U₀.ι q₁)
          = Points.map (yoneda.map U₀.ι) (schemePoint _ q₁) :=
            (schemePoint_map _ _).symm
        _ = Points.map (imagePresheafMap P ((qdF P).obj (AsSmall.equiv.functor.obj U₀)))
            (Points.map g₁.φ.hom w₁) := by
            rw [imagePresheafMap_qdF]; exact congrArg _ hq₁
        _ = Points.map (imagePresheafMap P W₁) w₁ := by
            rw [← pointsMap_comp, ← imagePresheafMap_comp P g₁]
        _ = schemePoint P p := hw₁
    have h₂ : U₀.ι q₂ = p := by
      apply hspi
      calc schemePoint P (U₀.ι q₂)
          = Points.map (yoneda.map U₀.ι) (schemePoint _ q₂) :=
            (schemePoint_map _ _).symm
        _ = Points.map (imagePresheafMap P ((qdF P).obj (AsSmall.equiv.functor.obj U₀)))
            (Points.map g₂.φ.hom w₂) := by
            rw [imagePresheafMap_qdF]; exact congrArg _ hq₂
        _ = Points.map (imagePresheafMap P W₂) w₂ := by
            rw [← pointsMap_comp, ← imagePresheafMap_comp P g₂]
        _ = schemePoint P p := hw₂
    have hqeq : q₁ = q₂ := Subtype.ext (h₁.trans h₂.symm)
    exact hq₁.symm.trans ((congrArg (schemePoint _) hqeq).trans hq₂)
  classical
  have comp_α_hom : ∀ {A B C : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
      (f : A ⟶ B) (g : B ⟶ C) (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (EtaleSiteHom.α (f ≫ g) T x).hom =
        (EtaleSiteHom.α f T x).hom ≫
          (EtaleSiteHom.α g T ((EtaleSiteHom.φ f).hom.app T x)).hom := by
    intro A B C f g T x
    change (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp (f ≫ g).iso ⟨T⟩)).hom.app
        (ULift.up (Discrete.mk x)) = _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have isEtaleSpaceHom_pb_fst : ∀ {Q A₁ A₂ A₀ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
      (p₁ : Q ⟶ A₁) (p₂ : Q ⟶ A₂) (f₁ : A₁ ⟶ A₀) (f₂ : A₂ ⟶ A₀),
      IsPullback p₁.hom p₂.hom f₁.hom f₂.hom → IsEtaleSpaceHom f₂ →
      IsEtaleSpaceHom p₁ := by
    intro Q A₁ A₂ A₀ p₁ p₂ f₁ f₂ h hf₂
    rw [isEtaleSpaceHom_iff]
    refine ⟨fun _ => (ofAlgSpace Q).isGroupoid _, fun _ => (ofAlgSpace A₁).isGroupoid _,
      fun T t => ?_⟩
    obtain ⟨R, hR⟩ := ((isEtaleSpaceHom_iff _).1 hf₂).2.2 T
      (CategoryTheory.Pseudofunctor.ofPresheafMap (homOfStrongTrans t ≫ f₁.hom))
    obtain ⟨k, hk⟩ := SpaceRep.exists_isPullback
      (m := CategoryTheory.Pseudofunctor.ofPresheafMap f₂.hom) R
    have hk' : IsPullback k R.toBase f₂.hom (homOfStrongTrans t ≫ f₁.hom) := hk
    let l : R.space ⟶ Q.obj := h.lift (R.toBase ≫ homOfStrongTrans t) k
      (by rw [Category.assoc, hk'.w])
    have hpb_l : IsPullback l R.toBase p₁.hom (homOfStrongTrans t) :=
      IsPullback.of_right (h₁₂ := p₂.hom) (v₁₃ := f₂.hom) (h₂₂ := f₁.hom)
        (by rw [h.lift_snd]; exact hk') (h.lift_fst _ _ _) h.flip
    obtain ⟨R', e, hR'⟩ := exists_spaceRep_toBase_eq
      (m := CategoryTheory.Pseudofunctor.ofPresheafMap p₁.hom) (t := t)
      R.isAlgebraicSpace hpb_l
    refine ⟨R', ?_⟩
    have key : ∀ {S S' : TauCeti.AlgebraicGeometry.SchemePresheaf.{u}} (e : S = S')
        (q : S' ⟶ yoneda.obj T),
        HoldsViaSome @Etale q → HoldsViaSome @Etale (eqToHom e ≫ q) := by
      rintro _ _ rfl q hq; simpa using hq
    rw [hR']
    exact key e R.toBase hR
  let φ₁ := (EtaleSiteHom.φ g₁).hom
  let φ₂ := (EtaleSiteHom.φ g₂).hom
  let Psp : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} :=
    ⟨Limits.pullback φ₁ φ₂,
      isAlgebraicSpace_pullback φ₁ φ₂ W₁.V.property W₂.V.property
        (((qdF P).obj (AsSmall.equiv.functor.obj U₀)).V.property)⟩
  let p₁ : Psp ⟶ W₁.V := ObjectProperty.homMk (Limits.pullback.fst φ₁ φ₂)
  let p₂ : Psp ⟶ W₂.V := ObjectProperty.homMk (Limits.pullback.snd φ₁ φ₂)
  have hpb : IsPullback p₁.hom p₂.hom φ₁ φ₂ := IsPullback.of_hasPullback _ _
  have hp₁e : IsEtaleSpaceHom p₁ :=
    isEtaleSpaceHom_pb_fst p₁ p₂ _ _ hpb
      (etaleSiteHom_isEtale (schemeStack P) (schemeStack_isDeligneMumford P) g₂)
  let m₁ : (ofAlgSpace Psp).toSchPseudofunctor ⟶ (ofAlgSpace W₁.V).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap p₁.hom
  let m₂ : (ofAlgSpace Psp).toSchPseudofunctor ⟶ (ofAlgSpace W₂.V).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap p₂.hom
  let Z : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor :=
    ⟨Psp, m₁ ≫ (W₁.v : (ofAlgSpace W₁.V).toSchPseudofunctor ⟶
        (schemeStack P).toSchPseudofunctor),
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 hp₁e) W₁.isEtale⟩
  let k₁ : Z ⟶ W₁ := ⟨p₁, Iso.refl _⟩
  let n₁ : (ofAlgSpace W₁.V).toSchPseudofunctor ⟶
      (ofAlgSpace ((qdF P).obj (AsSmall.equiv.functor.obj U₀)).V).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap φ₁
  let n₂ : (ofAlgSpace W₂.V).toSchPseudofunctor ⟶
      (ofAlgSpace ((qdF P).obj (AsSmall.equiv.functor.obj U₀)).V).toSchPseudofunctor :=
    CategoryTheory.Pseudofunctor.ofPresheafMap φ₂
  let θpb : m₁ ≫ n₁ ≅ m₂ ≫ n₂ :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp p₁.hom φ₁).symm ≪≫
      eqToIso (congrArg CategoryTheory.Pseudofunctor.ofPresheafMap hpb.w) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp p₂.hom φ₂
  let b_iso : @Iso ((ofAlgSpace Psp).toSchPseudofunctor ⟶
        (schemeStack P).toSchPseudofunctor) _
      Z.v (m₂ ≫ (W₂.v : (ofAlgSpace W₂.V).toSchPseudofunctor ⟶
        (schemeStack P).toSchPseudofunctor)) :=
    Bicategory.whiskerLeftIso m₁ g₁.iso ≪≫
    (Bicategory.associator m₁ n₁
      (((qdF P).obj (AsSmall.equiv.functor.obj U₀)).v)).symm ≪≫
    Bicategory.whiskerRightIso θpb
      (((qdF P).obj (AsSmall.equiv.functor.obj U₀)).v) ≪≫
    Bicategory.associator m₂ n₂
      (((qdF P).obj (AsSmall.equiv.functor.obj U₀)).v) ≪≫
    Bicategory.whiskerLeftIso m₂ g₂.iso.symm
  let k₂ : Z ⟶ W₂ := ⟨p₂, b_iso⟩
  have α_eq_app : ∀ {A B : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
      (f : A ⟶ B) (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (EtaleSiteHom.α f T x).hom =
        (f.iso.hom.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := fun f T x =>
    congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_hom f.iso ⟨T⟩)
  have α_inv_eq_app : ∀ {A B : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
      (f : A ⟶ B) (T : Scheme.{u}ᵒᵖ) (x : A.V.obj.obj T),
      (EtaleSiteHom.α f T x).inv =
        (f.iso.inv.as.app ⟨T⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := fun f T x =>
    congrArg (fun m => m.toNatTrans.app (ULift.up (Discrete.mk x)))
      (Pseudofunctor.StrongTrans.isoApp_inv f.iso ⟨T⟩)
  have disc_map_heq : ∀ {V₀ : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
      (T : Scheme.{u}ᵒᵖ) {y₁ y₂ : V₀.V.obj.obj T}
      (e : (ULift.up (Discrete.mk y₁) : (ofAlgSpace V₀.V).toSchPseudofunctor.obj ⟨T⟩) ⟶
        ULift.up (Discrete.mk y₂))
      {O : (schemeStack P).toSchPseudofunctor.obj ⟨T⟩}
      (r : O ⟶ (V₀.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y₁))),
      r ≫ (V₀.v.app ⟨T⟩).toFunctor.map e ≍ r := by
    intro V₀ T y₁ y₂ e O r
    have h : y₁ = y₂ := Discrete.eq_of_hom e
    subst h
    have he : e = 𝟙 _ := Subsingleton.elim _ _
    rw [he]; erw [CategoryTheory.Functor.map_id, Category.comp_id]
  have ha_hom : ∀ (T : Scheme.{u}ᵒᵖ) (x : Psp.obj.obj T),
      (EtaleSiteHom.α k₁ T x).hom = 𝟙 _ := fun T x => by
    rw [α_eq_app]; rfl
  have hab : k₁ ≫ g₁ = k₂ ≫ g₂ := by
    refine EtaleSiteHom.ext_α (ObjectProperty.hom_ext _ hpb.w) fun T x => ?_
    rw [comp_α_hom, comp_α_hom, ha_hom]
    erw [Category.id_comp]
    have helem : g₁.φ.hom.app T (p₁.hom.app T x) = g₂.φ.hom.app T (p₂.hom.app T x) :=
      congrFun (congrArg (fun f => f.app T) hpb.w) x
    have htgt : ((((qdF P).obj (AsSmall.equiv.functor.obj U₀)).v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (g₁.φ.hom.app T (p₁.hom.app T x))))) =
      ((((qdF P).obj (AsSmall.equiv.functor.obj U₀)).v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (g₂.φ.hom.app T (p₂.hom.app T x))))) :=
      congrArg _ (congrArg ULift.up (congrArg Discrete.mk helem))
    haveI : ∀ (a b : (schemeStack P).toSchPseudofunctor.obj ⟨T⟩),
        Subsingleton (a ⟶ b) := fun a b =>
      inferInstanceAs (Subsingleton (a.down ⟶ b.down))
    refine HEq.trans (b := cast (congrArg (fun Tt => ((Z.v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk x))) ⟶ Tt) htgt.symm)
      ((EtaleSiteHom.α k₂ T x).hom ≫ (EtaleSiteHom.α g₂ T (p₂.hom.app T x)).hom)) ?_ ?_
    · exact heq_of_eq (Subsingleton.elim _ _)
    · exact cast_heq _ _
  have hpb2 : IsPullback k₁.φ.hom k₂.φ.hom g₁.φ.hom g₂.φ.hom := hpb
  obtain ⟨z, hz⟩ := points_lift_of_presheaf_isPullback hpb2 w₁ w₂ hu
  refine ⟨Z, k₁, k₂, hab, z, ?_⟩
  rw [imagePresheafMap_comp P k₁, pointsMap_comp, hz]
  exact hw₁

/-- The presheaf left Kan extended from the Zariski site along the open inclusion
separates everywhere and glues at an open object: identifying it with sections
over image opens, a covering étale family covers the image, and over an open
the image of a fibre product of charts is the intersection of the images. -/
@[blueprint "etale_zariski_qc_unit_geometric_presheaf_separated_gluing"]
theorem etaleZariskiQcUnitGeometricPresheafSeparatedGluing (P : Scheme.{u}) (U : P.Opens)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1)) :
    let Y := (schemeStack P).toSchPseudofunctor
    let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
    let G := zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale
    let e : P.Opens ≌ AsSmall.{u + 1} P.Opens := AsSmall.equiv
    let J₀ := Opens.grothendieckTopology P
    let J := e.inverse.inducedTopology J₀
    let K := etaleTopology Y
    let F := e.inverse ⋙ G
    let P' : (AsSmall.{u + 1} P.Opens)ᵒᵖ ⥤ Type (u + 1) :=
      ((SheafOfModules.toSheaf (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M).obj
    let Q : (AlgebraicSpaceEtaleObject Y)ᵒᵖ ⥤ Type (u + 1) :=
      F.op.leftKanExtension P'
    (∀ (W : AlgebraicSpaceEtaleObject Y) (S : Sieve W), S ∈ K W →
      ∀ x y : Q.obj (Opposite.op W),
        (∀ (W' : AlgebraicSpaceEtaleObject Y) (g : W' ⟶ W), S g →
          Q.map g.op x = Q.map g.op y) → x = y) ∧
    (∀ (S : Sieve (F.obj (e.functor.obj U))), S ∈ K (F.obj (e.functor.obj U)) →
      ∀ (fam : ∀ (W' : AlgebraicSpaceEtaleObject Y) (g : W' ⟶ F.obj (e.functor.obj U)),
          S g → Q.obj (Opposite.op W')),
      (∀ (W₁ W₂ Z : AlgebraicSpaceEtaleObject Y) (g₁ : W₁ ⟶ F.obj (e.functor.obj U))
          (g₂ : W₂ ⟶ F.obj (e.functor.obj U)) (h₁ : S g₁) (h₂ : S g₂)
          (k₁ : Z ⟶ W₁) (k₂ : Z ⟶ W₂), k₁ ≫ g₁ = k₂ ≫ g₂ →
          Q.map k₁.op (fam W₁ g₁ h₁) = Q.map k₂.op (fam W₂ g₂ h₂)) →
      ∃ x : Q.obj (Opposite.op (F.obj (e.functor.obj U))),
        ∀ (W' : AlgebraicSpaceEtaleObject Y) (g : W' ⟶ F.obj (e.functor.obj U))
          (hg : S g), Q.map g.op x = fam W' g hg) ∧
    Function.Bijective ((F.op.leftKanExtensionUnit P').app (Opposite.op (e.functor.obj U))) := by
  show (∀ (W : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor) (S : Sieve W),
      S ∈ etaleTopology (schemeStack P).toSchPseudofunctor W →
      ∀ x y : (qdQ P M).obj (op W),
        (∀ (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor) (g : W' ⟶ W),
          S g → (qdQ P M).map g.op x = (qdQ P M).map g.op y) → x = y) ∧
    (∀ (S : Sieve ((qdF P).obj (AsSmall.equiv.functor.obj U))),
      S ∈ etaleTopology (schemeStack P).toSchPseudofunctor
        ((qdF P).obj (AsSmall.equiv.functor.obj U)) →
      ∀ (fam : ∀ (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
          (g : W' ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U)), S g → (qdQ P M).obj (op W')),
      (∀ (W₁ W₂ Z : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
          (g₁ : W₁ ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U))
          (g₂ : W₂ ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U)) (h₁ : S g₁) (h₂ : S g₂)
          (k₁ : Z ⟶ W₁) (k₂ : Z ⟶ W₂), k₁ ≫ g₁ = k₂ ≫ g₂ →
          (qdQ P M).map k₁.op (fam W₁ g₁ h₁) = (qdQ P M).map k₂.op (fam W₂ g₂ h₂)) →
      ∃ x : (qdQ P M).obj (op ((qdF P).obj (AsSmall.equiv.functor.obj U))),
        ∀ (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
          (g : W' ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U)) (hg : S g),
          (qdQ P M).map g.op x = fam W' g hg) ∧
    Function.Bijective (((qdF P).op.leftKanExtensionUnit (qdPresheaf P M)).app
      (op (AsSmall.equiv.functor.obj U)))
  obtain ⟨eqv, hcompat, hunit⟩ := lanEquivImage P M
  have hMshA : Presheaf.IsSheaf
      (AsSmall.equiv.inverse.inducedTopology (Opens.grothendieckTopology P))
      (qdModPresheaf P M) := by
    apply Presheaf.isSheaf_comp_of_isSheaf
    exact M.isSheaf
  have hMsh : Presheaf.IsSheaf (Opens.grothendieckTopology P) (qdModOpens P M) :=
    AsSmall.equiv.functor.op_comp_isSheaf _ _ ⟨qdModPresheaf P M, hMshA⟩
  have hmapEq : ∀ {V W : P.Opens} (f f' : V ⟶ W) (t : (qdModOpens P M).obj (op W)),
      (qdModOpens P M).map f.op t = (qdModOpens P M).map f'.op t :=
    fun f f' t => by rw [Subsingleton.elim f f']
  refine ⟨?_, ?_, ?_⟩
  · intro W S hS x y hxy
    have key : ∀ {W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
        (g : W' ⟶ W), S g →
        (qdModOpens P M).map (homOfLE (imageOpen_mono P g)).op (eqv W x) =
          (qdModOpens P M).map (homOfLE (imageOpen_mono P g)).op (eqv W y) := by
      intro W' g hg
      rw [← hcompat g x, ← hcompat g y, hxy W' g hg]
    have hτ : Sieve.ofArrows
        (fun i : Σ' (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
          (g : W' ⟶ W), S g => imageOpen P i.1)
        (fun i => homOfLE (imageOpen_mono P i.2.1)) ∈
        Opens.grothendieckTopology P (imageOpen P W) := by
      rw [Opens.mem_grothendieckTopology]
      intro p hp
      obtain ⟨W', g, hg, hp'⟩ := coverImage P hS p hp
      exact ⟨imageOpen P W', homOfLE (imageOpen_mono P g),
        (Sieve.mem_ofArrows_iff _ _ _).mpr ⟨⟨W', g, hg⟩, 𝟙 _, Subsingleton.elim _ _⟩, hp'⟩
    obtain ⟨t, ht, huniq⟩ := (hMsh.isSheafFor _ hτ)
      (fun {V} (f : V ⟶ imageOpen P W) _ => (qdModOpens P M).map f.op (eqv W x)) (by
        intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ _ _ hk
        show (qdModOpens P M).map g₁.op ((qdModOpens P M).map f₁.op (eqv W x)) =
          (qdModOpens P M).map g₂.op ((qdModOpens P M).map f₂.op (eqv W x))
        rw [← ConcreteCategory.comp_apply, ← (qdModOpens P M).map_comp,
          ← ConcreteCategory.comp_apply, ← (qdModOpens P M).map_comp, ← op_comp, ← op_comp, hk])
    have hx : Presieve.FamilyOfElements.IsAmalgamation (P := qdModOpens P M) (R := (Sieve.ofArrows (fun i : Σ' (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor) (g : W' ⟶ W), S g => imageOpen P i.1) (fun i => homOfLE (imageOpen_mono P i.2.1))).arrows)
        (fun {V} (f : V ⟶ imageOpen P W) _ => (qdModOpens P M).map f.op (eqv W x))
        (eqv W x) :=
      fun {_} _ _ => rfl
    have hy : Presieve.FamilyOfElements.IsAmalgamation (P := qdModOpens P M) (R := (Sieve.ofArrows (fun i : Σ' (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor) (g : W' ⟶ W), S g => imageOpen P i.1) (fun i => homOfLE (imageOpen_mono P i.2.1))).arrows)
        (fun {V} (f : V ⟶ imageOpen P W) _ => (qdModOpens P M).map f.op (eqv W x))
        (eqv W y) := by
      intro V f hf
      obtain ⟨i, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ f).mp hf
      show (qdModOpens P M).map (a ≫ homOfLE (imageOpen_mono P i.2.1)).op (eqv W y) =
        (qdModOpens P M).map (a ≫ homOfLE (imageOpen_mono P i.2.1)).op (eqv W x)
      rw [op_comp, (qdModOpens P M).map_comp, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply, key i.2.1 i.2.2]
    exact (eqv W).injective ((huniq _ hx).trans (huniq _ hy).symm)
  · intro S hS fam hcompatFam
    have hcompatM : ∀ {W₁ W₂ : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor}
        {g₁ : W₁ ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U)}
        {g₂ : W₂ ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U)} (h₁ : S g₁) (h₂ : S g₂)
        {V : P.Opens} (a₁ : V ⟶ imageOpen P W₁) (a₂ : V ⟶ imageOpen P W₂),
        (qdModOpens P M).map a₁.op (eqv W₁ (fam W₁ g₁ h₁)) =
          (qdModOpens P M).map a₂.op (eqv W₂ (fam W₂ g₂ h₂)) := by
      intro W₁ W₂ g₁ g₂ h₁ h₂ V a₁ a₂
      have hτV : Sieve.ofArrows
          (fun j : Σ' (Z : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
            (k₁ : Z ⟶ W₁) (k₂ : Z ⟶ W₂), k₁ ≫ g₁ = k₂ ≫ g₂ => V ⊓ imageOpen P j.1)
          (fun j => homOfLE inf_le_left) ∈ Opens.grothendieckTopology P V := by
        rw [Opens.mem_grothendieckTopology]
        intro q hq
        obtain ⟨Z, k₁, k₂, hk, hqZ⟩ := interCoverImage P U g₁ g₂ q (a₁.le hq) (a₂.le hq)
        exact ⟨V ⊓ imageOpen P Z, homOfLE inf_le_left,
          (Sieve.mem_ofArrows_iff _ _ _).mpr ⟨⟨Z, k₁, k₂, hk⟩, 𝟙 _, Subsingleton.elim _ _⟩,
          ⟨hq, hqZ⟩⟩
      obtain ⟨t, ht, huniq⟩ := (hMsh.isSheafFor _ hτV)
        (fun {X} (f : X ⟶ V) _ => (qdModOpens P M).map f.op
          ((qdModOpens P M).map a₁.op (eqv W₁ (fam W₁ g₁ h₁)))) (by
          intro Y₁ Y₂ Z' g₁' g₂' f₁ f₂ _ _ hk
          show (qdModOpens P M).map g₁'.op ((qdModOpens P M).map f₁.op
              ((qdModOpens P M).map a₁.op (eqv W₁ (fam W₁ g₁ h₁)))) =
            (qdModOpens P M).map g₂'.op ((qdModOpens P M).map f₂.op
              ((qdModOpens P M).map a₁.op (eqv W₁ (fam W₁ g₁ h₁))))
          simp only [← ConcreteCategory.comp_apply, ← (qdModOpens P M).map_comp, ← op_comp]
          rw [← Category.assoc, hk, Category.assoc])
      have hA1 : Presieve.FamilyOfElements.IsAmalgamation (P := qdModOpens P M) (R := (Sieve.ofArrows (fun j : Σ' (Z : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor) (k₁ : Z ⟶ W₁) (k₂ : Z ⟶ W₂), k₁ ≫ g₁ = k₂ ≫ g₂ => V ⊓ imageOpen P j.1) (fun j => homOfLE inf_le_left)).arrows)
          (fun {X} (f : X ⟶ V) _ => (qdModOpens P M).map f.op
            ((qdModOpens P M).map a₁.op (eqv W₁ (fam W₁ g₁ h₁))))
          ((qdModOpens P M).map a₁.op (eqv W₁ (fam W₁ g₁ h₁))) :=
        fun {_} _ _ => rfl
      have hA2 : Presieve.FamilyOfElements.IsAmalgamation (P := qdModOpens P M) (R := (Sieve.ofArrows (fun j : Σ' (Z : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor) (k₁ : Z ⟶ W₁) (k₂ : Z ⟶ W₂), k₁ ≫ g₁ = k₂ ≫ g₂ => V ⊓ imageOpen P j.1) (fun j => homOfLE inf_le_left)).arrows)
          (fun {X} (f : X ⟶ V) _ => (qdModOpens P M).map f.op
            ((qdModOpens P M).map a₁.op (eqv W₁ (fam W₁ g₁ h₁))))
          ((qdModOpens P M).map a₂.op (eqv W₂ (fam W₂ g₂ h₂))) := by
        intro X f hf
        obtain ⟨j, a, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ f).mp hf
        show (qdModOpens P M).map (a ≫ homOfLE inf_le_left).op
            ((qdModOpens P M).map a₂.op (eqv W₂ (fam W₂ g₂ h₂))) =
          (qdModOpens P M).map (a ≫ homOfLE inf_le_left).op
            ((qdModOpens P M).map a₁.op (eqv W₁ (fam W₁ g₁ h₁)))
        rw [op_comp, (qdModOpens P M).map_comp, ConcreteCategory.comp_apply,
          ConcreteCategory.comp_apply]
        congr 1
        calc (qdModOpens P M).map (homOfLE inf_le_left).op
              ((qdModOpens P M).map a₂.op (eqv W₂ (fam W₂ g₂ h₂)))
            = (qdModOpens P M).map (homOfLE inf_le_right).op
              ((qdModOpens P M).map (homOfLE (imageOpen_mono P j.2.2.1)).op
                (eqv W₂ (fam W₂ g₂ h₂))) := by
              rw [← ConcreteCategory.comp_apply, ← (qdModOpens P M).map_comp, ← op_comp,
                ← ConcreteCategory.comp_apply, ← (qdModOpens P M).map_comp, ← op_comp]
              exact hmapEq _ _ _
          _ = (qdModOpens P M).map (homOfLE inf_le_right).op
              (eqv j.1 ((qdQ P M).map j.2.2.1.op (fam W₂ g₂ h₂))) :=
            congrArg _ (hcompat j.2.2.1 (fam W₂ g₂ h₂)).symm
          _ = (qdModOpens P M).map (homOfLE inf_le_right).op
              (eqv j.1 ((qdQ P M).map j.2.1.op (fam W₁ g₁ h₁))) :=
            congrArg (fun z => (qdModOpens P M).map (homOfLE inf_le_right).op (eqv j.1 z))
              (hcompatFam W₁ W₂ j.1 g₁ g₂ h₁ h₂ j.2.1 j.2.2.1 j.2.2.2).symm
          _ = (qdModOpens P M).map (homOfLE inf_le_right).op
              ((qdModOpens P M).map (homOfLE (imageOpen_mono P j.2.1)).op
                (eqv W₁ (fam W₁ g₁ h₁))) :=
            congrArg _ (hcompat j.2.1 (fam W₁ g₁ h₁))
          _ = (qdModOpens P M).map (homOfLE inf_le_left).op
              ((qdModOpens P M).map a₁.op (eqv W₁ (fam W₁ g₁ h₁))) := by
              rw [← ConcreteCategory.comp_apply, ← (qdModOpens P M).map_comp, ← op_comp,
                ← ConcreteCategory.comp_apply, ← (qdModOpens P M).map_comp, ← op_comp]
              exact hmapEq _ _ _
      exact (huniq _ hA1).trans (huniq _ hA2).symm
    have hτU : Sieve.ofArrows
        (fun i : Σ' (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
          (g : W' ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U)), S g => imageOpen P i.1)
        (fun i => homOfLE ((imageOpen_mono P i.2.1).trans (le_of_eq (imageOpen_restriction P U)))) ∈ Opens.grothendieckTopology P U := by
      rw [Opens.mem_grothendieckTopology]
      intro p hpU
      have hp : p ∈ imageOpen P ((qdF P).obj (AsSmall.equiv.functor.obj U)) := by
        rw [imageOpen_restriction]; exact hpU
      obtain ⟨W', g, hg, hp'⟩ := coverImage P hS p hp
      exact ⟨imageOpen P W', homOfLE ((imageOpen_mono P g).trans (le_of_eq (imageOpen_restriction P U))),
        (Sieve.mem_ofArrows_iff _ _ _).mpr ⟨⟨W', g, hg⟩, 𝟙 _, Subsingleton.elim _ _⟩, hp'⟩
    have hex : ∀ {V : P.Opens} (f : V ⟶ U),
        (Sieve.ofArrows
          (fun i : Σ' (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
            (g : W' ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U)), S g => imageOpen P i.1)
          (fun i => homOfLE ((imageOpen_mono P i.2.1).trans (le_of_eq (imageOpen_restriction P U))))) f →
        ∃ (i : Σ' (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
            (g : W' ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U)), S g)
          (a : V ⟶ imageOpen P i.1), f = a ≫ homOfLE ((imageOpen_mono P i.2.1).trans (le_of_eq (imageOpen_restriction P U))) :=
      fun f hf => (Sieve.mem_ofArrows_iff _ _ f).mp hf
    let fam' : Presieve.FamilyOfElements (qdModOpens P M)
        (Sieve.ofArrows
          (fun i : Σ' (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
            (g : W' ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U)), S g => imageOpen P i.1)
          (fun i => homOfLE ((imageOpen_mono P i.2.1).trans (le_of_eq (imageOpen_restriction P U))))).arrows :=
      fun {V} f hf => (qdModOpens P M).map
        (Classical.choose (Classical.choose_spec (hex f hf))).op
        (eqv (Classical.choose (hex f hf)).1
          (fam (Classical.choose (hex f hf)).1 (Classical.choose (hex f hf)).2.1
            (Classical.choose (hex f hf)).2.2))
    have hfameq : ∀ {V : P.Opens} (f : V ⟶ U)
        (hf : (Sieve.ofArrows
          (fun i : Σ' (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
            (g : W' ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U)), S g => imageOpen P i.1)
          (fun i => homOfLE ((imageOpen_mono P i.2.1).trans (le_of_eq (imageOpen_restriction P U))))).arrows f)
        {i : Σ' (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
          (g : W' ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U)), S g}
        (a : V ⟶ imageOpen P i.1),
        f = a ≫ homOfLE ((imageOpen_mono P i.2.1).trans (le_of_eq (imageOpen_restriction P U))) →
        fam' f hf = (qdModOpens P M).map a.op (eqv i.1 (fam i.1 i.2.1 i.2.2)) := by
      intro V f hf i a _
      show (qdModOpens P M).map (Classical.choose (Classical.choose_spec (hex f hf))).op
          (eqv (Classical.choose (hex f hf)).1
            (fam (Classical.choose (hex f hf)).1 (Classical.choose (hex f hf)).2.1
              (Classical.choose (hex f hf)).2.2)) = _
      exact hcompatM (Classical.choose (hex f hf)).2.2 i.2.2
        (Classical.choose (Classical.choose_spec (hex f hf))) a
    obtain ⟨t, ht, -⟩ := (hMsh.isSheafFor _ hτU) fam' (by
      intro Y₁ Y₂ Z' g₁ g₂ f₁ f₂ hf₁ hf₂ hk
      rw [hfameq f₁ hf₁ (Classical.choose (Classical.choose_spec (hex f₁ hf₁)))
          (Classical.choose_spec (Classical.choose_spec (hex f₁ hf₁))),
        hfameq f₂ hf₂ (Classical.choose (Classical.choose_spec (hex f₂ hf₂)))
          (Classical.choose_spec (Classical.choose_spec (hex f₂ hf₂)))]
      rw [← ConcreteCategory.comp_apply, ← (qdModOpens P M).map_comp, ← op_comp,
        ← ConcreteCategory.comp_apply, ← (qdModOpens P M).map_comp, ← op_comp]
      exact hcompatM (Classical.choose (hex f₁ hf₁)).2.2 (Classical.choose (hex f₂ hf₂)).2.2
        (g₁ ≫ Classical.choose (Classical.choose_spec (hex f₁ hf₁)))
        (g₂ ≫ Classical.choose (Classical.choose_spec (hex f₂ hf₂))))
    refine ⟨(eqv _).symm ((qdModOpens P M).map (eqToHom (imageOpen_restriction P U)).op t),
      fun W' g hg => ?_⟩
    apply (eqv W').injective
    rw [hcompat g ((eqv _).symm _), Equiv.apply_symm_apply]
    rw [← ConcreteCategory.comp_apply, ← (qdModOpens P M).map_comp, ← op_comp]
    rw [hmapEq ((homOfLE (imageOpen_mono P g)) ≫ eqToHom (imageOpen_restriction P U))
      (homOfLE ((imageOpen_mono P g).trans (le_of_eq (imageOpen_restriction P U)))) t]
    have hmem : (Sieve.ofArrows
        (fun i : Σ' (W' : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
          (g : W' ⟶ (qdF P).obj (AsSmall.equiv.functor.obj U)), S g => imageOpen P i.1)
        (fun i => homOfLE ((imageOpen_mono P i.2.1).trans (le_of_eq (imageOpen_restriction P U)))))
        (homOfLE ((imageOpen_mono P g).trans (le_of_eq (imageOpen_restriction P U)))) :=
      (Sieve.mem_ofArrows_iff _ _ _).mpr ⟨⟨W', g, hg⟩, 𝟙 _, Subsingleton.elim _ _⟩
    rw [ht _ hmem, hfameq (i := ⟨W', g, hg⟩) _ hmem (𝟙 _) (Subsingleton.elim _ _)]
    simp only [op_id, (qdModOpens P M).map_id]
    rfl
  · constructor
    · intro x y hxy
      apply (Equiv.cast (qdPresheaf_obj_eq P M U)).injective
      rw [← hunit U x, ← hunit U y, hxy]
    · intro z
      refine ⟨(Equiv.cast (qdPresheaf_obj_eq P M U)).symm
        (Equiv.cast (congrArg (fun V : P.Opens => (qdModOpens P M).obj (op V))
          (imageOpen_restriction P U)) (eqv _ z)), ?_⟩
      apply (eqv _).injective
      apply (Equiv.cast (congrArg (fun V : P.Opens => (qdModOpens P M).obj (op V))
        (imageOpen_restriction P U))).injective
      rw [hunit U _, Equiv.apply_symm_apply]

end HodgeAtoms.SchemeEtaleZariski
