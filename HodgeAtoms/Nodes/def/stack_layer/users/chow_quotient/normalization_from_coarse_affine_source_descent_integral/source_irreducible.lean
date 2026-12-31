module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import TauCeti.AlgebraicGeometry.Morphisms.Modification.Centre
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The source stack of a descended finite normalization of an integral closed substack has an
irreducible point space. -/
@[blueprint "normalization_source_descent_source_irreducible"]
theorem normalization_source_descent_source_irreducible (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (_hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (_hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (U' : Scheme.{u}) (q : U' ⟶ U)
    (_hqFin : IsFinite q) (_hqNorm : IsNormalScheme U')
    (U₀ : U.Opens) (_hqWit : IsModification.Witness q U₀)
    (S : StackOver (Spec (CommRingCat.of K))) (ν : StackOver.Hom S (W.W.toStackOver X))
    (_hνFin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q' : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q') ν.left)
    (R : SpaceRep ν.left p)
    (_hR : Nonempty (Over.mk (yoneda.map q) ≅ Over.mk R.toBase)) :
    @IrreducibleSpace (dmFiniteTypeProperStacks.points S.X)
      (dmFiniteTypeProperStacks.pointsTopology S.X) := by
  show @IrreducibleSpace (StackPoints S.X) (StackPoints.instTopologicalSpace S.X)
  haveI : IsIso (q ∣_ U₀) := _hqWit.isIso
  -- The descended étale atlas `p' : U' ⟶ S` of the source, from the representation `R`.
  obtain ⟨hR'⟩ := _hR
  let eR : yoneda.obj U' ≅ R.space := asIso hR'.hom.left
  let φ0 := R.bicategoricalEquivalence.hom.vcomp
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ν.left p)
  have hφEt : IsRepresentableWith (HoldsViaSome @Etale) φ0 :=
    R.firstProjection_isRepresentableWith _hνFin.1 _hpEt
  have hφSurj : IsRepresentableWith (HoldsViaSome @Surjective) φ0 :=
    R.firstProjection_isRepresentableWith _hνFin.1 _hpSurj
  let eBicat : Bicategory.Equivalence
      (schemeStack U').toSchPseudofunctor
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) := by
    let mapHom : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U') ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
      CategoryTheory.Pseudofunctor.ofPresheafMap eR.hom
    let mapInv : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶
        CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U') :=
      CategoryTheory.Pseudofunctor.ofPresheafMap eR.inv
    let unit : 𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U')) ≅
        mapHom ≫ mapInv :=
      Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
          (fun s => eqToIso (congrArg (fun r => ULift.up (Discrete.mk r)) (by
            have h : eR.inv.app b.as (eR.hom.app b.as s.down.as) = s.down.as := by simp
            exact h.symm)))
          (fun _ => Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _))
        (fun _ => by ext s; exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
    let counit : mapInv ≫ mapHom ≅
        𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
      Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
          (fun s => eqToIso (congrArg (fun r => ULift.up (Discrete.mk r)) (by
            have h : eR.hom.app b.as (eR.inv.app b.as s.down.as) = s.down.as := by simp
            exact h)))
          (fun _ => Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _))
        (fun _ => by ext s; exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
    exact Bicategory.Equivalence.mkOfAdjointifyCounit unit counit
  let p' : StackInGroupoids.Hom (schemeStack U') S.X := eBicat.hom.vcomp φ0
  have hp'Et : IsRepresentableWith (HoldsViaSome @Etale) p' :=
    IsRepresentableWith.comp_equivalence eBicat hφEt
  have hp'Surj : IsRepresentableWith (HoldsViaSome @Surjective) p' :=
    IsRepresentableWith.comp_equivalence eBicat hφSurj
  -- Étale implies smooth for representability, to package smooth atlases.
  have hSmooth : ∀ {T : Scheme.{u}} {Y : StackInGroupoids.{u}}
      {t : (schemeStack T).toSchPseudofunctor.StrongTrans Y.toSchPseudofunctor},
      IsRepresentableWith (HoldsViaSome @Etale) t →
        IsRepresentableWith (HoldsViaSome @Smooth) t := by
    intro T Y t ht
    refine ⟨ht.1, ht.2.1, fun Z z => ?_⟩
    obtain ⟨R', hR'⟩ := ht.2.2 Z z
    obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists (q := R'.toBase)).mp hR'
    exact ⟨R', (holdsViaSome_iff_exists _).mpr ⟨π, by haveI := hπ; infer_instance⟩⟩
  let A' : SmoothAtlas S.X.toSchPseudofunctor :=
    ⟨U', p', hSmooth hp'Et, hp'Surj⟩
  let A : SmoothAtlas W.W.toStack.toSchPseudofunctor :=
    ⟨U, p, hSmooth _hpEt, _hpSurj⟩
  let φ : U' → StackPoints S.X := StackPoints.ofScheme p'
  let ψp : U → StackPoints W.W.toStack := StackPoints.ofScheme p
  obtain ⟨fν, hfνcont, hfνmk⟩ := stackPoints_map_continuous ν.left
  have hfνcont' : @Continuous _ _ (StackPoints.instTopologicalSpace S.X)
      (StackPoints.instTopologicalSpace W.W.toStack) fν := hfνcont
  have hφcont : Continuous φ := smoothAtlas_pointOfScheme_continuous S.X A'
  have hφopen : IsOpenMap φ := smoothAtlas_pointOfScheme_isOpenMap S.X A'
  have hφsurj : Function.Surjective φ := smoothAtlas_pointOfScheme_surjective S.X A'
  have hψpcont : Continuous ψp :=
    smoothAtlas_pointOfScheme_continuous W.W.toStack A
  have hψpopen : IsOpenMap ψp := smoothAtlas_pointOfScheme_isOpenMap W.W.toStack A
  have hψpsurj : Function.Surjective ψp :=
    smoothAtlas_pointOfScheme_surjective W.W.toStack A
  -- The unique point of `U'` over a point of `U₀`, since `q` is an isomorphism over `U₀`.
  have hpre_ex : ∀ (u : U) (hu : u ∈ U₀), ∃! y : U', q y = u :=
    fun u hu => Scheme.Hom.existsUnique_apply_eq_of_isIso_morphismRestrict q U₀ hu
  let preU' : (u : U) → u ∈ U₀ → U' :=
    fun u hu => Classical.choose (hpre_ex u hu).exists
  have hpre : ∀ (u : U) (hu : u ∈ U₀), q (preU' u hu) = u :=
    fun u hu => Classical.choose_spec (hpre_ex u hu).exists
  have hpreuniq : ∀ (u : U) (hu : u ∈ U₀) (y : U'), q y = u → y = preU' u hu :=
    fun u hu y hy => (hpre_ex u hu).unique hy (hpre u hu)
  -- Fibre computation over a field: an object of `S` over a field whose image in `W` is the
  -- pullback of a `U`-point factoring through `U₀` comes from the descended chart.
  have pair_key : ∀ {L : Scheme.{u}} (hL : IsSpecOfField L)
      (x : S.X.toSchPseudofunctor.obj (.mk (op L))) (s : L ⟶ U)
      (hs : ∀ l : L, s l ∈ U₀)
      (e : (ν.left.app (.mk (op L))).toFunctor.obj x ≅
        (p.app (.mk (op L))).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
            (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩)))
      (hne : Nonempty L),
      ∃ x' : U', ∃ l : L, q x' = s l ∧ φ x' = Quot.mk _ ⟨L, hL, x⟩ := by
    intro L hL x s hs e hne
    obtain ⟨l₀⟩ := hne
    let uL : (schemeStack U).toSchPseudofunctor.obj (.mk (op L)) :=
      ((schemeStack U).toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
        (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩)
    let r : R.space.obj (op L) := R.pointOf ⟨x, uL, e⟩
    let t : L ⟶ U' := eR.inv.app (op L) r
    have hiso := (R.pointOf_eq_iff (c := ⟨x, uL, e⟩) (d := R.objOf r)).mp
      (by rw [R.pointOf_objOf])
    obtain ⟨eiso⟩ := hiso
    have hsnd : (R.objOf r).snd = uL := by
      have h2 := CategoryTheory.Discrete.eq_of_hom
        ((Limits.CategoricalPullback.π₂ _ _).mapIso eiso).hom
      change uL.down.as = ((R.objOf r).snd).down.as at h2
      apply ULift.ext
      exact congrArg Discrete.mk h2.symm
    have hcomp : (p'.app ⟨op L⟩).toFunctor.obj
          (show (schemeStack U').toSchPseudofunctor.obj (.mk (op L)) from ⟨⟨t⟩⟩) =
        (R.objOf (eR.hom.app (op L) t)).fst := rfl
    have hxiso : x ≅ (p'.app ⟨op L⟩).toFunctor.obj
          (show (schemeStack U').toSchPseudofunctor.obj (.mk (op L)) from ⟨⟨t⟩⟩) := by
      rw [hcomp, show eR.hom.app (op L) t = r from by simp [t]]
      exact (Limits.CategoricalPullback.π₁ _ _).mapIso eiso
    have hqt : t ≫ q = s := by
      have hw : eR.hom ≫ R.toBase = yoneda.map q := hR'.hom.w
      have h1 : (yoneda.map q).app (op L) t = s := by
        rw [← hw]
        show R.toBase.app (op L) (eR.hom.app (op L) t) = s
        rw [show eR.hom.app (op L) t = r from by simp [t], SpaceRep.toBase_app R (op L) r, hsnd]
        show Pseudofunctor.ofPresheaf.objEquiv (op L)
            (((Pseudofunctor.ofPresheaf (yoneda.obj U)).map s.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) = s
        exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj U)
          s.op.toLoc (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)).trans (by show s ≫ (𝟙 U) = s; exact Category.comp_id s)
      exact h1
    refine ⟨t l₀, l₀, ?_, ?_⟩
    · show q (t l₀) = s l₀
      rw [← hqt]
      rfl
    · have hmk1 : (Quot.mk _ (⟨L, hL, x⟩ : StackFieldPoint S.X.toSchPseudofunctor) :
            StackPoints S.X) =
          (Quot.mk _ (⟨L, hL, (p'.app ⟨op L⟩).toFunctor.obj
              (show (schemeStack U').toSchPseudofunctor.obj (.mk (op L)) from ⟨⟨t⟩⟩)⟩ :
            StackFieldPoint S.X.toSchPseudofunctor) : StackPoints S.X) := by
        apply StackPoints.mk_eq_of_pullback_iso hL hL hL (𝟙 L) (𝟙 L)
        exact (Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapId (.mk (op L)))).app x ≪≫
          hxiso ≪≫
          (Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapId (.mk (op L)))).symm.app _
      have hmk2 : φ (t l₀) =
          (Quot.mk _ (⟨L, hL, (p'.app ⟨op L⟩).toFunctor.obj
              (show (schemeStack U').toSchPseudofunctor.obj (.mk (op L)) from ⟨⟨t⟩⟩)⟩ :
            StackFieldPoint S.X.toSchPseudofunctor) : StackPoints S.X) := by
        show StackPoints.ofScheme p' (t l₀) = _
        rw [← StackPoints.ofScheme_precomp p' t l₀,
          StackPoints.ofScheme_eq_ofObj
            ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map t)).vcomp p') l₀,
          StackPoints.ofObj_eq_quot_mk]
        apply StackPoints.mk_eq_of_pullback_iso
          (⟨L.residueField l₀, Field.toIsField _, ⟨Iso.refl _⟩⟩ :
            IsSpecOfField (Spec (L.residueField l₀))) hL
          (⟨L.residueField l₀, Field.toIsField _, ⟨Iso.refl _⟩⟩ :
            IsSpecOfField (Spec (L.residueField l₀))) (𝟙 _) (L.fromSpecResidueField l₀)
        exact (Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapId
          (.mk (op (Spec (L.residueField l₀)))))).app _
      exact hmk2.trans hmk1.symm
  have chart_comp : ∀ x' : U', fν (φ x') = ψp (q x') := by
    intro x'
    have h1 : fν (φ x') = Quot.mk _ (⟨Spec (U'.residueField x'), ⟨U'.residueField x', Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (ν.left.app (.mk (op (Spec (U'.residueField x'))))).toFunctor.obj
          ((S.X.toSchPseudofunctor.map (U'.fromSpecResidueField x').op.toLoc).toFunctor.obj
            ((p'.app ⟨op U'⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U' ⟶ U')) from ⟨⟨𝟙 U'⟩⟩)))⟩ :
        StackFieldPoint W.W.toStack.toSchPseudofunctor) := by
      have e1 : φ x' = Quot.mk _ (⟨Spec (U'.residueField x'),
          ⟨U'.residueField x', Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (S.X.toSchPseudofunctor.map (U'.fromSpecResidueField x').op.toLoc).toFunctor.obj
            ((p'.app ⟨op U'⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U' ⟶ U')) from ⟨⟨𝟙 U'⟩⟩))⟩ :
          StackFieldPoint S.X.toSchPseudofunctor) := by
        show StackPoints.ofScheme p' x' = _
        rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
      rw [e1]
      exact hfνmk ⟨Spec (U'.residueField x'), ⟨U'.residueField x', Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (S.X.toSchPseudofunctor.map (U'.fromSpecResidueField x').op.toLoc).toFunctor.obj
          ((p'.app ⟨op U'⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U' ⟶ U')) from ⟨⟨𝟙 U'⟩⟩))⟩
    have h2 : ψp (q x') = Quot.mk _ (⟨Spec (U.residueField (q x')), ⟨U.residueField (q x'), Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (W.W.toStack.toSchPseudofunctor.map (U.fromSpecResidueField (q x')).op.toLoc).toFunctor.obj
          ((p.app ⟨op U⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))⟩ :
        StackFieldPoint W.W.toStack.toSchPseudofunctor) := by
      show StackPoints.ofScheme p (q x') = _
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
    rw [h1, h2]
    apply Quot.sound
    refine ⟨Spec (U'.residueField x'), ⟨U'.residueField x', Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      Spec.map (q.residueFieldMap x'), ⟨?_⟩⟩
    -- The isomorphism over the residue field at `x'`, from the pullback representation at `U'`.
    let r' : R.space.obj (op U') := eR.hom.app (op U') (𝟙 U')
    have hcomp' : (p'.app ⟨op U'⟩).toFunctor.obj
          (show (schemeStack U').toSchPseudofunctor.obj (.mk (op U')) from ⟨⟨𝟙 U'⟩⟩) =
        (R.objOf r').fst := rfl
    have hto' : R.toBase.app (op U') r' = q := by
      have h1 : ((eR.hom ≫ R.toBase).app (op U')) (𝟙 U') = q := by
        rw [show eR.hom ≫ R.toBase = yoneda.map q from hR'.hom.w]
        simp
      exact h1
    have hobj : Pseudofunctor.ofPresheaf.objEquiv (op U')
        (((schemeStack U).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩)) = q := by
      show Pseudofunctor.ofPresheaf.objEquiv (op U')
          (((Pseudofunctor.ofPresheaf (yoneda.obj U)).map q.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) = q
      exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := yoneda.obj U)
        q.op.toLoc (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)).trans
        (by show q ≫ (𝟙 U) = q; exact Category.comp_id q)
    have hsnd' : (R.objOf r').snd =
        (((schemeStack U).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩)) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op U')).injective
      rw [← SpaceRep.toBase_app R (op U') r', hto', hobj]
    have hciso : (ν.left.app ⟨op U'⟩).toFunctor.obj
          ((p'.app ⟨op U'⟩).toFunctor.obj
            (show (schemeStack U').toSchPseudofunctor.obj (.mk (op U')) from ⟨⟨𝟙 U'⟩⟩)) ≅
        (p.app ⟨op U'⟩).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩)) :=
      hcomp'.symm ▸ hsnd'.symm ▸ (R.objOf r').iso
    have hcomm : U'.fromSpecResidueField x' ≫ q =
        Spec.map (q.residueFieldMap x') ≫ U.fromSpecResidueField (q x') := by simp
    have heq : ((schemeStack U).toSchPseudofunctor.map
          (U'.fromSpecResidueField x').op.toLoc).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map q.op.toLoc).toFunctor.obj
            (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩)) =
        ((schemeStack U).toSchPseudofunctor.map
          (U'.fromSpecResidueField x' ≫ q).op.toLoc).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩) := by
      apply ULift.ext
      apply congrArg Discrete.mk
      show U'.fromSpecResidueField x' ≫ (q ≫ 𝟙 U) =
        (U'.fromSpecResidueField x' ≫ q) ≫ 𝟙 U
      simp
    exact (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId
        (.mk (op (Spec (U'.residueField x')))))).app _ ≪≫
      (Cat.Hom.toNatIso (ν.left.naturality (U'.fromSpecResidueField x').op.toLoc)).app _ ≪≫
      (W.W.toStack.toSchPseudofunctor.map (U'.fromSpecResidueField x').op.toLoc).toFunctor.mapIso
        hciso ≪≫
      ((Cat.Hom.toNatIso (p.naturality (U'.fromSpecResidueField x').op.toLoc)).app _).symm ≪≫
      eqToIso (congrArg (p.app ⟨op (Spec (U'.residueField x'))⟩).toFunctor.obj heq) ≪≫
      (Cat.Hom.toNatIso (p.naturality (U'.fromSpecResidueField x' ≫ q).op.toLoc)).app _ ≪≫
      eqToIso (congrArg (fun f : Spec (U'.residueField x') ⟶ U =>
        (W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((p.app ⟨op U⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) hcomm) ≪≫
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp
        (U.fromSpecResidueField (q x')).op.toLoc
        (Spec.map (q.residueFieldMap x')).op.toLoc)).app _)
  -- A point of `S` over a point of `U₀` in `W` is the chart point over it.
  have keyA : ∀ (a : StackPoints S.X) (u : U) (hu : u ∈ U₀),
      fν a = ψp u → a = φ (preU' u hu) := by
    intro a u hu hfa
    obtain ⟨⟨T, hT, x⟩, rfl⟩ := StackPoints.exists_rep a
    simp only [StackPoints.mk_eq_quot_mk]
    have hna : fν (StackPoints.mk ⟨T, hT, x⟩) =
        Quot.mk _ (⟨T, hT, (ν.left.app (.mk (op T))).toFunctor.obj x⟩ :
          StackFieldPoint W.W.toStack.toSchPseudofunctor) := hfνmk ⟨T, hT, x⟩
    have hfa' : Quot.mk _ (⟨T, hT, (ν.left.app (.mk (op T))).toFunctor.obj x⟩ :
        StackFieldPoint W.W.toStack.toSchPseudofunctor) = ψp u := hna.symm.trans hfa
    have h2 : ψp u = Quot.mk _ (⟨Spec (U.residueField u),
        ⟨U.residueField u, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (W.W.toStack.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj
          ((p.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))⟩ :
          StackFieldPoint W.W.toStack.toSchPseudofunctor) := by
      show StackPoints.ofScheme p u = _
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
    rw [h2] at hfa'
    obtain ⟨L, hL, i, j, ⟨e⟩⟩ := stackPoints_exact.mp hfa'
    let xL := (S.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj x
    let s : L ⟶ U := j ≫ U.fromSpecResidueField u
    have e1 : (ν.left.app (.mk (op L))).toFunctor.obj xL ≅
        (W.W.toStack.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          ((ν.left.app (.mk (op T))).toFunctor.obj x) :=
      (Cat.Hom.toNatIso (ν.left.naturality i.op.toLoc)).app x
    have e3 : (W.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map
              (U.fromSpecResidueField u).op.toLoc).toFunctor.obj
            ((p.app (.mk (op U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) ≅
        (p.app (.mk (op L))).toFunctor.obj
          (((schemeStack U).toSchPseudofunctor.map s.op.toLoc).toFunctor.obj
            (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩)) := by
      have hmc := (Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapComp
        (U.fromSpecResidueField u).op.toLoc j.op.toLoc)).app
        ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
      have hnat := (Cat.Hom.toNatIso (p.naturality s.op.toLoc)).app
        (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩)
      exact hmc.symm ≪≫ hnat.symm
    have hs : ∀ l : L, s l ∈ U₀ := by
      intro l
      show (j ≫ U.fromSpecResidueField u) l ∈ U₀
      simp [hu]
    have hne : Nonempty L := by
      obtain ⟨K, hK, ⟨eS⟩⟩ := hL
      letI := hK.toField
      obtain ⟨I, hI⟩ := Ideal.exists_maximal K
      exact ⟨eS.inv.base ⟨I, hI.isPrime⟩⟩
    obtain ⟨x', l, hx'q, hx'φ⟩ := pair_key hL xL s hs (e1 ≪≫ e ≪≫ e3) hne
    have hsl : s l = u := by
      show (j ≫ U.fromSpecResidueField u) l = u
      simp
    have hx'u : q x' = u := hx'q.trans hsl
    have hx'eq : x' = preU' u hu := hpreuniq u hu x' hx'u
    have hmk : (Quot.mk _ (⟨L, hL, xL⟩ : StackFieldPoint S.X.toSchPseudofunctor) : StackPoints S.X) =
        (Quot.mk _ (⟨T, hT, x⟩ : StackFieldPoint S.X.toSchPseudofunctor) : StackPoints S.X) := by
      apply StackPoints.mk_eq_of_pullback_iso hL hT hL (𝟙 L) i
      exact (Cat.Hom.toNatIso (S.X.toSchPseudofunctor.mapId (.mk (op L)))).app xL
    rw [← hmk, ← hx'φ, hx'eq]
  -- The image `V` of `U₀` in `|W|`: open, nonempty, irreducible.
  haveI : IrreducibleSpace (StackPoints W.W.toStack) := W.irreducible
  obtain ⟨w0⟩ := (inferInstance : Nonempty (StackPoints W.W.toStack))
  obtain ⟨u0, -⟩ := hψpsurj w0
  have hUne : Nonempty U := ⟨u0⟩
  have hU₀open : IsOpen (U₀ : Set U) := U₀.isOpen
  have hU₀ne : (U₀ : Set U).Nonempty := by
    obtain ⟨u1⟩ := hUne
    have hu1 := _hqWit.dense u1
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    rw [hcon, closure_empty] at hu1
    exact hu1
  let V : Set (StackPoints W.W.toStack) := ψp '' (U₀ : Set U)
  have hVopen : IsOpen V := hψpopen _ hU₀open
  have hVne : V.Nonempty := hU₀ne.image ψp
  have hVirr : IsIrreducible V :=
    ⟨hVne, PreirreducibleSpace.isPreirreducible_univ.open_subset hVopen (Set.subset_univ _)⟩
  let O : Set (StackPoints S.X) := fν ⁻¹' V
  have hOopen : IsOpen O := hVopen.preimage hfνcont'
  have hOφ : φ '' (q ⁻¹ᵁ U₀ : Set U') ⊆ O := by
    rintro _ ⟨x', hx', rfl⟩
    show fν (φ x') ∈ V
    rw [chart_comp]
    exact ⟨q x', hx', rfl⟩
  have hOne : O.Nonempty := by
    obtain ⟨u, hu⟩ := hU₀ne
    have hu' : u ∈ U₀ := hu
    have hmem : preU' u hu' ∈ (q ⁻¹ᵁ U₀ : Set U') := Set.mem_preimage.mpr (Eq.mpr (congrArg (fun x => x ∈ (U₀ : Set U)) (hpre u hu')) hu)
    exact ⟨φ (preU' u hu'), hOφ ⟨preU' u hu', hmem, rfl⟩⟩
  -- The image of an open subset of `U'` contained in `q ⁻¹ᵁ U₀` is open in `U`.
  have hq_image_open : ∀ (B : Set U'), IsOpen B → B ⊆ (q ⁻¹ᵁ U₀ : Set U') →
      IsOpen (q '' B) := by
    intro B hB hBsub
    let eqv := CategoryTheory.asIso (q ∣_ U₀)
    let Bt : Set ↥(q ⁻¹ᵁ U₀) := Subtype.val ⁻¹' B
    have hBt : IsOpen Bt := hB.preimage continuous_subtype_val
    have hopen_hom : IsOpenMap (⇑eqv.hom) := by
      intro s hs
      have hseq : eqv.hom '' s = eqv.inv ⁻¹' s := by
        ext y
        constructor
        · rintro ⟨x, hx, rfl⟩
          have hinv : eqv.inv (eqv.hom x) = x := by simp
          show eqv.inv (eqv.hom x) ∈ s
          rw [hinv]
          exact hx
        · intro hy
          exact ⟨eqv.inv y, hy, by simp⟩
      rw [hseq]
      exact hs.preimage eqv.inv.continuous
    have heq : q '' B = Subtype.val '' (eqv.hom '' Bt) := by
      ext y
      constructor
      · rintro ⟨x', hx'B, rfl⟩
        refine ⟨eqv.hom ⟨x', hBsub hx'B⟩, ⟨⟨x', hBsub hx'B⟩, hx'B, rfl⟩,
          AlgebraicGeometry.morphismRestrict_base_coe q U₀ ⟨x', hBsub hx'B⟩⟩
      · rintro ⟨z, ⟨⟨x', hx'pre⟩, hx'B, rfl⟩, rfl⟩
        exact ⟨x', hx'B, (AlgebraicGeometry.morphismRestrict_base_coe q U₀ ⟨x', hx'pre⟩).symm⟩
    rw [heq]
    exact hU₀open.isOpenMap_subtypeVal _ (hopen_hom _ hBt)
  have hOirr : IsIrreducible O := by
    refine ⟨hOne, ?_⟩
    intro U₁ U₂ hU₁ hU₂ h₁ h₂
    have step : ∀ (Uo : Set (StackPoints S.X)), IsOpen Uo → (O ∩ Uo).Nonempty →
        ∃ B : Set U', IsOpen B ∧ B ⊆ (q ⁻¹ᵁ U₀ : Set U') ∧ B.Nonempty ∧
          (∀ x' ∈ B, φ x' ∈ O ∩ Uo) ∧ IsOpen (ψp '' (q '' B)) ∧
            ψp '' (q '' B) ⊆ V := by
      intro Uo hUo hne
      obtain ⟨a, haO, haUo⟩ := hne
      obtain ⟨y, hy⟩ := hφsurj a
      have hAopen : IsOpen (φ ⁻¹' (O ∩ Uo)) := (hOopen.inter hUo).preimage hφcont
      have hAne : (φ ⁻¹' (O ∩ Uo)).Nonempty :=
        ⟨y, by show φ y ∈ O ∩ Uo; rw [hy]; exact ⟨haO, haUo⟩⟩
      obtain ⟨y₀, hy₀A, hy₀d⟩ := (mem_closure_iff.mp (_hqWit.dense_preimage y))
        (φ ⁻¹' (O ∩ Uo)) hAopen (by show φ y ∈ O ∩ Uo; rw [hy]; exact ⟨haO, haUo⟩)
      refine ⟨φ ⁻¹' (O ∩ Uo) ∩ (q ⁻¹ᵁ U₀ : Set U'),
        hAopen.inter (hU₀open.preimage q.continuous), Set.inter_subset_right,
        ⟨y₀, hy₀A, hy₀d⟩, fun x' hx' => hx'.1, ?_, ?_⟩
      · exact hψpopen _ (hq_image_open _ (hAopen.inter (hU₀open.preimage q.continuous))
          Set.inter_subset_right)
      · rintro _ ⟨_, ⟨x', hx'B, rfl⟩, rfl⟩
        exact ⟨q x', hx'B.2, rfl⟩
    obtain ⟨B₁, hB₁open, hB₁sub, hB₁ne, hB₁φ, hW₁open, hW₁sub⟩ := step U₁ hU₁ h₁
    obtain ⟨B₂, hB₂open, hB₂sub, hB₂ne, hB₂φ, hW₂open, hW₂sub⟩ := step U₂ hU₂ h₂
    have hW₁ne : (V ∩ ψp '' (q '' B₁)).Nonempty := by
      obtain ⟨x', hx'⟩ := hB₁ne
      exact ⟨ψp (q x'), hW₁sub ⟨q x', ⟨x', hx', rfl⟩, rfl⟩, ⟨q x', ⟨x', hx', rfl⟩, rfl⟩⟩
    have hW₂ne : (V ∩ ψp '' (q '' B₂)).Nonempty := by
      obtain ⟨x', hx'⟩ := hB₂ne
      exact ⟨ψp (q x'), hW₂sub ⟨q x', ⟨x', hx', rfl⟩, rfl⟩, ⟨q x', ⟨x', hx', rfl⟩, rfl⟩⟩
    obtain ⟨w, hwV, hw1, hw2⟩ := hVirr.isPreirreducible _ _ hW₁open hW₂open hW₁ne hW₂ne
    obtain ⟨y1, ⟨x₁, hx₁B, rfl⟩, rfl⟩ := hw1
    obtain ⟨y2, ⟨x₂, hx₂B, rfl⟩, h2eq⟩ := hw2
    have hu1O : q x₁ ∈ U₀ := hB₁sub hx₁B
    have hφx₁ : φ x₁ = φ (preU' (q x₁) hu1O) :=
      keyA (φ x₁) (q x₁) hu1O (chart_comp x₁)
    have hφx₂ : φ x₂ = φ (preU' (q x₁) hu1O) := by
      apply keyA (φ x₂) (q x₁) hu1O
      rw [chart_comp, h2eq]
    have hφeq : φ x₁ = φ x₂ := hφx₁.trans hφx₂.symm
    exact ⟨φ x₁, (hB₁φ x₁ hx₁B).1, (hB₁φ x₁ hx₁B).2, hφeq ▸ (hB₂φ x₂ hx₂B).2⟩
  have hφdense : Dense (φ '' (q ⁻¹ᵁ U₀ : Set U')) := by
    intro x
    obtain ⟨y, rfl⟩ := hφsurj x
    have hy : y ∈ closure (q ⁻¹ᵁ U₀ : Set U') := _hqWit.dense_preimage y
    exact image_closure_subset_closure_image hφcont ⟨y, hy, rfl⟩
  have hOdense : Dense O := hφdense.mono hOφ
  have hIrr : IsIrreducible (Set.univ : Set (StackPoints S.X)) := by
    have h := hOirr.closure
    rwa [hOdense.closure_eq] at h
  obtain ⟨x0, -⟩ := hIrr.nonempty
  exact { toPreirreducibleSpace := ⟨hIrr.isPreirreducible⟩, toNonempty := ⟨x0⟩ }

end HodgeAtoms.Stack.IntegralSubstack

