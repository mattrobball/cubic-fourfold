module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import Mathlib.Algebra.Category.Ring.Topology
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.atlas_base_change
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.flat_pure_dimension_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.closed_substack_inverse_image_scheme_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack_of_representable
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.FiniteTypeLocalAtSource

public section

set_option autoImplicit false

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- In a 2-Cartesian square presenting the pull-back of a closed substack `V` along a map `t`
from a scheme by a scheme map `ι`, the two composites agree on every point of `J`, and a
point of `U` is sent into `V` exactly when it factors through `ι`. -/
private theorem closedSubstack_chart_points {B : Scheme.{u}} {X : StackOver B}
    (V : ClosedSubstack X.X) {U J : Scheme.{u}}
    (t : StackInGroupoids.Hom (schemeStack U) X.X) (ι : J ⟶ U)
    (r : StackInGroupoids.Hom (schemeStack J) V.toStack)
    (hsq : IsTwoCartesian r (HodgeAtoms.schemeStackMap ι) (V.inclusionOver X).left t)
    (T : Scheme.{u}) :
    (∀ w : T ⟶ J, Nonempty
      (((V.inclusionOver X).left.app ⟨op T⟩).toFunctor.obj
          ((r.app ⟨op T⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ J)) from ⟨⟨w⟩⟩)) ≅
        (t.app ⟨op T⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨w ≫ ι⟩⟩))) ∧
    (∀ v : T ⟶ U, V.objects.prop ⟨op T⟩ ((t.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨v⟩⟩)) ↔
      ∃ w : T ⟶ J, w ≫ ι = v) := by
  obtain ⟨cell, hlift⟩ := hsq.exists_lift_isEquivalence
  have happ : ∀ w : T ⟶ J, ((HodgeAtoms.schemeStackMap ι).app ⟨op T⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ J)) from ⟨⟨w⟩⟩) =
      (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨w ≫ ι⟩⟩) := fun w =>
    schemeStackMap_app_obj_point ι (b := op T) w
  have hiso : ∀ w : T ⟶ J, Nonempty
      (((V.inclusionOver X).left.app ⟨op T⟩).toFunctor.obj
          ((r.app ⟨op T⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ J)) from ⟨⟨w⟩⟩)) ≅
        (t.app ⟨op T⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨w ≫ ι⟩⟩)) := fun w =>
    ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell ⟨op T⟩)).app
        (show ULift.{u + 1} (Discrete (T ⟶ J)) from ⟨⟨w⟩⟩) ≪≫
      (t.app ⟨op T⟩).toFunctor.mapIso (eqToIso (happ w))⟩
  refine ⟨hiso, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · let d : CategoricalPullback ((V.inclusionOver X).left.app ⟨op T⟩).toFunctor
        (t.app ⟨op T⟩).toFunctor :=
      ⟨⟨(t.app ⟨op T⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨v⟩⟩), hv⟩,
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨v⟩⟩), Iso.refl _⟩
    have := hlift (op T)
    let L := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (V.inclusionOver X).left t r
      (HodgeAtoms.schemeStackMap ι) cell).app ⟨op T⟩).toFunctor
    have : L.IsEquivalence := hlift (op T)
    let z := L.objPreimage d
    let e : L.obj z ≅ d := L.objObjPreimageIso d
    let w : T ⟶ J := (show ULift.{u + 1} (Discrete (T ⟶ J)) from z).down.as
    refine ⟨w, ?_⟩
    have h2 : ((HodgeAtoms.schemeStackMap ι).app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ J)) from ⟨⟨w⟩⟩) ⟶
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨v⟩⟩) := e.hom.snd
    exact (congrArg (fun y => y.down.as) (happ w)).symm.trans (Discrete.eq_of_hom h2)
  · rintro ⟨w, rfl⟩
    obtain ⟨e⟩ := hiso w
    have := V.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩
    exact (V.objects.prop ⟨op T⟩).prop_of_iso e
      ((r.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ J)) from ⟨⟨w⟩⟩)).property

/-- A flat morphism of pure relative dimension `s` shifts the geometric-point dimension of a
pure-dimensional closed substack by `s`. -/
@[blueprint "dm_closed_substack_flat_pullback_dimension"]
theorem dmClosedSubstackFlatPullbackDimension
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))} {s : ℕ} {n : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y)
    (flat : IsFlatMorphismDMStacks f.left)
    (pure : IsPureRelativeDimensionDMStacks f.left s)
    (Z : ClosedSubstack Y.X)
    (dim : ∀ x : GeometricPoint (Z.toStackOver Y).X, HasDimensionAt (Z.toStackOver Y) x n) :
    ∀ x : GeometricPoint ((Z.inverseImage f.left).toStackOver X).X,
      HasDimensionAt ((Z.inverseImage f.left).toStackOver X) x (n + (s : ℤ)) := by
  classical
  have smooth_of_etale : ∀ {F G : SchPseudofunctor.{u}} (q : F.StrongTrans G),
      IsRepresentableWith (HoldsViaSome @Etale) q →
      IsRepresentableWith (HoldsViaSome @Smooth) q := fun q hq => by
    refine ⟨hq.1, hq.2.1, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hq.2.2 T t
    exact ⟨R, π, inferInstance⟩
  -- The underlying morphism of stacks, typed as such.
  obtain ⟨g, hg⟩ : ∃ g : StackInGroupoids.Hom X.X Y.X, g = f.left := ⟨_, rfl⟩
  have hgstr : ∀ (T : Scheme.{u}) (y : X.X.toSchPseudofunctor.obj (.mk (op T))),
      Y.str ((g.app (.mk (op T))).toFunctor.obj y) = X.str y := fun T y => by
    rw [hg]
    exact f.str_app T y
  rw [← hg] at flat pure ⊢
  intro x
  -- An étale atlas of `Y` and the induced atlas of `X`.
  obtain ⟨V, a, haE, haS⟩ := hY.1.exists_etale_atlas
  obtain ⟨⟨U', p, hpE, hpS⟩, hpure⟩ := pure V a
  have hflat := flat V a U' p hpE hpS
  have hpure' := hpure U' p hpE hpS
  obtain ⟨h, hh, hflat, hpure'⟩ : ∃ h : U' ⟶ V, yoneda.map h = homOfStrongTrans
      (X := yoneda.obj U') (Y := yoneda.obj V)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g a)) ∧
      Flat h ∧ PureRelativeDimension s h := ⟨_, yoneda.map_preimage _, hflat, hpure'⟩
  obtain ⟨a', ha'⟩ : ∃ a' : StackInGroupoids.Hom (schemeStack U') X.X,
      a' = Pseudofunctor.StrongTrans.vcomp p
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g a) := ⟨_, rfl⟩
  have ha'E : IsRepresentableWith (HoldsViaSome @Etale) a' := by
    rw [ha']
    exact compositionRepresentableEtale p _ hpE
      (twoFibreProductFst_isRepresentableWith g a haE)
  have ha'S : IsRepresentableWith (HoldsViaSome @Surjective) a' := by
    rw [ha']
    exact compositionRepresentableSurjective p _ hpE hpS
      (twoFibreProductFst_isRepresentableWith g a haS)
  have hcomm : ∀ (T : Scheme.{u}) (t : T ⟶ U'), Nonempty
      ((g.app ⟨op T⟩).toFunctor.obj ((a'.app ⟨op T⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ U')) from ⟨⟨t⟩⟩)) ≅
        (a.app ⟨op T⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ V)) from ⟨⟨t ≫ h⟩⟩)) := by
    intro T t
    subst ha'
    let c : CategoricalPullback (g.app ⟨op T⟩).toFunctor (a.app ⟨op T⟩).toFunctor :=
      (p.app ⟨op T⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ U')) from ⟨⟨t⟩⟩)
    have h1 : (homOfStrongTrans (X := yoneda.obj U') (Y := yoneda.obj V)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g a))).app (op T) t =
        t ≫ h := by
      rw [← hh]
      rfl
    have h4 := homOfStrongTrans_app (X := yoneda.obj U') (Y := yoneda.obj V)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} g a)) (op T) t
    have hsnd : c.snd = (show ULift.{u + 1} (Discrete (T ⟶ V)) from ⟨⟨t ≫ h⟩⟩) :=
      (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj V) (op T)).injective (h4.symm.trans h1)
    exact ⟨c.iso ≪≫ (a.app ⟨op T⟩).toFunctor.mapIso (eqToIso hsnd)⟩
  -- Charts of the closed substack and of its inverse image.
  obtain ⟨ZV, j, b, hj, hsqZ⟩ := closedSubstackInverseImageSchemeRep (X := Y) Z V a
  obtain ⟨W, j', c, hj', hsqW⟩ :=
    closedSubstackInverseImageSchemeRep (X := X) (Z.inverseImage g) U' a'
  have hbE := isRepresentableWith_fst_of_isTwoCartesian hsqZ haE
  have hbS := isRepresentableWith_fst_of_isTwoCartesian hsqZ haS
  have hcE := isRepresentableWith_fst_of_isTwoCartesian hsqW ha'E
  have hcS := isRepresentableWith_fst_of_isTwoCartesian hsqW ha'S
  have hZpts := closedSubstack_chart_points Z a j b hsqZ
  have hWpts := closedSubstack_chart_points (Z.inverseImage g) a' j' c hsqW
  have hiff : ∀ (T : Scheme.{u}) (t : T ⟶ U'),
      (∃ w : T ⟶ W, w ≫ j' = t) ↔ (∃ z : T ⟶ ZV, z ≫ j = t ≫ h) := by
    intro T t
    rw [← (hWpts T).2 t, ← (hZpts T).2 (t ≫ h), ClosedSubstack.mem_inverseImage_iff]
    obtain ⟨e⟩ := hcomm T t
    have := Z.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms ⟨op T⟩
    exact (Z.objects.prop ⟨op T⟩).prop_iff_of_iso e
  obtain ⟨q, hq⟩ : ∃ q : W ⟶ ZV, q ≫ j = j' ≫ h :=
    (hiff W j').mp ⟨𝟙 W, Category.id_comp _⟩
  have sq : IsPullback j' q h j := by
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hq.symm
      (fun s => ((hiff s.pt s.fst).mpr ⟨s.snd, s.condition.symm⟩).choose)
      (fun s => ((hiff s.pt s.fst).mpr ⟨s.snd, s.condition.symm⟩).choose_spec)
      (fun s => ?_) (fun s m hm _ => ?_))
    · rw [← cancel_mono j, Category.assoc, hq, ← Category.assoc,
        ((hiff s.pt s.fst).mpr ⟨s.snd, s.condition.symm⟩).choose_spec]
      exact s.condition
    · rw [← cancel_mono j', hm]
      exact ((hiff s.pt s.fst).mpr ⟨s.snd, s.condition.symm⟩).choose_spec.symm
  -- Structure maps to `Spec K`.
  obtain ⟨gV, hgV⟩ := IntegralSubstack.exists_atlas_str_comp Y a
  obtain ⟨gU, hgU⟩ := IntegralSubstack.exists_atlas_str_comp X a'
  have lft_stack : ∀ S : StackOver (Spec (CommRingCat.of K)),
      dmFiniteTypeProperStacks.IsFiniteTypeStack S →
      dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack S := fun S hS => by
    obtain ⟨hAlg, A, -, hA⟩ := (dmFiniteTypeProperStacks_isFiniteTypeStack_iff S).mp hS
    exact (dmFiniteTypeProperStacks_isLocallyOfFiniteTypeStack_iff S).mpr ⟨hAlg, A, hA⟩
  have hgVl : LocallyOfFiniteType gV := by
    have := chartStr_locallyOfFiniteType Y (lft_stack Y hY.2.2) a (smooth_of_etale a haE)
    rwa [hgV, Category.id_comp] at this
  have hgUl : LocallyOfFiniteType gU := by
    have := chartStr_locallyOfFiniteType X (lft_stack X hX.2.2) a' (smooth_of_etale a' ha'E)
    rwa [hgU, Category.id_comp] at this
  have hgUV : gU = h ≫ gV := by
    obtain ⟨e⟩ := hcomm U' (𝟙 U')
    have h2 : Y.str ((g.app ⟨op U'⟩).toFunctor.obj ((a'.app ⟨op U'⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U' ⟶ U')) from ⟨⟨𝟙 U'⟩⟩))) =
        Y.str ((a.app ⟨op U'⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U' ⟶ V)) from ⟨⟨𝟙 U' ≫ h⟩⟩)) :=
      Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (Spec (CommRingCat.of K)))
        ((Y.toBase.app ⟨op U'⟩).toFunctor.map e.hom)
    have h3 := (hgstr U' _).symm.trans h2
    rw [hgU, hgV, Category.id_comp, Category.id_comp] at h3
    exact h3
  have hhl : LocallyOfFiniteType h :=
    Stacks.AlgebraicGeometry.LocallyOfFiniteType.of_comp (g := gV) (hgUV ▸ hgUl)
  have : AlgebraicGeometry.IsClosedImmersion j := hj
  have : AlgebraicGeometry.IsClosedImmersion j' := hj'
  have hqflat : Flat q := MorphismProperty.of_isPullback (P := @Flat) sq hflat
  have hqlft : LocallyOfFiniteType q :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) sq hhl
  have hqpure : TauCeti.AlgebraicGeometry.PureRelativeDimension s q :=
    TauCeti.AlgebraicGeometry.PureRelativeDimension.of_isPullback sq
  obtain ⟨gZ, hgZ⟩ : ∃ gZ : ZV ⟶ Spec (CommRingCat.of K), gZ = j ≫ gV := ⟨_, rfl⟩
  obtain ⟨gW, hgW⟩ : ∃ gW : W ⟶ Spec (CommRingCat.of K), gW = j' ≫ gU := ⟨_, rfl⟩
  have hgZl : LocallyOfFiniteType gZ := by rw [hgZ]; infer_instance
  have hgWl : LocallyOfFiniteType gW := by rw [hgW]; infer_instance
  have hbstr : ∀ (T : Scheme.{u}) (w : T ⟶ ZV), (Z.toStackOver Y).str
      ((b.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ ZV)) from ⟨⟨w⟩⟩)) = w ≫ gZ := by
    intro T w
    obtain ⟨e⟩ := (hZpts T).1 w
    have h5 := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (Spec (CommRingCat.of K)))
      ((Y.toBase.app ⟨op T⟩).toFunctor.map e.hom)
    refine ((Z.inclusionOver Y).str_app T _).symm.trans (h5.trans ((hgV T (w ≫ j)).trans ?_))
    rw [hgZ, Category.assoc]
  have hcstr : ∀ (T : Scheme.{u}) (w : T ⟶ W),
      ((Z.inverseImage g).toStackOver X).str
      ((c.app ⟨op T⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ W)) from ⟨⟨w⟩⟩)) = w ≫ gW := by
    intro T w
    obtain ⟨e⟩ := (hWpts T).1 w
    have h5 := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (Spec (CommRingCat.of K)))
      ((X.toBase.app ⟨op T⟩).toFunctor.map e.hom)
    refine (((Z.inverseImage g).inclusionOver X).str_app T _).symm.trans
      (h5.trans ((hgU T (w ≫ j')).trans ?_))
    rw [hgW, Category.assoc]
  let pZ : StackOver.Hom ⟨schemeStack ZV, schemeStackMap gZ⟩ (Z.toStackOver Y) :=
    StackOver.Hom.mk' b fun T y => by
      obtain ⟨⟨w⟩⟩ := y
      exact (hbstr T w).trans (congrArg (pt (yoneda.obj (Spec (CommRingCat.of K))))
        (schemeStackMap_app_obj_point gZ (b := op T) w)).symm
  let pW : StackOver.Hom ⟨schemeStack W, schemeStackMap gW⟩
      ((Z.inverseImage g).toStackOver X) :=
    StackOver.Hom.mk' c fun T y => by
      obtain ⟨⟨w⟩⟩ := y
      exact (hcstr T w).trans (congrArg (pt (yoneda.obj (Spec (CommRingCat.of K))))
        (schemeStackMap_app_obj_point gW (b := op T) w)).symm
  have hZalg : IsAlgebraicStack (Z.toStackOver Y).X := by
    have hi := (isClosedImmersion_iff_isRepresentableWith _).mp
      (show HodgeAtoms.Stack.IsClosedImmersion (Z.inclusionOver Y).left from
        Z.isClosedImmersion)
    refine isAlgebraicStack_of_representable (Z.inclusionOver Y).left
      ⟨hi.1, hi.2.1, fun T t => ?_⟩ hY.1.isAlgebraicStack
    obtain ⟨R, -⟩ := hi.2.2 T t
    exact ⟨R, trivial⟩
  -- Lift the geometric point to the chart and measure on both charts.
  let A : SmoothAtlas ((Z.inverseImage g).toStackOver X).X.toSchPseudofunctor :=
    ⟨W, c, smooth_of_etale c hcE, hcS⟩
  obtain ⟨ι, ⟨φ⟩⟩ := A.lift_geometricPoint x.K
    ((x.point.app ⟨op (Spec (.of x.K))⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (Spec (.of x.K) ⟶ Spec (.of x.K))) from ⟨⟨𝟙 _⟩⟩))
  change Spec (.of x.K) ⟶ W at ι
  let z : GeometricPoint (Z.toStackOver Y).X :=
    { K := x.K
      instField := x.instField
      instIsAlgClosed := x.instIsAlgClosed
      point := Pseudofunctor.StrongTrans.vcomp (schemeStackMap (ι ≫ q)) b }
  have hzpt : ((schemeStackMap (ι ≫ q)).app ⟨op (Spec (.of x.K))⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (Spec (.of x.K) ⟶ Spec (.of x.K))) from ⟨⟨𝟙 _⟩⟩) =
      (show ULift.{u + 1} (Discrete (Spec (.of x.K) ⟶ ZV)) from ⟨⟨ι ≫ q⟩⟩) :=
    (schemeStackMap_app_obj_point (ι ≫ q) (b := op (Spec (.of x.K))) (𝟙 _)).trans
      (congrArg (fun g : Spec (.of x.K) ⟶ ZV =>
        (show ULift.{u + 1} (Discrete (Spec (.of x.K) ⟶ ZV)) from ⟨⟨g⟩⟩)) (Category.id_comp _))
  obtain ⟨m, hm, hnm⟩ := topologicalKrullDimAt_eq_of_hasDimensionAt_etale_atlas
    (Z.toStackOver Y) hZalg (Over.mk gZ) pZ hgZl hbE hbS z (dim z) (ι ≫ q)
    ((b.app ⟨op (Spec (.of x.K))⟩).toFunctor.mapIso (eqToIso hzpt.symm))
  have hdimW : Stacks.topologicalKrullDimAt W (ι (IsLocalRing.closedPoint x.K)) =
      (((m + s : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    have hm' : Stacks.topologicalKrullDimAt ZV (q (ι (IsLocalRing.closedPoint x.K))) =
        ((m : ℕ∞) : WithBot ℕ∞) := hm
    rw [topologicalKrullDimAt_eq_add_of_flat_pure (s := s) q gZ, hm']
    push_cast
    rfl
  have key := hasDimensionAt_of_etale_atlas_lift ((Z.inverseImage g).toStackOver X)
    (Over.mk gW) pW hgWl hcE hcS x ι φ (m + s) hdimW
  rw [hnm]
  push_cast at key
  exact key

end HodgeAtoms.Stack
