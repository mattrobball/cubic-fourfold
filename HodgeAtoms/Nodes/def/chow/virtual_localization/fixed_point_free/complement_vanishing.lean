module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.finite_stabilizer_part
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.unit_torsor_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.cartesian_point_range
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_lifts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.stratum_sets
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence

public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Stacks.AlgebraicGeometry Stacks.Groupoids
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack
universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The points of a closed substack whose objects are the values of a map are the points in the
image of the map. -/
theorem range_inclusionOver_eq_of_objects {B : Scheme.{u}} {X Y : StackOver B}
    (f : StackOver.Hom X Y) (Z : ClosedSubstack Y.X)
    (hZ : ∀ (U : Scheme.{u}) (z : Y.X.toSchPseudofunctor.obj ⟨op U⟩),
      Z.objects.prop ⟨op U⟩ z ↔ ∃ y : X.X.toSchPseudofunctor.obj ⟨op U⟩,
        Nonempty ((f.left.app ⟨op U⟩).toFunctor.obj y ≅ z)) :
    Set.range (stackPointsMap (Z.inclusionOver Y).left) = Set.range (stackPointsMap f.left) := by
  ext q
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨⟨V, hT, ⟨w, hw⟩⟩, rfl⟩ := Quot.exists_rep w
    obtain ⟨y, ⟨e⟩⟩ := (hZ V w).mp hw
    refine ⟨Quot.mk _ ⟨V, hT, y⟩, (stackPointsMap_mk f.left V hT y).trans (Eq.trans ?_
      (stackPointsMap_mk (Z.inclusionOver Y).left V hT ⟨w, hw⟩).symm)⟩
    exact Quot.sound ⟨V, hT, 𝟙 V, 𝟙 V,
      ⟨(Y.X.toSchPseudofunctor.map (𝟙 V).op.toLoc).toFunctor.mapIso e⟩⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨⟨V, hT, y⟩, rfl⟩ := Quot.exists_rep y
    exact ⟨Quot.mk _ ⟨V, hT, ⟨_, (hZ V _).mpr ⟨y, ⟨Iso.refl _⟩⟩⟩⟩,
      (stackPointsMap_mk (Z.inclusionOver Y).left V hT _).trans
        (stackPointsMap_mk f.left V hT y).symm⟩

/-- The total space of the torsor of a good pair is a smooth separated scheme of finite type. -/
theorem goodPair_torsor_smooth {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {c : ℕ}
    (a : EdidinGrahamGoodPair G c) :
    Smooth a.torsorObject.E.hom ∧ IsSeparated a.torsorObject.E.hom ∧
      QuasiCompact a.torsorObject.E.hom := by
  let _ := a.action
  change Smooth a.openTorsor.E.hom ∧ IsSeparated a.openTorsor.E.hom ∧
    QuasiCompact a.openTorsor.E.hom
  have := a.isOpen
  have h : a.openTorsor.E.hom = a.openTorsor.eps.left ≫
      (AffineSpace (ULift.{u} (Fin a.dimension)) (Spec (CommRingCat.of k)) ↘
        Spec (CommRingCat.of k)) := a.openTorsor.eps.w.symm
  have hn : IsLocallyNoetherian (AffineSpace (ULift.{u} (Fin a.dimension))
      (Spec (CommRingCat.of k))) :=
    LocallyOfFiniteType.isLocallyNoetherian (AffineSpace (ULift.{u} (Fin a.dimension))
      (Spec (CommRingCat.of k)) ↘ Spec (CommRingCat.of k))
  have key : ∀ {Z A : Scheme.{u}} (g : Z ⟶ A) [IsLocallyNoetherian A] [IsOpenImmersion g],
      QuasiCompact g := fun g _ _ => inferInstance
  have hq : QuasiCompact a.openTorsor.eps.left := @key _ _ _ hn a.isOpen
  rw [h]
  exact ⟨inferInstance, inferInstance, inferInstance⟩

/-- When a chart of the target quotient away from the source quotient has locally quasi-finite
stabilizer, the complement of the source mixed space in the target mixed space has zero rational
Chow groups below the dimension of the pair. -/
theorem rationalChow_openComplement_subsingleton_of_chart (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val) (f : A.action ⟶ B.action)
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (T).X (Over.mk (𝟙 S))).X)
    (ht : ∀ (V : Scheme.{u}) (x : V ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
            ⟨V, (t.app ⟨op V⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice (T).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
    {U : Over S} [IsSeparated U.hom] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom]
    (c : StackInGroupoids.Hom (schemeStack U.left) (stackActionQuotient T Y B).X)
    (hs : IsRepresentableWith (HoldsViaSome @Smooth) c)
    (he : IsRepresentableWith (HoldsViaSome @Surjective) c)
    (θ : Nonempty (@Iso ((schemeStack U.left).toSchPseudofunctor ⟶
      (quotientStackOver (T).X (Over.mk (𝟙 S))).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (c.vcomp (stackActionQuotientForget T Y B).left) ((schemeStackMap U.hom).vcomp t)))
    (G : GroupoidScheme S) (o : G.objects ⟶ U) [IsOpenImmersion o.left]
    (ho : ∀ x, x ∈ Set.range o.left ↔ StackPoints.ofScheme c x ∉
      Set.range (stackPointsMap (stackActionQuotientMap T X Y A B f).left))
    (hG : IsTwoCartesian (schemeStackMap G.source.left) (schemeStackMap G.target.left)
      ((schemeStackMap o.left).vcomp c) ((schemeStackMap o.left).vcomp c))
    [QuasiCompact G.source.left] [Smooth G.source.left] [Smooth G.target.left]
    [LocallyQuasiFinite (stabilizer G).hom]
    {v d : ℤ} (a : EdidinGrahamStablePair (K := k) r v d)
    (hY : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget T Y B)))
    (Z : ClosedSubstack (a.mixed (stackActionQuotientForget T Y B)).X)
    (hZ : ∀ (V : Scheme.{u})
      (z : (a.mixed (stackActionQuotientForget T Y B)).X.toSchPseudofunctor.obj ⟨op V⟩),
      Z.objects.prop ⟨op V⟩ z ↔
        ∃ y : (a.mixed (stackActionQuotientForget T X A)).X.toSchPseudofunctor.obj ⟨op V⟩,
          Nonempty (((stackActionMixedQuotientMapAlong T X A a.classifying Y B f).left.app
            ⟨op V⟩).toFunctor.obj y ≅ z))
    (i : ℤ) (hi : i < a.pair.dimension) :
    Subsingleton (rationalChowGroup
      (Z.openComplement (a.mixed (stackActionQuotientForget T Y B))).1.X i) := by
  have := splitTorus_smooth (k := k) r
  have hW : IsSeparatedDMFiniteType
      (Z.openComplement (a.mixed (stackActionQuotientForget T Y B))).1 := by
    obtain ⟨-, hU, -⟩ := chowLocalizationSequence _ Z hY
    exact hU
  obtain ⟨hEs, hEp, hEq⟩ := goodPair_torsor_smooth a.pair
  have hE := isTwoCartesian_torsor_of_trivial T t ht a.pair.torsorObject a.classifying.left
    a.classifies
  have hsq := stackActionMixedQuotientMapAlong_isTwoCartesian T X A a.classifying Y B f
  have hr := range_inclusionOver_eq_of_objects
    (stackActionMixedQuotientMapAlong T X A a.classifying Y B f) Z hZ
  have hp (z : StackPoints (a.mixed (stackActionQuotientForget T Y B)).X) :
      stackPointsMap (a.toQuotient (stackActionQuotientForget T Y B)).left z ∉
        Set.range (stackPointsMap (stackActionQuotientMap T X Y A B f).left) ↔
      z ∉ Set.range (stackPointsMap
        (Z.inclusionOver (a.mixed (stackActionQuotientForget T Y B))).left) :=
    (not_congr (stackPointsMap_mem_range_iff_of_isTwoCartesian _ _ _ _ hsq z)).trans
      (not_congr (iff_of_eq (congrArg (fun s : Set (StackPoints _) => z ∈ s) hr.symm)))
  refine rationalChow_subsingleton_of_finite_stabilizer_part a (stackActionQuotientForget T Y B) t
    a.pair.torsorObject.E a.pair.torsorObject.π hE c hs he θ
    (Set.range (stackPointsMap (stackActionQuotientMap T X Y A B f).left))ᶜ G o ho hG hW
    (Z.openComplement _).2 ?_ ?_ ?_ i hi
  · intro b
    exact ⟨inferInstanceAs ((Z.openComplementObjects _).prop b).ι.Full,
      inferInstanceAs ((Z.openComplementObjects _).prop b).ι.Faithful⟩
  · intro x
    refine (hp _).mpr ?_
    have hx : stackPointsMap (Z.openComplement _).2.left x ∈
        Set.range (stackPointsMap (Z.openComplement _).2.left) := ⟨x, rfl⟩
    rw [range_openComplement_eq] at hx
    exact hx
  · intro N _ n hn
    exact liftOpenComplement_of_points Z n fun x => (hp _).mp (hn x)

end HodgeAtoms.Stack
