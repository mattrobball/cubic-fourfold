module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.is_finite_type_public.IsFiniteType
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.StackDefinitionBundle

/-!
# The finite-type, Deligne--Mumford and proper stack definition bundle

Split out of `dm_realization/v1.lean` (moved verbatim; names and statements unchanged)
so that its users do not rebuild when the lemmas there change.
-/

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v u₁ v₁

attribute [local instance] CategoryTheory.uliftCategory



/-- Points, topology, finite-type, Deligne–Mumford, separated, universally closed and proper
notions for stacks, and quasi-compactness and quasi-separatedness of morphisms. Points and their
topology are the landed `StackPoints`. For `𝒳` over `B` and `T` over `B`, the base-changed
points are `StackPoints` of the 2-fibre product stack
`twoFibreProductStack 𝒳.toBase (h_T ⟶ h_B)` (`h_T ⟶ h_B` induced by `T ⟶ B`): no separate
quotient, the discreteness of the scheme stacks identifying the compatibility isomorphisms with
the equalities of the maps to `B`. A chart point is `StackPoints.ofScheme` of the
`twoFibreProductLift` of the two maps over `B`; the topology is
`StackPoints.instTopologicalSpace` of that fibre product; the projection is induced by the
second projection `TauCeti.Stack.twoFiberProduct.snd`, followed by the discrete-fibre conversion
to `Points (yoneda.obj T.left)`. The finite-type value is directly `StackOver.IsFiniteType`,
characterised by `StackOver.IsFiniteType.iff_hasFiniteTypeAtlas`. The atlas conditions read the
structure map `U ⟶ B` of a smooth atlas `h_U ⟶ 𝒳` at the identity of `U`; separatedness asks
that `Isom_T(a, b) ⟶ h_T`, the equalizer of the two projections of a space representation (the
pullback along the absolute diagonal `h_T ⟶ h_T × h_T`), is proper for objects `a`, `b` with the
same structure map to `B`; the diagonal condition in (18) uses that same absolute diagonal, with
no base scheme. Deligne–Mumford is the layer's `IsDeligneMumford`. -/
@[blueprint "def.stack_layer.users.dm_realization.v1"]
noncomputable def dmFiniteTypeProperStacks : StackDefinitionBundle.{u} :=
  let baseMap : ∀ {B : Scheme.{u}} (T : Over B),
      StackInGroupoids.Hom (schemeStack T.left) (schemeStack B) := fun {B} T =>
    CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map T.hom)
  let baseChangeStack := fun {B : Scheme.{u}} (𝒳 : StackOver B) (T : Over B) =>
    twoFibreProductStack 𝒳.toBase (baseMap T)
  let BaseChangePoints := fun {B : Scheme.{u}} (𝒳 : StackOver B) (T : Over B) =>
    StackPoints (baseChangeStack 𝒳 T)
  let baseChangePointOfScheme : ∀ {B : Scheme.{u}} (𝒳 : StackOver B) (T W : Over B),
      StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map W.hom))) 𝒳 →
        (W ⟶ T) → W.left → BaseChangePoints 𝒳 T :=
    fun {B} 𝒳 T W p u s =>
      let f : 𝒳.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor := 𝒳.toBase
      let t : (schemeStack T.left).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor :=
        baseMap T
      let pMap : (schemeStack W.left).toSchPseudofunctor ⟶ 𝒳.X.toSchPseudofunctor := p.left
      let uMap : (schemeStack W.left).toSchPseudofunctor ⟶ (schemeStack T.left).toSchPseudofunctor :=
        CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map u.left)
      let θ : @Iso ((schemeStack W.left).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) _
          (pMap ≫ f) (uMap ≫ t) :=
        @eqToIso ((schemeStack W.left).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) _
          (pMap ≫ f) (uMap ≫ t)
          (strongTrans_eq_of_pt fun S x => by
            have hstr := p.str_app S x
            have hw : pt (yoneda.obj W.left) x ≫ W.hom =
                (pt (yoneda.obj W.left) x ≫ u.left) ≫ T.hom := by
              rw [Category.assoc, Over.w u]
            exact hstr.trans hw)
      let liftHom : StackInGroupoids.Hom (schemeStack W.left) (baseChangeStack 𝒳 T) :=
        twoFibreProductLift.{u, u + 1} f t pMap uMap θ
      StackPoints.ofScheme liftHom s
  let baseChangePointsProjection : ∀ {B : Scheme.{u}} (𝒳 : StackOver B) (T : Over B),
      BaseChangePoints 𝒳 T → Points (yoneda.obj T.left) := fun {B} 𝒳 T =>
    let f : 𝒳.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor := 𝒳.toBase
    let t : (schemeStack T.left).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor :=
      baseMap T
    let snd : StackInGroupoids.Hom (baseChangeStack 𝒳 T) (schemeStack T.left) :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t
    let onSnd : StackPoints (baseChangeStack 𝒳 T) → StackPoints (schemeStack T.left) :=
      StackPoints.map (fun a =>
        ⟨a.S, a.isSpecOfField, (snd.app (.mk (op a.S))).toFunctor.obj a.x⟩) (by
        rintro a b h
        obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
        refine StackPoints.rel_iff.mpr ⟨L, hL, i, j, ⟨?_⟩⟩
        exact (Cat.Hom.toNatIso (snd.naturality i.op.toLoc)).symm.app a.x ≪≫
          (snd.app (.mk (op L))).toFunctor.mapIso e ≪≫
          (Cat.Hom.toNatIso (snd.naturality j.op.toLoc)).app b.x)
    let toPoints : StackPoints (schemeStack T.left) → Points (yoneda.obj T.left) :=
      StackPoints.lift (fun a =>
          Points.mk (⟨a.S, a.isSpecOfField, pt (yoneda.obj T.left) a.x⟩ :
            FieldPoint (yoneda.obj T.left)))
        (by
          rintro a b h
          obtain ⟨L, hL, i, j, ⟨e⟩⟩ := StackPoints.rel_iff.mp h
          exact Points.sound ⟨L, hL, i, j, hom_eq (yoneda.obj T.left) e.hom⟩)
    toPoints ∘ onSnd
  let BaseChangeTopology := fun {B : Scheme.{u}} (𝒳 : StackOver B) (T : Over B) =>
    StackPoints.instTopologicalSpace (baseChangeStack 𝒳 T)
  let IsQuasiSeparatedHom' : BaseHomProperty.{u} := fun X T q =>
    ∀ (V : Scheme.{u}) (_ : IsAffine V) (s : yoneda.obj V ⟶ pullback q q),
      IsQuasiCompactHom (pullback.snd (pullback.diagonal q) s)
  let IsLocallyOfFiniteTypeStack' := fun {B : Scheme.{u}} (𝒳 : StackOver B) =>
    IsAlgebraicStack 𝒳.X ∧
      ∃ A : SmoothAtlas 𝒳.X.toSchPseudofunctor, LocallyOfFiniteType (𝒳.atlasStr A)
  let IsSeparatedStack' := fun {B : Scheme.{u}} (𝒳 : StackOver B) =>
    IsAlgebraicStack 𝒳.X ∧ ∀ (T : Scheme.{u})
      (a b : StackInGroupoids.Hom (schemeStack T) 𝒳.X),
      𝒳.str ((a.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
        𝒳.str ((b.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) →
      ∀ R : SpaceRep a b, IsProperHom R.isomToBase
  let IsUniversallyClosedStack' := fun {B : Scheme.{u}} (𝒳 : StackOver B) =>
    ∀ T : Over B,
      @IsClosedMap (BaseChangePoints 𝒳 T) (Points (yoneda.obj T.left))
        (BaseChangeTopology 𝒳 T) inferInstance (baseChangePointsProjection 𝒳 T)
  { fieldPoint := StackFieldPoint
    points := StackPoints
    pointOfScheme := fun _ _ p s => StackPoints.ofScheme p s
    pointsTopology := fun X => StackPoints.instTopologicalSpace X
    baseChangePoints := BaseChangePoints
    baseChangePointOfScheme := baseChangePointOfScheme
    baseChangePointsTopology := BaseChangeTopology
    baseChangePointsProjection := baseChangePointsProjection
    IsLocallyOfFiniteTypeStack := IsLocallyOfFiniteTypeStack'
    IsFiniteTypeStack := StackOver.IsFiniteType
    IsDeligneMumfordStack := IsDeligneMumford
    IsSeparatedStack := IsSeparatedStack'
    IsUniversallyClosedStack := IsUniversallyClosedStack'
    IsProperStack := fun 𝒳 =>
      StackOver.IsFiniteType 𝒳 ∧ IsSeparatedStack' 𝒳 ∧ IsUniversallyClosedStack' 𝒳
    IsQuasiSeparatedHom := IsQuasiSeparatedHom'
    IsQuasiCompactStackHom := fun f => IsRepresentableWith IsQuasiCompactHom f
    IsQuasiSeparatedStackHom := fun f => IsRepresentableWith IsQuasiSeparatedHom' f
    HasQuasiCompactAndQuasiSeparatedDiagonal := fun X =>
      ∀ (T : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack T) X),
        ∃ R : SpaceRep a b,
          IsQuasiCompactHom R.isomToBase ∧ IsQuasiSeparatedHom' R.isomToBase }


end HodgeAtoms.Stack
