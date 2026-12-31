module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.Morphisms.Unramified.Basic
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Torsor.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.functor_map_hom_inv_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.is_stack_public.functor_map_inv_hom_app
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.CategoryTheory.Sites.CommRingCat

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


set_option quotPrecheck false in
local notation "Fibre" X:max T:max => (StackInGroupoids.toSchPseudofunctor X).obj (.mk (op T))
set_option quotPrecheck false in
local notation "restrict" X:max i:max =>
  ((StackInGroupoids.toSchPseudofunctor X).map (Quiver.Hom.op i).toLoc).toFunctor
set_option quotPrecheck false in
local notation "component" p:max T:max => (Pseudofunctor.StrongTrans.app p (.mk (op T))).toFunctor

/-- The naturality square on points associated with a morphism of stacks. -/
def squareZeroLiftComparisonSquare {X S : StackInGroupoids.{u}} {T T' : Scheme.{u}}
    (i : T ⟶ T') (p : StackInGroupoids.Hom X S) :
    CategoricalPullback.CatCommSqOver (component p T) (restrict S i) (Fibre X T') where
  fst := restrict X i
  snd := component p T'
  iso := Cat.Hom.toNatIso (p.naturality i.op.toLoc)




namespace RelativeDmCotangentPresentationMap

variable {X S X' S' : StackInGroupoids.{u}}
    {f : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} {f' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
    {A : RelativeDmCotangentPresentation f} {A' : RelativeDmCotangentPresentation f'}
    {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {h : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {e : g ≫ f ≅ f' ≫ h}
    (P : RelativeDmCotangentPresentationMap A A' g h e)




end RelativeDmCotangentPresentationMap





set_option maxHeartbeats 900000 in
/-- Commutativity of a square of schemes gives the comparison between the two composite
restriction functors on the fibres of a stack. -/
def squareZeroRestrictionSquareIso (X : StackInGroupoids.{u})
    {T T' U U' : Scheme.{u}} {i : T ⟶ T'} {j : U ⟶ U'}
    {a : U ⟶ T} {b : U' ⟶ T'} (w : a ≫ i = j ≫ b) :
    restrict X i ⋙ restrict X a ≅ restrict X b ⋙ restrict X j :=
  (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp i.op.toLoc a.op.toLoc)).symm ≪≫
    eqToIso (congrArg (fun m : U ⟶ T' => restrict X m) w) ≪≫
    Cat.Hom.toNatIso (X.toSchPseudofunctor.mapComp b.op.toLoc j.op.toLoc)

set_option maxHeartbeats 1200000 in
/-- A commutative square of schemes gives a morphism from the cospan
`X(T) ⟶ S(T) ⟵ S(T')`, with arrows `p_T` and restriction along `i`, to the
cospan `X(U) ⟶ S(U) ⟵ S(U')`, with arrows `p_U` and restriction along `j`.
Its components are restriction along `a` on `X`, restriction along `a` on `S`,
and restriction along `b` on `S`. The two natural isomorphisms come from
naturality of `p` and from the commutative square, respectively. -/
def squareZeroLiftingDiagramCospan
    {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}}
    {i : T ⟶ T'} {j : U ⟶ U'} {a : U ⟶ T} {b : U' ⟶ T'}
    (w : a ≫ i = j ≫ b) (p : StackInGroupoids.Hom X S) :
    CatCospanTransform (component p T) (restrict S i) (component p U) (restrict S j) where
  left := restrict X a
  base := restrict S a
  right := restrict S b
  squareLeft := ⟨(Cat.Hom.toNatIso (p.naturality a.op.toLoc)).symm⟩
  squareRight := ⟨squareZeroRestrictionSquareIso S w⟩

set_option maxHeartbeats 1200000 in
/-- For stacks in groupoids over schemes satisfying fppf descent, the categorical pullback of
`component p T` and `restrict S i` is the category of lifting diagrams along `i`. Restricting
its source point, base point, and comparison isomorphism along a commutative square gives a
functor to the category of lifting diagrams along the other side. -/
def squareZeroLiftingDiagramRestriction
    {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}}
    {i : T ⟶ T'} {j : U ⟶ U'} {a : U ⟶ T} {b : U' ⟶ T'}
    (w : a ≫ i = j ≫ b) (p : StackInGroupoids.Hom X S) :
    CategoricalPullback (component p T) (restrict S i) ⥤
      CategoricalPullback (component p U) (restrict S j) :=
  (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    (((CategoricalPullback.CatCommSqOver.transform _).obj (squareZeroLiftingDiagramCospan w p)).obj
      ((CategoricalPullback.toCatCommSqOver _ _ _).obj (𝟭 _)))

set_option maxHeartbeats 1800000 in
/-- Restriction of the diagram induced by an extension agrees with the diagram
induced by its restriction. The components are the restriction-square isomorphism
on the source and pseudonaturality on the base. -/
@[no_expose] def squareZeroLiftComparisonRestrictionIso
    {X S : StackInGroupoids.{u}} {T T' U U' : Scheme.{u}}
    {i : T ⟶ T'} {j : U ⟶ U'} {a : U ⟶ T} {b : U' ⟶ T'}
    (w : a ≫ i = j ≫ b) (p : StackInGroupoids.Hom X S) :
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
      (squareZeroLiftComparisonSquare i p) ⋙ squareZeroLiftingDiagramRestriction w p ≅
      restrict X b ⋙ (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
        (squareZeroLiftComparisonSquare j p) := by
  let n := Cat.Hom.toNatIso (p.naturality b.op.toLoc)
  refine NatIso.ofComponents
    (fun x => CategoricalPullback.mkIso
      ((squareZeroRestrictionSquareIso X w).app x) (n.symm.app x) ?_) ?_
  · -- Apply pseudonaturality for the two composites and the invertible 2-cell
    -- between the two restriction paths.
    simp [squareZeroLiftingDiagramRestriction, squareZeroLiftingDiagramCospan,
      squareZeroLiftComparisonSquare, squareZeroRestrictionSquareIso, n]
    erw [show (CatCommSq.iso (self := (squareZeroLiftingDiagramCospan w p).squareLeft)
        (component p T) (restrict X a) (restrict S a) (component p U)).inv =
        (Cat.Hom.toNatIso (p.naturality a.op.toLoc)).hom from rfl]
    erw [show (CatCommSq.iso (self := (squareZeroLiftingDiagramCospan w p).squareRight)
        (restrict S i) (restrict S b) (restrict S a) (restrict S j)).hom =
        (squareZeroRestrictionSquareIso S w).hom from rfl]
    change (component p U).map ((X.toSchPseudofunctor.mapComp i.op.toLoc a.op.toLoc).inv.toNatTrans.app x ≫
        (eqToIso (congrArg (fun m : U ⟶ T' => restrict X m) w)).hom.app x ≫
        (X.toSchPseudofunctor.mapComp b.op.toLoc j.op.toLoc).hom.toNatTrans.app x) ≫
        (p.naturality j.op.toLoc).hom.toNatTrans.app ((restrict X b).obj x) = _
    change _ = ((p.naturality a.op.toLoc).hom.toNatTrans.app ((restrict X i).obj x) ≫
        (restrict S a).map ((p.naturality i.op.toLoc).hom.toNatTrans.app x) ≫
        (squareZeroRestrictionSquareIso S w).hom.app ((component p T').obj x)) ≫
        (restrict S j).map ((p.naturality b.op.toLoc).inv.toNatTrans.app x)
    -- Pseudonaturality along a composite, at a point, solved for the second cell.
    have hA : ∀ {A₁ A₂ A₃ : LocallyDiscrete Scheme.{u}ᵒᵖ} (f : A₁ ⟶ A₂) (g : A₂ ⟶ A₃)
        (y : X.toSchPseudofunctor.obj A₁),
        (p.naturality g).hom.toNatTrans.app ((X.toSchPseudofunctor.map f).toFunctor.obj y) =
          (p.app A₃).toFunctor.map ((X.toSchPseudofunctor.mapComp f g).inv.toNatTrans.app y) ≫
            (p.naturality (f ≫ g)).hom.toNatTrans.app y ≫
            (S.toSchPseudofunctor.mapComp f g).hom.toNatTrans.app ((p.app A₁).toFunctor.obj y) ≫
            (S.toSchPseudofunctor.map g).toFunctor.map ((p.naturality f).inv.toNatTrans.app y) := by
      intro A₁ A₂ A₃ f g y
      have h := congrArg (fun t => t.toNatTrans.app y) (p.naturality_comp f g)
      simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
        Cat.associator_hom_app, Cat.associator_inv_app, eqToHom_refl, Category.id_comp,
        Category.comp_id] at h
      rw [reassoc_of% h, ← CategoryTheory.Functor.map_comp_assoc,
        Cat.Hom.inv_hom_id_toNatTrans_app, CategoryTheory.Functor.map_id, Category.id_comp,
        ← CategoryTheory.Functor.map_comp, Cat.Hom.hom_inv_id_toNatTrans_app,
        CategoryTheory.Functor.map_id]
      simp
    -- Naturality cells at equal one-morphisms agree after transport.
    have hB : ∀ {A₁ A₂ : LocallyDiscrete Scheme.{u}ᵒᵖ} {f f' : A₁ ⟶ A₂} (h : f = f')
        (y : X.toSchPseudofunctor.obj A₁),
        (p.naturality f).hom.toNatTrans.app y ≫
            (eqToIso (congrArg (fun m => (S.toSchPseudofunctor.map m).toFunctor) h)).hom.app
              ((p.app A₁).toFunctor.obj y) =
          (p.app A₂).toFunctor.map
              ((eqToIso (congrArg (fun m => (X.toSchPseudofunctor.map m).toFunctor) h)).hom.app y) ≫
            (p.naturality f').hom.toNatTrans.app y := by
      intro A₁ A₂ f f' h y
      subst h
      simp
    rw [hA b.op.toLoc j.op.toLoc x, hA i.op.toLoc a.op.toLoc x]
    have hB' := hB (f := i.op.toLoc ≫ a.op.toLoc) (f' := b.op.toLoc ≫ j.op.toLoc)
      (congrArg (fun m : U ⟶ T' => (Quiver.Hom.op m).toLoc) w) x
    simp [squareZeroRestrictionSquareIso]
    first
      | rw [reassoc_of% hB']
      | erw [reassoc_of% hB']
  · intro x y f
    ext
    · exact (squareZeroRestrictionSquareIso X w).hom.naturality f
    · exact n.inv.naturality f


section

universe w












end





section RingedIsoHelpers

universe w




end RingedIsoHelpers









section

universe w




end

section




end




section DerivedDifference




end DerivedDifference

section TopDegreePullback

universe w






end TopDegreePullback





section DmDiagonal







end DmDiagonal

section BaseChangedLiftingProblem
















end BaseChangedLiftingProblem

end HodgeAtoms.Stack
