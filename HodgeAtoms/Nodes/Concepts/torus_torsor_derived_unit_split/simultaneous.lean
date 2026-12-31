module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.lam
public import Mathlib.CategoryTheory.Sites.Descent.IsPrestack
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.chart_fibre
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.equivariant_change
import Mathlib.Tactic.Choose

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open TauCeti.AlgebraicGeometry.Spaces CartesianMonoidalCategory MonoidalCategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option backward.isDefEq.respectTransparency false
/-- Choose torsor charts over a family of scheme charts so that all arrows
between base charts lift to equivariant changes of presentation. -/
theorem simultaneous_torsor_charts {S : Scheme.{u}} {I : Type*}
    (H : Over S) [GrpObj H] [IsCommMonObj H] [IsAffineHom H.hom]
    [Flat H.hom] [LocallyOfFinitePresentation H.hom]
    (U : I → Scheme.{u}) (r : ∀ i, U i ⟶ S)
    (a : QuotientStackObj H (Over.mk (𝟙 S)) (Over.mk (𝟙 S)))
    (b : ∀ i, QuotientStackObj H (Over.mk (𝟙 S)) (Over.mk (r i)))
    {P Z : StackInGroupoids.{u}} (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (q : P.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (v : ∀ i, (schemeStack (U i)).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (D : ∀ i, SpaceRep q (v i)) :
    let F := quotientSlice H (Over.mk (𝟙 S))
    ∀ (z : Z.toSchPseudofunctor ⟶ sliceExtension F)
      (e : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (_ : SliceExtension.mk (F := F) (𝟙 S) a = (e.app ⟨op S⟩).toFunctor.obj ⟨⟨𝟙 S⟩⟩)
      (_ : ∀ i, SliceExtension.mk (F := F) (r i) (b i) =
        ((v i ≫ z).app ⟨op (U i)⟩).toFunctor.obj ⟨⟨𝟙 (U i)⟩⟩)
      (L : P.toSchPseudofunctor ⟶ twoFiberProduct.{u+1,u} z e)
      (θ : q ≅ L ≫ twoFiberProduct.fst.{u+1,u} z e)
      (_ : ∀ A : Scheme.{u}ᵒᵖ, (L.app ⟨A⟩).toFunctor.IsEquivalence),
    let V (i : I) : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj (U i), v i, hv i⟩
    ∃ (W : I → Over S) (π : ∀ i, W i ⟶ Over.mk (r i)) (act : ∀ i, ModObj H (W i))
      (_ : ∀ i, @IsFppfGTorsor S H (Over.mk (r i)) (W i) _ (act i) (π i))
      (Y : I → AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
      (j : ∀ i, yoneda.obj (W i).left ≅ (Y i).V.obj)
      (s : ∀ i, (sectionPairPresheaf q (V i) hZ hP).obj (op (Y i))),
      (∀ i, IsAffineHom (π i).left) ∧
      (∀ i, (j i).hom ≫ (s i).1.hom = yoneda.map (π i).left) ∧
      ∀ i i' (d : V i ⟶ V i'),
        letI := act i
        letI := act i'
        ∃ (f : Y i ⟶ Y i') (u : W i ⟶ W i') (k : Over.mk (r i) ⟶ Over.mk (r i')),
          (sectionPairPresheaf q (V i') hZ hP).map f.op (s i') =
            ((sectionPairFunctor q hZ hP).map d).hom.app (op (Y i)) (s i) ∧
          u ≫ π i' = π i ≫ k ∧ IsModHom H u ∧
          yoneda.map u.left ≫ (j i').hom = (j i).hom ≫ f.φ.hom ∧
          yoneda.map k.left = d.φ.hom := by
  intro F z e ha hb L θ hL V
  choose W π act hT hAff hE hpair using fun i =>
    exists_torsor_chart_fibre H (r i) a (b i) hP hZ q (v i) (hv i) (D i)
      z e ha (hb i) L θ hL
  choose j l m hj hi using hE
  choose w hw c hc hs using hpair
  let Y (i : I) : AlgebraicSpaceEtaleObject P.toSchPseudofunctor :=
    ⟨⟨(D i).space, (D i).isAlgebraicSpace⟩, w i, hw i⟩
  let s (i : I) : (sectionPairPresheaf q (V i) hZ hP).obj (op (Y i)) :=
    ⟨ObjectProperty.homMk (D i).toBase, c i⟩
  refine ⟨W, π, act, hT, Y, j, s, hAff, hj, ?_⟩
  intro i i' d
  letI := act i
  letI := act i'
  letI := hT i
  letI := hT i'
  exact exists_equivariant_chart_change H (r i) (r i') a (b i) (b i') hP hZ q
    (v i) (v i') (hv i) (hv i') (W i) (W i') (π i) (π i') (Y i) (Y i') (j i) (j i')
    z e L θ (s i) (s i')
    ⟨hj i, fun _ x => (D i).objOf x, l i, m i, hc i, hi i⟩
    ⟨hj i', fun _ x => (D i').objOf x, l i', m i', hc i', hi i'⟩ (hs i' (Y i)) d

end HodgeAtoms.Stack
