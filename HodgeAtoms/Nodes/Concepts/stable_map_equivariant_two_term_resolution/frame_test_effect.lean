module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_class
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_natural
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_rep
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.scheme_change
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_naturality.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_comparison.api
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_quotient_aut
import HodgeAtoms.Nodes.def.chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import Mathlib.Tactic.Choose

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_test_system

public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms

open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open MonoidalCategory CartesianMonoidalCategory

open scoped MonObj

attribute [local instance] FrameTestSystem.act

variable {S : Scheme.{0}} {X : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    {z : X.toSchPseudofunctor ⟶ B} {e : (schemeStack S).toSchPseudofunctor ⟶ B}
    {H : Grp (Over S)} {I : Type*} {A : I → Scheme.{0}}
    {v : ∀ i, StackInGroupoids.Hom (schemeStack (A i)) X}
    (D : FrameTestSystem z e H A v)

set_option backward.isDefEq.respectTransparency false in
/-- A map of comparison schemes over a scheme map acts on each fibre by postcomposition with the given family of arrows. -/
structure FrameTestEffect
    (i j : I) (k : A i ⟶ A j)
    (β : ∀ (T : Scheme.{0}) (p : T ⟶ A i),
      (((v i).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ⟶
      (((v j).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p ≫ k⟩⟩)
    (f : D.W i ⟶ D.W j) : Prop where
  over : f.left ≫ (D.π j).left = (D.π i).left ≫ k
  point : ∀ (T : Over S) (p : T ⟶ Over.mk (D.b i))
    (x : {x : T ⟶ D.W i // x ≫ D.π i = p}) (q : T ⟶ Over.mk (D.b j))
    (y : {y : T ⟶ D.W j // y ≫ D.π j = q}), x.val ≫ f = y.val →
      ((D.test j).E T q y).hom ≍ ((D.test i).E T p x).hom ≫ β T.left p.left

set_option backward.isDefEq.respectTransparency false in
/-- Every comparison of classifying maps over a scheme morphism acts by postcomposition through an equivariant cartesian change of comparison schemes. -/
theorem frameTestEffectExists
    (i j : I) (k : A i ⟶ A j)
    (α : (show (schemeStack (A i)).toSchPseudofunctor ⟶ B from (v i).vcomp z) ≅
      ofPresheafHom (yoneda.map k) ≫ (v j).vcomp z) :
    ∃ f : D.W i ⟶ D.W j, IsPullback f.left (D.π i).left (D.π j).left k ∧ IsModHom H.X f ∧
      FrameTestEffect D i j k (fun _ p => (frameTestCell _ _ k α p).hom) f := by
  obtain ⟨l,hl,f,hf,hp,hm,hc⟩ := frameTestPostcomp D i j k α
  have h : IsPullback f.left (D.π i).left (D.π j).left k := by
    rw [← hl]
    exact hp.map (Over.forget S)
  refine ⟨f,h,hm,h.w,?_⟩
  intro T p x q y hy
  have hq : q = p ≫ l := by
    rw [← y.property,← hy,Category.assoc,hf,← Category.assoc,x.property]
  subst q
  have hy' : y = ⟨x.val ≫ f, by rw [Category.assoc,hf,← Category.assoc,x.property]⟩ :=
    Subtype.ext hy.symm
  rw [hy']
  exact hc T p x

variable {D} {i j n : I} {k : A i ⟶ A j} {f : D.W i ⟶ D.W j}
    {β : ∀ (T : Scheme.{0}) (p : T ⟶ A i),
      (((v i).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ⟶
      (((v j).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p ≫ k⟩⟩}

set_option backward.isDefEq.respectTransparency false in
/-- Maps between represented tests that lie over the same base map and have the same postcomposition formula are equal. -/
theorem frameTestUnique
    {g : D.W i ⟶ D.W j} (hf : FrameTestEffect D i j k β f)
    (hg : FrameTestEffect D i j k β g) : f = g := by
  let x : {x : D.W i ⟶ D.W i // x ≫ D.π i = D.π i} := ⟨𝟙 _,Category.id_comp _⟩
  have h : g ≫ D.π j = f ≫ D.π j := Over.OverMorphism.ext (hg.over.trans hf.over.symm)
  have h₁ := hf.point _ _ x _ ⟨f,rfl⟩ (Category.id_comp _)
  have h₂ := hg.point _ _ x _ ⟨g,h⟩ (Category.id_comp _)
  exact congrArg Subtype.val (((D.test j).E _ _).injective
    (Iso.ext (eq_of_heq (h₁.trans h₂.symm))))

set_option backward.isDefEq.respectTransparency false in
/-- The composite of two changes of represented tests acts by the composite point comparison, allowing reassociation of the underlying scheme maps. -/
theorem frameTestEffectComp
    {k' : A j ⟶ A n} {k'' : A i ⟶ A n} {g : D.W j ⟶ D.W n}
    {β' : ∀ (T : Scheme.{0}) (p : T ⟶ A j),
      (((v j).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ⟶
      (((v n).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p ≫ k'⟩⟩}
    {β'' : ∀ (T : Scheme.{0}) (p : T ⟶ A i),
      (((v i).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩ ⟶
      (((v n).vcomp z).app ⟨op T⟩).toFunctor.obj ⟨⟨p ≫ k''⟩⟩}
    (hf : FrameTestEffect D i j k β f) (hg : FrameTestEffect D j n k' β' g)
    (hk : k ≫ k' = k'')
    (he : ∀ T (p : T ⟶ A i), (β T p ≫ β' T (p ≫ k)) ≍ β'' T p) :
    FrameTestEffect D i n k'' β'' (f ≫ g) := by
  constructor
  · change (f.left ≫ g.left) ≫ _ = _
    rw [Category.assoc,hg.over,← Category.assoc,hf.over,Category.assoc,hk]
  intro T p x q y h
  let r := (x.val ≫ f) ≫ D.π j
  let w : {w : T ⟶ D.W j // w ≫ D.π j = r} := ⟨x.val ≫ f,rfl⟩
  have hr : r.left = p.left ≫ k := by
    change (x.val.left ≫ f.left) ≫ (D.π j).left = _
    rw [Category.assoc,hf.over,← Category.assoc]
    exact congrArg (· ≫ k) (congrArg CommaMorphism.left x.property)
  have h₁ := hf.point T p x r w rfl
  have h₂ := hg.point T r w q y ((Category.assoc _ _ _).trans h)
  refine h₂.trans (HEq.trans ?_ (HEq.trans (Category.assoc ((D.test i).E T p x).hom (β T.left p.left)
    (β' T.left (p.left ≫ k))).heq ?_))
  · exact heq_comp rfl
      (congrArg (fun a => (((v j).vcomp z).app ⟨op T.left⟩).toFunctor.obj ⟨⟨a⟩⟩) hr)
      (congrArg (fun a => (((v n).vcomp z).app ⟨op T.left⟩).toFunctor.obj ⟨⟨a ≫ k'⟩⟩) hr)
      h₁ (by rw [hr])
  · exact heq_comp rfl rfl
      (congrArg (fun a => (((v n).vcomp z).app ⟨op T.left⟩).toFunctor.obj ⟨⟨a⟩⟩)
        (show (p.left ≫ k) ≫ k' = p.left ≫ k'' by rw [Category.assoc,hk]))
      HEq.rfl (he T.left p.left)

end HodgeAtoms
