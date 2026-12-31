module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.total_proj
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.pull
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.pullComp
public import HodgeAtoms.Nodes.def.stack_layer.slice_extension.fiber_core_public.pullCompComponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.cone_setup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.schemePointIso

public noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Cones CategoricalPullback
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry MonObj

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

attribute [local instance] CategoryTheory.uliftCategory

/-- The composition comparison of the slice-extension pseudofunctor at a fibre object agrees
with the component of `SliceExtension.pullCompComponent`. -/
lemma pullCompComponent_eq_mapComp'
    {X : Scheme.{0}} (F : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    {T b b' : Scheme.{0}} (u : b ⟶ T) (f : b' ⟶ b)
    (x : (totalProj F).Fiber T) :
    (SliceExtension.pullCompComponent (F := F) u f x).hom =
      ((sliceExtension F).mapComp' u.op.toLoc f.op.toLoc (f ≫ u).op.toLoc rfl).hom.toNatTrans.app x := by
  change (SliceExtension.pullCompComponent (F := F) u f x).hom =
    ((sliceExtension F).mapComp' u.op.toLoc f.op.toLoc (u.op.toLoc ≫ f.op.toLoc) rfl).hom.toNatTrans.app x
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact (SliceExtension.pullComp_hom_app (F := F) u f x).symm

/-- The composition comparison of the slice extension of `F` agrees with
`SliceExtension.pullCompComponent` at a fibre object, stated for the stack of `F` over the
base scheme. -/
private lemma pullCompComponent_eq_mapComp'_ofSlice
    {X : Scheme.{0}} (F : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hG : ∀ U : (Over X)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over X))
    {T b b' : Scheme.{0}} (u : b ⟶ T) (f : b' ⟶ b)
    (x : (totalProj F).Fiber T) :
    (SliceExtension.pullCompComponent (F := F) u f x).hom =
      (((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.mapComp' u.op.toLoc f.op.toLoc
        (f ≫ u).op.toLoc rfl).hom.toNatTrans.app x) := by
  exact pullCompComponent_eq_mapComp' (F := F) u f x

/-- On morphisms of fibres, the map of the slice extension of `F` is `SliceExtension.pull`. -/
private lemma ofSlice_map_apply
    {X : Scheme.{0}} (F : LocallyDiscrete (Over X)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (hG : ∀ U : (Over X)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over X))
    {T T' : Scheme.{0}} (f : T' ⟶ T)
    {a b : (totalProj F).Fiber T} (φ : a ⟶ b) :
    (((StackOver.ofSlice F hG hS).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.map φ) =
      (SliceExtension.pull (F := F) f).map φ := rfl

namespace ConeQuotientSetup

variable {X : Scheme.{0}} (S : ConeQuotientSetup X)

/-- At a test scheme, the fibre category of the scheme stack of `T` is discrete, so any two
parallel morphisms between its objects coincide. -/
private lemma schemeStack_hom_subsingleton {T : Scheme.{0}} (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (a b : (schemeStack T).toSchPseudofunctor.obj V) (p q : a ⟶ b) : p = q :=
  Discrete.hom_eq (X := a.down) (Y := b.down)

/-- The canonical isomorphism `t(u) ≅ (pull u).obj z₀`. It is the point isomorphism of `t`
at `u` followed by the cast along `hz₀`. -/
noncomputable def tNat (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T) (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
    {b : Scheme.{0}} (u : b ⟶ T) :
    (t.app ⟨op b⟩).toFunctor.obj ⟨⟨u⟩⟩ ≅ (SliceExtension.pull (F := S.Q₀) u).obj z₀ :=
  _root_.HodgeAtoms.Stack.schemePointIso t u ≪≫
    eqToIso (congrArg (fun a => (SliceExtension.pull (F := S.Q₀) u).obj a) hz₀.symm)

/-- Unfolding of `tNat` at the level of the forward morphism. -/
lemma tNat_hom (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T) (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
    {b : Scheme.{0}} (u : b ⟶ T) :
    (tNat S t z₀ hz₀ u).hom =
      (_root_.HodgeAtoms.Stack.schemePointIso t u).hom ≫
        eqToHom (congrArg (fun a => (SliceExtension.pull (F := S.Q₀) u).obj a) hz₀.symm) := by
  delta tNat
  rfl

/-- Unfolding of `tNat` at the level of the backward morphism. -/
lemma tNat_inv (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T) (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
    {b : Scheme.{0}} (u : b ⟶ T) :
    (tNat S t z₀ hz₀ u).inv =
      eqToHom (congrArg (fun a => (SliceExtension.pull (F := S.Q₀) u).obj a) hz₀) ≫
        (_root_.HodgeAtoms.Stack.schemePointIso t u).inv := by
  delta tNat
  simp only [Iso.trans_inv, eqToIso.inv]

/-- If `u₁ = u₂`, then the inverse of `tNat u₁`, the cast along the induced equality of
stack-object functors at `⟨b⟩`, and the morphism `tNat u₂` collapse to the cast along the
fibre equality. Stated with arbitrary equality proofs, so it applies to any cast built from
an equality of morphisms `u₁ = u₂`. -/
lemma tNat_inv_eqToHom_tNat_hom (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T) (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
    {b : Scheme.{0}} (u₁ u₂ : b ⟶ T) (hu : u₁ = u₂)
    (h : (t.app ⟨op b⟩).toFunctor.obj ⟨⟨u₁⟩⟩ = (t.app ⟨op b⟩).toFunctor.obj ⟨⟨u₂⟩⟩) :
    (tNat S t z₀ hz₀ u₁).inv ≫ eqToHom h ≫ (tNat S t z₀ hz₀ u₂).hom =
      eqToHom (congrArg (fun u => (SliceExtension.pull (F := S.Q₀) u).obj z₀) hu) := by
  subst hu
  cases h
  simp

/-- The inverse naturality equation for `tNat`: the inverse of the naturality isomorphism
of `t` at `f`, followed by the forward `tNat` at `f ≫ u`, equals the pullback along `f` of
the forward `tNat` at `u`, followed by the inverse pullback-composition comparison. -/
lemma tNat_naturality_inv_pull (S : ConeQuotientSetup X) {T : Scheme.{0}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ S.Z.X.toSchPseudofunctor)
    (z₀ : (totalProj S.Q₀).Fiber T) (hz₀ : z₀ = (t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
    {b b' : Scheme.{0}} (u : b ⟶ T) (f : b' ⟶ b) :
    (t.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨u⟩⟩ ≫ (tNat S t z₀ hz₀ (f ≫ u)).hom =
      (SliceExtension.pull (F := S.Q₀) f).map (tNat S t z₀ hz₀ u).hom ≫
        (SliceExtension.pullCompComponent (F := S.Q₀) u f z₀).inv := by
  obtain rfl := hz₀
  simp only [tNat_hom, eqToHom_refl, Category.comp_id]
  have hmp : (SliceExtension.pullCompComponent (F := S.Q₀) u f
        ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)).hom =
      ((S.Z.X.toSchPseudofunctor.mapComp' u.op.toLoc f.op.toLoc (f ≫ u).op.toLoc rfl).hom.toNatTrans.app
        ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) :=
    pullCompComponent_eq_mapComp'_ofSlice (F := S.Q₀) S.Q₀_isGroupoid S.Q₀_isStack u f
      ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
  have h0 := _root_.HodgeAtoms.Stack.schemePointIso_comp t u f
  have h' : (_root_.HodgeAtoms.Stack.schemePointIso t (f ≫ u)).hom ≫
      (SliceExtension.pullCompComponent (F := S.Q₀) u f
        ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)).hom =
      (t.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨u⟩⟩ ≫
        (SliceExtension.pull (F := S.Q₀) f).map (_root_.HodgeAtoms.Stack.schemePointIso t u).hom := by
    rw [← hmp] at h0
    rw [ofSlice_map_apply (F := S.Q₀) S.Q₀_isGroupoid S.Q₀_isStack f
      ((_root_.HodgeAtoms.Stack.schemePointIso t u).hom)] at h0
    exact h0
  have hC : (t.naturality f.op.toLoc).inv.toNatTrans.app ⟨⟨u⟩⟩ ≫
      (t.naturality f.op.toLoc).hom.toNatTrans.app ⟨⟨u⟩⟩ = 𝟙 _ :=
    Cat.Hom.inv_hom_id_toNatTrans_app (t.naturality f.op.toLoc) ⟨⟨u⟩⟩
  refine ((Iso.comp_inv_eq (SliceExtension.pullCompComponent (F := S.Q₀) u f
    ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩))).mpr ?_).symm
  rw [Category.assoc, h']
  rw [← Category.assoc, hC, Category.id_comp]
  rfl

end ConeQuotientSetup

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
