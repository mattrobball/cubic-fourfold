module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonSliceLift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonSliceLift.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonShrink
import all HodgeAtoms.Nodes.«def».stack_layer.pseudofunctor_shrink_homs.shrink_map
import all HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientActionAtlasMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.zeroPush.fibre.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonCore.scale.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonScaleUnit.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.quotientComparisonAction.components

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite
open HodgeAtoms.Cones
open scoped AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension.SliceExtension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison

variable {X : Scheme.{0}} {S' S : ConeQuotientSetup X} (D : ConeQuotientComparison S' S)

attribute [local instance] CategoryTheory.uliftCategory ConeQuotientSetup.Q_locallySmall

/-- Equivariance on the image of a single fibre. -/
def G_actionPoint {T : Scheme.{0}} (g : T ⟶ X) (r : Γ(T, ⊤))
    (x : S'.Q.obj ⟨op (Over.mk g)⟩) :
    (D.G_phi.app ⟨op T⟩).toFunctor.obj
        ((S'.quotientAction.m T r).obj ((S'.fibFunctor (Over.mk g)).obj x)) ≅
      (S.quotientAction.m T r).obj
        ((D.G_phi.app ⟨op T⟩).toFunctor.obj ((S'.fibFunctor (Over.mk g)).obj x)) :=
  (D.G_phi.app ⟨op T⟩).toFunctor.mapIso ((S'.compareM (Over.mk g) r).app x) ≪≫
    (S.fibFunctor (Over.mk g)).mapIso ((D.F_scaleCommIso (Over.mk g) r).app x) ≪≫
    ((S.compareM (Over.mk g) r).app ((D.F.app ⟨op (Over.mk g)⟩).toFunctor.obj x)).symm

lemma G_actionPoint_naturality {T : Scheme.{0}} (g : T ⟶ X) (r : Γ(T, ⊤))
    {x y : S'.Q.obj ⟨op (Over.mk g)⟩} (u : x ⟶ y) :
    (D.G_phi.app ⟨op T⟩).toFunctor.map
        ((S'.quotientAction.m T r).map ((S'.fibFunctor (Over.mk g)).map u)) ≫
        (D.G_actionPoint g r y).hom =
      (D.G_actionPoint g r x).hom ≫
        (S.quotientAction.m T r).map
          ((D.G_phi.app ⟨op T⟩).toFunctor.map ((S'.fibFunctor (Over.mk g)).map u)) := by
  have paste {C : Type 1} [Category.{0} C] {a b c d a' b' c' d' : C}
      {i : a ⟶ b} {j : b ⟶ c} {k : c ⟶ d} {l : a ⟶ a'}
      {i' : a' ⟶ b'} {j' : b' ⟶ c'} {k' : c' ⟶ d'}
      {m : b ⟶ b'} {n : c ⟶ c'} {p : d ⟶ d'}
      (h : l ≫ i' = i ≫ m) (h' : m ≫ j' = j ≫ n) (h'' : n ≫ k' = k ≫ p) :
      l ≫ i' ≫ j' ≫ k' = (i ≫ j ≫ k) ≫ p := by
    rw [← Category.assoc, h, Category.assoc, ← Category.assoc m, h', Category.assoc j, h'']
    simp only [Category.assoc]
  let U := Over.mk g
  have fe {a b : S'.Q.obj ⟨op U⟩} (v : a ⟶ b) :
      (D.G_phi.app ⟨op T⟩).toFunctor.map ((S'.fibFunctor U).map v) =
        (S.fibFunctor U).map ((D.F.app ⟨op U⟩).toFunctor.map v) := by
    exact (D.G_phi_map_fibFunctor g v).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have h := congrArg (D.G_phi.app ⟨op T⟩).toFunctor.map ((S'.compareM U r).hom.naturality u)
  have h' := congrArg (S.fibFunctor U).map ((D.F_scaleCommIso U r).hom.naturality u)
  have h'' := (S.compareM U r).inv.naturality ((D.F.app ⟨op U⟩).toFunctor.map u)
  simp only [Functor.comp_map, Functor.map_comp] at h h' h''
  rw [fe] at h
  rw [← fe u] at h''
  exact paste h h' h''

/-- The scalar comparison on every object of the quotient stack. -/
def G_actionComponent (T : Scheme.{0}) (r : Γ(T, ⊤))
    (a : S'.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (D.G_phi.app ⟨op T⟩).toFunctor.obj ((S'.quotientAction.m T r).obj a) ≅
      (S.quotientAction.m T r).obj ((D.G_phi.app ⟨op T⟩).toFunctor.obj a) := by
  rcases a with ⟨⟨⟨U, _, g⟩, x⟩, hU⟩
  change U = T at hU
  subst hU
  exact D.G_actionPoint g r ((ShrinkHoms.inverse.{0} _).obj x)

lemma G_actionComponent_mk {T : Scheme.{0}} (g : T ⟶ X) (r : Γ(T, ⊤))
    (x : S'.Q.obj ⟨op (Over.mk g)⟩) :
    D.G_actionComponent T r ((S'.fibFunctor (Over.mk g)).obj x) = D.G_actionPoint g r x := by
  rfl

lemma G_actionComponent_natural (T : Scheme.{0}) (r : Γ(T, ⊤))
    {a b : S'.Z.X.toSchPseudofunctor.obj ⟨op T⟩} (φ : a ⟶ b) :
    (D.G_phi.app ⟨op T⟩).toFunctor.map ((S'.quotientAction.m T r).map φ) ≫
      (D.G_actionComponent T r b).hom =
    (D.G_actionComponent T r a).hom ≫
      (S.quotientAction.m T r).map ((D.G_phi.app ⟨op T⟩).toFunctor.map φ) := by
  obtain ⟨g, x, rfl⟩ := S'.fiber_exists_eq a
  obtain ⟨h, y, rfl⟩ := S'.fiber_exists_eq b
  have gh := (S'.fiberBase_mk g x).symm.trans
    ((S'.fiberBase_eq_of_hom φ).trans (S'.fiberBase_mk h y))
  subst h
  rw [D.G_actionComponent_mk, D.G_actionComponent_mk]
  have hu := S'.fibFunctor_map_fiberHom (g := g) (x := x) (y := y) φ
  rw [← hu]
  exact D.G_actionPoint_naturality g r (S'.fiberHom φ)

def G_eqActMod (T : Scheme.{0}) (r : Γ(T, ⊤)) :
    S'.quotientAction.m T r ⋙ (D.G_phi.app ⟨op T⟩).toFunctor ≅
      (D.G_phi.app ⟨op T⟩).toFunctor ⋙ S.quotientAction.m T r :=
  isoOfCompositeComponents (S'.quotientAction.m T r) (D.G_phi.app ⟨op T⟩).toFunctor
    (S.quotientAction.m T r) (D.G_actionComponent T r) (D.G_actionComponent_natural T r)

lemma G_eqActMod_hom_app {T : Scheme.{0}} (g : T ⟶ X) (r : Γ(T, ⊤))
    (x : S'.Q.obj ⟨op (Over.mk g)⟩) :
    (D.G_eqActMod T r).hom.app ((S'.fibFunctor (Over.mk g)).obj x) =
      (D.G_actionPoint g r x).hom := by
  exact (isoOfCompositeComponents_app (S'.quotientAction.m T r) (D.G_phi.app ⟨op T⟩).toFunctor
    (S.quotientAction.m T r) (D.G_actionComponent T r) (D.G_actionComponent_natural T r)
    ((S'.fibFunctor (Over.mk g)).obj x)).trans (congrArg Iso.hom (D.G_actionComponent_mk g r x))

lemma G_eqActMod_unit (T : Scheme.{0}) (z : S'.Z.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (D.G_phi.app ⟨op T⟩).toFunctor.map ((S'.quotientAction.unitIso T).hom.app z) ≫
        (D.G_eqActMod T 1).hom.app z =
      (S.quotientAction.unitIso T).hom.app ((D.G_phi.app ⟨op T⟩).toFunctor.obj z) := by
  have glue {C : Type 1} [Category.{0} C] {a b c d e : C}
      {u : a ⟶ b} {i : b ⟶ c} {m m' : a ⟶ c}
      {j : c ⟶ d} {n : a ⟶ d} {v : a ⟶ e} (k : e ≅ d)
      (h : u ≫ i = m) (hm : m = m') (h' : m' ≫ j = n) (h'' : v ≫ k.hom = n) :
      u ≫ i ≫ j ≫ k.inv = v := by
    rw [← Category.assoc, h, hm, ← Category.assoc, h', ← h'', Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
  obtain ⟨g, y, rfl⟩ := S'.fiber_exists_eq z
  rw [D.G_eqActMod_hom_app]
  let W := Over.mk g
  let y' := (D.F.app ⟨op W⟩).toFunctor.obj y
  have push {C E : Type 1} [Category.{0} C] [Category.{0} E] (P : C ⥤ E)
      {a b c : C} {u : a ⟶ b} {i : b ⟶ c} {m : a ⟶ c} (h : u ≫ i = m) :
      P.map u ≫ P.map i = P.map m := (P.map_comp _ _).symm.trans (congrArg P.map h)
  have h := push (D.G_phi.app ⟨op T⟩).toFunctor (S'.compareM_unit W y)
  have h' := ((S.fibFunctor W).map_comp
    ((D.F.app ⟨op W⟩).toFunctor.map ((S'.scaleQUnitIso W).hom.app y))
    ((D.F_scaleCommIso W 1).hom.app y)).symm.trans
      (congrArg (S.fibFunctor W).map (D.F_scaleCommIso_unit W y))
  have hm := (D.G_phi_map_fibFunctor g ((S'.scaleQUnitIso W).hom.app y)).trans
    ((Category.id_comp _).trans (Category.comp_id _))
  have e := glue ((S.compareM W 1).app y') h hm h' (S.compareM_unit W y')
  exact e

end HodgeAtoms.Stack.SmoothAmbientConeQuotient.ConeQuotientComparison
