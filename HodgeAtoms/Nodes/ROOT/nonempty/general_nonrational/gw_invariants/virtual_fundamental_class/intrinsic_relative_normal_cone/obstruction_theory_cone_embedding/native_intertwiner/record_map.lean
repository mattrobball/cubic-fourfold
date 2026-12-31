module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison.api

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "pullScalar(" A ", " q ", " p ", " f ", " c ", " x ")" =>
  scalarActionPullbackAt q p (A).action f c ((A).restrictSection f c) x

local notation "tests(" Z ", " T ")" => Pseudofunctor.CoGrothendieck.ι (Z).toSchPseudofunctor T

section general

universe v₁ v₂ v₃ v₄ v₅ u₁ u₂ u₃ u₄ u₅

variable {Base : Scheme.{0}} {Y N : StackInGroupoids.{0}}
  {p : StackInGroupoids.Hom Y (schemeStack Base)} {πN : StackInGroupoids.Hom N Y}
  {A : Cones.PointedContractingA1Action Y N πN p}
  {C : Type u₁} [Category.{v₁} C] {H : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v₃, u₃}}
  {C' : Type u₂} [Category.{v₂} C'] {H' : Pseudofunctor (LocallyDiscrete C'ᵒᵖ) Cat.{v₄, u₄}}
  {m : N.toSchPseudofunctor.CoGrothendieck ⥤ H.CoGrothendieck}
  {d : (actionDomain Y N πN p).CoGrothendieck ⥤ H'.CoGrothendieck}

local notation "pt(" T ", " s ", " y ")" =>
  (Pseudofunctor.CoGrothendieck.ι (actionDomain Y N πN p) T).obj
    ((scalarSectionOnTest πN p T s).obj y)

variable (A) {qA qS : H'.CoGrothendieck ⥤ H.CoGrothendieck} (κA : map A.action ⋙ m ≅ d ⋙ qA)
  (κS : map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πN) ⋙ m ≅ d ⋙ qS)

/-- An arrow of a fibre joins the comparison records of its two ends at one scalar, for functors to
arbitrary total categories. -/
theorem totalRecord_map {T : Scheme.{0}} (s : Γ(T, ⊤)) {w w' : fibre(N, T)} (κ : w ⟶ w')
    {u : ScalarActionComparisonAt qS qA (m.obj ((tests(N, T)).obj w))
      (m.obj ((tests(N, T)).obj ((A.m T s).obj w)))}
    {u' : ScalarActionComparisonAt qS qA (m.obj ((tests(N, T)).obj w'))
      (m.obj ((tests(N, T)).obj ((A.m T s).obj w')))}
    (hu : u = ⟨d.obj pt(T, s, w), κS.app pt(T, s, w), κA.app pt(T, s, w)⟩)
    (hu' : u' = ⟨d.obj pt(T, s, w'), κS.app pt(T, s, w'), κA.app pt(T, s, w')⟩) :
    ∃ k : u.point ⟶ u'.point,
      m.map ((tests(N, T)).map κ) ≫ u'.projection.hom = u.projection.hom ≫ qS.map k ∧
      m.map ((tests(N, T)).map ((A.m T s).map κ)) ≫ u'.action.hom =
        u.action.hom ≫ qA.map k := by
  subst hu hu'
  let k := (Pseudofunctor.CoGrothendieck.ι (actionDomain Y N πN p) T).map
    ((scalarSectionOnTest πN p T s).map κ)
  have hS := (coGrothendieck_map_ι_map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πN) T
      ((scalarSectionOnTest πN p T s).map κ)).trans
    (congrArg (tests(N, T)).map (scalarSectionOnTest_map_snd πN p T s κ))
  have hA := coGrothendieck_map_ι_map A.action T ((scalarSectionOnTest πN p T s).map κ)
  exact ⟨d.map k,
    (congrArg (fun t => m.map t ≫ κS.hom.app _) hS).symm.trans (κS.hom.naturality k),
    (congrArg (fun t => m.map t ≫ κA.hom.app _) hA).symm.trans (κA.hom.naturality k)⟩

end general

/-- The comparison points of two joined points of a fibre at one scalar are joined by an arrow over
the given one. -/
theorem compareAt_map {Base : Scheme.{0}} {Y N : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom Y (schemeStack Base)} {πN : StackInGroupoids.Hom N Y}
    {A : Cones.PointedContractingA1Action Y N πN p}
    {X : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    {L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P}
    {bc : Y.toSchPseudofunctor.CoGrothendieck ⥤ X.CoGrothendieck}
    {a : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck}
    (ca : IntrinsicConeActionComparisonMaps A L bc a) {T : Scheme.{0}} (s : Γ(T, ⊤))
    {w w' : fibre(N, T)} (κ : w ⟶ w') :
    let u := intrinsicConeActionCompareAt ca T s w
    let u' := intrinsicConeActionCompareAt ca T s w'
    ∃ k : u.point ⟶ u'.point,
      a.functor.map ((tests(N, T)).map κ) ≫ u'.projection.hom = u.projection.hom ≫
        (map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj X)
          (totalStackProj P))).map k ∧
      a.functor.map ((tests(N, T)).map ((A.m T s).map κ)) ≫ u'.action.hom =
        u.action.hom ≫ (map (nativeScalarAction L)).map k := by
  intro u u'
  obtain ⟨k, h₁, h₂⟩ := totalRecord_map A (qA := map (nativeScalarAction L)) ca.action ca.actedOn s κ
    (intrinsicConeActionCompareAt_eq ca T s w) (intrinsicConeActionCompareAt_eq ca T s w')
  refine ⟨k, ?_, ?_⟩
  · with_reducible exact h₁
  · with_reducible exact h₂

end HodgeAtoms.Stack
