module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.section_points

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

/-- The unit clause for functors to arbitrary total categories, read on a comparison record. -/
theorem totalRecord_unit {qA qS : H'.CoGrothendieck ⥤ H.CoGrothendieck}
    {sec : H.CoGrothendieck → H'.CoGrothendieck} {σ : ∀ y : H.CoGrothendieck, y ⟶ qS.obj (sec y)}
    {η : ∀ y : H.CoGrothendieck, y ⟶ qA.obj (sec y)} {κA : map A.action ⋙ m ≅ d ⋙ qA}
    {κS : map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πN) ⋙ m ≅ d ⋙ qS}
    (h : HodgeAtoms.UnitClauseFor m d qA qS sec σ η κA κS) (T : Scheme.{0}) (z : fibre(N, T))
    {u : ScalarActionComparisonAt qS qA (m.obj ((tests(N, T)).obj z))
      (m.obj ((tests(N, T)).obj ((A.m T 1).obj z)))}
    (hu : u = ⟨d.obj pt(T, 1, z), κS.app pt(T, 1, z), κA.app pt(T, 1, z)⟩) :
    ∃ e : u.point ≅ sec (m.obj ((tests(N, T)).obj z)),
      qS.map e.hom = u.projection.inv ≫ σ (m.obj ((tests(N, T)).obj z)) ∧
      m.map ((tests(N, T)).map (X := z) (Y := (A.m T 1).obj z) ((A.unitIso T).hom.app z)) ≫ u.action.hom ≫ qA.map e.hom =
        η (m.obj ((tests(N, T)).obj z)) := by
  subst hu
  exact h.out T z

/-- The zero clause for functors to arbitrary total categories, read on a comparison record. -/
theorem totalRecord_zero {W : Type u₅} [Category.{v₅} W]
    {qA qS : H'.CoGrothendieck ⥤ H.CoGrothendieck} {sec : H.CoGrothendieck → H'.CoGrothendieck}
    {σ : ∀ y : H.CoGrothendieck, y ⟶ qS.obj (sec y)}
    {c : Y.toSchPseudofunctor.CoGrothendieck ⥤ W} {zs : W ⥤ H.CoGrothendieck}
    {pE : H.CoGrothendieck ⥤ W} {ζ : ∀ y : H.CoGrothendieck, qA.obj (sec y) ⟶ zs.obj (pE.obj y)}
    {κA : map A.action ⋙ m ≅ d ⋙ qA}
    {κS : map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πN) ⋙ m ≅ d ⋙ qS}
    {zero₁ : map A.zeroSection ⋙ m ≅ c ⋙ zs} {proj₁ : map πN ⋙ c ≅ m ⋙ pE}
    (h : HodgeAtoms.ZeroClauseFor m d qA qS sec σ c zs pE ζ κA κS zero₁ proj₁)
    (T : Scheme.{0}) (z : fibre(N, T))
    {u : ScalarActionComparisonAt qS qA (m.obj ((tests(N, T)).obj z))
      (m.obj ((tests(N, T)).obj ((A.m T 0).obj z)))}
    (hu : u = ⟨d.obj pt(T, 0, z), κS.app pt(T, 0, z), κA.app pt(T, 0, z)⟩) :
    ∃ e : u.point ≅ sec (m.obj ((tests(N, T)).obj z)),
      qS.map e.hom = u.projection.inv ≫ σ (m.obj ((tests(N, T)).obj z)) ∧
      u.action.hom ≫ qA.map e.hom ≫ ζ (m.obj ((tests(N, T)).obj z)) =
        m.map ((tests(N, T)).map (X := (A.m T 0).obj z)
            (Y := atTest(A.zeroSection, T).obj (atTest(πN, T).obj z)) ((A.zeroIso T).hom.app z)) ≫
          zero₁.hom.app ((map πN).obj ((tests(N, T)).obj z)) ≫
          zs.map (proj₁.hom.app ((tests(N, T)).obj z)) := by
  subst hu
  exact h.out T z

variable (A) {qA qS : H'.CoGrothendieck ⥤ H.CoGrothendieck} (κA : map A.action ⋙ m ≅ d ⋙ qA)
  (κS : map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πN) ⋙ m ≅ d ⋙ qS)

/-- Comparison records of a scalar and of its restriction, for functors to arbitrary total categories, are joined by an
arrow over the cartesian arrow of the acted-on point. -/
theorem totalRecord_source_natural {T T' : Scheme.{0}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (z : fibre(N, T)) :
    let zf := (N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z
    ∀ {u' : ScalarActionComparisonAt qS qA (m.obj ((tests(N, T')).obj zf))
        (m.obj ((tests(N, T')).obj ((A.m T' (f.appTop s)).obj zf)))}
      {u : ScalarActionComparisonAt qS qA (m.obj ((tests(N, T)).obj z))
        (m.obj ((tests(N, T)).obj ((A.m T s).obj z)))}
      (_ : u' = ⟨d.obj pt(T', (f.appTop s), zf), κS.app pt(T', (f.appTop s), zf),
        κA.app pt(T', (f.appTop s), zf)⟩)
      (_ : u = ⟨d.obj pt(T, s, z), κS.app pt(T, s, z), κA.app pt(T, s, z)⟩),
    ∃ g : u'.point ⟶ u.point,
      qS.map g ≫ u.projection.inv = u'.projection.inv ≫
        m.map (⟨f, 𝟙 zf⟩ : (tests(N, T')).obj zf ⟶ (tests(N, T)).obj z) ∧
      m.map (⟨f, pullScalar(A, πN, p, f, s, z)⟩ :
        (tests(N, T')).obj ((A.m T' (f.appTop s)).obj zf) ⟶
          (tests(N, T)).obj ((A.m T s).obj z)) ≫ u.action.hom = u'.action.hom ≫ qA.map g := by
  intro zf u' u hu' hu
  obtain ⟨k, hk, hk'⟩ := scalarSection_source_natural A f s z
  subst hu hu'
  exact ⟨d.map k, (κS.inv.naturality k).trans (congrArg (fun t => κS.inv.app _ ≫ m.map t) hk),
    (congrArg (fun t => m.map t ≫ κA.hom.app _) hk').symm.trans (κA.hom.naturality k)⟩

/-- Comparison records of a scalar and of its restriction at the image of a point, for functors to arbitrary total
categories, are joined by an arrow over the image of the cartesian arrow. -/
theorem totalRecord_target_natural {N₀ : StackInGroupoids.{0}}
    (φ : N₀.toSchPseudofunctor ⟶ N.toSchPseudofunctor) {T T' : Scheme.{0}} (f : T' ⟶ T)
    (s : Γ(T, ⊤)) (z : fibre(N₀, T)) :
    let zf := (N₀.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z
    let φf := (φ.naturality f.op.toLoc).hom.toNatTrans
    let w := atTest(φ, T).obj z
    let w' := atTest(φ, T').obj zf
    ∀ {u' : ScalarActionComparisonAt qS qA (m.obj ((tests(N, T')).obj w'))
        (m.obj ((tests(N, T')).obj ((A.m T' (f.appTop s)).obj w')))}
      {u : ScalarActionComparisonAt qS qA (m.obj ((tests(N, T)).obj w))
        (m.obj ((tests(N, T)).obj ((A.m T s).obj w)))}
      (_ : u' = ⟨d.obj pt(T', (f.appTop s), w'), κS.app pt(T', (f.appTop s), w'),
        κA.app pt(T', (f.appTop s), w')⟩)
      (_ : u = ⟨d.obj pt(T, s, w), κS.app pt(T, s, w), κA.app pt(T, s, w)⟩),
    ∃ g : u'.point ⟶ u.point,
      u'.projection.hom ≫ qS.map g =
        m.map (⟨f, φf.app z⟩ : (tests(N, T')).obj w' ⟶ (tests(N, T)).obj w) ≫
          u.projection.hom ∧
      m.map (⟨f, ((A.m T' (f.appTop s)).map (φf.app z) ≫ pullScalar(A, πN, p, f, s, w) :
          (A.m T' (f.appTop s)).obj w' ⟶
            (N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.m T s).obj w))⟩ :
        (tests(N, T')).obj ((A.m T' (f.appTop s)).obj w') ⟶
          (tests(N, T)).obj ((A.m T s).obj w)) ≫ u.action.hom = u'.action.hom ≫ qA.map g := by
  intro zf φf w w' u' u hu' hu
  obtain ⟨k, hk, hk'⟩ := scalarSection_target_natural A φ f s z
  subst hu hu'
  exact ⟨d.map k,
    (κS.hom.naturality k).symm.trans (congrArg (fun t => m.map t ≫ κS.hom.app _) hk),
    (congrArg (fun t => m.map t ≫ κA.hom.app _) hk').symm.trans (κA.hom.naturality k)⟩

end general

end HodgeAtoms.Stack
