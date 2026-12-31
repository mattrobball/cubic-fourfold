module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action.api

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

set_option backward.isDefEq.respectTransparency false in
/-- For a comparison of the acted-on point with another functor, restriction of a scalar section
along a map of test schemes gives an arrow lying over the cartesian arrow of the point; for a
comparison of the action it lies over the restriction arrow of the scaled point. -/
theorem scalarSection_source_natural {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {N : StackInGroupoids.{0}} {πN : StackInGroupoids.Hom N Y}
    (A : Cones.PointedContractingA1Action Y N πN p) {T T' : Scheme.{0}}
    (f : T' ⟶ T) (s : Γ(T, ⊤)) (z : fibre(N, T)) :
    let zf := (N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z
    let dA' := (Pseudofunctor.CoGrothendieck.ι (actionDomain Y N πN p) T').obj
      ((scalarSectionOnTest πN p T' (f.appTop s)).obj zf)
    let dA := (Pseudofunctor.CoGrothendieck.ι (actionDomain Y N πN p) T).obj
      ((scalarSectionOnTest πN p T s).obj z)
    ∃ k : dA' ⟶ dA,
      (map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πN)).map k =
        (⟨f, 𝟙 zf⟩ : (tests(N, T')).obj zf ⟶ (tests(N, T)).obj z) ∧
      (map A.action).map k = (⟨f, pullScalar(A, πN, p, f, s, z)⟩ :
        (tests(N, T')).obj ((A.m T' (f.appTop s)).obj zf) ⟶ (tests(N, T)).obj ((A.m T s).obj z)) := by
  intro zf dA' dA
  have hA_id : ((A.restrictSection f s).hom.app z).snd = 𝟙 zf :=
    A.coherence.2.2.2.2.2.2.1 f s z
  refine ⟨⟨f, (A.restrictSection f s).hom.app z⟩, ?_, ?_⟩
  · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    exact (Category.comp_id _).trans (hA_id.trans (Category.comp_id _).symm)
  · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    rw [scalarActionPullbackAt_eq]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- For an equivariant pair, restriction of the scalar section at the image point gives an arrow
lying over the image of the cartesian arrow, and over the restriction arrow of the scaled image
point. -/
theorem scalarSection_target_natural {Base : Scheme.{0}}
    {Y : StackInGroupoids.{0}} {p : StackInGroupoids.Hom Y (schemeStack Base)}
    {N V : StackInGroupoids.{0}} {πV : StackInGroupoids.Hom V Y}
    (B : Cones.PointedContractingA1Action Y V πV p)
    (φ : N.toSchPseudofunctor ⟶ V.toSchPseudofunctor) {T T' : Scheme.{0}}
    (f : T' ⟶ T) (s : Γ(T, ⊤)) (z : fibre(N, T)) :
    let zf := (N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z
    let φf := (φ.naturality f.op.toLoc).hom.toNatTrans
    let w := atTest(φ, T).obj z
    let w' := atTest(φ, T').obj zf
    let dB' := (Pseudofunctor.CoGrothendieck.ι (actionDomain Y V πV p) T').obj
      ((scalarSectionOnTest πV p T' (f.appTop s)).obj w')
    let dB := (Pseudofunctor.CoGrothendieck.ι (actionDomain Y V πV p) T).obj
      ((scalarSectionOnTest πV p T s).obj w)
    ∃ k : dB' ⟶ dB,
      (map (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} Base ↘ Base)) p) πV)).map k =
        (⟨f, φf.app z⟩ : (tests(V, T')).obj w' ⟶ (tests(V, T)).obj w) ∧
      (map B.action).map k =
        (⟨f, (B.m T' (f.appTop s)).map (φf.app z) ≫ pullScalar(B, πV, p, f, s, w)⟩ :
        (tests(V, T')).obj ((B.m T' (f.appTop s)).obj w') ⟶ (tests(V, T)).obj ((B.m T s).obj w)) := by
  intro zf φf w w' dB' dB
  have hB_id : ((B.restrictSection f s).hom.app w).snd =
      𝟙 ((V.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) :=
    B.coherence.2.2.2.2.2.2.1 f s w
  refine ⟨⟨f, (scalarSectionOnTest πV p T' (f.appTop s)).map (φf.app z) ≫
    (B.restrictSection f s).hom.app w⟩, ?_, ?_⟩
  · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    have hcomp : ∀ {a b c : (actionDomain Y V πV p).obj ⟨op T'⟩}
        (r₁ : a ⟶ b) (r₂ : b ⟶ c), (r₁ ≫ r₂).snd = r₁.snd ≫ r₂.snd := fun _ _ => rfl
    have h : ((scalarSectionOnTest πV p T' (f.appTop s)).map (φf.app z) ≫
        (B.restrictSection f s).hom.app w).snd = φf.app z := by
      rw [hcomp, scalarSectionOnTest_map_snd, hB_id]
      exact Category.comp_id _
    exact (Category.comp_id _).trans (h.trans (Category.comp_id _).symm)
  · refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    refine Eq.trans ?_ (Category.comp_id _).symm
    rw [scalarActionPullbackAt_eq]
    change (B.action.app ⟨op T'⟩).toFunctor.map
        ((scalarSectionOnTest πV p T' (f.appTop s)).map (φf.app z) ≫
          (B.restrictSection f s).hom.app w) ≫
        (B.action.naturality f.op.toLoc).hom.toNatTrans.app
          ((scalarSectionOnTest πV p T s).obj w) = _
    rw [Functor.map_comp, Category.assoc]
    rfl

end HodgeAtoms.Stack
