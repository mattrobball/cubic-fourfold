module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwiner.total_records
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

/-- The unit clause of an action comparison, at the comparison point of the scalar one. -/
theorem compareAt_unit {Base : Scheme.{0}} {Y N : StackInGroupoids.{0}}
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
    (ca : IntrinsicConeActionComparisonMaps A L bc a)
    (h : intrinsicConeScalarUnitZeroComparison ca) (T : Scheme.{0}) (z : fibre(N, T)) :
    let u := intrinsicConeActionCompareAt ca T 1 z
    let x := a.functor.obj ((tests(N, T)).obj z)
    ∃ e : u.point ≅ (map (scalarSection (R := (commRingSheafUniverseLift.{1, 0, 0, 1}
          (Scheme.bigStructureSheaf Base)).obj) (P := P) true)).obj x,
      (map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj X)
          (totalStackProj P))).map e.hom = u.projection.inv ≫ HodgeAtoms.sectionSigma true x ∧
      a.functor.map ((tests(N, T)).map (X := z) (Y := (A.m T 1).obj z) ((A.unitIso T).hom.app z)) ≫ u.action.hom ≫
        (map (nativeScalarAction L)).map e.hom = HodgeAtoms.scalarEta L x := by
  intro u x
  obtain ⟨e, h₁, h₂⟩ := totalRecord_unit h.unit T z (intrinsicConeActionCompareAt_eq ca T 1 z)
  refine ⟨e, ?_, ?_⟩
  · with_reducible exact h₁
  · with_reducible exact h₂

/-- The zero clause of an action comparison, at the comparison point of the scalar zero. -/
theorem compareAt_zero {Base : Scheme.{0}} {Y N : StackInGroupoids.{0}}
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
    (ca : IntrinsicConeActionComparisonMaps A L bc a)
    (h : intrinsicConeScalarUnitZeroComparison ca) (T : Scheme.{0}) (z : fibre(N, T)) :
    let u := intrinsicConeActionCompareAt ca T 0 z
    let x := a.functor.obj ((tests(N, T)).obj z)
    ∃ e : u.point ≅ (map (scalarSection (R := (commRingSheafUniverseLift.{1, 0, 0, 1}
          (Scheme.bigStructureSheaf Base)).obj) (P := P) false)).obj x,
      (map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj X)
          (totalStackProj P))).map e.hom = u.projection.inv ≫ HodgeAtoms.sectionSigma false x ∧
      u.action.hom ≫ (map (nativeScalarAction L)).map e.hom ≫ HodgeAtoms.scalarZeta L x =
        a.functor.map ((tests(N, T)).map (X := (A.m T 0).obj z)
            (Y := atTest(A.zeroSection, T).obj (atTest(πN, T).obj z)) ((A.zeroIso T).hom.app z)) ≫
          ca.zero.hom.app ((map πN).obj ((tests(N, T)).obj z)) ≫
          (map (scalarZeroSection L)).map (ca.projection.hom.app ((tests(N, T)).obj z)) := by
  intro u x
  obtain ⟨e, h₁, h₂⟩ := totalRecord_zero h.zero T z (intrinsicConeActionCompareAt_eq ca T 0 z)
  refine ⟨e, ?_, ?_⟩
  · with_reducible exact h₁
  · with_reducible exact h₂

/-- The comparison points of a scalar and of its restriction are joined by an arrow over the
cartesian arrow of the acted-on point. -/
theorem compareAt_source_natural {Base : Scheme.{0}} {Y N : StackInGroupoids.{0}}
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
    (ca : IntrinsicConeActionComparisonMaps A L bc a) {T T' : Scheme.{0}} (f : T' ⟶ T)
    (s : Γ(T, ⊤)) (z : fibre(N, T)) :
    let zf := (N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z
    let u' := intrinsicConeActionCompareAt ca T' (f.appTop s) zf
    let u := intrinsicConeActionCompareAt ca T s z
    ∃ g : u'.point ⟶ u.point,
      (map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj X)
          (totalStackProj P))).map g ≫ u.projection.inv = u'.projection.inv ≫
        a.functor.map (⟨f, 𝟙 zf⟩ : (tests(N, T')).obj zf ⟶ (tests(N, T)).obj z) ∧
      a.functor.map (⟨f, pullScalar(A, πN, p, f, s, z)⟩ :
        (tests(N, T')).obj ((A.m T' (f.appTop s)).obj zf) ⟶
          (tests(N, T)).obj ((A.m T s).obj z)) ≫ u.action.hom =
        u'.action.hom ≫ (map (nativeScalarAction L)).map g := by
  intro zf u' u
  obtain ⟨g, h₁, h₂⟩ := totalRecord_source_natural A
    (qA := map (nativeScalarAction L)) ca.action ca.actedOn f s z
    (intrinsicConeActionCompareAt_eq ca T' (f.appTop s) _) (intrinsicConeActionCompareAt_eq ca T s z)
  refine ⟨g, ?_, ?_⟩
  · with_reducible exact h₁
  · with_reducible exact h₂

/-- The comparison points of a scalar and of its restriction at the image of a point are joined by
an arrow over the image of the cartesian arrow. -/
theorem compareAt_target_natural {Base : Scheme.{0}} {Y N : StackInGroupoids.{0}}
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
    (ca : IntrinsicConeActionComparisonMaps A L bc a) {N₀ : StackInGroupoids.{0}}
    (φ : N₀.toSchPseudofunctor ⟶ N.toSchPseudofunctor) {T T' : Scheme.{0}} (f : T' ⟶ T)
    (s : Γ(T, ⊤)) (z : fibre(N₀, T)) :
    let zf := (N₀.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj z
    let φf := (φ.naturality f.op.toLoc).hom.toNatTrans
    let w := atTest(φ, T).obj z
    let w' := atTest(φ, T').obj zf
    let u' := intrinsicConeActionCompareAt ca T' (f.appTop s) w'
    let u := intrinsicConeActionCompareAt ca T s w
    ∃ g : u'.point ⟶ u.point,
      u'.projection.hom ≫ (map (TauCeti.Stack.twoFiberProduct.snd.{2, 1, 0, 1} (scalarProdSnd
          (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj X)
          (totalStackProj P))).map g =
        a.functor.map (⟨f, φf.app z⟩ : (tests(N, T')).obj w' ⟶ (tests(N, T)).obj w) ≫
          u.projection.hom ∧
      a.functor.map (⟨f, ((A.m T' (f.appTop s)).map (φf.app z) ≫ pullScalar(A, πN, p, f, s, w) :
          (A.m T' (f.appTop s)).obj w' ⟶
            (N.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj ((A.m T s).obj w))⟩ :
        (tests(N, T')).obj ((A.m T' (f.appTop s)).obj w') ⟶
          (tests(N, T)).obj ((A.m T s).obj w)) ≫ u.action.hom =
        u'.action.hom ≫ (map (nativeScalarAction L)).map g := by
  intro zf φf w w' u' u
  obtain ⟨g, h₁, h₂⟩ := totalRecord_target_natural A
    (qA := map (nativeScalarAction L)) ca.action ca.actedOn φ f s z
    (intrinsicConeActionCompareAt_eq ca T' (f.appTop s) _) (intrinsicConeActionCompareAt_eq ca T s _)
  refine ⟨g, ?_, ?_⟩
  · with_reducible exact h₁
  · with_reducible exact h₂

end HodgeAtoms.Stack
