module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_lemmas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.section_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.native_cells
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_unit_zero_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.folded_clause_defs.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.normalActionScaledArrow.api
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_restriction_comparison_public.scalarSectionRestrictionIso
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Snd(" B ", " b ", " π ")" =>
  TauCeti.Stack.twoFiberProduct.snd.{1,0} (TauCeti.Stack.twoFiberProduct.snd.{1,0}
    (HodgeAtoms.schemeStackMap (AffineSpace PUnit.{1} B ↘ B)) b) π
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
set_option quotPrecheck false in
set_option hygiene false in
local notation "pt(" z ", " s ")" =>
  (⟨(z).base, (scalarSectionOnTest π p (z).base s).obj (z).fiber⟩ :
    (actionDomain X N π p).CoGrothendieck)
set_option quotPrecheck false in
local notation "R(" B ")" => (commRingSheafUniverseLift.{1,0,0,1} (Scheme.bigStructureSheaf B)).obj
open Pseudofunctor.CoGrothendieck (map forget)
/-- Check a three-arrow composite after applying a faithful functor and
transporting the intermediate object along the prescribed equality. -/
theorem normalZeroPasting {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) [F.Faithful]
    {x y z w v : A} {z' z'' w' : B} (f : x ⟶ y) (g : y ⟶ z) (k : z ⟶ w) (p : x ⟶ v) (q : v ⟶ w)
    {a : F.obj x ⟶ z'} {b : z'' ⟶ w'} {c : F.obj v ⟶ w'}
    (j : z' = z'') (jz : z'' = F.obj z) (ha : HEq (F.map f ≫ F.map g) a)
    (jw : w' = F.obj w) (hb : HEq (F.map k) b) (hc : HEq c (F.map q))
    (h : a ≫ eqToHom j ≫ b = F.map p ≫ c) : f ≫ g ≫ k = p ≫ q := by
  subst z' z'' w'
  apply F.map_injective
  rw [F.map_comp, F.map_comp, F.map_comp, ← Category.assoc, eq_of_heq ha, eq_of_heq hb, ← eq_of_heq hc]
  simpa using h

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- The endpoints of the native zero constraint flatten to the zero multiple and tensor unit. -/
theorem normalNativeZeroObject {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (x : (totalStack P).CoGrothendieck) :
    let b := (map (scalarSection (R := R(Base)) (P := P) false)).obj x
    let T := totalStackComparison P
    let X := T.obj x
    (⟨X.base, (L.scalar X.base 0).obj X.fiber⟩ : P.CoGrothendieck) =
      T.obj ((map (nativeScalarAction L)).obj b) ∧
    (⟨X.base, @MonoidalCategoryStruct.tensorUnit (P.obj ⟨op X.base⟩) _
        (L.monoidal X.base).toMonoidalCategoryStruct⟩ : P.CoGrothendieck) =
      T.obj ((map (scalarZeroSection L)).obj ((map (totalStackProj P)).obj x)) := by
  exact ⟨rfl,rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- At a native point with scalar zero, the flattened zero equation lifts along the total comparison. -/
theorem normalNativeZeroSection {Base : Scheme.{0}}
    {Fbig : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete Fbig.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology Fbig.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget Fbig).op ⋙
      (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf Base)).obj)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (x y z : (totalStack P).CoGrothendieck)
    (a : (TauCeti.Stack.twoFiberProduct.{2,1,0,1}
        (scalarProdSnd (R(Base)) Fbig) (totalStackProj P)).CoGrothendieck) :
    let Q := map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
      (scalarProdSnd (R(Base)) Fbig) (totalStackProj P))
    let A := map (nativeScalarAction L)
    let b := (map (scalarSection (R := R(Base)) (P := P) false)).obj x
    let T := totalStackComparison P
    let X := T.obj x
    let scaled (r : R(Base).obj (op X.base.base)) : P.CoGrothendieck :=
      ⟨X.base, (L.scalar X.base r).obj X.fiber⟩
    ∀ (e : Q.obj a = x) (f : y ⟶ A.obj a) (p : y ⟶ z)
      (q : z ⟶ (map (scalarZeroSection L)).obj ((map (totalStackProj P)).obj x))
      (r : R(Base).obj (op X.base.base)) (h0 : r = 0)
      (c : T.obj y ⟶ scaled r)
      (d : T.obj z ⟶ (⟨X.base, @MonoidalCategoryStruct.tensorUnit (P.obj ⟨op X.base⟩) _
        (L.monoidal X.base).toMonoidalCategoryStruct⟩ : P.CoGrothendieck)),
      HEq a.fiber.fst.1.as.down r.down → HEq (T.map f) c → HEq d (T.map q) →
      c ≫ eqToHom (congrArg scaled h0) ≫
        (Pseudofunctor.CoGrothendieck.ι P X.base).map ((L.scalarZero X.base).hom.app X.fiber) =
        T.map p ≫ d →
      ∃ u : a ≅ b, Q.map u.hom = eqToHom e ∧
        f ≫ A.map u.hom ≫ scalarZeta L x = p ≫ q := by
  intro Q A b T X scaled e f p q r h0 c d hs ha hz hzero
  let _ : T.IsEquivalence := totalStackComparison_isEquivalence P
  have hsc : HEq a.fiber.fst.1.as.down b.fiber.fst.1.as.down := by
    rw [h0] at hs
    exact hs
  obtain ⟨u,hq⟩ := normalNativeSectionLift (totalStackProj P) a b e hsc
  have hcmp := (normalNativeSectionCompare L a b u.hom e hq hsc f).trans ha
  obtain ⟨jz,jw⟩ := normalNativeZeroObject L x
  exact ⟨u,hq,normalZeroPasting T f (A.map u.hom) (scalarZeta L x) p q
    (a := c) (c := d) (b := (Pseudofunctor.CoGrothendieck.ι P X.base).map
      ((L.scalarZero X.base).hom.app X.fiber))
    (congrArg scaled h0) jz hcmp jw (heq_of_eq (normalNativeZeroMap L x)) hz hzero⟩

end HodgeAtoms.Stack
