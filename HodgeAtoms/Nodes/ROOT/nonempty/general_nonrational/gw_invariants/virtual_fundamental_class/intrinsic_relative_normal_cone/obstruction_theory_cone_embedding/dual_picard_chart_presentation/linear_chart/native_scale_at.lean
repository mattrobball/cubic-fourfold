module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_identity

public noncomputable section
open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (map forget ι)

open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack
section
variable {D E : Type*} [Category* D] [Category* E]
    (T : D ⥤ E) {i j k l m p : D} {x : E}

/-- Transport a unit triangle along a functor and a chosen factorization. -/
theorem chartNativeCellUnit {y : E} (g : i ⟶ j) (u : j ⟶ k) (v : k ⟶ l) (η : i ⟶ l)
    (e : g ≫ u ≫ v = η) (a : T.obj j ⟶ x) (b : x ⟶ y)
    (hy : y = T.obj l) (h : HEq (a ≫ b) (T.map u ≫ T.map v)) (z : y ⟶ T.obj i)
    (he : T.map η ≫ eqToHom hy.symm ≫ z = 𝟙 _) :
    T.map g ≫ a ≫ b ≫ z = 𝟙 _ := by
  subst y
  have h := eq_of_heq h
  rw [eqToHom_refl, Category.id_comp] at he
  rw [← Category.assoc a, h, ← T.map_comp, ← Category.assoc, ← T.map_comp, e, he]

/-- Transport a zero comparison along a functor and a chosen factorization. -/
theorem chartNativeCellZero {y : E} (g : i ⟶ j) (u : j ⟶ k) (v : k ⟶ l)
    (a : i ⟶ m) (b : m ⟶ p) (c : p ⟶ l)
    (e : g ≫ u ≫ v = a ≫ b ≫ c) (d : T.obj i ⟶ x) (f : x ⟶ y)
    (hy : y = T.obj k) (h : HEq (d ≫ f) (T.map g ≫ T.map u)) (z : y ⟶ T.obj l) (hz : HEq (T.map v) z) :
    d ≫ f ≫ z = T.map a ≫ T.map b ≫ T.map c := by
  subst y
  have h := eq_of_heq h
  have hz := eq_of_heq hz
  rw [← Category.assoc, h, ← hz, Category.assoc, ← T.map_comp, ← T.map_comp,
    e, T.map_comp, T.map_comp]

end



variable {C : Type 1} [Category.{0} C]
    {R : Cᵒᵖ ⥤ CommRingCat.{1}}
    {X : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {P : LocallyDiscrete X.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{1, 2}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
    {i j : (totalStack P).CoGrothendieck}

set_option quotPrecheck false
set_option hygiene false in
local notation "NQ" => map (TauCeti.Stack.twoFiberProduct.snd.{2,1,0,1}
  (scalarProdSnd R X) (totalStackProj P))
set_option hygiene false in
local notation "NA" => map (nativeScalarAction L)
set_option hygiene false in
local notation "NT" => totalStackComparison P

variable (a : ScalarActionComparisonAt NQ NA i j)

set_option hygiene false in
local notation "val(" a ")" => R.map ((NT).map (a).projection.hom).base.base.op (a).point.fiber.fst.1.as
set_option hygiene false in
local notation "cmp(" a ")" => (chartNativeScaleData L a).choose
set_option hygiene false in
local notation "sec(" b ")" => map (scalarSection (R := R) (P := P) b)



set_option backward.isDefEq.respectTransparency false in
/-- Factorization over a constant scalar section, with no identification
of the action target required of the consumer. -/
theorem chartNativeScaleHEq (b : Bool)
    (f : a.point ⟶ (sec(b)).obj i) (hp : (NQ).map f = a.projection.inv) :
    let x := (NT).obj i
    let s := ((sec(b)).obj i).fiber.fst.1.as
    let scaled (r : R.obj (op i.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base r).obj x.fiber⟩
    ∃ h : val(a) = s, HEq (cmp(a).hom ≫ eqToHom (congrArg scaled h))
      ((NT).map a.action.hom ≫ (NT).map ((NA).map f)) := by
  intro x s scaled
  obtain ⟨h, he⟩ := chartNativeScaleIdentity L a b f hp
  exact ⟨h, heq_of_eq he⟩

end HodgeAtoms.Stack
