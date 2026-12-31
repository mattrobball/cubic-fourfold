module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.native_scale_at

public noncomputable section
open CategoryTheory Opposite Bicategory
open Pseudofunctor.CoGrothendieck (map forget ι)
namespace HodgeAtoms.Stack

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
/-- Transport the unit equation to the specified scalar on the input. -/
theorem chartNativeUnitAt (b : Bool) (g : i ⟶ j)
    (f : a.point ⟶ (sec(b)).obj i) (hp : (NQ).map f = a.projection.inv)
    (η : i ⟶ (NA).obj ((sec(b)).obj i)) (ha : g ≫ a.action.hom ≫ (NA).map f = η) :
    let x := (NT).obj i
    let scaled (r : R.obj (op i.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base r).obj x.fiber⟩
    ∀ (t : R.obj (op i.base)) (_ : ((sec(b)).obj i).fiber.fst.1.as = t)
      (z : scaled t ⟶ x) (e : scaled t = (NT).obj ((NA).obj ((sec(b)).obj i))),
      (NT).map η ≫ eqToHom e.symm ≫ z = 𝟙 x →
      ∃ h : val(a) = t, (NT).map g ≫ cmp(a).hom ≫ eqToHom (congrArg scaled h) ≫ z = 𝟙 x := by
  intro x scaled t ht z e hη
  subst t
  obtain ⟨h, he⟩ := chartNativeScaleHEq L a b f hp
  exact ⟨h, chartNativeCellUnit (NT) g a.action.hom ((NA).map f) η ha
    cmp(a).hom (eqToHom (congrArg scaled h)) e he z hη⟩

set_option backward.isDefEq.respectTransparency false in
/-- Transport the zero equation to the specified scalar on the input. -/
theorem chartNativeZeroAt (b : Bool) {k l p : (totalStack P).CoGrothendieck}
    (g : j ⟶ k) (u : k ⟶ l) (v : l ⟶ p)
    (f : a.point ⟶ (sec(b)).obj i) (hp : (NQ).map f = a.projection.inv)
    (ζ : (NA).obj ((sec(b)).obj i) ⟶ p)
    (ha : a.action.hom ≫ (NA).map f ≫ ζ = g ≫ u ≫ v) :
    let x := (NT).obj i
    let scaled (r : R.obj (op i.base)) : P.CoGrothendieck :=
      ⟨x.base, (L.scalar x.base r).obj x.fiber⟩
    ∀ (t : R.obj (op i.base)) (_ : ((sec(b)).obj i).fiber.fst.1.as = t)
      (z : scaled t ⟶ (NT).obj p), scaled t = (NT).obj ((NA).obj ((sec(b)).obj i)) →
      HEq ((NT).map ζ) z →
      ∃ h : val(a) = t, cmp(a).hom ≫ eqToHom (congrArg scaled h) ≫ z =
        (NT).map g ≫ (NT).map u ≫ (NT).map v := by
  intro x scaled t ht z e hζ
  subst t
  obtain ⟨h, he⟩ := chartNativeScaleHEq L a b f hp
  exact ⟨h, chartNativeCellZero (NT) a.action.hom ((NA).map f) ζ g u v ha
    cmp(a).hom (eqToHom (congrArg scaled h)) e he z hζ⟩

end HodgeAtoms.Stack
