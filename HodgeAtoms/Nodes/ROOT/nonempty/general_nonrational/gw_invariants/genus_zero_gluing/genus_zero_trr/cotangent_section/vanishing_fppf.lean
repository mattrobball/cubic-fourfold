module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
public import HodgeAtoms.Nodes.«def».chow.transverse_gysin.zero_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.vanishing_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_unique
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections
open CategoryTheory.Pseudofunctor (CoGrothendieck)

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal curve, as a stack over the complex numbers. -/
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)
/-- The composite of two maps of stacks over the base. -/
local notation "cmp(" f "," g ";" X "," Z ")" =>
  ((show StackOver.toOver X ⟶ StackOver.toOver Z from f ≫ g) : StackOver.Hom X Z)
/-- Two maps of stacks are isomorphic. -/
local notation "Cell(" X "," Z ";" f "," g ")" => Nonempty (@Iso
  (StackInGroupoids.toSchPseudofunctor (StackOver.X X) ⟶ StackInGroupoids.toSchPseudofunctor (StackOver.X Z))
  Pseudofunctor.StrongTrans.homCategory f g)
/-- The point of the universal curve is a node that separates the first mark from the next two marks. -/
local notation "Sep(" Y "," s "," e "," β "," V "," k "," ν ")" =>
  ∃ (I : Finset (Fin s)) (δ₁ δ₂ : H₂(Y))
    (x : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(I.card + 2),δ₁))
    (y : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(Iᶜ.card + 3),δ₂))
    (g : StackOver.Hom (schemeOverStack (Over.mk k)) M(Y,(s + 3),β))
    (G : OneNodeCutGluing Y (Fin.last (I.card + 1)) (0 : Fin (Iᶜ.card + 3)) (e I) x y g),
    G.IsNode V ν

local notation "val(" f "," T "," x ")" => (Pseudofunctor.StrongTrans.app f ⟨op T⟩).toFunctor.obj x

/-- Vanishing of the normalized pole at the third marking can be tested after a faithfully flat base change locally of finite presentation. -/
theorem crossVanishing_fppf
    {A : SmoothProjectiveComplexVariety} {s : ℕ} {d : H₂(A)}
    {U : StackInGroupoids.{0}} (j : StackInGroupoids.Hom U M(A,(s + 3),d).X)
    {T L : Scheme.{0}} (g : L ⟶ T) [Flat g] [LocallyOfFinitePresentation g] [Surjective g]
    (x : U.toSchPseudofunctor.obj ⟨op T⟩) (y : U.toSchPseudofunctor.obj ⟨op L⟩)
    (e : y ≅ (U.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) :
    crossVanishing (stableMapPointedFamily (Y := A) (β := d) (CoGrothendieck.mk T val(j,T,x))) ↔
    crossVanishing (stableMapPointedFamily (Y := A) (β := d) (CoGrothendieck.mk L val(j,L,y))) := by
  let z : U.toSchPseudofunctor.CoGrothendieck := ⟨T, x⟩
  let w : U.toSchPseudofunctor.CoGrothendieck := ⟨L, y⟩
  let a : w ⟶ z := ⟨g, e.hom⟩
  let f := (CoGrothendieck.map j).map a
  let P := stableMapPointedFamily (Y := A) (β := d) ((CoGrothendieck.map j).obj z)
  let Q := stableMapPointedFamily (Y := A) (β := d) ((CoGrothendieck.map j).obj w)
  have sq : IsPullback ((stableMapCurve A (s+3) d).map f) Q.toBase P.toBase g :=
    stableMapCurve_isPullback f
  have hm (m) : Q.marking m ≫ (stableMapCurve A (s+3) d).map f = g ≫ P.marking m :=
    stableMapCurveMark_natural m f
  refine ⟨crossVanishing_baseChange (P := P) (Q := Q) sq hm, fun h => ?_⟩
  have h20 : (2 : Fin (s + 3)) ≠ 0 := by
    intro h
    have hh : 2 % (s + 3) = 0 % (s + 3) := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hh
    contradiction
  have h10 : (1 : Fin (s + 3)) ≠ 0 := one_ne_zero
  apply (crossVanishing_iff P h20).mpr
  intro t
  obtain ⟨B, ht, ⟨F⟩⟩ := exists_normalPole P (stableMapPointedFamily_genusZero _) h10 t
  refine ⟨B, ht, F, ?_⟩
  obtain ⟨G, -, -, -, ha⟩ := NormalPole.exists_baseChange (P := P) (P' := Q)
    sq hm F (B' := g ⁻¹ᵁ B) le_rfl
  apply Stacks.AlgebraicGeometry.Scheme.Hom.app_injective_of_flat_of_surjective g B
  have hat := ha h20
  rw [Scheme.Hom.appLE_eq_app] at hat
  rw [map_zero]
  refine hat.symm.trans ?_
  refine function_eq_of_local _ _ fun u hu => ?_
  obtain ⟨C, hc, H, hh⟩ := (crossVanishing_iff Q h20).mp h u
  obtain ⟨D, _, hd, ε, hu', _, _, _, eq⟩ := H.exists_unit
    (stableMapPointedFamily_genusZero _) h10 G hc hu
  refine ⟨D, hd, hu', ?_⟩
  rw [map_zero]
  have hz := eq h20
  rw [hh, map_zero, mul_zero] at hz
  exact hz

end HodgeAtoms
