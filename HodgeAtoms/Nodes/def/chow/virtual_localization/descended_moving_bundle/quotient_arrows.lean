module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness

/-!
# Arrows between charts of a quotient map
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Let `f` be a morphism of quotients with atlases `t` and `tX` and base change `i` on the atlases. Let
the groupoids `P` over `F` and `Z` over `X`, with a map `j` over `i`, have labels `l` and `m` which agree
under the cells. Then every pair of arrows between the images in the quotients of two charts of `i`, over
the squares of the charts, comes from a point of `j` and arrows from its two images to the charts. -/
theorem quotientArrowsGamma {F X Q R P Z : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {f : StackInGroupoids.Hom Q R} {i : StackInGroupoids.Hom F X} {tX : StackInGroupoids.Hom X R}
    {p₁ p₂ : StackInGroupoids.Hom P F} {j : StackInGroupoids.Hom P Z} {g₁ g₂ : StackInGroupoids.Hom Z X}
    {κ : Cell(F, R; t.vcomp f, i.vcomp tX)} {c₁ : Cell(P, X; p₁.vcomp i, j.vcomp g₁)}
    {c₂ : Cell(P, X; p₂.vcomp i, j.vcomp g₂)} {l : Cell(P, Q; p₁.vcomp t, p₂.vcomp t)}
    {m : Cell(Z, R; g₁.vcomp tX, g₂.vcomp tX)} {B A : ClosedBaseChangeChart i}
    {a : (CoGrothendieck.map t).obj B.u ⟶ (CoGrothendieck.map t).obj A.u}
    {b : (CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶
      (CoGrothendieck.map tX).obj (schemePointObject A.t)}
    {x0 : P.toSchPseudofunctor.obj ⟨op B.u.base⟩} {y0 : Z.toSchPseudofunctor.obj ⟨op B.T⟩}
    (fx : (p₁.app ⟨op B.u.base⟩).toFunctor.obj x0 ⟶ B.u.fiber)
    (gx : (j.app ⟨op B.u.base⟩).toFunctor.obj x0 ⟶
      (CoGrothendieck.domainCartesianLift y0 B.arrow.base).fiber)
    (ft : (g₁.app ⟨op B.T⟩).toFunctor.obj y0 ⟶ (schemePointObject B.t).fiber)
    (gt : (g₂.app ⟨op B.T⟩).toFunctor.obj y0 ⟶
      (CoGrothendieck.domainCartesianLift (schemePointObject A.t).fiber b.base).fiber)
    (s : (CoGrothendieck.map p₂).obj ⟨B.u.base, x0⟩ ⟶ A.u)
    (hab : (CoGrothendieck.map f).map a ≫ squareCellComponent t f i tX κ A.u ≫
        (CoGrothendieck.map tX).map A.arrow =
      squareCellComponent t f i tX κ B.u ≫ (CoGrothendieck.map tX).map B.arrow ≫ b)
    (hcompatx : (CoGrothendieck.map f).map (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩) ≫
        squareCellComponent t f i tX κ ((CoGrothendieck.map p₂).obj ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map tX).map (squareCellComponent p₂ i j g₂ c₂ ⟨B.u.base, x0⟩) =
      squareCellComponent t f i tX κ ((CoGrothendieck.map p₁).obj ⟨B.u.base, x0⟩) ≫
        (CoGrothendieck.map tX).map (squareCellComponent p₁ i j g₁ c₁ ⟨B.u.base, x0⟩) ≫
          squareCellComponent g₁ tX g₂ tX m ((CoGrothendieck.map j).obj ⟨B.u.base, x0⟩))
    (heq1 : (CoGrothendieck.map i).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫
        B.arrow =
      squareCellComponent p₁ i j g₁ c₁ ⟨B.u.base, x0⟩ ≫
        (CoGrothendieck.map g₁).map ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
          CoGrothendieck.cartesianLift y0 B.arrow.base) ≫
        (CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft)
    (hs : (CoGrothendieck.map i).map s ≫ A.arrow =
      squareCellComponent p₂ i j g₂ c₂ ⟨B.u.base, x0⟩ ≫
        (CoGrothendieck.map g₂).map ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
          CoGrothendieck.cartesianLift y0 B.arrow.base) ≫
        ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
          CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base))
    (heq4 : (CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft) ≫ b =
      squareCellComponent g₁ tX g₂ tX m ⟨B.T, y0⟩ ≫
        (CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
          CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base)) :
    (CoGrothendieck.map f).map
        ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ a) ≫
        (squareCellComponent t f i tX κ A.u ≫ (CoGrothendieck.map tX).map A.arrow) =
      (CoGrothendieck.map f).map
        (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s) ≫
        (squareCellComponent t f i tX κ A.u ≫ (CoGrothendieck.map tX).map A.arrow) := by
  calc (CoGrothendieck.map f).map
        ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ a) ≫
        (squareCellComponent t f i tX κ A.u ≫ (CoGrothendieck.map tX).map A.arrow)
      = (CoGrothendieck.map f).map ((CoGrothendieck.map t).map
          ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
          (CoGrothendieck.map f).map a ≫ squareCellComponent t f i tX κ A.u ≫
          (CoGrothendieck.map tX).map A.arrow := by
        rw [Functor.map_comp, Category.assoc]
    _ = (CoGrothendieck.map f).map ((CoGrothendieck.map t).map
          ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
          squareCellComponent t f i tX κ B.u ≫ (CoGrothendieck.map tX).map B.arrow ≫ b := by
        rw [hab]
    _ = squareCellComponent t f i tX κ ((CoGrothendieck.map p₁).obj ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map tX).map ((CoGrothendieck.map i).map
            ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
          (CoGrothendieck.map tX).map B.arrow ≫ b := by
        rw [← Category.assoc,
          squareCellComponent_naturality t f i tX κ
            (show (CoGrothendieck.map p₁).obj ⟨B.u.base, x0⟩ ⟶ B.u from
              ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)), Category.assoc]
    _ = squareCellComponent t f i tX κ ((CoGrothendieck.map p₁).obj ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map tX).map (squareCellComponent p₁ i j g₁ c₁ ⟨B.u.base, x0⟩ ≫
            (CoGrothendieck.map g₁).map ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
              CoGrothendieck.cartesianLift y0 B.arrow.base) ≫
            (CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft) ≫ b := by
        rw [← Category.assoc ((CoGrothendieck.map tX).map ((CoGrothendieck.map i).map
              ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)))
            ((CoGrothendieck.map tX).map B.arrow) b, ← Functor.map_comp, heq1]
    _ = squareCellComponent t f i tX κ ((CoGrothendieck.map p₁).obj ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map tX).map (squareCellComponent p₁ i j g₁ c₁ ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map tX).map ((CoGrothendieck.map g₁).map
            ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
              CoGrothendieck.cartesianLift y0 B.arrow.base)) ≫
          (CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft) ≫ b := by
        rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
    _ = squareCellComponent t f i tX κ ((CoGrothendieck.map p₁).obj ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map tX).map (squareCellComponent p₁ i j g₁ c₁ ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map tX).map ((CoGrothendieck.map g₁).map
            ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
              CoGrothendieck.cartesianLift y0 B.arrow.base)) ≫
          (squareCellComponent g₁ tX g₂ tX m ⟨B.T, y0⟩ ≫
            (CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
              CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base)) := by
        rw [heq4]
    _ = squareCellComponent t f i tX κ ((CoGrothendieck.map p₁).obj ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map tX).map (squareCellComponent p₁ i j g₁ c₁ ⟨B.u.base, x0⟩) ≫
          squareCellComponent g₁ tX g₂ tX m ((CoGrothendieck.map j).obj ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map tX).map ((CoGrothendieck.map g₂).map
            ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
              CoGrothendieck.cartesianLift y0 B.arrow.base)) ≫
          (CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
            CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base) := by
        rw [← Category.assoc ((CoGrothendieck.map tX).map ((CoGrothendieck.map g₁).map
              ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
                CoGrothendieck.cartesianLift y0 B.arrow.base)))
            (squareCellComponent g₁ tX g₂ tX m ⟨B.T, y0⟩)
            ((CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
              CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base)),
          squareCellComponent_naturality g₁ tX g₂ tX m
            (show (CoGrothendieck.map j).obj ⟨B.u.base, x0⟩ ⟶ ⟨B.T, y0⟩ from
              ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
                CoGrothendieck.cartesianLift y0 B.arrow.base)), Category.assoc]
    _ = (CoGrothendieck.map f).map (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩) ≫
          squareCellComponent t f i tX κ ((CoGrothendieck.map p₂).obj ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map tX).map (squareCellComponent p₂ i j g₂ c₂ ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map tX).map ((CoGrothendieck.map g₂).map
            ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
              CoGrothendieck.cartesianLift y0 B.arrow.base)) ≫
          (CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
            CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base) := by
        rw [← Category.assoc ((CoGrothendieck.map tX).map
              (squareCellComponent p₁ i j g₁ c₁ ⟨B.u.base, x0⟩))
            (squareCellComponent g₁ tX g₂ tX m ((CoGrothendieck.map j).obj ⟨B.u.base, x0⟩))
            ((CoGrothendieck.map tX).map ((CoGrothendieck.map g₂).map
                ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
                  CoGrothendieck.cartesianLift y0 B.arrow.base)) ≫
              (CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
                CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base)),
          ← Category.assoc (squareCellComponent t f i tX κ ((CoGrothendieck.map p₁).obj ⟨B.u.base, x0⟩))
            ((CoGrothendieck.map tX).map (squareCellComponent p₁ i j g₁ c₁ ⟨B.u.base, x0⟩) ≫
              squareCellComponent g₁ tX g₂ tX m ((CoGrothendieck.map j).obj ⟨B.u.base, x0⟩))
            ((CoGrothendieck.map tX).map ((CoGrothendieck.map g₂).map
                ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
                  CoGrothendieck.cartesianLift y0 B.arrow.base)) ≫
              (CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
                CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base)),
          ← hcompatx, Category.assoc, Category.assoc]
    _ = (CoGrothendieck.map f).map (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩) ≫
          squareCellComponent t f i tX κ ((CoGrothendieck.map p₂).obj ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map tX).map ((CoGrothendieck.map i).map s ≫ A.arrow) := by
        rw [← Category.assoc ((CoGrothendieck.map tX).map
              (squareCellComponent p₂ i j g₂ c₂ ⟨B.u.base, x0⟩))
            ((CoGrothendieck.map tX).map ((CoGrothendieck.map g₂).map
                ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
                  CoGrothendieck.cartesianLift y0 B.arrow.base)))
            ((CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
              CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base)),
          ← Functor.map_comp, ← Functor.map_comp,
          Category.assoc (squareCellComponent p₂ i j g₂ c₂ ⟨B.u.base, x0⟩)
            ((CoGrothendieck.map g₂).map ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
              CoGrothendieck.cartesianLift y0 B.arrow.base))
            ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
              CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base), ← hs]
    _ = (CoGrothendieck.map f).map (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩) ≫
          squareCellComponent t f i tX κ ((CoGrothendieck.map p₂).obj ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map tX).map ((CoGrothendieck.map i).map s) ≫
          (CoGrothendieck.map tX).map A.arrow := by
        rw [Functor.map_comp]
    _ = (CoGrothendieck.map f).map (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩) ≫
          (CoGrothendieck.map f).map ((CoGrothendieck.map t).map s) ≫
          squareCellComponent t f i tX κ A.u ≫ (CoGrothendieck.map tX).map A.arrow := by
        rw [← Category.assoc (squareCellComponent t f i tX κ ((CoGrothendieck.map p₂).obj ⟨B.u.base, x0⟩))
            ((CoGrothendieck.map tX).map ((CoGrothendieck.map i).map s))
            ((CoGrothendieck.map tX).map A.arrow),
          ← squareCellComponent_naturality t f i tX κ s, Category.assoc]
    _ = (CoGrothendieck.map f).map
          (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s) ≫
          (squareCellComponent t f i tX κ A.u ≫ (CoGrothendieck.map tX).map A.arrow) := by
        rw [← Category.assoc ((CoGrothendieck.map f).map
              (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩))
            ((CoGrothendieck.map f).map ((CoGrothendieck.map t).map s))
            (squareCellComponent t f i tX κ A.u ≫ (CoGrothendieck.map tX).map A.arrow),
          ← Functor.map_comp]

theorem quotientArrowsEq {F X Q R P : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {f : StackInGroupoids.Hom Q R} {i : StackInGroupoids.Hom F X} {tX : StackInGroupoids.Hom X R}
    {p₁ p₂ : StackInGroupoids.Hom P F}
    {κ : Cell(F, R; t.vcomp f, i.vcomp tX)} {l : Cell(P, Q; p₁.vcomp t, p₂.vcomp t)}
    {B A : ClosedBaseChangeChart i}
    {a : (CoGrothendieck.map t).obj B.u ⟶ (CoGrothendieck.map t).obj A.u}
    {x0 : P.toSchPseudofunctor.obj ⟨op B.u.base⟩}
    (fx : (p₁.app ⟨op B.u.base⟩).toFunctor.obj x0 ⟶ B.u.fiber)
    (s : (CoGrothendieck.map p₂).obj ⟨B.u.base, x0⟩ ⟶ A.u)
    (s₀ : (CoGrothendieck.map p₂).obj ⟨B.u.base, x0⟩ ⟶
      CoGrothendieck.domainCartesianLift A.u.fiber a.base)
    (hs₀base : s₀.base = 𝟙 B.u.base)
    (hs₀ : s₀ ≫ CoGrothendieck.cartesianLift A.u.fiber a.base = s)
    (a₀ : (CoGrothendieck.map t).obj B.u ⟶
      (CoGrothendieck.map t).obj (CoGrothendieck.domainCartesianLift A.u.fiber a.base))
    (ha₀base : a₀.base = 𝟙 B.u.base)
    (ha₀ : a₀ ≫ (CoGrothendieck.map t).map (CoGrothendieck.cartesianLift A.u.fiber a.base) = a)
    (hΓ : (CoGrothendieck.map f).map
        ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ a) ≫
        (squareCellComponent t f i tX κ A.u ≫ (CoGrothendieck.map tX).map A.arrow) =
      (CoGrothendieck.map f).map
        (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s) ≫
        (squareCellComponent t f i tX κ A.u ≫ (CoGrothendieck.map tX).map A.arrow))
    (hbαβ : ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫
        a).base =
      (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s).base)
    (hκ : IsTwoCartesianWithCell f tX t i κ) :
    (CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ a =
      squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s := by
  have hcell : ∀ {W F' Z' X' : StackInGroupoids.{u}}
      (pW : W.toSchPseudofunctor ⟶ F'.toSchPseudofunctor)
      (f' : F'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
      (w : W.toSchPseudofunctor ⟶ Z'.toSchPseudofunctor)
      (pZ : Z'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
      (cell : pW ≫ f' ≅ w ≫ pZ) (z : Pseudofunctor.CoGrothendieck W.toSchPseudofunctor),
      squareCellComponent pW f' w pZ cell z =
        (CoGrothendieck.ι X'.toSchPseudofunctor z.base).map (cellAt cell.hom ⟨op z.base⟩ z.fiber) :=
    fun pW f' w pZ cell z =>
      (Category.id_comp _).trans ((Category.comp_id _).trans (totalModificationComponent_hom cell z))
  have htrIso : IsIso ((CoGrothendieck.map t).map
      ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) := by
    have := F.isGroupoid
    exact Functor.map_isIso _ _
  have := htrIso
  have hlIso : IsIso (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩) := by
    rw [hcell p₁ t p₂ t l ⟨B.u.base, x0⟩]
    have := Q.isGroupoid
    exact Functor.map_isIso _ _
  have := hlIso
  obtain ⟨s₀f, hs₀f⟩ := exists_ι_map_of_base_eq_id s₀ hs₀base
  have hs₀Iso : IsIso s₀ := by
    rw [← hs₀f]
    have := F.isGroupoid
    exact Functor.map_isIso _ _
  have := hs₀Iso
  have hts₀Iso : IsIso ((CoGrothendieck.map t).map s₀) := Functor.map_isIso _ _
  have := hts₀Iso
  have ha₀'Iso : IsIso (inv ((CoGrothendieck.map t).map
        ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
      squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) :=
    inferInstance
  have := ha₀'Iso
  obtain ⟨a₀f, ha₀f⟩ := exists_ι_map_of_base_eq_id a₀ ha₀base
  have ha₀Iso : IsIso a₀ := by
    rw [← ha₀f]
    have := Q.isGroupoid
    exact Functor.map_isIso _ _
  have := ha₀Iso
  have hff : (CoGrothendieck.map f).map
        ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ a) =
      (CoGrothendieck.map f).map
        (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s) :=
    eq_of_comp_eq_of_base_eq R.toSchPseudofunctor R.isGroupoid _ _
      (squareCellComponent t f i tX κ A.u ≫ (CoGrothendieck.map tX).map A.arrow) hbαβ hΓ
  have htra : (CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫
        (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
          squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s) =
      squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s := by
    rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  have hfa : (CoGrothendieck.map f).map a =
      (CoGrothendieck.map f).map (inv ((CoGrothendieck.map t).map
          ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
        squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s) := by
    have h1 : (CoGrothendieck.map f).map ((CoGrothendieck.map t).map
          ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫ (CoGrothendieck.map f).map a =
        (CoGrothendieck.map f).map ((CoGrothendieck.map t).map
          ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
          (CoGrothendieck.map f).map (inv ((CoGrothendieck.map t).map
              ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
            squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s) := by
      calc (CoGrothendieck.map f).map ((CoGrothendieck.map t).map
            ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫ (CoGrothendieck.map f).map a
          = (CoGrothendieck.map f).map ((CoGrothendieck.map t).map
              ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ a) :=
            (Functor.map_comp _ _ _).symm
        _ = (CoGrothendieck.map f).map
              (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s) := hff
        _ = (CoGrothendieck.map f).map ((CoGrothendieck.map t).map
              ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫
              (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
                squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s)) :=
            congrArg (fun k => (CoGrothendieck.map f).map k) htra.symm
        _ = (CoGrothendieck.map f).map ((CoGrothendieck.map t).map
              ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
              (CoGrothendieck.map f).map (inv ((CoGrothendieck.map t).map
                  ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
                squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s) :=
            Functor.map_comp _ _ _
    have htrfIso : IsIso ((CoGrothendieck.map f).map ((CoGrothendieck.map t).map
        ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx))) := Functor.map_isIso _ _
    have := htrfIso
    exact (cancel_epi _).mp h1
  have ha'eq : (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
        squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s) =
      (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
          squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) ≫
        (CoGrothendieck.map t).map (CoGrothendieck.cartesianLift A.u.fiber a.base) := by
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, hs₀]
  have ha₀'base : (inv ((CoGrothendieck.map t).map
        ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
      squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀).base =
      𝟙 B.u.base := by
    have htrinvbase : (inv ((CoGrothendieck.map t).map
        ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx))).base = 𝟙 B.u.base := by
      have h := congrArg (fun k => k.base) (IsIso.hom_inv_id ((CoGrothendieck.map t).map
        ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)))
      simp only [CoGrothendieck.categoryStruct_comp_base, CoGrothendieck.categoryStruct_id_base,
        CoGrothendieck.map_map_base, CoGrothendieck.ι_map_base, Category.id_comp] at h
      exact h
    have hLCbase : (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩).base = 𝟙 B.u.base :=
      squareCellComponent_base p₁ t p₂ t l ⟨B.u.base, x0⟩
    exact (congrArg₂ (· ≫ ·) htrinvbase (congrArg₂ (· ≫ ·) hLCbase
      (show ((CoGrothendieck.map t).map s₀).base = 𝟙 B.u.base from hs₀base))).trans
      ((Category.id_comp _).trans (Category.comp_id _))
  have hfa₀ : (CoGrothendieck.map f).map a₀ =
      (CoGrothendieck.map f).map (inv ((CoGrothendieck.map t).map
          ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
        squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) := by
    have h1 : (CoGrothendieck.map f).map a₀ ≫
          (CoGrothendieck.map f).map ((CoGrothendieck.map t).map
            (CoGrothendieck.cartesianLift A.u.fiber a.base)) =
        (CoGrothendieck.map f).map (inv ((CoGrothendieck.map t).map
            ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
          squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) ≫
          (CoGrothendieck.map f).map ((CoGrothendieck.map t).map
            (CoGrothendieck.cartesianLift A.u.fiber a.base)) := by
      rw [← Functor.map_comp, ← Functor.map_comp, ha₀, ← ha'eq]
      exact hfa
    exact eq_of_comp_eq_of_base_eq R.toSchPseudofunctor R.isGroupoid _ _ _ (by
      simp only [CoGrothendieck.map_map_base, ha₀base, ha₀'base]) h1
  have ha₀'invbase : (inv (inv ((CoGrothendieck.map t).map
        ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
      squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀)).base =
      𝟙 B.u.base := by
    have h := congrArg (fun k => k.base) (IsIso.inv_hom_id (inv ((CoGrothendieck.map t).map
      ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
      squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀))
    simp only [CoGrothendieck.categoryStruct_comp_base, CoGrothendieck.categoryStruct_id_base,
      ha₀'base, Category.comp_id] at h
    exact h
  obtain ⟨q₀, hq₀⟩ := exists_ι_map_of_base_eq_id
    (inv (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
          squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) ≫ a₀)
    (by
      show (inv (inv ((CoGrothendieck.map t).map
            ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
          squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫
          (CoGrothendieck.map t).map s₀)).base ≫ a₀.base = 𝟙 B.u.base
      rw [ha₀'invbase, ha₀base]
      exact Category.id_comp _)
  have hq₀' : (CoGrothendieck.ι Q.toSchPseudofunctor B.u.base).map q₀ =
      inv (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
          squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) ≫ a₀ := hq₀
  have hfq : (CoGrothendieck.map f).map
      (inv (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
          squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) ≫ a₀) =
      𝟙 _ := by
    calc (CoGrothendieck.map f).map
          (inv (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
              squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) ≫ a₀)
        = (CoGrothendieck.map f).map (inv (inv ((CoGrothendieck.map t).map
              ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
            squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀)) ≫
            (CoGrothendieck.map f).map a₀ := Functor.map_comp _ _ _
      _ = (CoGrothendieck.map f).map (inv (inv ((CoGrothendieck.map t).map
              ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
            squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀)) ≫
            (CoGrothendieck.map f).map (inv ((CoGrothendieck.map t).map
              ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
            squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) := by
          rw [hfa₀]
      _ = (CoGrothendieck.map f).map
            (inv (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
                squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) ≫
              (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
                squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀)) :=
          (Functor.map_comp _ _ _).symm
      _ = 𝟙 _ := by
          rw [IsIso.inv_hom_id]
          exact CategoryTheory.Functor.map_id _ _
  have hιinj : ∀ {a b : R.toSchPseudofunctor.obj ⟨op B.u.base⟩} {φ ψ : a ⟶ b},
      (CoGrothendieck.ι R.toSchPseudofunctor B.u.base).map φ =
        (CoGrothendieck.ι R.toSchPseudofunctor B.u.base).map ψ → φ = ψ := by
    intro a b φ ψ h
    have := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful
      (F := R.toSchPseudofunctor) B.u.base
    exact (CoGrothendieck.ι R.toSchPseudofunctor B.u.base).map_injective h
  have hκ' : IsTwoCartesianWithCell (F := Q) (X := R) (F' := F) (X' := X) f tX t i κ := hκ
  obtain ⟨δq, hδqt, hδqi⟩ := (isTwoCartesianWithCell_iff_points.mp hκ').2.1 ⟨op B.u.base⟩
    (CoGrothendieck.domainCartesianLift A.u.fiber a.base).fiber
    (CoGrothendieck.domainCartesianLift A.u.fiber a.base).fiber q₀ (𝟙 _) (hιinj (by
      rw [Functor.map_comp, Functor.map_comp,
        ← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
        ← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, hq₀', hfq]
      have h2 : (CoGrothendieck.map tX).map
          ((CoGrothendieck.ι X.toSchPseudofunctor B.u.base).map
            (𝟙 ((i.app ⟨op B.u.base⟩).toFunctor.obj
              (CoGrothendieck.domainCartesianLift A.u.fiber a.base).fiber))) = 𝟙 _ := by
        rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι]
        exact (congrArg ((CoGrothendieck.ι R.toSchPseudofunctor B.u.base).map)
          (CategoryTheory.Functor.map_id ((tX.app ⟨op B.u.base⟩).toFunctor) _)).trans
          (CategoryTheory.Functor.map_id (CoGrothendieck.ι R.toSchPseudofunctor B.u.base) _)
      rw [h2]
      exact (Category.id_comp _).trans (Category.comp_id _).symm))
  obtain ⟨δu, hδu, hδuniq⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian
    (CoGrothendieck.domainCartesianLift A.u.fiber a.base)
    ((CoGrothendieck.map i).map (CoGrothendieck.cartesianLift A.u.fiber a.base) ≫ A.arrow)
  have hδqcart : (CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map δq ≫
        CoGrothendieck.cartesianLift A.u.fiber a.base =
      CoGrothendieck.cartesianLift A.u.fiber a.base := by
    have e1 : (CoGrothendieck.map i).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map δq ≫
          CoGrothendieck.cartesianLift A.u.fiber a.base) ≫ A.arrow =
        (CoGrothendieck.map i).map (CoGrothendieck.cartesianLift A.u.fiber a.base) ≫ A.arrow := by
      rw [Functor.map_comp, Category.assoc,
        Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, hδqi]
      exact (congrArg (· ≫ ((CoGrothendieck.map i).map
          (CoGrothendieck.cartesianLift A.u.fiber a.base) ≫ A.arrow))
        (CategoryTheory.Functor.map_id (CoGrothendieck.ι X.toSchPseudofunctor B.u.base) _)).trans
          (Category.id_comp _)
    exact (hδuniq _ e1).trans (hδuniq _ rfl).symm
  have hδqId : (CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map δq = 𝟙 _ :=
    eq_of_comp_eq_of_base_eq F.toSchPseudofunctor F.isGroupoid _ _
      (CoGrothendieck.cartesianLift A.u.fiber a.base)
      (by
        simp only [CoGrothendieck.ι_map_base, CoGrothendieck.categoryStruct_id_base]
        exact rfl)
      (by rw [hδqcart, Category.id_comp])
  have hqId : inv (inv ((CoGrothendieck.map t).map
          ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
        squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) ≫ a₀ =
      𝟙 _ := by
    have h1 : (CoGrothendieck.map t).map
        ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map δq) = 𝟙 _ := by
      rw [hδqId]
      exact CategoryTheory.Functor.map_id _ _
    rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, hδqt] at h1
    rw [← hq₀]
    exact h1
  have ha₀eq : (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
        squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) = a₀ := by
    calc (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
          squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀)
        = (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
            squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) ≫ 𝟙 _ :=
          (Category.comp_id _).symm
      _ = (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
            squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) ≫
            (inv (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
                squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) ≫ a₀) := by
          rw [hqId]
      _ = ((inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
            squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) ≫
            inv (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
                squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀)) ≫ a₀ :=
          (Category.assoc _ _ _).symm
      _ = a₀ := by rw [IsIso.hom_inv_id, Category.id_comp]
  calc (CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ a
      = (CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫
          (a₀ ≫ (CoGrothendieck.map t).map (CoGrothendieck.cartesianLift A.u.fiber a.base)) :=
        congrArg _ ha₀.symm
    _ = (CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫
          ((inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
              squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s₀) ≫
            (CoGrothendieck.map t).map (CoGrothendieck.cartesianLift A.u.fiber a.base)) := by
        rw [← ha₀eq]
    _ = (CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫
          (inv ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx)) ≫
            squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s) := by
        rw [ha'eq]
    _ = squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s := by
        rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]

theorem exists_groupoid_point_of_quotient_arrows {F X Q R P Z : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {f : StackInGroupoids.Hom Q R} {i : StackInGroupoids.Hom F X} {tX : StackInGroupoids.Hom X R}
    {p₁ p₂ : StackInGroupoids.Hom P F} {j : StackInGroupoids.Hom P Z} {g₁ g₂ : StackInGroupoids.Hom Z X}
    (κ : Cell(F, R; t.vcomp f, i.vcomp tX)) (hκ : IsTwoCartesianWithCell f tX t i κ)
    (c₁ : Cell(P, X; p₁.vcomp i, j.vcomp g₁)) (hc₁ : IsTwoCartesianWithCell i g₁ p₁ j c₁)
    (c₂ : Cell(P, X; p₂.vcomp i, j.vcomp g₂))
    (l : Cell(P, Q; p₁.vcomp t, p₂.vcomp t)) (m : Cell(Z, R; g₁.vcomp tX, g₂.vcomp tX))
    (hm : IsTwoCartesianWithCell tX tX g₁ g₂ m)
    (compat : ∀ z, (Pseudofunctor.CoGrothendieck.map f).map (squareCellComponent p₁ t p₂ t l z) ≫
        squareCellComponent t f i tX κ ((Pseudofunctor.CoGrothendieck.map p₂).obj z) ≫
          (Pseudofunctor.CoGrothendieck.map tX).map (squareCellComponent p₂ i j g₂ c₂ z) =
      squareCellComponent t f i tX κ ((Pseudofunctor.CoGrothendieck.map p₁).obj z) ≫
        (Pseudofunctor.CoGrothendieck.map tX).map (squareCellComponent p₁ i j g₁ c₁ z) ≫
          squareCellComponent g₁ tX g₂ tX m ((Pseudofunctor.CoGrothendieck.map j).obj z))
    (B A : ClosedBaseChangeChart i)
    (a : (Pseudofunctor.CoGrothendieck.map t).obj B.u ⟶ (Pseudofunctor.CoGrothendieck.map t).obj A.u)
    (b : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶ (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject A.t))
    (hab : (Pseudofunctor.CoGrothendieck.map f).map a ≫ squareCellComponent t f i tX κ A.u ≫ (Pseudofunctor.CoGrothendieck.map tX).map A.arrow =
      squareCellComponent t f i tX κ B.u ≫ (Pseudofunctor.CoGrothendieck.map tX).map B.arrow ≫ b) :
    ∃ (x : P.toSchPseudofunctor.CoGrothendieck) (y : Z.toSchPseudofunctor.CoGrothendieck)
      (ιx : (Pseudofunctor.CoGrothendieck.map j).obj x ⟶ y)
      (r : (Pseudofunctor.CoGrothendieck.map p₁).obj x ⟶ B.u) (r' : (Pseudofunctor.CoGrothendieck.map g₁).obj y ⟶ schemePointObject B.t)
      (s : (Pseudofunctor.CoGrothendieck.map p₂).obj x ⟶ A.u) (s' : (Pseudofunctor.CoGrothendieck.map g₂).obj y ⟶ schemePointObject A.t),
      IsIso r ∧ IsIso r' ∧
      (Pseudofunctor.CoGrothendieck.map i).map r ≫ B.arrow =
        squareCellComponent p₁ i j g₁ c₁ x ≫ (Pseudofunctor.CoGrothendieck.map g₁).map ιx ≫ r' ∧
      (Pseudofunctor.CoGrothendieck.map i).map s ≫ A.arrow =
        squareCellComponent p₂ i j g₂ c₂ x ≫ (Pseudofunctor.CoGrothendieck.map g₂).map ιx ≫ s' ∧
      (Pseudofunctor.CoGrothendieck.map t).map r ≫ a = squareCellComponent p₁ t p₂ t l x ≫ (Pseudofunctor.CoGrothendieck.map t).map s ∧
      (Pseudofunctor.CoGrothendieck.map tX).map r' ≫ b = squareCellComponent g₁ tX g₂ tX m y ≫ (Pseudofunctor.CoGrothendieck.map tX).map s' := by
  have hm' : IsTwoCartesianWithCell (F := X) (X := R) (F' := Z) (X' := X) tX tX g₁ g₂ m := hm
  obtain ⟨b₀, hb₀base, hb₀⟩ := StackBigFlatSite.factor_over R.toSchPseudofunctor R.isGroupoid b
    ((CoGrothendieck.map tX).map (CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base))
    (𝟙 B.T) (Category.id_comp _)
  obtain ⟨φ, hφ⟩ := exists_ι_map_of_base_eq_id b₀ hb₀base
  have hφ' : (CoGrothendieck.ι R.toSchPseudofunctor B.T).map φ = b₀ := hφ
  obtain ⟨y0, ft, gt, hcompatm⟩ := (isTwoCartesianWithCell_iff_points.mp hm').2.2 ⟨op B.T⟩
    (schemePointObject B.t).fiber
    (CoGrothendieck.domainCartesianLift (schemePointObject A.t).fiber b.base).fiber φ
  obtain ⟨B₀, hB₀base, hB₀⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid B.arrow
    (CoGrothendieck.cartesianLift (schemePointObject B.t).fiber B.arrow.base) (𝟙 B.u.base)
    (Category.id_comp _)
  obtain ⟨r'₀, hr'₀base, hr'₀⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid
    ((CoGrothendieck.map g₁).map (CoGrothendieck.cartesianLift y0 B.arrow.base) ≫
      (CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft)
    (CoGrothendieck.cartesianLift (schemePointObject B.t).fiber B.arrow.base) (𝟙 B.u.base)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  obtain ⟨φr, hφr⟩ := exists_ι_map_of_base_eq_id r'₀ hr'₀base
  have hr'₀iso : IsIso r'₀ := by
    rw [← hφr]
    have := X.isGroupoid
    exact Functor.map_isIso _ _
  have := hr'₀iso
  have hr'₀invbase : (inv r'₀).base = 𝟙 B.u.base := by
    have h := congrArg (fun k => k.base) (IsIso.inv_hom_id r'₀)
    simp only [CoGrothendieck.categoryStruct_comp_base, CoGrothendieck.categoryStruct_id_base,
      hr'₀base, Category.comp_id] at h
    exact h
  obtain ⟨θf, hθf⟩ := exists_ι_map_of_base_eq_id (B₀ ≫ inv r'₀) (by
    simp only [CoGrothendieck.categoryStruct_comp_base, hB₀base, hr'₀invbase, Category.id_comp])
  have hc1' : IsTwoCartesianWithCell (F := F) (X := X) (F' := P) (X' := Z) i g₁ p₁ j c₁ := hc₁
  obtain ⟨x0, fx, gx, hcompatc⟩ := (isTwoCartesianWithCell_iff_points.mp hc1').2.2 ⟨op B.u.base⟩
    B.u.fiber (CoGrothendieck.domainCartesianLift y0 B.arrow.base).fiber θf
  have hcell : ∀ {W F' Z' X' : StackInGroupoids.{u}}
      (pW : W.toSchPseudofunctor ⟶ F'.toSchPseudofunctor)
      (f' : F'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
      (w : W.toSchPseudofunctor ⟶ Z'.toSchPseudofunctor)
      (pZ : Z'.toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
      (cell : pW ≫ f' ≅ w ≫ pZ) (z : Pseudofunctor.CoGrothendieck W.toSchPseudofunctor),
      squareCellComponent pW f' w pZ cell z =
        (CoGrothendieck.ι X'.toSchPseudofunctor z.base).map (cellAt cell.hom ⟨op z.base⟩ z.fiber) :=
    fun pW f' w pZ cell z =>
      (Category.id_comp _).trans ((Category.comp_id _).trans (totalModificationComponent_hom cell z))
  have heq4 : (CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft) ≫ b =
      squareCellComponent g₁ tX g₂ tX m ⟨B.T, y0⟩ ≫
        (CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
          CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base) := by
    calc (CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft) ≫ b
        = (CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft) ≫ b₀ ≫
            (CoGrothendieck.map tX).map
              (CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base) :=
          congrArg (fun k => (CoGrothendieck.map tX).map
            ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft) ≫ k) hb₀.symm
      _ = (CoGrothendieck.ι R.toSchPseudofunctor B.T).map ((tX.app ⟨op B.T⟩).toFunctor.map ft) ≫
            (CoGrothendieck.ι R.toSchPseudofunctor B.T).map φ ≫
            (CoGrothendieck.map tX).map
              (CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base) := by
          rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, ← hφ']
      _ = (CoGrothendieck.ι R.toSchPseudofunctor B.T).map
            ((tX.app ⟨op B.T⟩).toFunctor.map ft ≫ φ) ≫
            (CoGrothendieck.map tX).map
              (CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base) := by
          rw [← Category.assoc, ← Functor.map_comp]
      _ = (CoGrothendieck.ι R.toSchPseudofunctor B.T).map
            (cellAt m.hom ⟨op B.T⟩ y0 ≫ (tX.app ⟨op B.T⟩).toFunctor.map gt) ≫
            (CoGrothendieck.map tX).map
              (CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base) := by
          rw [hcompatm]
      _ = squareCellComponent g₁ tX g₂ tX m ⟨B.T, y0⟩ ≫
            (CoGrothendieck.map tX).map ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
              CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base) := by
          rw [Functor.map_comp, ← hcell g₁ tX g₂ tX m ⟨B.T, y0⟩,
            ← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, Category.assoc,
            ← Functor.map_comp]
  have hcompatc' : (CoGrothendieck.map i).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫
        (B₀ ≫ inv r'₀) =
      squareCellComponent p₁ i j g₁ c₁ ⟨B.u.base, x0⟩ ≫
        (CoGrothendieck.map g₁).map ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx) := by
    have h := congrArg ((CoGrothendieck.ι X.toSchPseudofunctor B.u.base).map) hcompatc
    simp only [Functor.map_comp] at h
    rw [← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι,
      ← Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι, hθf,
      ← hcell p₁ i j g₁ c₁ ⟨B.u.base, x0⟩] at h
    exact h
  have heq1 : (CoGrothendieck.map i).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ B.arrow =
      squareCellComponent p₁ i j g₁ c₁ ⟨B.u.base, x0⟩ ≫
        (CoGrothendieck.map g₁).map ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
          CoGrothendieck.cartesianLift y0 B.arrow.base) ≫
        (CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft := by
    calc (CoGrothendieck.map i).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ B.arrow
        = (CoGrothendieck.map i).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ B₀ ≫
            CoGrothendieck.cartesianLift (schemePointObject B.t).fiber B.arrow.base :=
          congrArg (fun k => (CoGrothendieck.map i).map
            ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ k) hB₀.symm
      _ = (CoGrothendieck.map i).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫
            (B₀ ≫ inv r'₀) ≫ r'₀ ≫
            CoGrothendieck.cartesianLift (schemePointObject B.t).fiber B.arrow.base := by
          rw [← Category.assoc (B₀ ≫ inv r'₀) r'₀
            (CoGrothendieck.cartesianLift (schemePointObject B.t).fiber B.arrow.base),
            Category.assoc B₀ (inv r'₀) r'₀, IsIso.inv_hom_id, Category.comp_id]
      _ = ((CoGrothendieck.map i).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫
            (B₀ ≫ inv r'₀)) ≫ r'₀ ≫
            CoGrothendieck.cartesianLift (schemePointObject B.t).fiber B.arrow.base := by
          rw [← Category.assoc]
      _ = (squareCellComponent p₁ i j g₁ c₁ ⟨B.u.base, x0⟩ ≫
            (CoGrothendieck.map g₁).map ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx)) ≫
            r'₀ ≫ CoGrothendieck.cartesianLift (schemePointObject B.t).fiber B.arrow.base := by
          rw [hcompatc']
      _ = (squareCellComponent p₁ i j g₁ c₁ ⟨B.u.base, x0⟩ ≫
            (CoGrothendieck.map g₁).map ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx)) ≫
            ((CoGrothendieck.map g₁).map (CoGrothendieck.cartesianLift y0 B.arrow.base) ≫
              (CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft) := by
          rw [hr'₀]
      _ = squareCellComponent p₁ i j g₁ c₁ ⟨B.u.base, x0⟩ ≫
            (CoGrothendieck.map g₁).map ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
              CoGrothendieck.cartesianLift y0 B.arrow.base) ≫
            (CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft := by
          simp only [Functor.map_comp, Category.assoc]
  obtain ⟨s, hs, -⟩ := (terminal_arrow_iff A.arrow).mp A.cartesian
    ((CoGrothendieck.map p₂).obj ⟨B.u.base, x0⟩)
    (squareCellComponent p₂ i j g₂ c₂ ⟨B.u.base, x0⟩ ≫
      (CoGrothendieck.map g₂).map ((CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
        CoGrothendieck.cartesianLift y0 B.arrow.base) ≫
      ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
        CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base))
  have hrIso : IsIso ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) := by
    have := F.isGroupoid
    exact Functor.map_isIso _ _
  have hr'Iso : IsIso ((CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft) := by
    have := X.isGroupoid
    exact Functor.map_isIso _ _
  have hmono : Mono A.arrow.base :=
    ((AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono A.arrow.base).mp A.closed).2
  have habb : a.base ≫ A.arrow.base = B.arrow.base ≫ b.base := by
    have h := congrArg (fun k => k.base) hab
    simp only [CoGrothendieck.categoryStruct_comp_base, CoGrothendieck.map_map_base,
      squareCellComponent_base, Category.comp_id, Category.id_comp] at h
    exact h
  have hsb : s.base ≫ A.arrow.base = B.arrow.base ≫ b.base := by
    have h := congrArg (fun k => k.base) hs
    simp only [CoGrothendieck.categoryStruct_comp_base, CoGrothendieck.map_map_base,
      squareCellComponent_base, CoGrothendieck.ι_map_base, Category.comp_id, Category.id_comp] at h
    exact h
  have hseq : s.base = a.base := by
    have := hmono
    exact (cancel_mono A.arrow.base).mp (hsb.trans habb.symm)
  have hbαβ : ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ a).base =
      (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s).base := by
    simp only [CoGrothendieck.categoryStruct_comp_base, CoGrothendieck.map_map_base,
      squareCellComponent_base, CoGrothendieck.ι_map_base, Category.comp_id, Category.id_comp]
    exact hseq.symm
  obtain ⟨s₀, hs₀base, hs₀⟩ := StackBigFlatSite.factor_over F.toSchPseudofunctor F.isGroupoid s
    (CoGrothendieck.cartesianLift A.u.fiber a.base) (𝟙 B.u.base) (by
      simp only [Category.id_comp]
      exact hseq.symm)
  obtain ⟨a₀, ha₀base, ha₀⟩ := StackBigFlatSite.factor_over Q.toSchPseudofunctor Q.isGroupoid a
    ((CoGrothendieck.map t).map (CoGrothendieck.cartesianLift A.u.fiber a.base)) (𝟙 B.u.base)
    (Category.id_comp _)
  have hΓ : (CoGrothendieck.map f).map
        ((CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ a) ≫
        (squareCellComponent t f i tX κ A.u ≫ (CoGrothendieck.map tX).map A.arrow) =
      (CoGrothendieck.map f).map
        (squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s) ≫
        (squareCellComponent t f i tX κ A.u ≫ (CoGrothendieck.map tX).map A.arrow) :=
    quotientArrowsGamma fx gx ft gt s hab (compat ⟨B.u.base, x0⟩) heq1 hs heq4
  have heq3 : (CoGrothendieck.map t).map ((CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx) ≫ a =
      squareCellComponent p₁ t p₂ t l ⟨B.u.base, x0⟩ ≫ (CoGrothendieck.map t).map s :=
    quotientArrowsEq fx s s₀ hs₀base hs₀ a₀ ha₀base ha₀ hΓ hbαβ hκ
  refine ⟨⟨B.u.base, x0⟩, ⟨B.T, y0⟩,
    (CoGrothendieck.ι Z.toSchPseudofunctor B.u.base).map gx ≫
      CoGrothendieck.cartesianLift y0 B.arrow.base,
    (CoGrothendieck.ι F.toSchPseudofunctor B.u.base).map fx,
    (CoGrothendieck.ι X.toSchPseudofunctor B.T).map ft,
    s,
    (CoGrothendieck.ι X.toSchPseudofunctor B.T).map gt ≫
      CoGrothendieck.cartesianLift (schemePointObject A.t).fiber b.base,
    hrIso, hr'Iso, heq1, hs, heq3, heq4⟩

end HodgeAtoms
