module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_values
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback

/-!
# A smooth chart through a point of the action groupoid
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

local notation "Tot(" a ")" => Pseudofunctor.CoGrothendieck.map a

/-- Let `x` be a point of the closed substack `j` of the action groupoid, over a point `y`, and let its
image under the projection map to a chart `B` of `i`. Then `x` lies on a smooth chart `D` of `j` whose
image under the projection maps to `B`, and whose image under the action is a chart `A₁` of `i`. -/
theorem exists_chart_of_groupoid_point {F X P Z : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {p₁ p₂ : StackInGroupoids.Hom P F}
    {j : StackInGroupoids.Hom P Z} {g₁ g₂ : StackInGroupoids.Hom Z X}
    (hj : Stack.IsClosedImmersion j)
    (c₁ : Cell(P, X; p₁.vcomp i, j.vcomp g₁)) (hc₁ : IsTwoCartesianWithCell i g₁ p₁ j c₁)
    (c₂ : Cell(P, X; p₂.vcomp i, j.vcomp g₂)) (hc₂ : IsTwoCartesianWithCell i g₂ p₂ j c₂)
    (smooth₁ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z),
      IsRepresentableWith (HoldsViaSome @Smooth) t →
        IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₁))
    (smooth₂ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z),
      IsRepresentableWith (HoldsViaSome @Smooth) t →
        IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₂))
    (B : ClosedBaseChangeChart i) {x : P.toSchPseudofunctor.CoGrothendieck}
    {y : Z.toSchPseudofunctor.CoGrothendieck} (ιx : Tot(j).obj x ⟶ y)
    (r : Tot(p₁).obj x ⟶ B.u) (r' : Tot(g₁).obj y ⟶ schemePointObject B.t)
    (h₁ : Tot(i).map r ≫ B.arrow =
      squareCellComponent p₁ i j g₁ c₁ x ≫ Tot(g₁).map ιx ≫ r')
    (chart : ∃ (T' : Scheme.{u}) (y' : StackInGroupoids.Hom (schemeStack T') Z)
      (_ : IsRepresentableWith (HoldsViaSome @Smooth) y') (v₁ : y ⟶ schemePointObject y')
      (v₂ : Tot(g₁).obj (schemePointObject y') ⟶ schemePointObject B.t),
      Tot(g₁).map v₁ ≫ v₂ = r')
    (sqB : IsPullback (show x.base ⟶ y.base from ιx.base) (show x.base ⟶ B.u.base from r.base)
      (show y.base ⟶ B.T from r'.base) B.immersion) :
    ∃ (D : ClosedBaseChangeChart j) (_ : IsRepresentableWith (HoldsViaSome @Smooth) D.t)
      (ξ : x ⟶ D.u) (v₁ : y ⟶ schemePointObject D.t) (r₁ : Tot(p₁).obj D.u ⟶ B.u)
      (v₂ : Tot(g₁).obj (schemePointObject D.t) ⟶ schemePointObject B.t)
      (A₁ : ClosedBaseChangeChart i) (_ : IsRepresentableWith (HoldsViaSome @Smooth) A₁.t)
      (a₁ : Tot(p₂).obj D.u ⟶ A₁.u)
      (b₁ : Tot(g₂).obj (schemePointObject D.t) ⟶ schemePointObject A₁.t),
      Tot(g₁).map v₁ ≫ v₂ = r' ∧ Tot(p₁).map ξ ≫ r₁ = r ∧
      Tot(i).map r₁ ≫ B.arrow =
        squareCellComponent p₁ i j g₁ c₁ D.u ≫ Tot(g₁).map D.arrow ≫ v₂ ∧
      Tot(i).map a₁ ≫ A₁.arrow =
        squareCellComponent p₂ i j g₂ c₂ D.u ≫ Tot(g₂).map D.arrow ≫ b₁ ∧
      Tot(i).map (Tot(p₂).map ξ ≫ a₁) ≫ A₁.arrow =
        (squareCellComponent p₂ i j g₂ c₂ x ≫ Tot(g₂).map ιx) ≫ Tot(g₂).map v₁ ≫ b₁ ∧
      IsPullback D.immersion (show D.u.base ⟶ B.u.base from r₁.base)
        (show D.T ⟶ B.T from v₂.base) B.immersion ∧
      IsPullback D.immersion (show D.u.base ⟶ A₁.u.base from a₁.base)
        (show D.T ⟶ A₁.T from b₁.base) A₁.immersion ∧
      IsPullback (show x.base ⟶ y.base from ιx.base) (show x.base ⟶ D.u.base from ξ.base)
        (show y.base ⟶ D.T from v₁.base) D.immersion := by
  let P₁ := Tot(p₁)
  let P₂ := Tot(p₂)
  let G₁ := Tot(g₁)
  let G₂ := Tot(g₂)
  let Pi := Tot(i)
  let Pj := Tot(j)
  obtain ⟨T', y', hy', v₁, v₂, hv⟩ := chart
  obtain ⟨u, d, hd, hd'⟩ := exists_terminal_arrow_of_isClosedImmersion hj y'
  let D : ClosedBaseChangeChart j := ⟨T', y', u, d, hd, hd'⟩
  obtain ⟨ξ, hξ, -⟩ := (terminal_arrow_iff D.arrow).1 D.cartesian x (ιx ≫ v₁)
  -- its image under the projection maps to `B`
  obtain ⟨r₁, hr₁, -⟩ := (terminal_arrow_iff B.arrow).1 B.cartesian (P₁.obj D.u)
    (squareCellComponent p₁ i j g₁ c₁ D.u ≫ G₁.map D.arrow ≫ v₂)
  have hr₁r : P₁.map ξ ≫ r₁ = r := by
    refine ((terminal_arrow_iff B.arrow).1 B.cartesian (P₁.obj x)
      (squareCellComponent p₁ i j g₁ c₁ x ≫ G₁.map ιx ≫ r')).unique ?_ h₁
    have hn := squareCellComponent_naturality p₁ i j g₁ c₁ ξ
    calc Pi.map (P₁.map ξ ≫ r₁) ≫ B.arrow
        = Pi.map (P₁.map ξ) ≫ squareCellComponent p₁ i j g₁ c₁ D.u ≫ G₁.map D.arrow ≫ v₂ := by
          rw [Functor.map_comp, Category.assoc, hr₁]
      _ = squareCellComponent p₁ i j g₁ c₁ x ≫ G₁.map (Pj.map ξ ≫ D.arrow) ≫ v₂ := by
          rw [← Category.assoc, hn, Functor.map_comp, Category.assoc, Category.assoc]
      _ = _ := by rw [hξ, Functor.map_comp, Category.assoc, hv]
  -- its image under the action is a chart of `i`
  have hDc : AlgebraicGeometry.IsClosedImmersion
      (show D.u.base ⟶ (schemePointObject y').base from D.arrow.base) := D.closed
  obtain ⟨A₁, hA₁, a₁, a₁', b₁, b₁', -, -, -, -, h₅⟩ :=
    exists_closedBaseChangeChart_of_square c₂ (isTwoCartesian_of_withCell hc₂) hj D.arrow
      D.cartesian (fun t' n hn => smooth₂ _ t' (isRepresentableWith_of_schemePointObject_arrow n hn hy'))
  -- the Cartesian squares of schemes
  let k : x.base ⟶ y.base := ιx.base
  have sqr₁ := isPullback_of_square_arrows hj c₁ hc₁ smooth₁ D hy' B r₁ v₂ hr₁
  have sqa₁ := isPullback_of_square_arrows hj c₂ hc₂ smooth₂ D hy' A₁ a₁ b₁ h₅
  have hξr : (show x.base ⟶ D.u.base from ξ.base) ≫ (show D.u.base ⟶ B.u.base from r₁.base) =
      (show x.base ⟶ B.u.base from r.base) := congrArg (fun k => k.base) hr₁r
  have hvr : (show y.base ⟶ D.T from v₁.base) ≫ (show D.T ⟶ B.T from v₂.base) =
      (show y.base ⟶ B.T from r'.base) := congrArg (fun k => k.base) hv
  have hξv : k ≫ (show y.base ⟶ D.T from v₁.base) =
      (show x.base ⟶ D.u.base from ξ.base) ≫ D.immersion := (congrArg (fun k => k.base) hξ).symm
  have sqξ : IsPullback k (show x.base ⟶ D.u.base from ξ.base) (show y.base ⟶ D.T from v₁.base)
      D.immersion := IsPullback.of_bot (isPullback_congr_sides sqB hξr.symm hvr.symm) hξv sqr₁
  have hα₁ : Pi.map (P₂.map ξ ≫ a₁) ≫ A₁.arrow =
      (squareCellComponent p₂ i j g₂ c₂ x ≫ G₂.map ιx) ≫ G₂.map v₁ ≫ b₁ := by
    have hn : Pi.map (P₂.map ξ) ≫ squareCellComponent p₂ i j g₂ c₂ D.u =
        squareCellComponent p₂ i j g₂ c₂ x ≫ G₂.map (Pj.map ξ) :=
      squareCellComponent_naturality p₂ i j g₂ c₂ ξ
    have hm : G₂.map (Pj.map ξ) ≫ G₂.map D.arrow = G₂.map ιx ≫ G₂.map v₁ :=
      (G₂.map_comp _ _).symm.trans ((congrArg G₂.map hξ).trans (G₂.map_comp _ _))
    rw [Pi.map_comp, Category.assoc, h₅, reassoc_of% hn, reassoc_of% hm, Category.assoc]
  exact ⟨D, hy', ξ, v₁, r₁, v₂, A₁, hA₁, a₁, b₁, hv, hr₁r, hr₁, h₅, hα₁, sqr₁, sqa₁, sqξ⟩

end HodgeAtoms
