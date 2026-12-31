module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_values
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_groupoid_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_value
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_value_along
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.quotient_arrows
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_equivariant_charts
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback

/-!
# A conormal surjection presenting an equivariant map is natural for arrows of the quotients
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

/-- Let `x` be a point of the closed substack `j` of the action groupoid over a point `y`, whose image under
the projection is the source of a chart `B` of `i` up to a Cartesian square. Then the image of `x` under the
action maps to a chart `A₁` of `i`. If the values of `Q₀` agree through the charts of `j`, then its values
on `B` and `A₁` agree at `x`. -/
private theorem StackConormalSurjection.exists_value_at_action {F X Q P Z : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {i : StackInGroupoids.Hom F X}
    {p₁ p₂ : StackInGroupoids.Hom P F} {j : StackInGroupoids.Hom P Z} {g₁ g₂ : StackInGroupoids.Hom Z X}
    (hj : Stack.IsClosedImmersion j)
    (c₁ : Cell(P, X; p₁.vcomp i, j.vcomp g₁)) (hc₁ : IsTwoCartesianWithCell i g₁ p₁ j c₁)
    (c₂ : Cell(P, X; p₂.vcomp i, j.vcomp g₂)) (hc₂ : IsTwoCartesianWithCell i g₂ p₂ j c₂)
    (l : Cell(P, Q; p₁.vcomp t, p₂.vcomp t))
    (smooth₁ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₁))
    (smooth₂ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₂))
    (charts : ∀ (T : Scheme.{u}) (r : StackInGroupoids.Hom (schemeStack T) X), IsRepresentableWith (HoldsViaSome @Smooth) r →
      ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (v : (Pseudofunctor.CoGrothendieck.map g₁).obj y ⟶ schemePointObject r),
        ∃ (T' : Scheme.{u}) (r' : StackInGroupoids.Hom (schemeStack T') Z) (_ : IsRepresentableWith (HoldsViaSome @Smooth) r')
          (v₁ : y ⟶ schemePointObject r')
          (v₂ : (Pseudofunctor.CoGrothendieck.map g₁).obj (schemePointObject r') ⟶ schemePointObject r),
          (Pseudofunctor.CoGrothendieck.map g₁).map v₁ ≫ v₂ = v)
    (N : StackFiniteLocallyFreeModule Q)
    {Q₀ : StackConormalSurjection i (stackFiniteLocallyFree_pullback t N)}
    (hE : ∀ (D : ClosedBaseChangeChart j) (hD : IsRepresentableWith (HoldsViaSome @Smooth) D.t)
    (B A : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (r : (Pseudofunctor.CoGrothendieck.map p₁).obj D.u ⟶ B.u) (r' : (Pseudofunctor.CoGrothendieck.map g₁).obj (schemePointObject D.t) ⟶ schemePointObject B.t)
    (hr : (Pseudofunctor.CoGrothendieck.map i).map r ≫ B.arrow =
      squareCellComponent p₁ i j g₁ c₁ D.u ≫ (Pseudofunctor.CoGrothendieck.map g₁).map D.arrow ≫ r')
    (sqr : IsPullback D.immersion (show D.u.base ⟶ B.u.base from r.base)
      (show D.T ⟶ B.T from r'.base) B.immersion)
    (s : (Pseudofunctor.CoGrothendieck.map p₂).obj D.u ⟶ A.u) (s' : (Pseudofunctor.CoGrothendieck.map g₂).obj (schemePointObject D.t) ⟶ schemePointObject A.t)
    (hs : (Pseudofunctor.CoGrothendieck.map i).map s ≫ A.arrow =
      squareCellComponent p₂ i j g₂ c₂ D.u ≫ (Pseudofunctor.CoGrothendieck.map g₂).map D.arrow ≫ s')
    (e : (Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₁).obj D.u) ⟶ (Pseudofunctor.CoGrothendieck.map t).obj A.u)
    (he : e = squareCellComponent p₁ t p₂ t l D.u ≫ (Pseudofunctor.CoGrothendieck.map t).map s)
    (sqs : IsPullback D.immersion (show D.u.base ⟶ A.u.base from e.base)
      (show D.T ⟶ A.T from s'.base) A.immersion),
    conormalValue N (Tot(t).map r) sqr (Q₀.map B hB) = conormalValue N e sqs (Q₀.map A hA))
    (B : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
    {x : P.toSchPseudofunctor.CoGrothendieck} {y : Z.toSchPseudofunctor.CoGrothendieck}
    (ιx : (Pseudofunctor.CoGrothendieck.map j).obj x ⟶ y)
    (r : (Pseudofunctor.CoGrothendieck.map p₁).obj x ⟶ B.u)
    (r' : (Pseudofunctor.CoGrothendieck.map g₁).obj y ⟶ schemePointObject B.t)
    (h₁ : (Pseudofunctor.CoGrothendieck.map i).map r ≫ B.arrow =
      squareCellComponent p₁ i j g₁ c₁ x ≫ (Pseudofunctor.CoGrothendieck.map g₁).map ιx ≫ r')
    {k : x.base ⟶ y.base} (hk : k = ιx.base) [AlgebraicGeometry.IsClosedImmersion k]
    (sqB : IsPullback k (show x.base ⟶ B.u.base from r.base) (show y.base ⟶ B.T from r'.base)
      B.immersion) :
    ∃ (A₁ : ClosedBaseChangeChart i) (hA₁ : IsRepresentableWith (HoldsViaSome @Smooth) A₁.t)
      (α₁ : (Pseudofunctor.CoGrothendieck.map p₂).obj x ⟶ A₁.u)
      (β₁ : (Pseudofunctor.CoGrothendieck.map g₂).obj y ⟶ schemePointObject A₁.t)
      (_ : (Pseudofunctor.CoGrothendieck.map i).map α₁ ≫ A₁.arrow =
        (squareCellComponent p₂ i j g₂ c₂ x ≫ (Pseudofunctor.CoGrothendieck.map g₂).map ιx) ≫ β₁)
      (_ : IsPullback k (show x.base ⟶ A₁.u.base from α₁.base) (show y.base ⟶ A₁.T from β₁.base)
        A₁.immersion)
      (sqA₁ : IsPullback k (show x.base ⟶ A₁.u.base from
          (squareCellComponent p₁ t p₂ t l x ≫ (Pseudofunctor.CoGrothendieck.map t).map α₁).base)
        (show y.base ⟶ A₁.T from β₁.base) A₁.immersion),
      conormalValue N (Tot(t).map r) sqB (Q₀.map B hB) =
        conormalValue N (squareCellComponent p₁ t p₂ t l x ≫ Tot(t).map α₁) sqA₁ (Q₀.map A₁ hA₁) := by
  have sqB₀ : IsPullback (show x.base ⟶ y.base from ιx.base) (show x.base ⟶ B.u.base from r.base)
      (show y.base ⟶ B.T from r'.base) B.immersion := hk ▸ sqB
  have hlb : ∀ z, (squareCellComponent p₁ t p₂ t l z).base = 𝟙 _ := squareCellComponent_base p₁ t p₂ t l
  obtain ⟨D, hy', ξ, v₁, r₁, v₂, A₁, hA₁, a₁, b₁, hv, hr₁r, hr₁, h₅, hα₁, sqr₁, sqa₁, sqξ₀⟩ :=
    exists_chart_of_groupoid_point hj c₁ hc₁ c₂ hc₂ smooth₁ smooth₂ B ιx r r' h₁
      (charts B.T B.t hB y r') sqB₀
  have sqξ : IsPullback k (show x.base ⟶ D.u.base from ξ.base) (show y.base ⟶ D.T from v₁.base)
      D.immersion := hk.symm ▸ sqξ₀
  have hvr : (show y.base ⟶ D.T from v₁.base) ≫ (show D.T ⟶ B.T from v₂.base) =
      (show y.base ⟶ B.T from r'.base) := congrArg (fun k => k.base) hv
  have sqA₁ : IsPullback k (show x.base ⟶ A₁.u.base from (Tot(p₂).map ξ ≫ a₁).base)
      (show y.base ⟶ A₁.T from (Tot(g₂).map v₁ ≫ b₁).base) A₁.immersion := sqξ.paste_vert sqa₁
  -- the values on `B` and `A₁` agree on the chart of `j`, and so on `x`
  have hle : (squareCellComponent p₁ t p₂ t l D.u ≫ Tot(t).map a₁).base = a₁.base :=
    (congrArg (· ≫ a₁.base) (hlb D.u)).trans (Category.id_comp _)
  have sqa₁' : IsPullback D.immersion (show D.u.base ⟶ A₁.u.base from (squareCellComponent p₁ t p₂ t l D.u ≫ Tot(t).map a₁).base)
      (show D.T ⟶ A₁.T from b₁.base) A₁.immersion := isPullback_congr_sides sqa₁ hle.symm rfl
  have hE' := hE D hy' B A₁ hB hA₁ r₁ v₂ hr₁ sqr₁ a₁ b₁ h₅ (squareCellComponent p₁ t p₂ t l D.u ≫ Tot(t).map a₁) rfl sqa₁'
  have hl₀ : Tot(t).map (Tot(p₁).map ξ) ≫ squareCellComponent p₁ t p₂ t l D.u ≫ Tot(t).map a₁ = (squareCellComponent p₁ t p₂ t l x) ≫ Tot(t).map (Tot(p₂).map ξ ≫ a₁) := by
    have hn : Tot(t).map (Tot(p₁).map ξ) ≫ squareCellComponent p₁ t p₂ t l D.u = (squareCellComponent p₁ t p₂ t l x) ≫ Tot(t).map (Tot(p₂).map ξ) :=
      squareCellComponent_naturality p₁ t p₂ t l ξ
    rw [← Category.assoc, hn, Category.assoc, Functor.map_comp]
  have hbase : ∀ {w : F.toSchPseudofunctor.CoGrothendieck} (σ : Tot(p₂).obj x ⟶ w),
      ((squareCellComponent p₁ t p₂ t l x) ≫ Tot(t).map σ).base = σ.base := fun σ =>
    (congrArg (· ≫ σ.base) (hlb x)).trans (Category.id_comp _)
  have sqA₁' : IsPullback k (show x.base ⟶ A₁.u.base from ((squareCellComponent p₁ t p₂ t l x) ≫ Tot(t).map (Tot(p₂).map ξ ≫ a₁)).base)
      (show y.base ⟶ A₁.T from (Tot(g₂).map v₁ ≫ b₁).base) A₁.immersion :=
    isPullback_congr_sides sqA₁ (hbase (Tot(p₂).map ξ ≫ a₁)).symm rfl
  have step₁ := conormalValue_eq_of_comp N (Tot(t).map (Tot(p₁).map ξ)) (Tot(t).map r₁) (squareCellComponent p₁ t p₂ t l D.u ≫ Tot(t).map a₁)
    sqr₁ sqa₁' sqξ hE' (Tot(t).map r) ((congrArg (Tot(t)).map hr₁r).symm.trans ((Tot(t)).map_comp _ _))
    ((squareCellComponent p₁ t p₂ t l x) ≫ Tot(t).map (Tot(p₂).map ξ ≫ a₁)) hl₀.symm hvr.symm rfl sqB sqA₁'
  exact ⟨A₁, hA₁, (Tot(p₂).map ξ ≫ a₁), Tot(g₂).map v₁ ≫ b₁, hα₁, sqA₁, sqA₁', step₁⟩

/-- At a point of the action groupoid with isomorphisms to the charts `B` and `A`, the square over `B`
is cartesian, and with a cartesian square from `B` to `A` so is the square over `A`. -/
private theorem isPullback_of_groupoid_point {F X Q R P Z : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {i : StackInGroupoids.Hom F X} {tX : StackInGroupoids.Hom X R}
    {p₁ p₂ : StackInGroupoids.Hom P F} {j : StackInGroupoids.Hom P Z} {g₁ g₂ : StackInGroupoids.Hom Z X}
    (c₁ : Cell(P, X; p₁.vcomp i, j.vcomp g₁))
    (l : Cell(P, Q; p₁.vcomp t, p₂.vcomp t)) (m : Cell(Z, R; g₁.vcomp tX, g₂.vcomp tX))
    (B A : ClosedBaseChangeChart i)
    (a : (Pseudofunctor.CoGrothendieck.map t).obj B.u ⟶ (Pseudofunctor.CoGrothendieck.map t).obj A.u)
    (b : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶
      (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject A.t))
    (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
      (show B.T ⟶ A.T from b.base) A.immersion)
    {x : P.toSchPseudofunctor.CoGrothendieck} {y : Z.toSchPseudofunctor.CoGrothendieck}
    (ιx : (Pseudofunctor.CoGrothendieck.map j).obj x ⟶ y)
    (r : (Pseudofunctor.CoGrothendieck.map p₁).obj x ⟶ B.u)
    (r' : (Pseudofunctor.CoGrothendieck.map g₁).obj y ⟶ schemePointObject B.t)
    (s : (Pseudofunctor.CoGrothendieck.map p₂).obj x ⟶ A.u)
    (s' : (Pseudofunctor.CoGrothendieck.map g₂).obj y ⟶ schemePointObject A.t)
    [IsIso r] [IsIso r']
    (h₁ : (Pseudofunctor.CoGrothendieck.map i).map r ≫ B.arrow =
      squareCellComponent p₁ i j g₁ c₁ x ≫ (Pseudofunctor.CoGrothendieck.map g₁).map ιx ≫ r')
    (h₃ : (Pseudofunctor.CoGrothendieck.map t).map r ≫ a =
      squareCellComponent p₁ t p₂ t l x ≫ (Pseudofunctor.CoGrothendieck.map t).map s)
    (h₄ : (Pseudofunctor.CoGrothendieck.map tX).map r' ≫ b =
      squareCellComponent g₁ tX g₂ tX m y ≫ (Pseudofunctor.CoGrothendieck.map tX).map s') :
    IsPullback (show x.base ⟶ y.base from ιx.base) (show x.base ⟶ B.u.base from r.base)
        (show y.base ⟶ B.T from r'.base) B.immersion ∧
      (show y.base ⟶ B.T from r'.base) ≫ (show B.T ⟶ A.T from b.base) =
        (show y.base ⟶ A.T from s'.base) ∧
      IsPullback (show x.base ⟶ y.base from ιx.base) (show x.base ⟶ A.u.base from s.base)
        (show y.base ⟶ A.T from s'.base) A.immersion := by
  have hlb : ∀ z, (squareCellComponent p₁ t p₂ t l z).base = 𝟙 _ := squareCellComponent_base p₁ t p₂ t l
  have sqB : IsPullback (show x.base ⟶ y.base from ιx.base) (show x.base ⟶ B.u.base from r.base) (show y.base ⟶ B.T from r'.base)
      B.immersion := by
    have hr₂ : IsIso (show x.base ⟶ B.u.base from r.base) :=
      inferInstanceAs (IsIso ((CoGrothendieck.forget F.toSchPseudofunctor).map r))
    have hr₃ : IsIso (show y.base ⟶ B.T from r'.base) :=
      inferInstanceAs (IsIso ((CoGrothendieck.forget X.toSchPseudofunctor).map r'))
    refine IsPullback.of_vert_isIso ⟨?_⟩
    have h : r.base ≫ B.arrow.base = (squareCellComponent p₁ i j g₁ c₁ x).base ≫ ιx.base ≫ r'.base :=
      congrArg (fun k => k.base) h₁
    rw [squareCellComponent_base] at h
    exact (h.trans (Category.id_comp _)).symm
  have hrs : (show x.base ⟶ B.u.base from r.base) ≫ (show B.u.base ⟶ A.u.base from a.base) =
      (show x.base ⟶ A.u.base from s.base) := by
    have h : r.base ≫ a.base = (squareCellComponent p₁ t p₂ t l x).base ≫ s.base :=
      congrArg (fun k => k.base) h₃
    rw [hlb] at h
    exact h.trans (Category.id_comp _)
  have hrs' : (show y.base ⟶ B.T from r'.base) ≫ (show B.T ⟶ A.T from b.base) =
      (show y.base ⟶ A.T from s'.base) := by
    have h : r'.base ≫ b.base = (squareCellComponent g₁ tX g₂ tX m y).base ≫ s'.base :=
      congrArg (fun k => k.base) h₄
    rw [squareCellComponent_base] at h
    exact h.trans (Category.id_comp _)
  have sqA : IsPullback (show x.base ⟶ y.base from ιx.base) (show x.base ⟶ A.u.base from s.base) (show y.base ⟶ A.T from s'.base)
      A.immersion := isPullback_congr_sides (sqB.paste_vert sq) hrs hrs'
  exact ⟨sqB, hrs', sqA⟩

/-- Let `f` be a morphism of quotients with atlases `t` and `tX` and closed base change `i` on the
atlases, and suppose that the values of `Q₀` agree through the charts of the action groupoid. Then `Q₀` is natural for all arrows between the images in the quotients of smooth charts
of `i`. -/
private theorem StackConormalSurjection.natural_of_agree {F X Q R P Z : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {f : StackInGroupoids.Hom Q R} {i : StackInGroupoids.Hom F X} {tX : StackInGroupoids.Hom X R}
    {p₁ p₂ : StackInGroupoids.Hom P F} {j : StackInGroupoids.Hom P Z} {g₁ g₂ : StackInGroupoids.Hom Z X}
    (hi : Stack.IsClosedImmersion i) (hj : Stack.IsClosedImmersion j)
    (κ : Cell(F, R; t.vcomp f, i.vcomp tX)) (hκ : IsTwoCartesianWithCell f tX t i κ)
    (c₁ : Cell(P, X; p₁.vcomp i, j.vcomp g₁)) (hc₁ : IsTwoCartesianWithCell i g₁ p₁ j c₁)
    (c₂ : Cell(P, X; p₂.vcomp i, j.vcomp g₂)) (hc₂ : IsTwoCartesianWithCell i g₂ p₂ j c₂)
    (l : Cell(P, Q; p₁.vcomp t, p₂.vcomp t)) (m : Cell(Z, R; g₁.vcomp tX, g₂.vcomp tX))
    (hm : IsTwoCartesianWithCell tX tX g₁ g₂ m)
    (compat : ∀ z, (Pseudofunctor.CoGrothendieck.map f).map (squareCellComponent p₁ t p₂ t l z) ≫
        squareCellComponent t f i tX κ ((Pseudofunctor.CoGrothendieck.map p₂).obj z) ≫
          (Pseudofunctor.CoGrothendieck.map tX).map (squareCellComponent p₂ i j g₂ c₂ z) =
      squareCellComponent t f i tX κ ((Pseudofunctor.CoGrothendieck.map p₁).obj z) ≫
        (Pseudofunctor.CoGrothendieck.map tX).map (squareCellComponent p₁ i j g₁ c₁ z) ≫
          squareCellComponent g₁ tX g₂ tX m ((Pseudofunctor.CoGrothendieck.map j).obj z))
    (smooth₁ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₁))
    (smooth₂ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₂))
    (charts : ∀ (T : Scheme.{u}) (r : StackInGroupoids.Hom (schemeStack T) X), IsRepresentableWith (HoldsViaSome @Smooth) r →
      ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (v : (Pseudofunctor.CoGrothendieck.map g₁).obj y ⟶ schemePointObject r),
        ∃ (T' : Scheme.{u}) (r' : StackInGroupoids.Hom (schemeStack T') Z) (_ : IsRepresentableWith (HoldsViaSome @Smooth) r')
          (v₁ : y ⟶ schemePointObject r')
          (v₂ : (Pseudofunctor.CoGrothendieck.map g₁).obj (schemePointObject r') ⟶ schemePointObject r),
          (Pseudofunctor.CoGrothendieck.map g₁).map v₁ ≫ v₂ = v)
    (N : StackFiniteLocallyFreeModule Q)
    {Q₀ : StackConormalSurjection i (stackFiniteLocallyFree_pullback t N)}
    (hE : ∀ (D : ClosedBaseChangeChart j) (hD : IsRepresentableWith (HoldsViaSome @Smooth) D.t)
    (B A : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (r : (Pseudofunctor.CoGrothendieck.map p₁).obj D.u ⟶ B.u) (r' : (Pseudofunctor.CoGrothendieck.map g₁).obj (schemePointObject D.t) ⟶ schemePointObject B.t)
    (hr : (Pseudofunctor.CoGrothendieck.map i).map r ≫ B.arrow =
      squareCellComponent p₁ i j g₁ c₁ D.u ≫ (Pseudofunctor.CoGrothendieck.map g₁).map D.arrow ≫ r')
    (sqr : IsPullback D.immersion (show D.u.base ⟶ B.u.base from r.base)
      (show D.T ⟶ B.T from r'.base) B.immersion)
    (s : (Pseudofunctor.CoGrothendieck.map p₂).obj D.u ⟶ A.u) (s' : (Pseudofunctor.CoGrothendieck.map g₂).obj (schemePointObject D.t) ⟶ schemePointObject A.t)
    (hs : (Pseudofunctor.CoGrothendieck.map i).map s ≫ A.arrow =
      squareCellComponent p₂ i j g₂ c₂ D.u ≫ (Pseudofunctor.CoGrothendieck.map g₂).map D.arrow ≫ s')
    (e : (Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₁).obj D.u) ⟶ (Pseudofunctor.CoGrothendieck.map t).obj A.u)
    (he : e = squareCellComponent p₁ t p₂ t l D.u ≫ (Pseudofunctor.CoGrothendieck.map t).map s)
    (sqs : IsPullback D.immersion (show D.u.base ⟶ A.u.base from e.base)
      (show D.T ⟶ A.T from s'.base) A.immersion),
    conormalValue N (Tot(t).map r) sqr (Q₀.map B hB) = conormalValue N e sqs (Q₀.map A hA)) :
    ∀ (B A : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map t).obj B.u ⟶ (Pseudofunctor.CoGrothendieck.map t).obj A.u)
        (b : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶
          (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject A.t))
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ squareCellComponent t f i tX κ A.u ≫
            (Pseudofunctor.CoGrothendieck.map tX).map A.arrow =
          squareCellComponent t f i tX κ B.u ≫ (Pseudofunctor.CoGrothendieck.map tX).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        Q₀.map B hB = conormalValue N a sq (Q₀.map A hA) := by
  intro B A hB hA a b hab sq
  obtain ⟨x, y, ιx, r, r', s, s', hr, hr', h₁, h₂, h₃, h₄⟩ :=
    exists_groupoid_point_of_quotient_arrows κ hκ c₁ hc₁ c₂ l m hm compat B A a b hab
  have hlb : ∀ z, (squareCellComponent p₁ t p₂ t l z).base = 𝟙 _ := squareCellComponent_base p₁ t p₂ t l
  obtain ⟨sqB, hrs', sqA⟩ := isPullback_of_groupoid_point c₁ l m B A a b sq ιx r r' s s' h₁ h₃ h₄
  have hkc : AlgebraicGeometry.IsClosedImmersion (show x.base ⟶ y.base from ιx.base) :=
    MorphismProperty.of_isPullback (P := @AlgebraicGeometry.IsClosedImmersion) sqB.flip B.closed
  obtain ⟨A₁, hA₁, α₁, β₁, hα₁, sqA₁, sqA₁', step₁⟩ := StackConormalSurjection.exists_value_at_action hj
    c₁ hc₁ c₂ hc₂ l smooth₁ smooth₂ charts N hE B hB ιx r r' h₁ (k := (show x.base ⟶ y.base from ιx.base)) rfl sqB
  have hls : ((squareCellComponent p₁ t p₂ t l x) ≫ Tot(t).map s).base = s.base :=
    (congrArg (· ≫ s.base) (hlb x)).trans (Category.id_comp _)
  have sqA' : IsPullback (show x.base ⟶ y.base from ιx.base) (show x.base ⟶ A.u.base from ((squareCellComponent p₁ t p₂ t l x) ≫ Tot(t).map s).base)
      (show y.base ⟶ A.T from s'.base) A.immersion := isPullback_congr_sides sqA hls.symm rfl
  -- the values on `A₁` and `A` agree at the image of `x` under the action
  have hk₂ : (squareCellComponent p₂ i j g₂ c₂ x ≫ Tot(g₂).map ιx).base = (show x.base ⟶ y.base from ιx.base) :=
    (congrArg (· ≫ ιx.base) (squareCellComponent_base p₂ i j g₂ c₂ x)).trans (Category.id_comp _)
  have sqid : IsPullback (show x.base ⟶ y.base from ιx.base) (show x.base ⟶ x.base from (squareCellComponent p₁ t p₂ t l x).base) (𝟙 y.base) (show x.base ⟶ y.base from ιx.base) :=
    isPullback_congr_sides (IsPullback.of_vert_isIso ⟨(Category.comp_id (show x.base ⟶ y.base from ιx.base)).trans
      (Category.id_comp (show x.base ⟶ y.base from ιx.base)).symm⟩) (hlb x).symm rfl
  have step₂ := StackConormalSurjection.value_eq_along hi N Q₀ (squareCellComponent p₂ i j g₂ c₂ x ≫ Tot(g₂).map ιx)
    hk₂ A₁ A hA₁ hA α₁ β₁ hα₁ sqA₁ s s' (h₂.trans (Category.assoc _ _ _).symm) sqA (squareCellComponent p₁ t p₂ t l x) sqid
    (Category.id_comp _).symm (Category.id_comp _).symm sqA₁' sqA'
  -- cancel the isomorphism from `x` to the chart `B`
  have hr₂ : IsIso (Tot(t).map r).base :=
    inferInstanceAs (IsIso ((CoGrothendieck.forget F.toSchPseudofunctor).map r))
  have hr₃ : IsIso (show y.base ⟶ B.T from r'.base) :=
    inferInstanceAs (IsIso ((CoGrothendieck.forget X.toSchPseudofunctor).map r'))
  exact conormalValue_eq_of_chain N (Tot(t).map r) a ((squareCellComponent p₁ t p₂ t l x) ≫ Tot(t).map α₁) ((squareCellComponent p₁ t p₂ t l x) ≫ Tot(t).map s) h₃ hrs' sqB sq sqA₁'
    sqA' step₁ step₂

/-- The values of a conormal surjection which presents an equivariant map agree through every smooth chart
of the action groupoid. -/
private theorem ConormalSurjectionPresents.conormalValue_eq_of_equivariant {F X Q P Z : StackInGroupoids.{u}}
    {t : StackInGroupoids.Hom F Q} {i : StackInGroupoids.Hom F X}
    {p₁ p₂ : StackInGroupoids.Hom P F} {j : StackInGroupoids.Hom P Z}
    {g₁ g₂ : StackInGroupoids.Hom Z X} {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z} (hi : Stack.IsClosedImmersion i)
    (c₁ : Cell(P, X; p₁.vcomp i, j.vcomp g₁)) (hc₁ : IsTwoCartesianWithCell i g₁ p₁ j c₁)
    (c₂ : Cell(P, X; p₂.vcomp i, j.vcomp g₂)) (hc₂ : IsTwoCartesianWithCell i g₂ p₂ j c₂)
    (smooth₁ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₁))
    (smooth₂ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₂))
    (l : Cell(P, Q; p₁.vcomp t, p₂.vcomp t)) (N : StackFiniteLocallyFreeModule Q)
    {Q₀ : StackConormalSurjection i (stackFiniteLocallyFree_pullback t N)}
    {M : DifferentialStackModules F}
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))) ≅ M)
    (q : M ⟶ dmConormalModule i hX hF)
    (h₀ : ConormalSurjectionPresents (hF := hF) (hX := hX) Q₀
      ((dualPullbackEtaleIso t N).inv ≫ ε.hom ≫ q))
    (lin : (dmModulePullback p₁ hF hP).obj M ≅ (dmModulePullback p₂ hF hP).obj M)
    (hlin : IsQuotientModuleLinearization t p₁ p₂ hF hP (stackFiniteLocallyFree_dual N) M ε l lin)
    {b₁ : (dmModulePullback p₁ hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    (hb₁ : IsDmConormalBaseChange hF hX hP hZ i g₁ p₁ j c₁ b₁)
    {b₂ : (dmModulePullback p₂ hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    (hb₂ : IsDmConormalBaseChange hF hX hP hZ i g₂ p₂ j c₂ b₂)
    (equivariant : (dmModulePullback p₁ hF hP).map q ≫ b₁ =
      lin.hom ≫ (dmModulePullback p₂ hF hP).map q ≫ b₂)
    (D : ClosedBaseChangeChart j) (hD : IsRepresentableWith (HoldsViaSome @Smooth) D.t)
    (B A : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (r : (Pseudofunctor.CoGrothendieck.map p₁).obj D.u ⟶ B.u) (r' : (Pseudofunctor.CoGrothendieck.map g₁).obj (schemePointObject D.t) ⟶ schemePointObject B.t)
    (hr : (Pseudofunctor.CoGrothendieck.map i).map r ≫ B.arrow =
      squareCellComponent p₁ i j g₁ c₁ D.u ≫ (Pseudofunctor.CoGrothendieck.map g₁).map D.arrow ≫ r')
    (sqr : IsPullback D.immersion (show D.u.base ⟶ B.u.base from r.base)
      (show D.T ⟶ B.T from r'.base) B.immersion)
    (s : (Pseudofunctor.CoGrothendieck.map p₂).obj D.u ⟶ A.u) (s' : (Pseudofunctor.CoGrothendieck.map g₂).obj (schemePointObject D.t) ⟶ schemePointObject A.t)
    (hs : (Pseudofunctor.CoGrothendieck.map i).map s ≫ A.arrow =
      squareCellComponent p₂ i j g₂ c₂ D.u ≫ (Pseudofunctor.CoGrothendieck.map g₂).map D.arrow ≫ s')
    (e : (Pseudofunctor.CoGrothendieck.map t).obj ((Pseudofunctor.CoGrothendieck.map p₁).obj D.u) ⟶ (Pseudofunctor.CoGrothendieck.map t).obj A.u)
    (he : e = squareCellComponent p₁ t p₂ t l D.u ≫ (Pseudofunctor.CoGrothendieck.map t).map s)
    (sqs : IsPullback D.immersion (show D.u.base ⟶ A.u.base from e.base)
      (show D.T ⟶ A.T from s'.base) A.immersion) :
    conormalValue N (Tot(t).map r) sqr (Q₀.map B hB) = conormalValue N e sqs (Q₀.map A hA) :=
  (conormalValue_eq N (Tot(t).map r) sqr (Q₀.map B hB)).trans
    ((h₀.pullback_eq_of_equivariant hi c₁ hc₁ c₂ hc₂ smooth₁ smooth₂ l N ε q lin hlin hb₁ hb₂ equivariant
      D hD B A hB hA r r' hr sqr s s' hs e he sqs).trans (conormalValue_eq N e sqs (Q₀.map A hA)).symm)

/-- Let `f` be a morphism of quotients with atlases `t` and `tX` and closed base change `i` on the
atlases, and let `Q₀` present an equivariant map from the dual of the pullback of `N` to the conormal
module of `i`. Then `Q₀` is natural for all arrows between the images in the quotients of smooth charts
of `i`. -/
theorem ConormalSurjectionPresents.natural_of_equivariant {F X Q R P Z : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {f : StackInGroupoids.Hom Q R} {i : StackInGroupoids.Hom F X} {tX : StackInGroupoids.Hom X R}
    {p₁ p₂ : StackInGroupoids.Hom P F} {j : StackInGroupoids.Hom P Z} {g₁ g₂ : StackInGroupoids.Hom Z X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    (hi : Stack.IsClosedImmersion i) (hj : Stack.IsClosedImmersion j)
    (κ : Cell(F, R; t.vcomp f, i.vcomp tX)) (hκ : IsTwoCartesianWithCell f tX t i κ)
    (c₁ : Cell(P, X; p₁.vcomp i, j.vcomp g₁)) (hc₁ : IsTwoCartesianWithCell i g₁ p₁ j c₁)
    (c₂ : Cell(P, X; p₂.vcomp i, j.vcomp g₂)) (hc₂ : IsTwoCartesianWithCell i g₂ p₂ j c₂)
    (l : Cell(P, Q; p₁.vcomp t, p₂.vcomp t)) (m : Cell(Z, R; g₁.vcomp tX, g₂.vcomp tX))
    (hm : IsTwoCartesianWithCell tX tX g₁ g₂ m)
    (compat : ∀ z, (Pseudofunctor.CoGrothendieck.map f).map (squareCellComponent p₁ t p₂ t l z) ≫
        squareCellComponent t f i tX κ ((Pseudofunctor.CoGrothendieck.map p₂).obj z) ≫
          (Pseudofunctor.CoGrothendieck.map tX).map (squareCellComponent p₂ i j g₂ c₂ z) =
      squareCellComponent t f i tX κ ((Pseudofunctor.CoGrothendieck.map p₁).obj z) ≫
        (Pseudofunctor.CoGrothendieck.map tX).map (squareCellComponent p₁ i j g₁ c₁ z) ≫
          squareCellComponent g₁ tX g₂ tX m ((Pseudofunctor.CoGrothendieck.map j).obj z))
    (smooth₁ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₁))
    (smooth₂ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₂))
    (charts : ∀ (T : Scheme.{u}) (r : StackInGroupoids.Hom (schemeStack T) X), IsRepresentableWith (HoldsViaSome @Smooth) r →
      ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (v : (Pseudofunctor.CoGrothendieck.map g₁).obj y ⟶ schemePointObject r),
        ∃ (T' : Scheme.{u}) (r' : StackInGroupoids.Hom (schemeStack T') Z) (_ : IsRepresentableWith (HoldsViaSome @Smooth) r')
          (v₁ : y ⟶ schemePointObject r')
          (v₂ : (Pseudofunctor.CoGrothendieck.map g₁).obj (schemePointObject r') ⟶ schemePointObject r),
          (Pseudofunctor.CoGrothendieck.map g₁).map v₁ ≫ v₂ = v)
    (N : StackFiniteLocallyFreeModule Q)
    {Q₀ : StackConormalSurjection i (stackFiniteLocallyFree_pullback t N)}
    {M : DifferentialStackModules F}
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))) ≅ M)
    (q : M ⟶ dmConormalModule i hX hF)
    (h₀ : ConormalSurjectionPresents (hF := hF) (hX := hX) Q₀
      ((dualPullbackEtaleIso t N).inv ≫ ε.hom ≫ q))
    (lin : (dmModulePullback p₁ hF hP).obj M ≅ (dmModulePullback p₂ hF hP).obj M)
    (hlin : IsQuotientModuleLinearization t p₁ p₂ hF hP (stackFiniteLocallyFree_dual N) M ε l lin)
    {b₁ : (dmModulePullback p₁ hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    (hb₁ : IsDmConormalBaseChange hF hX hP hZ i g₁ p₁ j c₁ b₁)
    {b₂ : (dmModulePullback p₂ hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    (hb₂ : IsDmConormalBaseChange hF hX hP hZ i g₂ p₂ j c₂ b₂)
    (equivariant : (dmModulePullback p₁ hF hP).map q ≫ b₁ =
      lin.hom ≫ (dmModulePullback p₂ hF hP).map q ≫ b₂) :
    ∀ (B A : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map t).obj B.u ⟶ (Pseudofunctor.CoGrothendieck.map t).obj A.u)
        (b : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶
          (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject A.t))
        (_ : (Pseudofunctor.CoGrothendieck.map f).map a ≫ squareCellComponent t f i tX κ A.u ≫
            (Pseudofunctor.CoGrothendieck.map tX).map A.arrow =
          squareCellComponent t f i tX κ B.u ≫ (Pseudofunctor.CoGrothendieck.map tX).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        Q₀.map B hB =
          (dualPullbackIsoOfIso (show B.u.base ⟶ A.u.base from a.base)
            ((stackFiniteLocallyFree_pullback t N).pullback A.u)
            ((stackFiniteLocallyFree_pullback t N).pullback B.u)
            (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show B.u.base ⟶ A.u.base from a.base)).map (Q₀.map A hA) ≫
            conormalCartesianMap sq := by
  intro B A hB hA a b hab sq
  refine (StackConormalSurjection.natural_of_agree hi hj κ hκ c₁ hc₁ c₂ hc₂ l m hm compat smooth₁ smooth₂ charts N
    ?_ B A hB hA a b hab sq).trans (conormalValue_eq N a sq (Q₀.map A hA))
  intro D hD B A hB hA r r' hr sqr s s' hs e he sqs
  exact h₀.conormalValue_eq_of_equivariant hi c₁ hc₁ c₂ hc₂ smooth₁ smooth₂ l N ε q lin hlin hb₁ hb₂ equivariant
    D hD B A hB hA r r' hr sqr s s' hs e he sqs

end HodgeAtoms
