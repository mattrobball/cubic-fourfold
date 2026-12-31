module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_values
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.is_dm_conormal_differential.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.chart_point_factor
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.chart_exists
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_module_cell_map
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_trans_pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.RelativeDifferentialChart
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.schemeMap
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.action_product_chart_lifts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_nodes.chart_points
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


/-- Chart data for a descended conormal surjection over a Cartesian chart: a closed base
change chart of the source immersion through the chart point, with the descended chart
transported to it. -/
theorem conormalLiesOver_chartData {F F' X X' : StackInGroupoids.{u}}
    {tF : StackInGroupoids.Hom F F'} {tX : StackInGroupoids.Hom X X'}
    {i : StackInGroupoids.Hom F X} {f : StackInGroupoids.Hom F' X'}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X} (hi : Stack.IsClosedImmersion i)
    (κ : Cell(F, X'; tF.vcomp f, i.vcomp tX))
    (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) (hc_cart : IsDmCartesianChart c)
    (hc : AlgebraicGeometry.IsClosedImmersion c.schemeMap)
    (e : (Pseudofunctor.CoGrothendieck.map (HodgeAtoms.Stack.ofPresheafHom c.square.1.hom : (ofAlgSpace c.source.object.V).toSchPseudofunctor ⟶ (ofAlgSpace c.target.object.V).toSchPseudofunctor)).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)) ⟶ (schemePointObject (X := ofAlgSpace c.target.object.V) (T := c.target.U) (ofPresheafHom c.target.chart.inv.hom)))
    (he : e.base = c.schemeMap)
    (A : ClosedBaseChangeChart f) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
    (a : (Pseudofunctor.CoGrothendieck.map tF).obj ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))) ⟶ A.u)
    (b : (Pseudofunctor.CoGrothendieck.map tX).obj
        ((Pseudofunctor.CoGrothendieck.map c.target.object.v).obj (schemePointObject (X := ofAlgSpace c.target.object.V) (T := c.target.U) (ofPresheafHom c.target.chart.inv.hom))) ⟶ schemePointObject A.t)
    (hab : (Pseudofunctor.CoGrothendieck.map f).map a ≫ A.arrow =
      squareCellComponent tF f i tX κ ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))) ≫
        (Pseudofunctor.CoGrothendieck.map tX).map
          (@squareCellComponent (ofAlgSpace c.source.object.V) F (ofAlgSpace c.target.object.V) X
            c.source.object.v i (HodgeAtoms.Stack.ofPresheafHom c.square.1.hom : (ofAlgSpace c.source.object.V).toSchPseudofunctor ⟶ (ofAlgSpace c.target.object.V).toSchPseudofunctor) c.target.object.v c.square.2.symm (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)) ≫
            (Pseudofunctor.CoGrothendieck.map c.target.object.v).map e) ≫ b)
    (sq : IsPullback c.schemeMap a.base b.base A.immersion) :
    ∃ (B : ClosedBaseChangeChart i) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
      (a₀ : ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))) ⟶ B.u)
      (b₀ : (Pseudofunctor.CoGrothendieck.map c.target.object.v).obj (schemePointObject (X := ofAlgSpace c.target.object.V) (T := c.target.U) (ofPresheafHom c.target.chart.inv.hom)) ⟶ schemePointObject B.t)
      (inv : B.u ⟶ ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)))) (aB : (Pseudofunctor.CoGrothendieck.map tF).obj B.u ⟶ A.u)
      (bB : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject B.t) ⟶ schemePointObject A.t),
      (Pseudofunctor.CoGrothendieck.map i).map a₀ ≫ B.arrow =
          @squareCellComponent (ofAlgSpace c.source.object.V) F (ofAlgSpace c.target.object.V) X
            c.source.object.v i (HodgeAtoms.Stack.ofPresheafHom c.square.1.hom : (ofAlgSpace c.source.object.V).toSchPseudofunctor ⟶ (ofAlgSpace c.target.object.V).toSchPseudofunctor) c.target.object.v c.square.2.symm (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)) ≫
            (Pseudofunctor.CoGrothendieck.map c.target.object.v).map e ≫ b₀ ∧
        IsPullback c.schemeMap a₀.base b₀.base B.immersion ∧
        (Pseudofunctor.CoGrothendieck.map f).map aB ≫ A.arrow =
          squareCellComponent tF f i tX κ B.u ≫
            (Pseudofunctor.CoGrothendieck.map tX).map B.arrow ≫ bB ∧
        IsPullback B.immersion aB.base bB.base A.immersion ∧
        a₀ ≫ inv = 𝟙 ((Pseudofunctor.CoGrothendieck.map c.source.object.v).obj (schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom))) ∧
        a = (Pseudofunctor.CoGrothendieck.map tF).map a₀ ≫ aB ∧
        b.base = b₀.base ≫ bB.base := by
  classical
  have : AlgebraicGeometry.IsClosedImmersion c.schemeMap := hc
  -- The chart of `X` from `c`, and a closed base change chart `B` of `i` over it.
  let chartT : StackInGroupoids.Hom (schemeStack c.target.U) X :=
    (ofPresheafHom c.target.chart.inv.hom).vcomp c.target.object.v
  obtain ⟨u, carr, hclosed_u, hterm_u⟩ := exists_terminal_arrow_of_isClosedImmersion hi chartT
  have : AlgebraicGeometry.IsClosedImmersion (show u.base ⟶ c.target.U from carr.base) :=
    hclosed_u
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) chartT := by
    have ht : IsRepresentableWith (HoldsViaSome @Etale) chartT :=
      chartTargetToX_isRepresentableEtale (X := X) c.target
    refine ⟨ht.1, ht.2.1, fun S s => ?_⟩
    obtain ⟨R, π, hπ⟩ := ht.2.2 S s
    have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
    exact ⟨R, π, inferInstance⟩
  let ptIso : (Pseudofunctor.CoGrothendieck.map c.target.object.v).obj
      (schemePointObject (X := ofAlgSpace c.target.object.V) (T := c.target.U)
        (ofPresheafHom c.target.chart.inv.hom)) ≅ schemePointObject chartT := Iso.refl _
  have hptbase : ptIso.hom.base = 𝟙 c.target.U := rfl
  let y : Pseudofunctor.CoGrothendieck (ofAlgSpace c.source.object.V).toSchPseudofunctor :=
    schemePointObject (X := ofAlgSpace c.source.object.V) (T := c.source.U)
      (ofPresheafHom c.source.chart.inv.hom)
  let x : Pseudofunctor.CoGrothendieck F.toSchPseudofunctor :=
    (Pseudofunctor.CoGrothendieck.map c.source.object.v).obj y
  let xarr : (Pseudofunctor.CoGrothendieck.map i).obj x ⟶ schemePointObject chartT :=
    @squareCellComponent (ofAlgSpace c.source.object.V) F (ofAlgSpace c.target.object.V) X c.source.object.v i (HodgeAtoms.Stack.ofPresheafHom c.square.1.hom : (ofAlgSpace c.source.object.V).toSchPseudofunctor ⟶ (ofAlgSpace c.target.object.V).toSchPseudofunctor) c.target.object.v
        c.square.2.symm y ≫
      (Pseudofunctor.CoGrothendieck.map c.target.object.v).map e ≫ ptIso.hom
  obtain ⟨a₀, ha₀, -⟩ := (terminal_arrow_iff carr).1 hterm_u x xarr
  have hxarrbase : xarr.base = c.schemeMap := by
    have h2 : xarr.base =
        (@squareCellComponent (ofAlgSpace c.source.object.V) F (ofAlgSpace c.target.object.V) X
          c.source.object.v i (HodgeAtoms.Stack.ofPresheafHom c.square.1.hom :
            (ofAlgSpace c.source.object.V).toSchPseudofunctor ⟶
              (ofAlgSpace c.target.object.V).toSchPseudofunctor) c.target.object.v
          c.square.2.symm y).base ≫ e.base ≫ ptIso.hom.base := rfl
    rw [h2, squareCellComponent_base, he, hptbase, Category.id_comp]
    exact Category.comp_id _
  have ha₀base : a₀.base ≫ carr.base = c.schemeMap := by
    have h1 := congrArg (fun k => k.base) ha₀
    change a₀.base ≫ carr.base = xarr.base at h1
    rw [hxarrbase] at h1
    exact h1
  obtain ⟨gammaIso⟩ := nonempty_iso_of_arrow_schemePointObject (T := u.base) chartT
    ((i.app ⟨op u.base⟩).toFunctor.obj u.fiber) carr
  obtain ⟨g, hg⟩ := hc_cart.exists_schemeMap_factor carr.base u.fiber gammaIso
  have hg₁ : a₀.base ≫ g = 𝟙 x.base := by
    apply (cancel_mono c.schemeMap).1
    simp only [Category.assoc, hg, ha₀base, Category.id_comp]
  have hg₂ : g ≫ a₀.base = 𝟙 u.base := by
    apply (cancel_mono carr.base).1
    simp only [Category.assoc, ha₀base, hg]
    exact (Category.id_comp _).symm
  let ebase : u.base ≅ x.base := ⟨g, a₀.base, hg₂, hg₁⟩
  have hclosed : AlgebraicGeometry.IsClosedImmersion (show x.base ⟶ c.target.U from xarr.base) :=
    by rw [hxarrbase]; exact hc
  have hterm := terminal_arrow_of_base_eq (ν := i) carr hterm_u xarr ebase
    (by change carr.base = g ≫ xarr.base; rw [hxarrbase, hg])
  let B : ClosedBaseChangeChart i := ⟨c.target.U, chartT, x, xarr, hclosed, hterm⟩
  have hb : B.immersion = c.schemeMap := hxarrbase
  refine ⟨B, hsm, 𝟙 x, ptIso.hom, 𝟙 x, a, b, ?_, ?_, ?_, ?_, Category.id_comp _, ?_, ?_⟩
  · rw [CategoryTheory.Functor.map_id, Category.id_comp]
  · change IsPullback c.schemeMap (𝟙 c.source.U) (𝟙 c.target.U) B.immersion
    exact IsPullback.of_vert_isIso ⟨by rw [hb, Category.comp_id, Category.id_comp]⟩
  · rw [hab]
    change _ = squareCellComponent tF f i tX κ x ≫ (Pseudofunctor.CoGrothendieck.map tX).map xarr ≫ b
    dsimp only [xarr, ptIso, Iso.refl_hom]
    rw [Category.comp_id]
  · rw [hb]
    exact sq
  · rw [CategoryTheory.Functor.map_id, Category.id_comp]
  · exact (Category.id_comp _).symm

end HodgeAtoms
