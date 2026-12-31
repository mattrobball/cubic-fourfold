module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.curve_index_chart_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.curve_index_chart_data.api
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import TauCeti.AlgebraicGeometry.Curves.Prestable

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-!
# The geometric-fibre clause of `globalCurveIndexResolution`

For an algebraically closed field `k`, a geometric point `x` of `X` and presenting charts
`(D, p, q, α)` and `(D', p', q', α')` of the same 2-fibre product, the schemes `D` and `D'`
are isomorphic over `Spec k`. Hence prestableness, which the node takes as an assumption only
for the chart chosen in its first hypothesis, holds for every presenting chart.
-/

local notation "Cell(" A "," B ";" u "," v ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A)
    (G := StackInGroupoids.toSchPseudofunctor B)) u v

/-- The representing space of a chart `(D, p, q, α)` via the 2-fibre product lift. -/
abbrev chartSpaceRep {U X : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom U X) {T D : Scheme.{0}}
    (t : StackInGroupoids.Hom (schemeStack T) X) (p : D ⟶ T)
    (q : StackInGroupoids.Hom (schemeStack D) U)
    (α : Cell(schemeStack D, X; q.vcomp f, (schemeStackMap p).vcomp t))
    (C : TwoCartesianSquare f t) (hapex : C.apex = (schemeStack D).toSchPseudofunctor)
    (hfst : HEq C.fst q) (hsnd : HEq C.snd (schemeStackMap p))
    (hcomm : HEq C.comm α) :
    SpaceRep f t :=
  let L := twoFibreProductLift.{0, 1, 0, 1} f t q (schemeStackMap p) α
  have hθ : (TwoCartesianSquareAt.mk C hapex hfst hsnd).comm = α := by
    rcases C with ⟨hg1, hg2, hg3, apex, fstC, sndC, commC, isEqC⟩
    dsimp only at hapex hfst hsnd hcomm
    subst hapex
    obtain rfl : fstC = q := eq_of_heq hfst
    obtain rfl : sndC = schemeStackMap p := eq_of_heq hsnd
    obtain rfl : commC = α := eq_of_heq hcomm
    exact TwoCartesianSquareAt.comm_mk_self _ rfl HEq.rfl HEq.rfl
  { space := yoneda.obj D
    isAlgebraicSpace := IsAlgebraicSpace.yoneda_obj D
    equiv := fun b => (L.app ⟨b⟩).toFunctor
    isEquivalence := fun b => by
      have h := twoCartesianSquareAt_lift_app_isEquivalence C q (schemeStackMap p)
        hapex hfst hsnd ⟨b⟩
      rw [hθ] at h
      exact h
    naturality := fun u => Cat.Hom.toNatIso (L.naturality u.toLoc) }

theorem chartSpaceRep_toBase {U X : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom U X) {T D : Scheme.{0}}
    (t : StackInGroupoids.Hom (schemeStack T) X) (p : D ⟶ T)
    (q : StackInGroupoids.Hom (schemeStack D) U)
    (α : Cell(schemeStack D, X; q.vcomp f, (schemeStackMap p).vcomp t))
    (C : TwoCartesianSquare f t) (hapex : C.apex = (schemeStack D).toSchPseudofunctor)
    (hfst : HEq C.fst q) (hsnd : HEq C.snd (schemeStackMap p))
    (hcomm : HEq C.comm α) :
    (chartSpaceRep f t p q α C hapex hfst hsnd hcomm).toBase = yoneda.map p := by
  let L := twoFibreProductLift.{0, 1, 0, 1} f t q (schemeStackMap p) α
  ext b x
  change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
    (((L.app ⟨b⟩).toFunctor.obj (show ULift.{1, 0} (Discrete ((yoneda.obj D).obj b)) from ⟨⟨x⟩⟩)).snd) = _
  rw [twoFibreProductLift_app_obj_snd]
  rfl


/-- Two charts `(D, p, q, α)` and `(D', p', q', α')` presenting the same object `t` differ by
an isomorphism of presheaf representatives over `yoneda.obj T`. -/
theorem presents_yoneda_iso_over_base
    {U X : StackInGroupoids.{0}} (f : StackInGroupoids.Hom U X)
    {T D D' : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) X) (p : D ⟶ T)
    (q : StackInGroupoids.Hom (schemeStack D) U)
    (α : Cell(schemeStack D, X; q.vcomp f, (schemeStackMap p).vcomp t))
    (hrep : curveChartPresents f t p q α)
    (p' : D' ⟶ T) (q' : StackInGroupoids.Hom (schemeStack D') U)
    (α' : Cell(schemeStack D', X; q'.vcomp f, (schemeStackMap p').vcomp t))
    (hrep' : curveChartPresents f t p' q' α') :
    ∃ e : yoneda.obj D ≅ yoneda.obj D', e.hom ≫ yoneda.map p' = yoneda.map p := by
  rcases (curveChartPresents_iff f t p q α).mp hrep with ⟨C, hapex, hfst, hsnd, hcomm⟩
  rcases (curveChartPresents_iff f t p' q' α').mp hrep' with ⟨C', hapex', hfst', hsnd', hcomm'⟩
  let R := chartSpaceRep f t p q α C hapex hfst hsnd hcomm
  let R' := chartSpaceRep f t p' q' α' C' hapex' hfst' hsnd' hcomm'
  obtain ⟨e, he⟩ := space_representation_iso_over_base R R'
  refine ⟨e, ?_⟩
  have hR := chartSpaceRep_toBase f t p q α C hapex hfst hsnd hcomm
  have hR' := chartSpaceRep_toBase f t p' q' α' C' hapex' hfst' hsnd' hcomm'
  rw [← hR, ← hR']
  exact he

/-- Two charts presenting the same object over `T` are isomorphic over `T`. -/
theorem presents_iso_over_base
    {U X : StackInGroupoids.{0}} (f : StackInGroupoids.Hom U X)
    {T D D' : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) X) (p : D ⟶ T)
    (q : StackInGroupoids.Hom (schemeStack D) U)
    (α : Cell(schemeStack D, X; q.vcomp f, (schemeStackMap p).vcomp t))
    (hrep : curveChartPresents f t p q α)
    (p' : D' ⟶ T) (q' : StackInGroupoids.Hom (schemeStack D') U)
    (α' : Cell(schemeStack D', X; q'.vcomp f, (schemeStackMap p').vcomp t))
    (hrep' : curveChartPresents f t p' q' α') :
    ∃ i : D ≅ D', i.hom ≫ p' = p := by
  obtain ⟨e, he⟩ := presents_yoneda_iso_over_base f t p q α hrep p' q' α' hrep'
  let i := yoneda.preimage e.hom
  let j := yoneda.preimage e.inv
  have hij : i ≫ j = 𝟙 D := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage, e.hom_inv_id, yoneda.map_id]
  have hji : j ≫ i = 𝟙 D' := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage, e.inv_hom_id, yoneda.map_id]
  refine ⟨⟨i, j, hij, hji⟩, ?_⟩
  apply yoneda.map_injective
  rw [yoneda.map_comp, yoneda.map_preimage]
  exact he

/-- Prestableness transports across an isomorphism of presenting charts over `T`. -/
theorem presents_prestableFamily_of_prestable
    {U X : StackInGroupoids.{0}} (f : StackInGroupoids.Hom U X)
    {T D D' : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) X) (p : D ⟶ T)
    (q : StackInGroupoids.Hom (schemeStack D) U)
    (α : Cell(schemeStack D, X; q.vcomp f, (schemeStackMap p).vcomp t))
    (hrep : curveChartPresents f t p q α)
    (p' : D' ⟶ T) (q' : StackInGroupoids.Hom (schemeStack D') U)
    (α' : Cell(schemeStack D', X; q'.vcomp f, (schemeStackMap p').vcomp t))
    (hrep' : curveChartPresents f t p' q' α')
    (hp' : PrestableFamily p') :
    PrestableFamily p := by
  obtain ⟨i, hi⟩ := presents_iso_over_base f t p q α hrep p' q' α' hrep'
  rw [← hi]
  exact MorphismProperty.RespectsIso.precomp (@PrestableFamily) i.hom p' hp'

/-- On a geometric fibre, every presenting chart is prestable, given the existence of a
prestable chart at each `(T, t)`. -/
theorem geometric_fibre_prestableFamily
    {U X : StackInGroupoids.{0}} (f : StackInGroupoids.Hom U X)
    (hePres : ∀ (T : Scheme.{0}) (t : StackInGroupoids.Hom (schemeStack T) X),
      ∃ (D : Scheme.{0}) (p : D ⟶ T) (q : StackInGroupoids.Hom (schemeStack D) U),
        (∃ α, curveChartPresents f t p q α) ∧ PrestableFamily p)
    {k : Type} [Field k] [IsAlgClosed k]
    (x : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of k))) X)
    (D : Scheme.{0}) (p : D ⟶ Spec (CommRingCat.of k)) (q : StackInGroupoids.Hom (schemeStack D) U)
    (hrep : ∃ α, curveChartPresents f x p q α) :
    PrestableFamily p := by
  obtain ⟨α, hα⟩ := hrep
  obtain ⟨D', p', q', ⟨α', hα'⟩, hp'⟩ := hePres (Spec (CommRingCat.of k)) x
  exact presents_prestableFamily_of_prestable f x p q α hα p' q' α' hα' hp'

end HodgeAtoms.Stack
