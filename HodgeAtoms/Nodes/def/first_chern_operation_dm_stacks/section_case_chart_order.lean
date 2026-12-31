module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_trivialization_public.sectionOrderChartTrivialization
public import TauCeti.AlgebraicGeometry.LineBundle.BaseIdeal.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_order_one
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.ZeroLocus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.affine_section_basis_preserved.child1.child1Child1

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A global representative can be trivialized by its own section away from its
zero locus. A maximal zero ideal at the chart point then gives order one. -/
theorem sectionOrder_eq_one_of_global_representative
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X)
    (a : normalizationDatum X W)
    (M : SheafOfModules.{u + 1} (structureSheaf a.source.X.toSchPseudofunctor))
    [TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf a.source.X.toSchPseudofunctor) M]
    (s : rationalSection a.source.X M)
    (hs : s ≠ zeroRationalSection a.source.X M)
    (D : IntegralClosedSubstack a.source)
    (c : sectionOrderChartEtale X W a D)
    (r : rationalSectionRepresentative a.source.X M)
    (hr : rationalSection.mk r = s) (htop : r.denseOpen.val = Set.univ)
    (L : InvertibleSheaf c.U)
    (e : uliftModulePresheaf.{u + 1} _ L.obj.val ≅
      ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj M).val)
    (σ : Γ(L.obj, ⊤)) (hσ : σ ≠ 0)
    (he : e.hom.app (op ⊤) (ULift.up σ) = r.sectionData.val
      (op ⟨zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp ⊤,
        fun _ _ _ => by rw [htop]; trivial⟩))
    (hm : (L.zeroIdealSheaf σ).stalkIdeal c.u =
      IsLocalRing.maximalIdeal (c.U.presheaf.stalk c.u)) :
    sectionOrder X W a M s hs D = 1 := by
  have : IsIntegral c.U := c.hIntegral
  have : SheafOfModules.isInvertible c.U L.obj := L.property
  let O := (L.zeroIdealSheaf σ).support.compl
  have hd : Dense (O : Set c.U) := (L.isEffectiveCartier_zeroIdealSheaf hσ).dense_support_compl
  let i : O ⟶ ⊤ := homOfLE le_top
  let v := L.obj.presheaf.map i.op σ
  have hv : O ≤ L.obj.nonvanishingLocus v := by
    change O ≤ L.obj.nonvanishingLocus (L.obj.presheaf.map i.op σ)
    rw [Scheme.Modules.nonvanishingLocus_map]
    exact le_inf le_rfl (fun x hx => (L.notMem_support_zeroIdealSheaf_iff σ x).mp hx)
  obtain ⟨b, hb⟩ := HodgeAtoms.exists_trivialization_generator_eq L.obj v hv
  let P : ObjectProperty (AlgebraicSpaceEtaleObject a.source.X.toSchPseudofunctor) :=
    fun V => ∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ V.V) (x : T),
      dmFiniteTypeProperStacks.pointOfScheme a.source.X T
        ((HodgeAtoms.Stack.ofPresheafHom g.hom).vcomp V.v) x ∈ r.denseOpen.val
  let U := zariskiRestrictionObj a.source.X.toSchPseudofunctor c.U c.p c.hp
  have mem (A : c.U.Opens) : P (U A) := by
    intro T g x
    rw [htop]
    trivial
  have hgen : e.hom.app (op O) (ULift.up (Scheme.Modules.trivializationGenerator L.obj b)) =
      r.sectionData.val (op ⟨U O, mem O⟩) := by
    have hn := congr($(e.hom.naturality i.op) (ULift.up σ))
    change e.hom.app (op O) (ULift.up v) =
      ((zariskiRestriction a.source.X.toSchPseudofunctor c.U c.p c.hp).obj M).val.map i.op
        (e.hom.app (op ⊤) (ULift.up σ)) at hn
    rw [hb, hn, he]
    exact r.sectionData.property (show (⟨U O, mem O⟩ : P.FullSubcategory) ⟶
      ⟨U ⊤, mem ⊤⟩ from ObjectProperty.homMk
        ((zariskiRestrictionSiteFunctor a.source.X.toSchPseudofunctor c.U c.p c.hp).map i)).op
  let t : sectionOrderChartTrivialization X W a M s hs D c :=
    ⟨L.obj, e, L.property, O, b, hd, r, hr, mem O, hgen⟩
  exact sectionOrder_eq_one_of_chart_global_section X W a M s hs D c t σ hb hm

end HodgeAtoms.Stack
