module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_etale_chart_public.sectionOrderChartEtale
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_normalized_chart.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_image_generic
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_case_dvr_chart
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component.api

public section

open CategoryTheory CategoryTheory.MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- For a regular section, the distinguished component of the inverse image
has a normalized chart with a simple zero over the image of the generic point. -/
theorem section_case_normalized_image
    {K : Type u} [Field K]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (q : StackOver.Hom X Y) (hq : IsFlatMorphismDMStacks q.left)
    (hpure : IsPureRelativeDimensionDMStacks q.left 1)
    (s : StackOver.Hom Y X)
    (Gamma : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (s.left.vcomp q.left) (Pseudofunctor.StrongTrans.id Y.X.toSchPseudofunctor))
    (hs : IsStackRegularClosedImmersionOfCodimension 1 s.left)
    (F : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)))
    [hFInv : TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) F]
    (σ : 𝟙_ (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))) ⟶ F)
    (hD : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ σ).objects.prop
          ⟨op T⟩ x ↔
        ∃ y : Y.X.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty ((s.left.app ⟨op T⟩).toFunctor.obj y ≅ x))
    (W : IntegralClosedSubstack Y) (k : ℤ)
    (hW : W.dimension = WithBot.some (Int.toNat k : ℕ∞)) (hk : 0 ≤ k)
    (V_s : IntegralClosedSubstack X)
    (hVs_dim : V_s.dimension = WithBot.some (Int.toNat k : ℕ∞))
    (hVs_char : ∀ (T : Scheme.{u}) (x : X.X.toSchPseudofunctor.obj ⟨op T⟩),
      V_s.W.objects.prop ⟨op T⟩ x ↔
        (locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ σ).objects.prop
            ⟨op T⟩ x ∧
          W.W.objects.prop ⟨op T⟩ ((q.left.app ⟨op T⟩).toFunctor.obj x))
    (V₀ : IntegralClosedSubstack X) (hV₀_comp : IsInverseImageComponent q W V₀)
    (huniq : ∀ Z : IntegralClosedSubstack X, IsInverseImageComponent q W Z →
      (∃ (S : Scheme.{u}) (_ : IsSpecOfField S)
        (y : Y.X.toSchPseudofunctor.obj ⟨op S⟩),
        Z.W.objects.prop ⟨op S⟩ ((s.left.app ⟨op S⟩).toFunctor.obj y)) → Z = V₀)
    (hle : V_s.W ≤ V₀.W)
    (r : StackInGroupoids.Hom W.W.toStack V_s.W.toStack)
    (hr : r.IsFiberwiseEquiv)
    (e : @Iso _ Pseudofunctor.StrongTrans.homCategory
      (r.vcomp (V_s.W.inclusionOver X).left) ((W.W.inclusionOver Y).left.vcomp s.left))
    (a : normalizationDatum X V₀) :
    let Z := locallyFreeSectionZeroSubstack hX.1 F ⟨inferInstance, inferInstance⟩ σ
    (∃ pt, V₀.W.pointsMap pt ∉ Set.range Z.pointsMap) ∧
    ∃ (D_s : IntegralClosedSubstack a.source)
      (hDs_dim : D_s.dimension = WithBot.some (Int.toNat k : ℕ∞)),
      (∃ (c : sectionOrderChartEtale X V₀ a D_s) (I : c.U.IdealSheafData),
        I ≠ ⊥ ∧ I.stalkIdeal c.u = IsLocalRing.maximalIdeal (c.U.presheaf.stalk c.u) ∧
        ∀ (S : Scheme.{u}) (f : S ⟶ c.U), I ≤ f.ker ↔
          Z.objects.prop ⟨op S⟩
            ((((c.p.vcomp a.nu.left).vcomp (V₀.W.inclusionOver X).left).app
              ⟨op S⟩).toFunctor.obj ⟨⟨f⟩⟩)) ∧
      (∀ (D : IntegralClosedSubstack a.source),
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) →
        (∀ (T : Scheme.{u}) (x : D.W.toStack.toSchPseudofunctor.obj ⟨op T⟩),
          Z.objects.prop ⟨op T⟩
            ((((D.W.inclusionOver a.source).left.vcomp
              (a.nu.left.vcomp (V₀.W.inclusionOver X).left)).app ⟨op T⟩).toFunctor.obj x)) →
        D = D_s) ∧
      cyclePushforward
        ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated, a.sourceWhole.isFiniteType⟩
        ⟨V₀.isDeligneMumford, V₀.isSeparated, V₀.isFiniteType⟩
        (show a.source.toOver ⟶ X.toOver from a.nu ≫ ClosedSubstack.inclusionOver X V₀.W)
        (normalization_pushforward_proper X V₀ a)
        k (Finsupp.single ⟨D_s, hDs_dim, hk⟩ 1) =
        Finsupp.single ⟨V_s, hVs_dim, hk⟩ 1 := by
  classical
  intro Z
  obtain ⟨U, hU, hn, p, hp, x, η, J, hη, he, hout, hJ, hm, hdvr, hi⟩ :=
    section_case_dvr_chart_of_section hX hY q hq hpure s Gamma hs F σ hD W k hW hk
      V_s hVs_dim hVs_char V₀ hV₀_comp (by
        rintro A hA ⟨K', hK', w, hw⟩
        exact huniq A hA ⟨Spec (CommRingCat.of K'), IsSpecOfField.ofSpec _ (Field.toIsField _), w.obj, hw⟩)
  refine ⟨⟨_, hout⟩, ?_⟩
  have hci := ((isStackRegularClosedImmersionOfCodimension_iff 1 s.left).mp hs).1
  have hg := section_case_genericPoint_of_section_image (X := X) (Y := Y) s.left hci
    W.W V_s.W r hr e η hη
  erw [← he] at hg
  obtain ⟨D, hd, hc, hu, hpush⟩ := section_case_normalized_chart X V₀ a U p hp x Z J
    hJ hm V_s hle k hVs_dim hk hg
  obtain ⟨c, I, hne, hI, hprop⟩ := hc
  have hj : J.stalkIdeal x ≠ ⊥ := by
    rw [← hm]
    exact IsDiscreteValuationRing.not_a_field _
  refine ⟨D, hd, ⟨c, I, hne hj, hI, hprop⟩, ?_, hpush⟩
  intro A hA ha
  apply hu A hA
  intro T y
  let z := (((A.W.inclusionOver a.source).left.vcomp a.nu.left).app ⟨op T⟩).toFunctor.obj y
  exact (hVs_char T z.obj).mpr ⟨ha T y,
    isContainedInInverseImage_apply (hV₀_comp.isContainedInInverseImage q W V₀) ⟨op T⟩ z.obj z.property⟩

end HodgeAtoms.Stack
