module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.Topology.Sober
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_order.refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_order.fibre_maximal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_order.field_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.open_ordhom_pullback_order_dvr_flat_local
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.flat_local_source_dvr
import HodgeAtoms.Nodes.«def».chow.pushforward_div_norm.coheight_one
import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.Local.StalkDimension
import Hironaka.Scheme.Smooth.Origin

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory WithZero Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For the germ-induced identification `ψS` of the function field of the whole normalization
source with the function field of the generic-fibre scheme `F`, where `θ` is moreover the
geometric generic-fibre morphism (`j_V ∘ θ = c ∘ h ∘ η_F` to the selected coarse space: `h`
the represented first projection to the normalization source, `c` its coarse map and `η_F`
the generic-point morphism of `F`), the chart order at a discrete-valuation point `u` of an
étale chart equals the order of `ψS(s)` at every codimension-one point `x` of `F` lying over
the same point of the source as `u`. -/
@[blueprint "contracted_image.generic_fibre_coefficient_eq_degree.horizontal_orders.chart_horizontal_orders.field_iso_chart_order.canonical_order"]
theorem genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder_canonicalOrder
    {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [AlgebraicGeometry.IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [AlgebraicGeometry.IsIntegral F] [IsLocallyNoetherian F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (ψS : substackFunctionField νM₁.source νM₁.sourceWhole ≃+* F.functionField)
    (θ : Spec F.functionField ⟶
      (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1)
    (hθ : letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 :=
        (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
      ∀ r : Γ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1, ⊤),
      ψS ((eqToIso (substackFunctionField_def νM₁.source νM₁.sourceWhole)).commRingCatIsoToRingEquiv.symm
        ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1.germToFunctionField
          ⊤ r)) =
        (Scheme.ΓSpecIso F.functionField).hom (θ.appTop r))
    (hθgeom :
      (ofPresheafHom (yoneda.map θ ≫
          (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.2.1) :
        (schemeStack (Spec F.functionField)).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace
            (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).1).X.toSchPseudofunctor) =
      (ofPresheafHom
          (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F))).vcomp
        ((ofPresheafHom e.hom).vcomp
          ((R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst _ _)).vcomp
            ((νM₁.sourceWhole.W.lift
                (Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor)
                (fun _ _ => by rw [νM₁.source_is_whole]; trivial)).vcomp
              (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.1.left)))) :
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
    ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) νM₁.source.X)
      (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) (u : U)
      [IsDomain (U.presheaf.stalk u)]
      [IsDiscreteValuationRing (U.presheaf.stalk u)]
      (x : {x : F // Order.coheight x = 1})
      (_ : dmFiniteTypeProperStacks.pointOfScheme νM₁.source.X U p u =
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1))
        (s : (substackFunctionField νM₁.source νM₁.sourceWhole)ˣ),
      (WithZero.unitsWithZeroEquiv
        (Units.map (Ring.ordFrac (U.presheaf.stalk u)).toMonoidHom
          (Units.map
            (chartRationalPullback (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj
              u).toMonoidHom s))).toAdd =
        F.ord ((Units.map ψS.toMonoidHom s : F.functionFieldˣ) : F.functionField) x.1 := by
  intro U p hEt hSurj u hUdom hUdvr x hxpts s
  obtain ⟨W, πF, πU, w, r, hπF, hπU, hwU, hwF, ⟨hrF⟩, ⟨hrU⟩⟩ :=
    genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder_canonicalOrder_refinement
      k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim
      νM₁ g gStack hg_eq hg_proper hg_dense R F e hF_proper ψS θ hθ hθgeom
      U p hEt hSurj u x hxpts
  obtain ⟨x, hxcoh⟩ := x
  subst hwU
  subst hwF
  haveI : Etale πF := hπF
  haveI : Flat πU := hπU
  have hNoethW : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian πF
  have hNoethC : IsNoetherianRing (W.presheaf.stalk w) := by
    obtain ⟨_, ⟨W₀, hW₀, rfl⟩, hwW₀, -⟩ :=
      W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
    have : IsNoetherianRing Γ(W, W₀) :=
      IsLocallyNoetherian.component_noetherian ⟨W₀, hW₀⟩
    let : Algebra Γ(W, W₀) (W.presheaf.stalk w) :=
      TopCat.Presheaf.algebra_section_stalk W.presheaf ⟨w, hwW₀⟩
    have : IsLocalization (hW₀.primeIdealOf ⟨w, hwW₀⟩).asIdeal.primeCompl
        (W.presheaf.stalk w) := hW₀.isLocalization_stalk ⟨w, hwW₀⟩
    exact IsLocalization.isNoetherianRing (hW₀.primeIdealOf ⟨w, hwW₀⟩).asIdeal.primeCompl
      (W.presheaf.stalk w) inferInstance
  haveI : IsNoetherianRing (W.presheaf.stalk w) := hNoethC
  haveI : Ring.KrullDimLE 1 (F.presheaf.stalk (πF w)) :=
    Stacks.Chow.krullDimLE_one_stalk_of_coheight_eq_one hxcoh
  haveI : IsDomain (F.presheaf.stalk (πF w)) := inferInstance
  have hFlatU : ((πU.stalkMap w).hom).Flat := Flat.stalkMap πU w
  have hFlatF : ((πF.stalkMap w).hom).Flat := Flat.stalkMap πF w
  have hMaxU : (IsLocalRing.maximalIdeal (U.presheaf.stalk (πU w))).map (πU.stalkMap w).hom =
      IsLocalRing.maximalIdeal (W.presheaf.stalk w) :=
    genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder_canonicalOrder_fibreMaximal
      k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim
      νM₁ g gStack hg_eq hg_proper hg_dense R F e hF_proper ψS θ hθ hθgeom
      U p hEt hSurj (πU w) ⟨πF w, hxcoh⟩ hxpts W πF πU w r hπF hπU rfl rfl ⟨hrF⟩ ⟨hrU⟩
  have hMaxF : (IsLocalRing.maximalIdeal (F.presheaf.stalk (πF w))).map (πF.stalkMap w).hom =
      IsLocalRing.maximalIdeal (W.presheaf.stalk w) :=
    AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale πF w
  obtain ⟨hCdom, hCdvr, F_U, hF_U, hOrd_U⟩ :=
    ordFrac_eq_of_flat_local_dvr (πU.stalkMap w).hom hFlatU hMaxU
  haveI : IsDomain (W.presheaf.stalk w) := hCdom
  haveI : IsDiscreteValuationRing (W.presheaf.stalk w) := hCdvr
  haveI : IsDiscreteValuationRing (F.presheaf.stalk (πF w)) :=
    HodgeAtoms.flatLocal_source_dvr (πF.stalkMap w).hom hFlatF hMaxF
  obtain ⟨hBdom0, hBdvr0, F_Fr, hF_Fr, hOrd_F⟩ :=
    ordFrac_eq_of_flat_local_dvr (πF.stalkMap w).hom hFlatF hMaxF
  let eF : FractionRing (F.presheaf.stalk (πF w)) ≃+* F.functionField :=
    (IsLocalization.algEquiv (nonZeroDivisors (F.presheaf.stalk (πF w)))
      (FractionRing (F.presheaf.stalk (πF w))) F.functionField).toRingEquiv
  let F_F : F.functionField →+* FractionRing (W.presheaf.stalk w) := F_Fr.comp eF.symm
  have hF_F : ∀ z : (F.presheaf.stalk (πF w)),
      F_F (algebraMap (F.presheaf.stalk (πF w)) F.functionField z) =
        algebraMap (W.presheaf.stalk w) (FractionRing (W.presheaf.stalk w))
          ((πF.stalkMap w).hom z) := by
    intro z
    have h1 : eF.symm (algebraMap (F.presheaf.stalk (πF w)) F.functionField z) =
        algebraMap (F.presheaf.stalk (πF w)) (FractionRing (F.presheaf.stalk (πF w))) z := by
      apply eF.injective
      simp [eF, AlgEquiv.commutes]
    show F_Fr (eF.symm (algebraMap (F.presheaf.stalk (πF w)) F.functionField z)) = _
    rw [h1]
    exact hF_Fr z
  have hOrdF : ∀ z : F.functionField, Ring.ordFrac (W.presheaf.stalk w) (F_F z) =
      Ring.ordFrac (F.presheaf.stalk (πF w)) z := by
    intro z
    have hkey : Ring.ordFrac (F.presheaf.stalk (πF w)) z =
        Ring.ordFrac (F.presheaf.stalk (πF w)) (eF.symm z) := by
      obtain ⟨⟨a, b⟩, hab⟩ :=
        IsLocalization.mk'_surjective (nonZeroDivisors (F.presheaf.stalk (πF w))) z
      have he0 : eF.symm (IsLocalization.mk' F.functionField a b) =
          IsLocalization.mk' (FractionRing (F.presheaf.stalk (πF w))) a b := by
        apply eF.injective
        rw [RingEquiv.apply_symm_apply]
        have hmk : eF (IsLocalization.mk' (FractionRing (F.presheaf.stalk (πF w))) a b) =
            IsLocalization.mk' F.functionField a b := by
          have hc1 : eF (algebraMap (F.presheaf.stalk (πF w))
              (FractionRing (F.presheaf.stalk (πF w))) a) =
              algebraMap (F.presheaf.stalk (πF w)) F.functionField a := by
            simp [eF, AlgEquiv.commutes]
          have hc2 : eF (algebraMap (F.presheaf.stalk (πF w))
              (FractionRing (F.presheaf.stalk (πF w))) (b : F.presheaf.stalk (πF w))) =
              algebraMap (F.presheaf.stalk (πF w)) F.functionField (b : F.presheaf.stalk (πF w)) := by
            simp [eF, AlgEquiv.commutes]
          have hb0 : algebraMap (F.presheaf.stalk (πF w)) F.functionField
              (b : F.presheaf.stalk (πF w)) ≠ 0 :=
            (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr
              (nonZeroDivisors.ne_zero b.2)
          calc eF (IsLocalization.mk' (FractionRing (F.presheaf.stalk (πF w))) a b)
              = algebraMap (F.presheaf.stalk (πF w)) F.functionField a /
                  algebraMap (F.presheaf.stalk (πF w)) F.functionField
                    (b : F.presheaf.stalk (πF w)) := by
                rw [eq_div_iff hb0, ← hc2, ← map_mul,
                  mul_comm (IsLocalization.mk' (FractionRing (F.presheaf.stalk (πF w))) a b),
                  IsLocalization.mk'_spec', hc1]
            _ = IsLocalization.mk' F.functionField a b := by
                rw [eq_comm, eq_div_iff hb0]
                exact (mul_comm _ _).trans (IsLocalization.mk'_spec' F.functionField a b)
        rw [hmk]
      rw [← hab, he0]
      change Ring.ordFrac _ (IsLocalization.mk' F.functionField a b) =
        Ring.ordFrac _ (IsLocalization.mk' (FractionRing (F.presheaf.stalk (πF w))) a b)
      by_cases ha0 : a = 0
      · subst ha0
        simp
      · have ha' : a ∈ nonZeroDivisors (F.presheaf.stalk (πF w)) :=
          mem_nonZeroDivisors_iff_ne_zero.mpr ha0
        have hdiv1 := Ring.ordFrac_eq_div (R := F.presheaf.stalk (πF w))
          (K := F.functionField) ⟨a, ha'⟩ b
        have hdiv2 := Ring.ordFrac_eq_div (R := F.presheaf.stalk (πF w))
          (K := FractionRing (F.presheaf.stalk (πF w))) ⟨a, ha'⟩ b
        rw [hdiv1, hdiv2]
    show Ring.ordFrac (W.presheaf.stalk w) (F_Fr (eF.symm z)) = _
    rw [hOrd_F, ← hkey]
  have hC3 := genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder_canonicalOrder_fieldEq
    k hk M₁ M₂ hM₁ hM₂ hM₂_int B jB hB_ne hjB_open hjB_dense hB_dim MW₁ hMW₁_top hMW₁_dim
    νM₁ g gStack hg_eq hg_proper hg_dense R F e hF_proper ψS θ hθ hθgeom
    U p hEt hSurj (πU w) ⟨πF w, hxcoh⟩ hxpts W πF πU w r hπF hπU rfl rfl ⟨hrF⟩ ⟨hrU⟩ F_U hF_U F_F hF_F
    ((eqToIso (substackFunctionField_def νM₁.source νM₁.sourceWhole)).commRingCatIsoToRingEquiv
      s.val)
  simp only [RingEquiv.symm_apply_apply] at hC3
  have hρs : chartRationalPullback (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj (πU w)
        ((eqToIso (substackFunctionField_def νM₁.source νM₁.sourceWhole)).commRingCatIsoToRingEquiv
          s.val) =
      chartRationalPullback (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj (πU w) s.val := rfl
  have keylog : ∀ (w : WithZero (Multiplicative ℤ)) (hw : w ≠ 0),
      Multiplicative.toAdd (WithZero.unzero hw) = WithZero.log w := by
    intro w hw
    lift w to Multiplicative ℤ using hw
    rfl
  have hLHS : (WithZero.unitsWithZeroEquiv
        (Units.map (Ring.ordFrac (U.presheaf.stalk (πU w))).toMonoidHom
          (Units.map
            (chartRationalPullback (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj
              (πU w)).toMonoidHom s))).toAdd =
      WithZero.log (Ring.ordFrac (U.presheaf.stalk (πU w))
        (chartRationalPullback (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj (πU w) s.val)) := by
    rw [WithZero.unitsWithZeroEquiv_apply]
    exact keylog _ _
  rw [hLHS, HodgeAtoms.AlgebraicCycle.NormPushforward.ord_eq_log_ordFrac (πF w) hxcoh _
    (Units.ne_zero (Units.map ψS.toMonoidHom s))]
  show WithZero.log (Ring.ordFrac (U.presheaf.stalk (πU w))
      (chartRationalPullback (StackOver.ofAlgSpace M₁) MW₁ νM₁ U p hEt hSurj (πU w) s.val)) =
    WithZero.log (Ring.ordFrac (F.presheaf.stalk (πF w)) (ψS s.val))
  rw [← hOrd_U, ← hρs, hC3, hOrdF]

end HodgeAtoms.Stack
