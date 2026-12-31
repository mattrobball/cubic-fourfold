module

public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow.reduce_to_scheme_base
public import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow.identity_comp
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class_presentation_independence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.cone_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.chart_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_conormal_square.descent_square
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.unique

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.compatible_square
public import HodgeAtoms.Nodes.def.chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.cotangent
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.absolute_theory_iso_aux
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.bf_cone_flat_base_change_witness
import HodgeAtoms.Nodes.Concepts.dm_cotangent_action_square_isos
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at.square_mk.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- A flat change of the scheme and curve bases transports the virtual
class of an absolute theory obtained from the relative stable map theory. -/
theorem behrendFantechiVirtualClass_eq_flatPullback_of_relative_square
    {K : Type} [Field K] {S S' : Scheme.{0}}
    (u : StackInGroupoids.Hom (schemeStack S) (schemeStack (Spec (CommRingCat.of K))))
    (u' : StackInGroupoids.Hom (schemeStack S') (schemeStack (Spec (CommRingCat.of K))))
    {X X' B₁ B₂ : StackOver (Spec (CommRingCat.of K))} {b b' : ℤ} {r₁ r₀ s₁ s₀ s : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack S, u⟩ b)
    (hX' : IsSeparatedDMFiniteType X')
    (hB' : SmoothAlgebraicStackOfDimension ⟨schemeStack S', u'⟩ b')
    (h₁ : SmoothAlgebraicStackOfDimension B₁ b) (h₂ : SmoothAlgebraicStackOfDimension B₂ b')
    (p : StackOver.Hom X ⟨schemeStack S, u⟩)
    (p' : StackOver.Hom X' ⟨schemeStack S', u'⟩) (p₁ : StackOver.Hom X B₁) (p₂ : StackOver.Hom X' B₂)
    (i₁ : StackInGroupoids.Hom B₁.X (schemeStack S)) (i₂ : StackInGroupoids.Hom B₂.X (schemeStack S'))
    (hi₁ : ∀ V, (i₁.app V).toFunctor.IsEquivalence)
    (hi₂ : ∀ V, (i₂.app V).toFunctor.IsEquivalence)
    (e₁ : p.left = p₁.left.vcomp i₁) (e₂ : p'.left = p₂.left.vcomp i₂)
    (E₁ : RelativePerfectObstructionTheory (X := X.X) (Y := B₁.X) p₁.left hX.1 h₁.1)
    (E₂ : RelativePerfectObstructionTheory (X := X'.X) (Y := B₂.X) p₂.left hX'.1 h₂.1)
    (H₁ : BehrendFantechiConeWitness hX h₁ p₁ E₁ r₁ r₀)
    (H₂ : BehrendFantechiConeWitness hX' h₂ p₂ E₂ s₁ s₀)
    (P₁ : RelativeDmCotangentPresentation (X := X.X) (S := (schemeStack S)) p.left)
    (P₂ : RelativeDmCotangentPresentation (X := X'.X) (S := (schemeStack S')) p'.left)
    (t₁ : StackCotangentTransitivityForComposite (X := X.X) (B := B₁.X) (S := (schemeStack S))
      p₁.left i₁ hX.1 h₁.1 hB.1 E₁.presentation (e₁ ▸ P₁))
    (t₂ : StackCotangentTransitivityForComposite (X := X'.X) (B := B₂.X) (S := (schemeStack S'))
      p₂.left i₂ hX'.1 h₂.1 hB'.1 E₂.presentation (e₂ ▸ P₂))
    {C : StackInGroupoids.{0}} (hC : IsAlgebraicStack C)
    {C' : StackInGroupoids.{0}} (hC' : IsAlgebraicStack C')
    (h : StackInGroupoids.Hom C (schemeStack S))
    (h' : StackInGroupoids.Hom C' (schemeStack S')) (hSm : IsSmoothOver ⟨C', h'⟩)
    (g₁ : StackInGroupoids.Hom X.X C)
    (g₂ : StackInGroupoids.Hom X'.X C')
    (hf₁ : p.left = g₁.vcomp h) (hf₂ : p'.left = g₂.vcomp h')
    (R₁ : RelativePerfectObstructionTheory g₁ hX.1 hC)
    (R₂ : RelativePerfectObstructionTheory g₂ hX'.1 hC')
    (T₁ : StackCotangentTransitivityForComposite g₁ h hX.1 hC hB.1 R₁.presentation (hf₁ ▸ P₁))
    (T₂ : StackCotangentTransitivityForComposite g₂ h' hX'.1 hC' hB'.1 R₂.presentation (hf₂ ▸ P₂))
    (A₁ : StableMapAbsoluteObstructionTheory g₁ h p.left hf₁ hX.1 hC hB.1 R₁ P₁ T₁)
    (A₂ : StableMapAbsoluteObstructionTheory g₂ h' p'.left hf₂ hX'.1 hC' hB'.1 R₂ P₂ T₂)
    (j₁ : DerivedCategory.Q.obj E₁.resolution ≅ A₁.homotopyFiber.fiber)
    (j₂ : DerivedCategory.Q.obj E₂.resolution ≅ A₂.homotopyFiber.fiber)
    (τ : StackOver.Hom X' X)
    (flat : IsFlatMorphismDMStacks τ.left) (pure : IsPureRelativeDimensionDMStacks τ.left s)
    (j : StackOver.Hom ⟨schemeStack S', u'⟩ ⟨schemeStack S, u⟩)
    (i : StackInGroupoids.Hom C' C)
    (hi : (i ≫ h : St C' ⟶ St (schemeStack S)) ≅ h' ≫ j.left)
    (e : (τ.left ≫ g₁ : St X'.X ⟶ St C) ≅ g₂ ≫ i)
    (t : (τ.left ≫ p.left : St X'.X ⟶ St (schemeStack S)) ≅ p'.left ≫ j.left)
    (hiFlat : IsRepresentableWith (HoldsViaSome @Flat) i)
    (hjFlat : IsRepresentableWith (HoldsViaSome @Flat) j.left)
    (sqE : IsTwoCartesianWithCell g₁ i τ.left g₂ e)
    (sqT : IsTwoCartesianWithCell p.left j.left τ.left p'.left t)
    (degree : b + s = b')
    (compat : R₁.IsBaseChangeCompatible R₂ τ.left i e) :
    let transport : ∀ {g g' : StackInGroupoids.Hom X.X (schemeStack S)} (e : g = g')
        (P : RelativeDmCotangentPresentation g),
        (e ▸ P : RelativeDmCotangentPresentation g').cotangentObject hX.1 hB.1 =
          P.cotangentObject hX.1 hB.1 := by
      intro g g' e P
      cases e
      rfl
    let transport' : ∀ {g g' : StackInGroupoids.Hom X'.X (schemeStack S')} (e : g = g')
        (P : RelativeDmCotangentPresentation g),
        (e ▸ P : RelativeDmCotangentPresentation g').cotangentObject hX'.1 hB'.1 =
          P.cotangentObject hX'.1 hB'.1 := by
      intro g g' e P
      cases e
      rfl
    E₁.morphism = j₁.hom ≫ A₁.morphism ≫ eqToHom (transport hf₁ P₁) ≫ eqToHom (transport e₁ P₁).symm ≫
      relativeDmCotangentChangeBaseMap i₁ _ t₁.chartComparison hX.1 h₁.1 hB.1 →
    E₂.morphism = j₂.hom ≫ A₂.morphism ≫ eqToHom (transport' hf₂ P₂) ≫ eqToHom (transport' e₂ P₂).symm ≫
      relativeDmCotangentChangeBaseMap i₂ _ t₂.chartComparison hX'.1 h₂.1 hB'.1 →
    ∀ hd : (r₀ : ℤ) - r₁ = (s₀ : ℤ) - s₁,
      rationalChowReindex (X := X'.X) (show b + (r₀ : ℤ) - r₁ + s = b' + s₀ - s₁ by omega)
        (rationalChowFlatPullback hX' hX τ flat s pure _
          (behrendFantechiVirtualClass hX h₁ p₁ E₁ H₁)) =
      behrendFantechiVirtualClass hX' h₂ p₂ E₂ H₂ := by
  intro transport transport' he₁ he₂ hd
  let L := dmStackDerivedPullback τ.left hX.1 hX'.1
  obtain ⟨F₁, W₁, k₁, hk₁, hv₁⟩ := behrendFantechiVirtualClass_reduce_etale_base
    hX hB h₁ p p₁ i₁ hi₁ e₁ E₁ H₁ P₁ t₁ (j₁.hom ≫ A₁.morphism ≫ eqToHom (transport hf₁ P₁))
    (by simpa only [Category.assoc] using he₁)
  obtain ⟨F₂, W₂, k₂, hk₂, hv₂⟩ := behrendFantechiVirtualClass_reduce_etale_base
    hX' hB' h₂ p' p₂ i₂ hi₂ e₂ E₂ H₂ P₂ t₂ (j₂.hom ≫ A₂.morphism ≫ eqToHom (transport' hf₂ P₂))
    (by simpa only [Category.assoc] using he₂)
  obtain ⟨Q,ha,hf,hs,hc⟩ := sqT.exists_square
  obtain ⟨R,ra,rf,rs,rc⟩ := sqE.exists_square
  obtain ⟨_, F, _, _, _, ⟨cF, -⟩, -⟩ :=
    bfConeFlatBaseChangeWitness hX hX' hB hB' p p' τ j t Q ha hf hs hc
      hjFlat F₁ W₁.geometry P₂
  obtain ⟨θ, hθ⟩ := exists_stableMapAbsoluteObstructionTheory_baseChange_iso
    hX.1 hC hB.1 hX'.1 hC' hB'.1 p.left p'.left g₁ g₂ h h' hSm hf₁ hf₂ τ.left i j.left e t
    R₁ R₂ compat P₁ P₂ T₁ T₂ A₁ A₂
    (fun k hk hk' => IsZero.of_iso (F.isZero_homology_of_ne k hk hk')
      ((DerivedCategory.homologyFunctor _ k).mapIso (L.mapIso (k₁ ≪≫ j₁).symm ≪≫ cF)))
    (fun k hk hk' => IsZero.of_iso (E₂.isZero_homology_of_ne k hk hk')
      ((DerivedCategory.homologyFunctor _ k).mapIso j₂.symm))
    (transport hf₁ P₁) (transport' hf₂ P₂)
    (fun a₁ a₂ => relativeDmCotangentChangeBaseMap_baseChange_square hX.1 hX'.1 hC hC' hB.1 hB'.1
      p.left p'.left g₁ g₂ h h' a₁ a₂ τ.left i j.left hi e t P₁ P₂ R₁.presentation R₂.presentation)
    (chartComparison_transport hX.1 hC hB.1 h hf₁ R₁ P₁ T₁ (transport hf₁ P₁))
    (chartComparison_transport hX'.1 hC' hB'.1 h' hf₂ R₂ P₂ T₂ (transport' hf₂ P₂))
    (isIso_cotangentDescent_of_cartesianSquareAt hX.1 hX'.1 hC hC' g₁ g₂ i τ.left hiFlat
      (TwoCartesianSquareAt.mk R ra rf rs) e (by
        rw [← cartesianSquareCell_eq, TwoCartesianSquareAt.mk_eq]
        have H := (TwoCartesianSquareAt.mk R ra rf rs).comm_heq
        rw [TwoCartesianSquareAt.square_mk] at H
        exact eq_of_heq (H.trans rc)) _ _)
    (isIso_cotangentDescent_of_cartesianSquareAt hX.1 hX'.1 hB.1 hB'.1 p.left p'.left j.left τ.left hjFlat
      (TwoCartesianSquareAt.mk Q ha hf hs) t (by
        rw [← cartesianSquareCell_eq, TwoCartesianSquareAt.mk_eq]
        have H := (TwoCartesianSquareAt.mk Q ha hf hs).comm_heq
        rw [TwoCartesianSquareAt.square_mk] at H
        exact eq_of_heq (H.trans hc)) _ _)
  rw [hv₁, hv₂]
  refine behrendFantechiVirtualClass_eq_flatPullback_of_compatible_square hX hX' hB hB'
    p p' τ j t Q ha hf hs hc hjFlat flat pure degree
    F₁ F₂ ⟨L.mapIso (k₁ ≪≫ j₁) ≪≫ θ ≪≫ (k₂ ≪≫ j₂).symm, ?_⟩ W₁ W₂ hd
  apply (cancel_mono (dmCotangentIdentitySquareIso hX'.1 hB'.1 p'.left F₂.presentation P₂).hom).mp
  have h2 : (k₂ ≪≫ j₂).inv ≫ F₂.morphism ≫
      (dmCotangentIdentitySquareIso hX'.1 hB'.1 p'.left F₂.presentation P₂).hom =
      A₂.morphism ≫ eqToHom (transport' hf₂ P₂) := by
    rw [Iso.inv_comp_eq, Iso.trans_hom, Category.assoc]
    exact hk₂.symm
  have h1 : L.map (k₁ ≪≫ j₁).hom ≫ L.map (A₁.morphism ≫ eqToHom (transport hf₁ P₁)) =
      L.map F₁.morphism ≫ L.map (dmCotangentIdentitySquareIso hX.1 hB.1 p.left
        F₁.presentation P₁).hom := by
    rw [← L.map_comp, ← L.map_comp, Iso.trans_hom, Category.assoc]
    exact congrArg L.map hk₁
  have h3 := dmStackDerivedPullback_map_identitySquareIso_comp hX.1 hX'.1 hB.1 hB'.1 p.left p'.left
    τ.left j.left t F₁.presentation P₁ P₂
  have h4 := relativeDmCotangentDescent_comp_identitySquareIso hX.1 hX'.1 hB.1 hB'.1 p.left p'.left
    τ.left j.left t F₁.presentation F₂.presentation P₂
  calc _ = L.map (k₁ ≪≫ j₁).hom ≫ θ.hom ≫ ((k₂ ≪≫ j₂).inv ≫ F₂.morphism ≫
        (dmCotangentIdentitySquareIso hX'.1 hB'.1 p'.left F₂.presentation P₂).hom) := by
        simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, Category.assoc]
    _ = (L.map (k₁ ≪≫ j₁).hom ≫ L.map (A₁.morphism ≫ eqToHom (transport hf₁ P₁))) ≫
        (RelativeDmCotangentDescent hX.1 hX'.1 hB.1 hB'.1 p.left p'.left τ.left
          j.left t P₁ P₂).val := by
        rw [h2, hθ, Category.assoc]
    _ = L.map F₁.morphism ≫ (RelativeDmCotangentDescent hX.1 hX'.1 hB.1 hB'.1 p.left p'.left τ.left
          j.left t F₁.presentation P₂).val := by
        rw [h1, Category.assoc]; exact congrArg (_ ≫ ·) h3
    _ = _ := by rw [Category.assoc]; exact congrArg (_ ≫ ·) h4.symm

end HodgeAtoms.Stack
