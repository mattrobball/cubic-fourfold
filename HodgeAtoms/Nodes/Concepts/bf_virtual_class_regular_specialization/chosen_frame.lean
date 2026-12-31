module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.split_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame


public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_frame_splitting
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.free_refinement
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.refine_compare
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.trunc_factor
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.point_chain
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.descent_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_end
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.exact_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_chain
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.representative_neighborhood
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.site_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.slice_over_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chosen_square
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

open DerivedCategory (Q)

/-- A covering sieve supporting local representatives gives a representative
on a refined embedding chart through the specified point. -/
theorem regularSpecialization_chosenChain (hX : IsDeligneMumford X)
    (c : RelativeConeEmbeddingChart p) (x : c.U)
    (GoodP : ∀ P : Scheme.{0}, (P ⟶ c.P) → Prop)
    (localize : ∀ (P : Scheme.{0}) (r : P ⟶ c.P) [Etale r] (z : P),
      r z = c.i x → ∃ (H : Scheme.{0}) (a : H ⟶ P),
        IsAffine H ∧ Etale a ∧ z ∈ Set.range a ∧ GoodP H (a ≫ r))
    {P T : CochainComplex Mod((schemeStack c.U).toSchPseudofunctor) ℤ}
    (χ : Q.obj P ⟶ Q.obj T) :
    let Z := (normalSheafChartEtaleObject c).object
    let R := structureSheafCommRing X.toSchPseudofunctor
    let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
    ∀ (W : Sieve Z), W ∈ etaleTopology X.toSchPseudofunctor Z →
    (∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : V ⟶ Z), W f →
      ∀ {D : Type 2} [Category.{1} D] [Abelian D] [HasDerivedCategory.{1} D]
        (G : Mod((schemeStack c.U).toSchPseudofunctor) ⥤ D) [G.Additive]
        {LG : DerivedCategory Mod((schemeStack c.U).toSchPseudofunctor) ⥤ DerivedCategory D}
        (b : Q ⋙ LG ⟶ G.mapHomologicalComplex (.up ℤ) ⋙ Q)
        (H : SheafOfModules.{1} ((ringCatSheaf R).over V) ⥤ D) [H.IsEquivalence],
        ((normalChartSliceModules hX Z ⋙ G) ≅ (SheafOfModules.overMap (ringCatSheaf R) f ⋙ H)) →
        ∃ v : (G.mapHomologicalComplex (.up ℤ)).obj P ⟶ (G.mapHomologicalComplex (.up ℤ)).obj T,
          LG.map χ ≫ b.app T = b.app P ≫ Q.map v) →
    ∃ (b : RelativeConeEmbeddingChart p) (θ : b.point ⟶ c.point)
      (sq : RelativeChartSquare (p := p) (p' := p) (g := 𝟙 X.toSchPseudofunctor)
        (i := 𝟙 S.toSchPseudofunctor) ((Bicategory.leftUnitor p) ≪≫ (Bicategory.rightUnitor p).symm) c b),
      IsAffine b.U ∧ IsAffine b.P ∧ Etale θ.base ∧ x ∈ Set.range θ.base ∧ θ.base = sq.h ∧ GoodP b.P sq.r ∧
      Nonempty ((normalSheafChartEtaleObject b).object ⟶ Z) ∧
      let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj b.U)
      let RV := structureSheafCommRing (schemeStack b.U).toSchPseudofunctor
      let g := schemeStackMap sq.h
      let ψ := inducedEtaleRingedToposMorphism g hU hV
      let G := Sheaf.modulePullback RU RV ψ
      letI : G.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RV ψ).choose
      let β := Sheaf.ringedToposPullbackCochainComparison RU RV ψ
      ∃ v : (G.mapHomologicalComplex (.up ℤ)).obj P ⟶ (G.mapHomologicalComplex (.up ℤ)).obj T,
        (Sheaf.ringedToposTotalLeftPullback RU RV ψ).map χ ≫ β.app T = β.app P ≫ Q.map v := by
  intro Z R RU hU W hw h
  obtain ⟨b, θ, sq, f, ht, hx, he, hf, hwf, hau, hap, hp⟩ := regularSpecialization_chosenSquare hX c x GoodP localize hw
  refine ⟨b, θ, sq, hau, hap, ht, hx, he, hp, ⟨f⟩, ?_⟩
  intro hV RV g ψ G β
  let : G.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso RU RV ψ).choose
  let V := (normalSheafChartEtaleObject b).object
  let H : SheafOfModules.{1} ((ringCatSheaf R).over V) ⥤ Mod((schemeStack b.U).toSchPseudofunctor) :=
    normalChartSliceModules hX V
  let : H.IsEquivalence := normalChartSliceModules_isEquivalence X hX V
  have compare (hX : IsDeligneMumford X)
      {c b : RelativeConeEmbeddingChart p}
      (f : (normalSheafChartEtaleObject b).object ⟶ (normalSheafChartEtaleObject c).object)
      (a : b.U ⟶ c.U) (hf : EtaleSiteHom.φ f = AlgSpace.ofScheme.map a) :
      let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
      let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj b.U)
      let R := structureSheafCommRing X.toSchPseudofunctor
      let RU := structureSheafCommRing (schemeStack c.U).toSchPseudofunctor
      let RV := structureSheafCommRing (schemeStack b.U).toSchPseudofunctor
      Nonempty (normalChartSliceModules hX (normalSheafChartEtaleObject c).object ⋙
          Sheaf.modulePullback RU RV (inducedEtaleRingedToposMorphism (schemeStackMap a) hU hV) ≅
        SheafOfModules.overMap (ringCatSheaf R) f ⋙
          normalChartSliceModules hX (normalSheafChartEtaleObject b).object) := by
    intro hU hV R RU RV
    have he : schemeStackMap a = algebraicSpaceStackMap (EtaleSiteHom.φ f) := by
      rw [hf]
      exact schemeStackMap_def a
    rw [he]
    exact chartSlice_overMap_iso hX f
  have e := compare hX (c := c) (b := b) f sq.h hf
  exact h (V := V) f hwf (D := Mod((schemeStack b.U).toSchPseudofunctor)) G
    (LG := Sheaf.ringedToposTotalLeftPullback RU RV ψ) β H e.some

/-- Retain the ambient comparison for a split frame over a free chart. -/
theorem regularSpecialization_chosenFrame (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS) (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual) (c : RelativeConeEmbeddingChart p) (x : c.U)
    (GoodP : ∀ P : Scheme.{0}, (P ⟶ c.P) → Prop)
    (localize : ∀ (P : Scheme.{0}) (r : P ⟶ c.P) [Etale r] (z : P),
      r z = c.i x → ∃ (H : Scheme.{0}) (a : H ⟶ P),
        IsAffine H ∧ Etale a ∧ z ∈ Set.range a ∧ GoodP H (a ≫ r))
    (hfree : Stacks.SheafOfModules.IsFiniteFree
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over (normalSheafChartEtaleObject c).object)
      (P.neg.over (normalSheafChartEtaleObject c).object) ∧
    Stacks.SheafOfModules.IsFiniteFree
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over (normalSheafChartEtaleObject c).object)
      (P.zero.over (normalSheafChartEtaleObject c).object)) :
    ∃ (b : RelativeConeEmbeddingChart p) (θ : b.point ⟶ c.point)
      (sq : RelativeChartSquare (p := p) (p' := p) (g := 𝟙 X.toSchPseudofunctor)
        (i := 𝟙 S.toSchPseudofunctor) ((Bicategory.leftUnitor p) ≪≫ (Bicategory.rightUnitor p).symm) c b),
      IsAffine b.U ∧ IsAffine b.P ∧ Etale θ.base ∧ x ∈ Set.range θ.base ∧ θ.base = sq.h ∧ GoodP b.P sq.r ∧
      (∃ (n : ℕ) (w : letI := b.isClosedImmersion; Fin n → Γ(b.i.conormal.obj, ⊤))
          (s : Fin n → N.carrier.val.obj (op b.point)),
        IsConormalFrame hX hS A P.differential (P.iso.hom ≫ m) N dualIso b w s) ∧
      let Z := (normalSheafChartEtaleObject b).object
      let R := structureSheafCommRing X.toSchPseudofunctor
      ∃ (k : ℕ)
        (ι : Fin k → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ P.zero.over Z))
        (π : Fin k → (P.zero.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
        ∑ i, π i ≫ ι i = 𝟙 _ := by
  let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
  let hP := (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)).isAlgebraicStack
  let f := inducedEtaleRingedToposMorphism c.toSource hX hU
  let α := Sheaf.ringedToposPullbackCochainComparison _ _ f
  let L := dmStackDerivedPullback c.toSource hX hU
  let Y := double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)
  obtain ⟨hl, hc, -⟩ := etaleModulePullback_exact_and_kInjective c.toSource hX hU c.etale
  have hi : IsIso (α.app Y) := isIso_pullbackCochainComparison_of_exact f Y
  obtain ⟨M, _, I, t, _⟩ := exists_embeddingConormalEnd c
  let δ := (RelativeDmCotangentDescent hX hU hS hP p (schemeStackMap c.i)
    c.toSource c.toTarget c.overTarget.symm A I).val
  let χ := inv (α.app Y) ≫ L.map (P.iso.hom ≫ m) ≫ δ ≫ conormalTruncationMap t
  obtain ⟨W, hw, h⟩ := exists_chartChainMapSieve hX P.differential c hfree M χ
  obtain ⟨b, θ, sq, hau, hap, ht, hx, heq, hp, ⟨u⟩, v, hv⟩ := regularSpecialization_chosenChain hX c x GoodP localize χ W hw h
  obtain ⟨M', r, I', t', ht'⟩ := exists_embeddingConormalEnd b
  obtain ⟨a, e, d, he, hd⟩ := exists_chartRefinementComparison hX hS A sq I I'
  let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj b.U)
  let g := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hU hV
  obtain ⟨k, hk⟩ := exists_conormalTruncationMap_factor g t (d ≫ conormalTruncationMap t')
  let : (Sheaf.modulePullback _ _ f).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose
  let : (Sheaf.modulePullback _ _ g).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
  let j := inducedEtaleRingedToposMorphism b.toSource hX hV
  let : (Sheaf.modulePullback _ _ j).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ j).choose
  obtain ⟨γ, hγ⟩ := exists_representative_after_descent (α := α)
    (β := Sheaf.ringedToposPullbackCochainComparison _ _ g)
    (η := Sheaf.ringedToposPullbackCochainComparison _ _ (inducedEtaleRingedToposMorphism b.toSource hX hV))
    a e (he Y) (P.iso.hom ≫ m) δ _ d (conormalTruncationMap t) (conormalTruncationMap t') k hd hk
    (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)) v hv
  obtain ⟨n, ι, π, hsplit⟩ := exists_etaleFrameSplitting (X := X) u P.neg hfree.1
  have rep := (hasConormalRepresentative_iff hX hS A P.differential (P.iso.hom ≫ m) b).mpr
    ⟨M', r, I', t', γ, n, ι, π, ht', hγ, hsplit⟩
  refine ⟨b, θ, sq, hau, hap, ht, hx, heq, hp,
    exists_conormalFrameSections hX hS A P.differential (P.iso.hom ≫ m) N dualIso b rep,
    exists_etaleFrameSplitting (X := X) u P.zero hfree.2⟩

end HodgeAtoms.Stack
