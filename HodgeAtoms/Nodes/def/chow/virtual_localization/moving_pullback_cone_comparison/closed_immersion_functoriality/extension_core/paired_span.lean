module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_representative
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_pairing
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_sections
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_stack_resolution_cutoff
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedEquivalence
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

-- The module structure over Γ(W.U, ⊤) needs the point ring unfolded.
set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_pairedSpan
    {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (hX : IsDeligneMumford X)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (N : StackFiniteLocallyFreeModule X)
    (dual : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual)
    (W : RelativeConeEmbeddingChart p) [IsAffine W.U] :
    let R := structureSheafCommRing X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject W).object
    ∀ (k : R.obj.obj (op Z) ≃+* Γ(W.U, ⊤))
      (_ : ∀ r, k.symm r = chartRingSection X Z ((representedGlobalSectionsEvaluation W.U).symm r))
      {ι : Type} [Fintype ι] [DecidableEq ι] (y : ι → P.neg.val.obj (op Z))
      (B : Module.Basis (ι) Γ(W.U, ⊤) (N.carrier.val.obj (op W.point)))
      (ub : ι → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z))
      (_ : ∀ i, (ub i).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = B i)
      (_ : ∀ i h, evaluateSheafDualSection R P.neg Z
        (y h) (dual.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (ub i))) =
          if i = h then 1 else 0),
    ∀ {A₁ : W.U.Modules} (a : P.neg.val.obj (op Z) ≃+ Γ(A₁, ⊤)),
      (∀ (r : R.obj.obj (op Z)) x, a (r • x) = k r • a x) →
      Submodule.span Γ(W.U, ⊤) (Set.range fun i => a (y i)) = ⊤ := by
  intro R Z k hk ι _ _ y B ub hub hpair A₁ a ha
  let A := R.obj.obj (op Z)
  have hz : IsAffineEtaleObject Z := isAffineEtaleObject_schemeChart W.toSource W.etale
  obtain ⟨l,hl,he⟩ := coneSpecialization_chartPairing hX P N dual W
  have hlin (r : A) x : l (r • x) = k r • l x := by
    have h := hl (k r) x
    rw [← hk, k.symm_apply_apply] at h
    exact h
  have hv (i j : ι) : l (y j) (B i) = if i = j then 1 else 0 := by
    rw [← hub]
    apply he
    refine (hpair i j).trans ?_
    rw [← hk]
    split <;> simp
  let φ (i : ι) : P.neg.val.obj (op Z) →ₗ[A] A :=
    { toFun := fun x => k.symm (l x (B i))
      map_add' := by intros; simp
      map_smul' := by
        intro r x
        rw [hlin, LinearMap.smul_apply, smul_eq_mul, map_mul, k.symm_apply_apply]
        rfl }
  have hφ (x : P.neg.val.obj (op Z)) : ∑ i, φ i x • y i = x := by
    apply l.injective
    rw [map_sum]
    apply B.ext
    intro j
    rw [LinearMap.sum_apply]
    simp only [hlin, LinearMap.smul_apply, hv, smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, mul_one]
    exact k.apply_symm_apply _
  refine eq_top_iff.mpr fun z _ => ?_
  obtain ⟨x,rfl⟩ := a.surjective z
  have eq := congrArg a (hφ x)
  rw [map_sum] at eq
  rw [← eq]
  exact Submodule.sum_mem _ fun i _ => by
    rw [ha]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
end HodgeAtoms.Stack
