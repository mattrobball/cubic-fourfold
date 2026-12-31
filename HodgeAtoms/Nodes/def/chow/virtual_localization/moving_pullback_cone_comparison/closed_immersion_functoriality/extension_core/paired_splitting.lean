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

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_pairedSplitting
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
      {n : ℕ} (y : Fin n → P.neg.val.obj (op Z))
      (B : Module.Basis (Fin n) Γ(W.U, ⊤) (N.carrier.val.obj (op W.point)))
      (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier Z))
      (_ : ∀ i, (ub i).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = B i)
      (_ : ∀ i h, evaluateSheafDualSection R P.neg Z
        (y h) (dual.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (ub i))) =
          if i = h then 1 else 0),
    let T := op (Over.mk (𝟙 Z))
    ∃ (l : P.neg.val.obj (op Z) ≃+ Module.Dual Γ(W.U, ⊤) (N.carrier.val.obj (op W.point)))
      (ι : Fin n → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ P.neg.over Z))
      (π : Fin n → (P.neg.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
      (∀ (r : R.obj.obj (op Z)) x, l (r • x) = k r • l x) ∧
      ∑ i, π i ≫ ι i = 𝟙 _ ∧
      (∀ i, (ι i).val.app T (1 : R.obj.obj (op Z)) = y i) ∧
      ∀ i j, evaluateSheafDualSection R P.neg Z (y j)
        (dual.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (ub i))) =
        (π i).val.app T ((ι j).val.app T (1 : R.obj.obj (op Z))) := by
  intro R Z k hk n y B ub hub hpair T
  let A := R.obj.obj (op Z)
  have hz : IsAffineEtaleObject Z := isAffineEtaleObject_schemeChart W.toSource W.etale
  obtain ⟨l,hl,he⟩ := coneSpecialization_chartPairing hX P N dual W
  have hlin (r : A) x : l (r • x) = k r • l x := by
    have h := hl (k r) x
    rw [← hk, k.symm_apply_apply] at h
    exact h
  have hv (i j : Fin n) : l (y j) (B i) = if i = j then 1 else 0 := by
    rw [← hub]
    apply he
    refine (hpair i j).trans ?_
    rw [← hk]
    split <;> simp
  let φ (i : Fin n) : P.neg.val.obj (op Z) →ₗ[A] A :=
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
  have hlf : P.neg.IsLocallyFree := P.neg_locallyFree.1
  have hm : P.neg.IsQuasicoherent := inferInstance
  let L := SheafOfModules.unit (ringCatSheaf R)
  let u := Stacks.SheafOfModules.unitHomEquivOfIsTerminal Over.mkIdTerminal (P.neg.over Z)
  let ι := fun i => u.symm (y i)
  choose π hπ using fun i => (affineFrameEvaluation hX Z hz P.neg L hm).2 (ModuleCat.ofHom (φ i))
  have hi (i : Fin n) : (ι i).val.app T (1 : A) = y i := u.apply_symm_apply (y i)
  have hπ' (i : Fin n) (x : P.neg.val.obj (op Z)) : (π i).val.app T x = φ i x :=
    congrArg (fun g => g x) (hπ i)
  have hs : ∑ i, π i ≫ ι i = 𝟙 _ := by
    apply (affineFrameEvaluation hX Z hz P.neg P.neg hm).1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let e : (P.neg.over Z ⟶ P.neg.over Z) →+ P.neg.val.obj (op Z) :=
      AddMonoidHom.mk' (fun f => (f.val.app T).hom x) (fun _ _ => rfl)
    change e (∑ i, π i ≫ ι i) = x
    rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) (hφ x)
    change (ι i).val.app T ((π i).val.app T x) = _
    refine (congrArg (fun a : A => (ι i).val.app T a) (hπ' i x)).trans ?_
    refine Eq.trans ?_ (congrArg ((φ i x) • ·) (hi i))
    exact (congrArg (fun a : A => (ι i).val.app T a) (mul_one (φ i x)).symm).trans
      (((ι i).val.app T).hom.map_smul (φ i x) (1 : A))
  have hdual (i j : Fin n) : evaluateSheafDualSection R P.neg Z (y j)
      (dual.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection N (op Z) (ub i))) =
      (π i).val.app T ((ι j).val.app T (1 : A)) := by
    rw [hpair, hi, hπ']
    change _ = k.symm (l (y j) (B i))
    rw [hv]
    split <;> simp
  exact ⟨l, ι, π, hlin, hs, hi, hdual⟩

end HodgeAtoms.Stack
