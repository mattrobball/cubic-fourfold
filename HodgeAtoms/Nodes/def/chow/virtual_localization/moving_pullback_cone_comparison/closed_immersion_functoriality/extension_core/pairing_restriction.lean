module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.restrict_point_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
set_option cleanup.letToHave false in
/-- On a chart over the identity the restricted compatible sections have the
prescribed point values and retain their Kronecker pairing with the restricted frame. -/
theorem coneSpecialization_pairingRestriction {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} (hX : IsDeligneMumford X)
    {K : DerivedCategory (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (P : GlobalTwoTermPresentation X hX K) (B : StackFiniteLocallyFreeModule X)
    (dual : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale B) ≅ P.neg.dual)
    (W W' : RelativeConeEmbeddingChart p)
    (sq : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
      ((λ_ p) ≪≫ (ρ_ p).symm) W W') :
    let Z := (normalSheafChartEtaleObject W).object
    let Z' := (normalSheafChartEtaleObject W').object
    let t : Z' ⟶ Z := ⟨AlgSpace.ofScheme.map sq.h, (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (a := (schemeStack W'.U).toSchPseudofunctor) (b := X.toSchPseudofunctor) W'.toSource).symm ≪≫ sq.c₁ ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso (schemeStackMap_def sq.h)) W.toSource⟩
    ∀ {n : ℕ} (y : Fin n → P.neg.val.obj (op Z))
      (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor B.carrier Z))
      (b₀ : Fin n → B.carrier.val.obj (op W.point)),
      (∀ i, (ub i).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = b₀ i) →
      (∀ i h, evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor) P.neg Z
        (y h) (dual.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection B (op Z) (ub i))) =
          if i = h then 1 else 0) →
    ∃ ub' : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor B.carrier Z'),
      (∀ i, (ub' i).1 (Functor.elementsMk Z'.V.obj (op W'.U) (𝟙 W'.U)) =
        B.carrier.val.map sq.pointMap.op (b₀ i)) ∧
      (∀ i h, evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor) P.neg Z'
        (P.neg.val.map t.op (y h)) (dual.hom.val.app (op Z')
          (stackFiniteLocallyFree_toEtaleSection B (op Z') (ub' i))) =
          if i = h then 1 else 0) := by
  intro Z Z' t n y ub b₀ hub hpair
  refine ⟨fun i => (stackFiniteLocallyFree_etalePresheaf B.carrier).map t.op (ub i), ?_, ?_⟩
  · intro i
    exact (coneSpecialization_restrictPointValue B W W' sq (ub i)).trans
      (congrArg (B.carrier.val.map sq.pointMap.op) (hub i))
  intro i h
  let R := structureSheafCommRing X.toSchPseudofunctor
  let x := stackFiniteLocallyFree_toEtaleSection B (op Z) (ub i)
  have hm := evaluateSheafDualSection_map (R := R) (M := P.neg) t (y h) (dual.hom.val.app (op Z) x)
  have hn := PresheafOfModules.naturality_apply dual.hom.val t.op x
  erw [stackFiniteLocallyFree_toEtaleSection_naturality B t.op (ub i), hn, hm, hpair i h]
  split <;> simp
end HodgeAtoms.Stack
