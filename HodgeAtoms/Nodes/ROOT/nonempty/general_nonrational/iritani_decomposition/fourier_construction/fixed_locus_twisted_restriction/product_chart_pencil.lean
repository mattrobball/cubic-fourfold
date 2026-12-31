module
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_local
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_complex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.affine_etale_presentation_homotopy_lift
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocus
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

/-- On an affine chart, a derived endomorphism of a two-term vector bundle
complex admits a polynomial controlling invertibility after restriction. -/
theorem bigJFixed_product_chart {V : Scheme.{0}} [IsAffine V]
    (hv : IsDeligneMumford (schemeStack V))
    [HasDerivedCategory.{1} (DifferentialStackModules (schemeStack V))]
    (P : CochainComplex (DifferentialStackModules (schemeStack V)) ℤ)
    (hz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n))
    (hf : ∀ n : ℤ, n = -1 ∨ n = 0 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)) (P.X n))
    (d : DerivedCategory.Q.obj P ⟶ DerivedCategory.Q.obj P)
    (scalar : ∀ (M : DifferentialStackModules (schemeStack V)) (t : Γ(V,⊤)),
      ∃ σ : M ⟶ M, (∀ x : M.val.obj (op (schemeEtaleObj V (𝟙 V))),
        σ.val.app (op (schemeEtaleObj V (𝟙 V))) x = schemeEtaleRingEquiv V (𝟙 V) t • x) ∧
        ∀ {W : Scheme.{0}} (r : W ⟶ V) (hw : IsDeligneMumford (schemeStack W)),
          IsUnit (r.appTop t) → IsIso ((dmModulePullback (schemeStackMap r) hv hw).map σ)) :
    ∃ p : Polynomial Γ(V,⊤), p.eval 0 = 1 ∧ ∀ (l : ℤ) {W : Scheme.{0}} (r : W ⟶ V)
      (hw : IsDeligneMumford (schemeStack W))
      [HasDerivedCategory.{1} (DifferentialStackModules (schemeStack W))],
      IsUnit (r.appTop (p.eval l)) →
      IsIso ((dmStackDerivedPullback (schemeStackMap r) hv hw).map (𝟙 _ + l • d)) := by
  obtain ⟨f,rfl⟩ := affine_etale_presentation_homotopy_lift V P P hz hz hf hf d
  have term (n : ℤ) (hn : n = -1 ∨ n = 0) :
      ∃ p : Polynomial Γ(V,⊤), p.eval 0 = 1 ∧ ∀ (l : ℤ) {W : Scheme.{0}} (r : W ⟶ V)
        (hw : IsDeligneMumford (schemeStack W)), IsUnit (r.appTop (p.eval l)) →
        IsIso ((dmModulePullback (schemeStackMap r) hv hw).map (𝟙 _ + l • f.f n)) := by
    obtain ⟨p,hp,H⟩ := bigJFixed_product_local hv (P.X n) (hf n hn) (f.f n)
    refine ⟨p,hp,?_⟩
    intro l W r hw hu
    obtain ⟨σ,hσ,hi⟩ := scalar (P.X n) (p.eval l)
    obtain ⟨g,ha,hb⟩ := H l σ hσ
    let F := dmModulePullback (schemeStackMap r) hv hw
    have ha' : IsIso (F.map (𝟙 _ + l • f.f n) ≫ F.map g) := by
      rw [← F.map_comp, ha]
      exact hi r hw hu
    have hb' : IsIso (F.map g ≫ F.map (𝟙 _ + l • f.f n)) := by
      rw [← F.map_comp, hb]
      exact hi r hw hu
    exact Stacks.AlgebraicGeometry.isIso_of_isIso_comp_left_and_right (F.map g) _ (F.map g)
  obtain ⟨p,hp,h⟩ := term (-1) (.inl rfl)
  obtain ⟨q,hq,k⟩ := term 0 (.inr rfl)
  refine ⟨p*q,by rw [Polynomial.eval_mul, hp, hq, one_mul],?_⟩
  intro l W r hw _ hu
  rw [Polynomial.eval_mul, map_mul] at hu
  refine bigJFixed_product_complex _ _ (inducedEtaleRingedToposMorphism
    (schemeStackMap r) hv hw) P hz hf f l ?_
  intro n hn
  rw [← dmModulePullback_def]
  rcases hn with rfl | rfl
  · exact h l r hw (isUnit_of_mul_isUnit_left hu)
  · exact k l r hw (isUnit_of_mul_isUnit_right hu)
end HodgeAtoms.Stack
