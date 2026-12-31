module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«change».«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.perfect_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fiber_pullback
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.amplitude.etale_local_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_pullback

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

/-- The case of a scheme on which both `A` and `B` have two-term presentations. -/
theorem bigJFixed_fiber_perfect_model {W : Scheme.{0}}
    {K A B : DerivedCategory (DifferentialStackModules (schemeStack W))}
    {a : K ⟶ A} {j : A ⟶ B} {d : B ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk a j d ∈ distTriang _)
    (hj : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules (schemeStack W)) 0).map j))
    {P G : CochainComplex (DifferentialStackModules (schemeStack W)) ℤ}
    (hPz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n))
    (hPf : ∀ n : ℤ, n = -1 ∨ n = 0 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) (P.X n))
    (hGz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (G.X n))
    (hGf : ∀ n : ℤ, n = -1 ∨ n = 0 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) (G.X n))
    (e : A ≅ DerivedCategory.Q.obj P) (f : B ≅ DerivedCategory.Q.obj G) :
    PerfectAmplitudeComplex (schemeStack W) (schemeStack_isDeligneMumford W) K := by
  refine perfectAmplitudeComplex_of_twoTerm_fiber_on_scheme _ hPz hPf hGz hGf
    (a ≫ e.hom) (e.inv ≫ j ≫ f.hom) (f.inv ≫ d) ?_ ?_
  · exact isomorphic_distinguished _ hT _
      (Triangle.isoMk _ _ (Iso.refl _) e.symm f.symm (by simp) (by simp) (by simp))
  · rw [Functor.map_comp, Functor.map_comp]
    infer_instance

/-- In a distinguished triangle `K ⟶ A ⟶ B` on a Deligne–Mumford stack with `A` and `B`
perfect of amplitude `[-1, 0]` and `H⁰(A) ⟶ H⁰(B)` an epimorphism, `K` is perfect of
amplitude `[-1, 0]`. -/
theorem bigJFixed_fiber_perfect {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {K A B : DerivedCategory (DifferentialStackModules X)}
    {a : K ⟶ A} {j : A ⟶ B} {d : B ⟶ K⟦(1 : ℤ)⟧} (hT : Triangle.mk a j d ∈ distTriang _)
    (hA : PerfectAmplitudeComplex X hX A) (hB : PerfectAmplitudeComplex X hX B)
    (hj : Epi ((DerivedCategory.homologyFunctor (DifferentialStackModules X) 0).map j)) :
    PerfectAmplitudeComplex X hX K := by
  obtain ⟨ι, V, v, hv, hs, hl⟩ := bigJFixed_perfect_charts hX hB
  refine perfectAmplitudeComplex_of_etaleCover hX K V v hv hs
    (fun i => smallEtaleHasDerivedCategory _) (fun i => ?_)
  let hV := schemeStack_isDeligneMumford (V i)
  obtain ⟨G, hGz, hGf, ⟨f⟩⟩ := hl i
  have hA' := perfectAmplitudeComplex_dmPullback (v i) hX hV hA
  have hB' := perfectAmplitudeComplex_dmPullback (v i) hX hV hB
  obtain ⟨⟨d', hT'⟩, hj'⟩ := bigJFixed_fiber_pullback hX hV (v i) hT
    (perfectAmplitudeComplex_isLE_zero hX A hA) (perfectAmplitudeComplex_isLE_zero hX B hB) hj
  obtain ⟨κ, W, w, hw, hs', hl'⟩ := bigJFixed_perfect_charts hV hA'
  refine perfectAmplitudeComplex_of_etaleCover hV _ W w hw hs'
    (fun k => smallEtaleHasDerivedCategory _) (fun k => ?_)
  let hW := schemeStack_isDeligneMumford (W k)
  obtain ⟨P, hPz, hPf, ⟨e⟩⟩ := hl' k
  obtain ⟨G', hGz', hGf', ⟨f'⟩⟩ := bigJFixed_two_term_pullback (w k) G hGz hGf
  obtain ⟨⟨d'', hT''⟩, hj''⟩ := bigJFixed_fiber_pullback hV hW (w k) hT'
    (perfectAmplitudeComplex_isLE_zero hV _ hA') (perfectAmplitudeComplex_isLE_zero hV _ hB') hj'
  exact bigJFixed_fiber_perfect_model hT'' hj'' hPz hPf hGz' hGf' e
    ((dmStackDerivedPullback (w k) hV hW).mapIso f ≪≫ f')

end HodgeAtoms
