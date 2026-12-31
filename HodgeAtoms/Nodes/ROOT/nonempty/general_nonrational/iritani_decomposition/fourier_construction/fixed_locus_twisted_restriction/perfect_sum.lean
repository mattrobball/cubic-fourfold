module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«change».«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.perfect_charts
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.amplitude.etale_local_split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex.of_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_nonvacuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_theory_perfect.perfect_pullback

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

/-- Derived pullback along a morphism of Deligne–Mumford stacks commutes with direct sums. -/
theorem bigJFixed_pullback_sum {X W : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hW : IsDeligneMumford W) (v : StackInGroupoids.Hom W X)
    (A B : DerivedCategory (DifferentialStackModules X)) :
    Nonempty ((dmStackDerivedPullback v hX hW).obj (A ⊞ B) ≅
      (dmStackDerivedPullback v hX hW).obj A ⊞ (dmStackDerivedPullback v hX hW).obj B) := by
  obtain ⟨hS, hTri⟩ := (CategoryTheory.Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing W.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism v hX hW)).1
  let : (dmStackDerivedPullback v hX hW).CommShift ℤ := hS
  have : (dmStackDerivedPullback v hX hW).IsTriangulated := hTri
  have : PreservesBinaryBiproducts (dmStackDerivedPullback v hX hW) :=
    preservesBinaryBiproducts_of_preservesBinaryProducts _
  exact ⟨(dmStackDerivedPullback v hX hW).mapBiprod A B⟩

/-- On a scheme, the direct sum of two complexes with two-term presentations is perfect of
amplitude `[-1, 0]`. -/
theorem bigJFixed_perfect_sum_model {W : Scheme.{u}}
    {A B : DerivedCategory (DifferentialStackModules (schemeStack W))}
    {P G : CochainComplex (DifferentialStackModules (schemeStack W)) ℤ}
    (hPz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n))
    (hPf : ∀ n : ℤ, n = -1 ∨ n = 0 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) (P.X n))
    (hGz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (G.X n))
    (hGf : ∀ n : ℤ, n = -1 ∨ n = 0 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) (G.X n))
    (e : A ≅ DerivedCategory.Q.obj P) (f : B ≅ DerivedCategory.Q.obj G) :
    PerfectAmplitudeComplex (schemeStack W) (schemeStack_isDeligneMumford W) (A ⊞ B) := by
  let ev (n : ℤ) : (P ⊞ G).X n ≅ P.X n ⊞ G.X n :=
    (HomologicalComplex.eval _ _ n).mapBiprod P G
  have hz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero ((P ⊞ G).X n) := fun n h1 h0 =>
    ((biprod_isZero_iff _ _).2 ⟨hPz n h1 h0, hGz n h1 h0⟩).of_iso (ev n)
  have hf : ∀ n : ℤ, n = -1 ∨ n = 0 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor))
      ((P ⊞ G).X n) := by
    intro n hn
    let R := structureSheafCommRing (schemeStack W).toSchPseudofunctor
    have h := isFiniteLocallyFree_biprod R (hPf n hn) (hGf n hn)
    have h' := (ObjectProperty.prop_inf_iff (SheafOfModules.isLocallyFree (ringCatSheaf R))
      (SheafOfModules.isFinitePresentation (ringCatSheaf R)) _).mp h
    exact (ObjectProperty.prop_inf_iff (SheafOfModules.isLocallyFree (ringCatSheaf R))
      (SheafOfModules.isFinitePresentation (ringCatSheaf R)) _).mpr
      ⟨ObjectProperty.prop_of_iso _ (ev n).symm h'.1,
        ObjectProperty.prop_of_iso _ (ev n).symm h'.2⟩
  let Q : CochainComplex (DifferentialStackModules (schemeStack W)) ℤ ⥤
    DerivedCategory (DifferentialStackModules (schemeStack W)) := DerivedCategory.Q
  have : Q.Additive := inferInstanceAs (DerivedCategory.Q).Additive
  have : PreservesBinaryBiproducts Q := preservesBinaryBiproducts_of_preservesBiproducts Q
  exact perfectAmplitudeComplex_of_iso
    ((biprod.mapIso e f ≪≫ (Q.mapBiprod P G).symm).symm)
    (perfectAmplitudeComplex_of_finiteLocallyFree _ (P ⊞ G) hz hf)

/-- The direct sum of two perfect complexes of amplitude `[-1, 0]` on a Deligne–Mumford stack
is perfect of amplitude `[-1, 0]`. -/
theorem bigJFixed_perfect_sum {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {A B : DerivedCategory (DifferentialStackModules X)}
    (hA : PerfectAmplitudeComplex X hX A) (hB : PerfectAmplitudeComplex X hX B) :
    PerfectAmplitudeComplex X hX (A ⊞ B) := by
  obtain ⟨ι, V, v, hv, hs, hl⟩ := bigJFixed_perfect_charts hX hB
  refine perfectAmplitudeComplex_of_etaleCover hX _ V v hv hs
    (fun i => smallEtaleHasDerivedCategory _) (fun i => ?_)
  let hV := schemeStack_isDeligneMumford (V i)
  obtain ⟨G, hGz, hGf, ⟨f⟩⟩ := hl i
  obtain ⟨s⟩ := bigJFixed_pullback_sum hX hV (v i) A B
  refine perfectAmplitudeComplex_of_iso s.symm ?_
  obtain ⟨κ, W, w, hw, hs', hl'⟩ :=
    bigJFixed_perfect_charts hV (perfectAmplitudeComplex_dmPullback (v i) hX hV hA)
  refine perfectAmplitudeComplex_of_etaleCover hV _ W w hw hs'
    (fun k => smallEtaleHasDerivedCategory _) (fun k => ?_)
  let hW := schemeStack_isDeligneMumford (W k)
  obtain ⟨P, hPz, hPf, ⟨e⟩⟩ := hl' k
  obtain ⟨G', hGz', hGf', ⟨f'⟩⟩ := bigJFixed_two_term_pullback (w k) G hGz hGf
  obtain ⟨s'⟩ := bigJFixed_pullback_sum hV hW (w k) ((dmStackDerivedPullback (v i) hX hV).obj A)
    ((dmStackDerivedPullback (v i) hX hV).obj B)
  exact perfectAmplitudeComplex_of_iso s'.symm (bigJFixed_perfect_sum_model hPz hPf hGz' hGf' e
    ((dmStackDerivedPullback (w k) hV hW).mapIso f ≪≫ f'))

end HodgeAtoms
