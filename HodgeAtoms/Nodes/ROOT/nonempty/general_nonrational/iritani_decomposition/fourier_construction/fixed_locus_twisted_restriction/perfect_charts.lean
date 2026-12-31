module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«change».«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_pullback_isFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_cochain_comparison_iso
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped CategoryTheory.Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory

/-- A complex on a scheme that is isomorphic to a two-term complex of finite locally free
modules stays so after derived pullback along a morphism of schemes. -/
theorem bigJFixed_two_term_pullback {V W : Scheme.{u}}
    (w : StackInGroupoids.Hom (schemeStack W) (schemeStack V))
    (P : CochainComplex (DifferentialStackModules (schemeStack V)) ℤ)
    (hPz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n))
    (hPf : ∀ n : ℤ, n = -1 ∨ n = 0 → SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)) (P.X n)) :
    ∃ P' : CochainComplex (DifferentialStackModules (schemeStack W)) ℤ,
      (∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P'.X n)) ∧
      (∀ n : ℤ, n = -1 ∨ n = 0 → SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack W).toSchPseudofunctor)) (P'.X n)) ∧
      Nonempty ((dmStackDerivedPullback w (schemeStack_isDeligneMumford V)
        (schemeStack_isDeligneMumford W)).obj (DerivedCategory.Q.obj P) ≅
          DerivedCategory.Q.obj P') := by
  let hV := schemeStack_isDeligneMumford V
  let hW := schemeStack_isDeligneMumford W
  let R := structureSheafCommRing (schemeStack V).toSchPseudofunctor
  let S := structureSheafCommRing (schemeStack W).toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism w hV hW
  let F := CategoryTheory.Sheaf.modulePullback R S φ
  let : F.Additive :=
    (CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  have hc : IsIso ((CategoryTheory.Sheaf.ringedToposPullbackCochainComparison R S φ).app P) :=
    localPresentation_restriction_cochain_comparison_iso R S φ P hPz hPf
  exact ⟨(F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P,
    fun n h1 h0 => F.map_isZero (hPz n h1 h0),
    fun n hn => localPresentation_restriction_pullback_isFiniteLocallyFree hV hW w _ (hPf n hn),
    ⟨@asIso _ _ _ _ _ hc⟩⟩

/-- A perfect complex of amplitude `[-1, 0]` has two-term presentations on a jointly
surjective family of étale charts, in the standard derived categories of the charts. -/
theorem bigJFixed_perfect_charts {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {E : DerivedCategory (DifferentialStackModules X)} (hE : PerfectAmplitudeComplex X hX E) :
    ∃ (ι : Type u) (V : ι → Scheme.{u}) (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X),
      (∀ i, IsRepresentableWith (HoldsViaSome @Etale) (v i)) ∧
      (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
        ∃ (i : ι) (R : SpaceRep (v i) t) (y : Points R.space),
          Points.map R.toBase y = schemePoint T x) ∧
      ∀ i, ∃ P : CochainComplex (DifferentialStackModules (schemeStack (V i))) ℤ,
        (∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n)) ∧
        (∀ n : ℤ, n = -1 ∨ n = 0 → SheafOfModules.isFiniteLocallyFree
          (ringCatSheaf (structureSheafCommRing (schemeStack (V i)).toSchPseudofunctor)) (P.X n)) ∧
        Nonempty ((dmStackDerivedPullback (v i) hX (schemeStack_isDeligneMumford (V i))).obj E ≅
          DerivedCategory.Q.obj P) := by
  obtain ⟨ι, V, v, hv, hs, hl⟩ := hE
  refine ⟨ι, V, v, hv, hs, fun i => ?_⟩
  obtain ⟨hVi, instV, P, hPz, hPf, ⟨e⟩⟩ := hl i
  have hα : Nonempty (@Iso ((schemeStack (V i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor) _
      (v i) ((schemeStackMap (𝟙 (V i))).vcomp (v i))) := by
    rw [HodgeAtoms.Stack.schemeStackMap_id_eq]
    let v' : (schemeStack (V i)).toSchPseudofunctor ⟶ X.toSchPseudofunctor := v i
    exact ⟨(Bicategory.leftUnitor v').symm⟩
  obtain ⟨α⟩ := hα
  obtain ⟨hz, hf, ⟨c, -⟩⟩ := @localPresentation_restriction X hX _ E (V i) (v i) (hv i) hVi instV
    P hPz hPf e.symm (V i) (v i) (hv i) (schemeStack_isDeligneMumford (V i))
    (smallEtaleHasDerivedCategory _) (𝟙 (V i)) α
  exact ⟨_, hz, hf, ⟨c.symm⟩⟩

end HodgeAtoms
