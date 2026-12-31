module
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.torsor_and_induced_frame.local_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Degree.EulerCharacteristic
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.SubschemeMap
import TauCeti.AlgebraicGeometry.LineBundle.GenusZero
import TauCeti.AlgebraicGeometry.Curves.Genus.Zero
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Curves.Degree.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Genus.GeometricallyIntegral
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry
universe u
namespace HodgeAtoms

/-- On a geometric fibre of a smooth genus-zero family the ideals of two sections define the same
line bundle class. -/
theorem pullback_class_sections_eq_one {C T : Scheme.{u}} (π : C ⟶ T) [PrestableFamily π]
    [SmoothOfRelativeDimension 1 π] (hg : Stack.GenusZero π) {x y : T ⟶ C} (hx : x ≫ π = 𝟙 T)
    (hy : y ≫ π = 𝟙 T) (hIx : x.ker.IsEffectiveCartier) (hIy : y.ker.IsEffectiveCartier)
    (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ T) :
    LineBundleClass.pullback (pullback.fst π s)
      ((LineBundleClass.mk hIx.toInvertibleSheaf)⁻¹ * LineBundleClass.mk hIy.toInvertibleSheaf) =
        1 := by
  have := SmoothOfRelativeDimension.smooth 1 π
  let _ : (pullback π s).Over (Spec (.of K)) := ⟨pullback.snd π s⟩
  have : IsProper (pullback π s ↘ Spec (.of K)) :=
    inferInstanceAs (IsProper (pullback.snd π s))
  have : SmoothOfRelativeDimension 1 (pullback π s ↘ Spec (.of K)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (pullback.snd π s))
  have : Smooth (pullback π s ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : GeometricallyIntegral (pullback π s ↘ Spec (.of K)) :=
    inferInstanceAs (GeometricallyIntegral (pullback.snd π s))
  have : IsIntegral (pullback π s) :=
    GeometricallyIntegral.isIntegral_of_subsingleton (pullback π s ↘ Spec (.of K))
  have := isDiscreteValuationRing_stalk_of_smooth (X := pullback π s) K
  have hdim : topologicalKrullDim ↥(pullback π s) = 1 :=
    topologicalKrullDim_eq_of_smoothOfRelativeDimension (pullback π s ↘ Spec (.of K))
  have hco : ∀ z : ↥(pullback π s), Order.coheight z ≤ 1 := fun z => by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim z).trans hdim.le
  have : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback π s)).obj 0) :=
    finiteDimensional_cohomology_of_isProper K _ _ 0
  have : FiniteDimensional K
      (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback π s)).obj 1) :=
    finiteDimensional_cohomology_of_isProper K _ _ 1
  have hg0 : (pullback π s).genus K = 0 := by
    have hs := hg K s
    have : Subsingleton
        (Scheme.Modules.Cohomology (InvertibleSheaf.trivial (pullback π s)).obj 1) :=
      @Equiv.subsingleton _ _ ((Scheme.Modules.cohomologyFunctor (pullback π s) 1).mapIso
        (InvertibleSheaf.trivialObjIsoUnit _)).addCommGroupIsoToAddEquiv.toEquiv hs
    rw [Scheme.genus_def]
    exact Module.finrank_zero_of_subsingleton
  have key : ∀ (z : T ⟶ C) (_ : z ≫ π = 𝟙 T) (hI : z.ker.IsEffectiveCartier),
      LineBundleClass.eulerDegree K (LineBundleClass.pullback (pullback.fst π s)
        (LineBundleClass.mk hI.toInvertibleSheaf)) = -1 := by
    intro z hz hI
    have hrel := Scheme.Hom.isRelativeEffectiveCartier_ker_of_smoothOfRelativeDimension z hz
    have hI' := hrel.isEffectiveCartier_comap_of_field s
    rw [hI.pullback_mk_toInvertibleSheaf hI', LineBundleClass.eulerDegree_mk]
    have : IsClosedImmersion z := z.isClosedImmersion_of_comp_eq_id hz
    have : IsIso (z.ker.subschemeι ≫ π) := Scheme.Hom.isIso_ker_subschemeι_comp z hz
    have : IsIso ((z.ker.comap (pullback.fst π s)).subschemeι ≫
        (pullback π s ↘ Spec (.of K))) :=
      Scheme.IdealSheafData.isIso_comap_subschemeι_comp_of_isPullback z.ker
        (IsPullback.of_hasPullback π s)
    exact Scheme.IdealSheafData.IsEffectiveCartier.eulerDegree_toInvertibleSheaf_eq_neg_one_of_isIso
      K _ hI'
  refine (LineBundleClass.eulerDegree_eq_zero_iff_of_genus_eq_zero hco
    ((pullback π s).baseRingToGlobalSections_bijective_of_geometricallyIntegral K).surjective
    hg0 _).1 ?_
  have h1 := LineBundleClass.eulerDegree_mul_of_smooth K
    (LineBundleClass.pullback (pullback.fst π s) (LineBundleClass.mk hIx.toInvertibleSheaf))⁻¹
    (LineBundleClass.pullback (pullback.fst π s) (LineBundleClass.mk hIx.toInvertibleSheaf))
  rw [inv_mul_cancel, LineBundleClass.eulerDegree_one, key x hx hIx] at h1
  rw [LineBundleClass.pullback_mul, LineBundleClass.pullback_inv,
    LineBundleClass.eulerDegree_mul_of_smooth, key y hy hIy]
  omega

/-- On a smooth genus-zero family the ideals of two sections are isomorphic line bundles over a
neighbourhood of every point of the base. -/
theorem exists_open_pullback_class_sections_eq {C T : Scheme.{u}} (π : C ⟶ T) [PrestableFamily π]
    [SmoothOfRelativeDimension 1 π] (hg : Stack.GenusZero π) {x y : T ⟶ C} (hx : x ≫ π = 𝟙 T)
    (hy : y ≫ π = 𝟙 T) (hIx : x.ker.IsEffectiveCartier) (hIy : y.ker.IsEffectiveCartier)
    (t : T) :
    ∃ U : T.Opens, t ∈ U ∧
      LineBundleClass.pullback (pullback.fst π U.ι) (LineBundleClass.mk hIx.toInvertibleSheaf) =
        LineBundleClass.pullback (pullback.fst π U.ι)
          (LineBundleClass.mk hIy.toInvertibleSheaf) := by
  obtain ⟨W, hW⟩ := LineBundleClass.mk_surjective
    ((LineBundleClass.mk hIx.toInvertibleSheaf)⁻¹ * LineBundleClass.mk hIy.toInvertibleSheaf)
  obtain ⟨U, htU, e⟩ := genusZero_exists_pullback_iso_unit_of_fiber_trivial π hg W (by
    intro K _ _ s
    have h := pullback_class_sections_eq_one π hg hx hy hIx hIy K s
    rw [← hW, LineBundleClass.pullback_mk, ← LineBundleClass.mk_trivial,
      LineBundleClass.mk_eq_mk_iff, InvertibleSheaf.pullback_obj_obj] at h
    exact h) t
  refine ⟨U, htU, ?_⟩
  have h : LineBundleClass.pullback (pullback.fst π U.ι) (LineBundleClass.mk W) = 1 := by
    rw [LineBundleClass.pullback_mk, ← LineBundleClass.mk_trivial, LineBundleClass.mk_eq_mk_iff,
      InvertibleSheaf.pullback_obj_obj]
    exact e
  rw [hW, LineBundleClass.pullback_mul, LineBundleClass.pullback_inv, inv_mul_eq_one] at h
  exact h
end HodgeAtoms
