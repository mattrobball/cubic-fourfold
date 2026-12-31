module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import StacksFrontier.AlgebraicGeometry.Morphisms.Integral.Dimension
import StacksFrontier.AlgebraicGeometry.Morphisms.QuasiFinite.ResidueField
import StacksFrontier.Topology.Dimension.SpecializingSurjection
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-! # Pure relative dimension descends along covers locally of finite type -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
  TopologicalSpace

universe u

namespace HodgeAtoms

/-- Over every point of the target of a surjective morphism locally of finite type lies a point
with a finite residue field extension. -/
private theorem exists_finite_residueFieldMap {W T : Scheme.{u}} (g : W ⟶ T)
    [LocallyOfFiniteType g] [Surjective g] (y : T) :
    ∃ w : W, g w = y ∧ (g.residueFieldMap w).hom.Finite := by
  have key : ∀ (y : T) (z : g.fiber y), IsClosed ({z} : Set (g.fiber y)) →
      ∀ w : W, g.fiberι y z = w → g w = y → (g.residueFieldMap w).hom.Finite := by
    intro y z hz w hzw hwy
    subst hwy
    have h : z = g.asFiber w :=
      (g.fiberι _).isEmbedding.injective (hzw.trans (g.fiberι_asFiber w).symm)
    subst h
    exact (Stacks.AlgebraicGeometry.isClosed_asFiber_iff_finite_residueField g w).1 hz
  obtain ⟨x, hx⟩ := g.surjective y
  have : LocallyOfFiniteType (g.fiberToSpecResidueField y) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd g (T.fromSpecResidueField y)))
  have : JacobsonSpace (g.fiber y) :=
    LocallyOfFiniteType.jacobsonSpace (g.fiberToSpecResidueField y)
  have : Nonempty (g.fiber y) := ⟨(g.fiberHomeo y).symm ⟨x, hx⟩⟩
  obtain ⟨z, -, hz⟩ := nonempty_inter_closedPoints (X := g.fiber y) (Z := Set.univ)
    Set.univ_nonempty isOpen_univ.isLocallyClosed
  have hw : g (g.fiberι y z) = y := by
    have h : g.fiberι y z ∈ Set.range (g.fiberι y) := ⟨z, rfl⟩
    rw [g.range_fiberι y] at h
    exact h
  exact ⟨g.fiberι y z, hw, key y z hz _ rfl hw⟩

/-- Pure dimensionality passes along a finite surjective morphism. -/
private theorem isPureDimensional_of_isFinite_surjective {X' X : Scheme.{u}} (h : X' ⟶ X)
    [IsFinite h] [Surjective h] {d : ℕ} (hp : IsPureDimensional d X') :
    IsPureDimensional d X := by
  refine isPureDimensional_iff.2 fun Z hZ => ?_
  have hZc : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  obtain ⟨η, hη⟩ := QuasiSober.sober (hZ.1) hZc
  obtain ⟨x', hx'⟩ := h.surjective η
  obtain ⟨Z', hZ', hxZ'⟩ : ∃ Z' ∈ irreducibleComponents X', x' ∈ Z' :=
    ⟨irreducibleComponent x', irreducibleComponent_mem_irreducibleComponents x',
      mem_irreducibleComponent⟩
  have hZ'c : IsClosed Z' := isClosed_of_mem_irreducibleComponents Z' hZ'
  obtain ⟨η', hη'⟩ := QuasiSober.sober (hZ'.1) hZ'c
  have hsp : h η' ⤳ η := hx' ▸ (hη'.specializes hxZ').map h.continuous
  have hsub : Z ⊆ closure {h η'} := by
    rw [← hη.def]
    exact closure_minimal (Set.singleton_subset_iff.2 (specializes_iff_mem_closure.1 hsp))
      isClosed_closure
  have hcl : closure {h η'} = Z :=
    le_antisymm (hZ.2 isIrreducible_singleton.closure hsub) hsub
  have himg : h '' Z' = Z := by
    rw [← hη'.def, ← h.isClosedMap.closure_image_eq_of_continuous h.continuous,
      Set.image_singleton, hcl]
  have hdim : topologicalKrullDim Z' = d := isPureDimensional_iff.1 hp Z' hZ'
  refine le_antisymm ?_ ?_
  · -- the dimension of the component is at most that of a component above it
    have : QuasiSober Z := hZc.isClosedEmbedding_subtypeVal.quasiSober
    let r : Z' → Z := fun x => ⟨h x.1, himg ▸ Set.mem_image_of_mem h x.2⟩
    have hr : Continuous r := (h.continuous.comp continuous_subtypeVal).subtype_mk _
    have hrs : Function.Surjective r := by
      rintro ⟨z, hz⟩
      rw [← himg] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact ⟨⟨x, hx⟩, rfl⟩
    have hrc : IsClosedMap r := by
      intro C hC
      have hC' : IsClosed (Subtype.val '' C) := hZ'c.isClosedEmbedding_subtypeVal.isClosedMap C hC
      have : r '' C = Subtype.val ⁻¹' (h '' (Subtype.val '' C)) := by
        ext ⟨z, hz⟩
        simp [r, Subtype.ext_iff, Set.mem_image]
      rw [this]
      exact (h.isClosedMap _ hC').preimage continuous_subtypeVal
    rw [← hdim]
    exact Stacks.Topology.topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      r hr hrs (Or.inl hrc.specializingMap)
  · -- the component above lies in the preimage of the component, which is integral over it
    let I := Scheme.IdealSheafData.vanishingIdeal (X := X) ⟨Z, hZc⟩
    have hrange : Set.range I.subschemeι = Z := by
      rw [I.range_subschemeι]
      exact Scheme.IdealSheafData.coe_support_vanishingIdeal _
    have hsubZ : Z' ⊆ Set.range (pullback.fst h I.subschemeι) := by
      intro x hx
      rw [Scheme.Pullback.range_fst, hrange, ← himg]
      exact Set.mem_image_of_mem h hx
    have h₁ : topologicalKrullDim Z' ≤ topologicalKrullDim (pullback h I.subschemeι : Scheme) := by
      let e := (pullback.fst h I.subschemeι).isEmbedding.toHomeomorph
      refine le_trans ?_ (IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph).ge
      exact (Topology.IsEmbedding.inclusion hsubZ).isInducing.topologicalKrullDim_le
    have h₂ := Stacks.AlgebraicGeometry.topologicalKrullDim_le_of_isIntegralHom
      (pullback.snd h I.subschemeι)
    have h₃ : topologicalKrullDim I.subscheme = topologicalKrullDim Z := by
      let e := I.subschemeι.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
      exact IsHomeomorph.topologicalKrullDim_eq _ e.isHomeomorph
    rw [← hdim]
    exact h₁.trans (h₂.trans h₃.le)

/-- Pure relative dimension descends along a surjective base change locally of finite type. -/
@[blueprint "pure_dim_fppf_descent"]
theorem pureRelativeDimension_of_pullback_snd {U W T : Scheme.{u}} (φ : U ⟶ T) (g : W ⟶ T)
    [LocallyOfFiniteType g] [Surjective g] (d : ℕ) [PureRelativeDimension d (pullback.snd φ g)] :
    PureRelativeDimension d φ := by
  have hSq := IsPullback.of_hasPullback φ g
  have fib : ∀ y : T, topologicalKrullDim (φ.fiber y) ≤ d ∧ IsPureDimensional d (φ.fiber y) := by
    intro y
    obtain ⟨w, rfl, hw⟩ := exists_finite_residueFieldMap g y
    have hpb := isPullback_fiberToSpecResidueField_of_isPullback hSq w
    have : IsFinite (Spec.map (g.residueFieldMap w)) := (IsFinite.SpecMap_iff _).2 hw
    have : Surjective (Spec.map (g.residueFieldMap w)) :=
      ⟨fun x => ⟨default, Subsingleton.elim _ _⟩⟩
    obtain ⟨m, hmf, hms⟩ : ∃ m : (pullback.snd φ g).fiber w ⟶ φ.fiber (g w),
        IsFinite m ∧ Surjective m :=
      ⟨_, MorphismProperty.of_isPullback (P := @IsFinite) hpb.flip ‹_›,
        MorphismProperty.of_isPullback (P := @Surjective) hpb.flip ‹_›⟩
    refine ⟨?_, ?_⟩
    · rw [← Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_isIntegralHom_of_surjective m]
      exact RelativeDimensionLE.topologicalKrullDim_fiber_le (f := pullback.snd φ g) w
    · exact isPureDimensional_of_isFinite_surjective m
        (PureRelativeDimension.isPureDimensional_fiber (pullback.snd φ g) w)
  exact (pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber φ).2
    ⟨⟨fun y => (fib y).1⟩, fun y => (fib y).2⟩

end HodgeAtoms
