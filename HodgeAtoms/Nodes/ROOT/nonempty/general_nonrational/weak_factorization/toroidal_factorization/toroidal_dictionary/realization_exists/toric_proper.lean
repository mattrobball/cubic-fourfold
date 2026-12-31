module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Toric.Algebraic.Fan.Scheme
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.lattice_valuation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.fan_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.cone_le_of_dual
import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ToProjectiveLine
import StacksFrontier.AlgebraicGeometry.Limits.NoetherianValuativeCriterion.GenericProperness
import StacksFrontier.AlgebraicGeometry.Variety.GeometricFieldChange.QuasiFiniteCodimensionOne

/-!
# The toric morphism of a subdivision is proper

Let `Φ` be a subdivision of a fan `Ψ`. A point of the dense torus with values in the fraction
field of a discrete valuation ring has a lattice vector of valuations. If the point extends to the
toric scheme of `Ψ`, this vector lies in the support of `Ψ`, hence in a cone of `Φ`, and the point
extends to the chart of this cone. So the toric morphism is proper.
-/

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

open TauCeti.Toric

section Ring

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}

/-- The monomial of an integral character in the coordinate ring of the dense torus. -/
private noncomputable def torusMonomial :
    Multiplicative (N →+ ℤ) →* affineCoordinateRing hi (⊥ : PointedCone ℝ V) where
  toFun m := MonoidAlgebra.single (.ofAdd ⟨m.toAdd, by simp⟩) 1
  map_one' := rfl
  map_mul' m m' := by rw [MonoidAlgebra.single_mul_single, one_mul]; rfl

private theorem faceMap_single (h : (⊥ : PointedCone ℝ V).IsFaceOf σ) (m : dualSemigroup hi σ) :
    faceAffineCoordinateRingMap hi h (MonoidAlgebra.single (.ofAdd m) 1) =
      torusMonomial hi (.ofAdd m.1) := by
  rw [faceAffineCoordinateRingMap_single]
  refine congrArg (fun t => MonoidAlgebra.single (Multiplicative.ofAdd t) (1 : ℂ)) (Subtype.ext ?_)
  simp

/-- A ring homomorphism from the coordinate ring of the dense torus to a field `K` sends the
coordinate ring of the chart of `σ` to the subring `A` as soon as it sends the constants and the
characters of the dual semigroup of `σ` to `A`. -/
private theorem faceMap_mem (h : (⊥ : PointedCone ℝ V).IsFaceOf σ) {K : Type*} [Field K]
    (A : Subring K) (φ : affineCoordinateRing hi (⊥ : PointedCone ℝ V) →+* K)
    (hc : ∀ z : ℂ, φ (algebraMap ℂ _ z) ∈ A)
    (hm : ∀ m ∈ dualSemigroup hi σ, φ (torusMonomial hi (.ofAdd m)) ∈ A)
    (x : affineCoordinateRing hi σ) : φ (faceAffineCoordinateRingMap hi h x) ∈ A := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero]; exact A.zero_mem
  | add x y hx hy => rw [map_add, map_add]; exact A.add_mem hx hy
  | single m z =>
    have h1 : (MonoidAlgebra.single m z : affineCoordinateRing hi σ) =
        algebraMap ℂ _ z * MonoidAlgebra.single (.ofAdd m.toAdd) 1 := by
      rw [← Algebra.smul_def, MonoidAlgebra.smul_single, smul_eq_mul, mul_one, ofAdd_toAdd]
    rw [h1, map_mul, map_mul, AlgHom.commutes, faceMap_single]
    exact A.mul_mem (hc z) (hm _ m.toAdd.2)

end Ring

/-- A morphism from the spectrum of a local ring factors through a chart of the toric scheme. -/
private theorem exists_factor_chart {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V]
    {i : N →+ V} (Ψ : TauCeti.Toric.Fan i) {A : CommRingCat} [IsLocalRing A]
    (g : Spec A ⟶ Ψ.algebraicRealization) :
    ∃ (τ : Ψ.cones) (j : Spec A ⟶ Ψ.affineToricChart τ), j ≫ Ψ.affineToricChartι τ = g := by
  obtain ⟨τ, y, hy⟩ := Ψ.exists_affineToricChartι_apply_eq (g (IsLocalRing.closedPoint A))
  refine ⟨τ, IsOpenImmersion.lift (Ψ.affineToricChartι τ) g ?_, IsOpenImmersion.lift_fac _ _ _⟩
  rintro _ ⟨x, rfl⟩
  exact ((IsLocalRing.specializes_closedPoint x).map g.continuous).mem_open
    (Ψ.affineToricChartι τ).isOpenEmbedding.isOpen_range ⟨y, hy⟩

section Extension

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {Φ Ψ : TauCeti.Toric.Fan i}

/-- The toric morphism of a subdivision is the identity on the dense torus. -/
private theorem denseTorusι_comp_toFanHom (h : Φ.IsSubdivision Ψ) (hΦ : Nonempty Φ.cones)
    (τ : Ψ.cones) :
    Φ.denseTorusι hΦ ≫ h.toFanHom.algebraicMap =
      faceAffineToricSchemeMap Ψ.lattice (Ψ.isToricCone τ.2).salient.bot_isFaceOf ≫
        Ψ.affineToricChartι τ := by
  rw [← Ψ.denseTorusι_face τ, FanHom.denseTorusι_comp_algebraicMap]
  have h1 : affineToricSchemeMap (σ := (⊥ : PointedCone ℝ V)) (τ := ⊥) Φ.lattice Ψ.lattice
      h.toFanHom.latticeMap h.toFanHom.realMap h.toFanHom.map_lattice (by simp [Set.MapsTo]) =
      𝟙 _ := by
    rw [← affineToricSchemeMap_id]
    congr 1
    · exact h.toFanHom_latticeMap
    · exact h.toFanHom_realMap
  rw [h1]
  exact Category.id_comp _

/-- A point of the dense torus with values in the fraction field of a discrete valuation ring which
extends to the toric scheme of `Ψ` extends to the toric scheme of a subdivision of `Ψ`. -/
private theorem exists_extension (h : Φ.IsSubdivision Ψ) (hΦ : Nonempty Φ.cones) {K : Type}
    [Field K] (A : Subring K) [IsDiscreteValuationRing A] [IsFractionRing A K]
    (g : Spec (.of K) ⟶ Φ.denseTorus) (i₂ : Spec (.of A) ⟶ Ψ.algebraicRealization)
    (sq : (g ≫ Φ.denseTorusι hΦ) ≫ h.toFanHom.algebraicMap =
      Spec.map (CommRingCat.ofHom A.subtype) ≫ i₂) :
    ∃ l : Spec (.of A) ⟶ Φ.algebraicRealization,
      Spec.map (CommRingCat.ofHom A.subtype) ≫ l = g ≫ Φ.denseTorusι hΦ := by
  have := Φ.lattice.free
  have := Φ.lattice.finite
  obtain ⟨τ, j, rfl⟩ := exists_factor_chart Ψ i₂
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  obtain ⟨ψ, rfl⟩ := Spec.map_surjective j
  have h1 : Spec.map φ ≫
      faceAffineToricSchemeMap Ψ.lattice (Ψ.isToricCone τ.2).salient.bot_isFaceOf =
      Spec.map (CommRingCat.ofHom A.subtype) ≫ Spec.map ψ := by
    rw [← cancel_mono (Ψ.affineToricChartι τ), Category.assoc, Category.assoc,
      ← denseTorusι_comp_toFanHom h hΦ τ, ← Category.assoc]
    exact sq
  rw [faceAffineToricSchemeMap_def, ← Spec.map_comp, ← Spec.map_comp] at h1
  have h2 (x : affineCoordinateRing Ψ.lattice τ.1) :
      φ.hom (faceAffineCoordinateRingMap Ψ.lattice (Ψ.isToricCone τ.2).salient.bot_isFaceOf x) =
        (ψ.hom x : K) := congrArg (fun k => k.hom x) (Spec.map_injective h1)
  have hc (z : ℂ) : φ.hom (algebraMap ℂ _ z) ∈ A := by
    have := h2 (algebraMap ℂ _ z)
    rw [AlgHom.commutes] at this
    exact this ▸ (ψ.hom _).2
  obtain ⟨n, hn⟩ := exists_lattice_vector_of_valuation A
    ((φ.hom : _ →* K).comp (torusMonomial Φ.lattice))
  have hn' (m : N →+ ℤ) : 0 ≤ m n ↔ φ.hom (torusMonomial Φ.lattice (.ofAdd m)) ∈ A :=
    (hn m).trans ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun ha => ⟨⟨_, ha⟩, rfl⟩⟩
  have hτ : i n ∈ τ.1 := by
    refine mem_cone_of_forall_dualSemigroup_nonneg Ψ.lattice (Ψ.isToricCone τ.2).rational
      fun m hm => (hn' m).2 ?_
    have := h2 (MonoidAlgebra.single (.ofAdd ⟨m, hm⟩) 1)
    rw [faceMap_single] at this
    exact this ▸ (ψ.hom _).2
  obtain ⟨σ, hσ, -, hnσ⟩ := h.exists_mem_cone τ.2 hτ
  have h3 (m : N →+ ℤ) (hm : m ∈ dualSemigroup Φ.lattice σ) :
      φ.hom (torusMonomial Φ.lattice (.ofAdd m)) ∈ A := by
    refine (hn' m).1 ?_
    have := (mem_dualSemigroup Φ.lattice m).1 hm hnσ
    rw [Φ.lattice.realCharacter_apply] at this
    exact_mod_cast this
  let χ : affineCoordinateRing Φ.lattice σ →+* A :=
    (φ.hom.comp (faceAffineCoordinateRingMap Φ.lattice
      (Φ.isToricCone hσ).salient.bot_isFaceOf).toRingHom).codRestrict A
      (faceMap_mem Φ.lattice _ A φ.hom hc h3)
  refine ⟨Spec.map (CommRingCat.ofHom χ) ≫ Φ.affineToricChartι ⟨σ, hσ⟩, ?_⟩
  rw [Φ.denseTorusι_eq hΦ ⟨⟨σ, hσ⟩⟩, Φ.denseTorusι_face ⟨σ, hσ⟩, ← Category.assoc, ← Category.assoc,
    faceAffineToricSchemeMap_def, ← Spec.map_comp, ← Spec.map_comp]
  rfl

/-- The morphism of toric schemes given by a subdivision of a fan is proper. -/
theorem isProper_toFanHom_algebraicMap (h : Φ.IsSubdivision Ψ) :
    IsProper h.toFanHom.algebraicMap := by
  have hcomp := h.toFanHom.algebraicMap_comp_algebraicRealizationStructureMap
  have := locallyOfFiniteType_algebraicRealizationStructureMap Φ
  have := locallyOfFiniteType_algebraicRealizationStructureMap Ψ
  have := quasiCompact_algebraicRealizationStructureMap Φ
  have := isSeparated_algebraicRealizationStructureMap Φ
  have := isSeparated_algebraicRealizationStructureMap Ψ
  have : LocallyOfFiniteType h.toFanHom.algebraicMap := by
    have : LocallyOfFiniteType (h.toFanHom.algebraicMap ≫ Ψ.algebraicRealizationStructureMap) :=
      hcomp ▸ inferInstance
    exact locallyOfFiniteType_of_comp _ Ψ.algebraicRealizationStructureMap
  have : QuasiCompact h.toFanHom.algebraicMap := by
    have : QuasiCompact (h.toFanHom.algebraicMap ≫ Ψ.algebraicRealizationStructureMap) :=
      hcomp ▸ inferInstance
    exact QuasiCompact.of_comp _ Ψ.algebraicRealizationStructureMap
  have : IsLocallyNoetherian Ψ.algebraicRealization :=
    LocallyOfFiniteType.isLocallyNoetherian Ψ.algebraicRealizationStructureMap
  have : IsLocallyNoetherian Φ.algebraicRealization :=
    LocallyOfFiniteType.isLocallyNoetherian Φ.algebraicRealizationStructureMap
  have hsep {Θ : TauCeti.Toric.Fan i} [IsSeparated Θ.algebraicRealizationStructureMap] :
      Θ.algebraicRealization.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from Θ.algebraicRealizationStructureMap]; infer_instance⟩
  have hΦs : Φ.algebraicRealization.IsSeparated := hsep
  have hΨs : Ψ.algebraicRealization.IsSeparated := hsep
  refine ((Stacks.AlgebraicGeometry.isProper_tfae_genericDiscreteValuativeCriterion
    h.toFanHom.algebraicMap).out 1 4).2 ?_
  intro η hη A _ _ i₂ sq
  have hdom : IsDominant (Spec.map (CommRingCat.ofHom A.subtype)) :=
    Stacks.AlgebraicGeometry.isDominant_Spec_map_of_injective _ Subtype.val_injective
  refine ⟨?_, ⟨fun l l' => CommSq.LiftStruct.ext (ext_of_isDominant
    (Spec.map (CommRingCat.ofHom A.subtype)) (l.fac_left.trans l'.fac_left.symm))⟩⟩
  obtain ⟨σ, -⟩ := Φ.exists_affineToricChartι_apply_eq η
  have hΦ : Nonempty Φ.cones := ⟨σ⟩
  have hη' : η ∈ Set.range (Φ.denseTorusι hΦ) :=
    Stacks.AlgebraicGeometry.scheme_genericPoints_mem_dense_open _
      (Φ.denseTorusι hΦ).isOpenEmbedding.isOpen_range (denseRange_denseTorusι Φ hΦ) hη
  have hr : Set.range (Φ.algebraicRealization.fromSpecResidueField η) ⊆
      Set.range (Φ.denseTorusι hΦ) := by
    rw [Scheme.range_fromSpecResidueField]
    exact Set.singleton_subset_iff.2 hη'
  let g := IsOpenImmersion.lift (Φ.denseTorusι hΦ) (Φ.algebraicRealization.fromSpecResidueField η) hr
  have hg : g ≫ Φ.denseTorusι hΦ = Φ.algebraicRealization.fromSpecResidueField η :=
    IsOpenImmersion.lift_fac _ _ _
  obtain ⟨l, hl⟩ := exists_extension h hΦ A g i₂ (by rw [hg]; exact sq.w)
  rw [hg] at hl
  exact ⟨⟨l, hl, ext_of_isDominant (Spec.map (CommRingCat.ofHom A.subtype))
    (by rw [← Category.assoc, hl]; exact sq.w)⟩⟩

end Extension

end HodgeAtoms
