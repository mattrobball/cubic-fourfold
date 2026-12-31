module

import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.point_range

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_point_normalized_factorization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.component_bijection
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The complex image of each normalized projective-line map is the image
of the points on an irreducible component of the original marked curve. -/
theorem seidelNormalizedComponentRange (Y : Over S) {n : ℕ}
    (ξ : Stack.MarkedMapObject Y.hom (𝟙 S) n) {V : Type}
    (g : V → (Pline ⟶ Y)) (h : stableMapPointNormalizedFactorization ℂ Y n ξ V g)
    (v : V) :
    let C := Over.mk ξ.of.obj.curve.toBase
    let f : C ⟶ Y := Over.homMk (ξ.of.obj.map ≫ pullback.fst Y.hom (𝟙 S))
      (by rw [Category.assoc, pullback.condition, Category.comp_id, ξ.of.obj.w]; rfl)
    ∃ Z ∈ irreducibleComponents C.left,
      Set.range (Point.map (g v)) = Point.map f ''
        {x : ComplexPoint C | x.left (IsLocalRing.closedPoint ℂ) ∈ Z} := by
  classical
  intro C f
  let D := ξ.of.obj.curve.total
  let ρ : D ⟶ S := ξ.of.obj.curve.toBase
  let j := Limits.Sigma.desc fun Z : irreducibleComponents D =>
    D.fromSpecResidueField Z.property.1.genericPoint
  have hD := Stack.markedMapFibreNodalAndNormalizationComponents ℂ Y.hom n ξ
  have : IsReduced D := hD.2.2.1
  have hqc : QuasiCompact j := hD.2.2.2.2.1
  have hqs : QuasiSeparated j := hD.2.2.2.2.2.1
  let N := j.normalization
  let ν : N ⟶ D := j.fromNormalization
  have : IsNoetherian N := hD.2.2.2.2.2.2.1 hqc hqs
  have hν : Set.BijOn (fun Z : Set N => closure (ν '' Z))
      (irreducibleComponents N) (irreducibleComponents D) :=
    normalization_component_bijection ℂ D ρ
  obtain ⟨W,_,e,he⟩ :
      ∃ W : V → irreducibleComponents N, Function.Bijective W ∧
      ∃ e : ∀ v, Over.mk ((N.irreducibleComponentι (W v).1 (W v).2 ≫ ν) ≫ ρ) ≅ Pline,
      ∀ v, (g v).left = (e v).inv.left ≫ (N.irreducibleComponentι (W v).1 (W v).2 ≫ ν) ≫ f.left :=
    (stableMapPointNormalizedFactorization_iff ℂ Y n ξ V g).mp h
  let b : (Pline).left ⟶ N := (e v).inv.left ≫ N.irreducibleComponentι (W v).1 (W v).2
  let a : Pline ⟶ C := Over.homMk (b ≫ ν) (by
    unfold b
    have hw := (e v).inv.w
    change (e v).inv.left ≫ ((N.irreducibleComponentι (W v).1 (W v).2 ≫ ν) ≫ C.hom) = (Pline).hom at hw
    simpa only [Category.assoc] using hw)
  have hg : g v = a ≫ f := by
    apply Over.OverMorphism.ext
    change (g v).left = (b ≫ ν) ≫ f.left
    rw [he v]
    simp only [b,Category.assoc]
  have hr : Set.range b = (W v).1 := by
    dsimp only [b]
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp,
      (Scheme.Hom.surjective (e v).inv.left).range_eq, Set.image_univ]
    rw [Scheme.irreducibleComponentι]
    exact (Scheme.IdealSheafData.range_subschemeι
      (I := N.irreducibleComponentIdeal (W v).1 (W v).2)).trans rfl
  haveI : IsProper (a.left ≫ C.hom) := by
    rw [a.w]
    exact ProjectiveSpace.toBaseProper (Fin 2) S
  haveI : IsSeparated C.hom := inferInstanceAs (IsSeparated ξ.of.obj.curve.toBase)
  haveI : IsProper a.left := IsProper.of_comp _ C.hom
  haveI : LocallyOfFiniteType a.left := (inferInstance : IsProper a.left).toLocallyOfFiniteType
  refine ⟨Set.range a.left, ?_, ?_⟩
  · have hz := hν.1 (W v).2
    change closure (ν '' (W v).1) ∈ irreducibleComponents D at hz
    rw [← hr, ← Set.range_comp] at hz
    change closure (Set.range a.left) ∈ irreducibleComponents C.left at hz
    rwa [a.left.isClosedMap.isClosed_range.closure_eq] at hz
  · rw [hg]
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨Point.map a x, ⟨x.left (IsLocalRing.closedPoint ℂ),rfl⟩, Category.assoc x a f⟩
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨u,rfl⟩ := exists_complexPoint_of_mem_range a x hx
      exact ⟨u,(Category.assoc u a f).symm⟩

end HodgeAtoms
