module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.generic_degree_fundamental_class.complex_point_surjective_dominant
import StacksFrontier.AlgebraicGeometry.Morphisms.Radicial
import StacksFrontier.AlgebraicGeometry.Curves.InseparableFrobeniusChainAssembly
import StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocus
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Resolution.CompleteCaseStepNormalization
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.AmpleSmoothIrreducible
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.Basic
import StacksFrontier.AlgebraicGeometry.InvertiblePullbackFlat.Stalks
import StacksFrontier.FieldTheory.PurelyInseparable.StacksDefinition
import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
import TauCeti.CategoryTheory.Comma.Over

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open CategoryTheory.Limits

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A morphism over `ℂ` between integral schemes that are proper and smooth over `ℂ` is an
isomorphism if it is bijective on complex points. -/
theorem isIso_of_bijective_points {X Z : Over S} (g : X ⟶ Z)
    [IsIntegral X.left] [IsIntegral Z.left]
    [Smooth Z.hom] [IsProper X.hom] [IsProper Z.hom]
    (h : Function.Bijective (Point.continuousMap g)) : IsIso g := by
  classical
  have hp : IsProper g.left := by
    have : IsProper (g.left ≫ Z.hom) := by
      rw [Over.w g]
      infer_instance
    exact IsProper.of_comp g.left Z.hom
  have : IsProper g.left := hp
  have : IsSeparated g.left := inferInstance
  have hdom : IsDominant g.left := HodgeAtoms.complexPoint_surjective_isDominant g h.2
  have : IsDominant g.left := hdom
  let P : Over S := Over.mk (pullback.fst g.left g.left ≫ X.hom)
  let p₁ : P ⟶ X := Over.homMk (pullback.fst g.left g.left) rfl
  let p₂ : P ⟶ X := Over.homMk (pullback.snd g.left g.left) (by
    change pullback.snd g.left g.left ≫ X.hom =
      pullback.fst g.left g.left ≫ X.hom
    calc
      pullback.snd g.left g.left ≫ X.hom
          = pullback.snd g.left g.left ≫ (g.left ≫ Z.hom) := by rw [← Over.w g]
      _ = (pullback.snd g.left g.left ≫ g.left) ≫ Z.hom := by rw [Category.assoc]
      _ = (pullback.fst g.left g.left ≫ g.left) ≫ Z.hom := by rw [pullback.condition]
      _ = pullback.fst g.left g.left ≫ (g.left ≫ Z.hom) := by rw [Category.assoc]
      _ = pullback.fst g.left g.left ≫ X.hom := by rw [Over.w g])
  let diagOver : X ⟶ P := Over.homMk (pullback.diagonal g.left) (by
    change pullback.diagonal g.left ≫ (pullback.fst g.left g.left ≫ X.hom) = X.hom
    rw [← Category.assoc, pullback.diagonal_fst, Category.id_comp])
  have hp1g : p₁ ≫ g = p₂ ≫ g := by
    apply Over.OverMorphism.ext
    exact pullback.condition
  have : LocallyOfFiniteType P.hom := by
    change LocallyOfFiniteType (pullback.fst g.left g.left ≫ X.hom)
    infer_instance
  have hdiag_surj : Function.Surjective (Point.continuousMap diagOver) := by
    intro q
    let q1 : Point ℂ X := q ≫ p₁
    let q2 : Point ℂ X := q ≫ p₂
    have hqeq : q1 = q2 := by
      refine h.1 ?_
      change Point.map g q1 = Point.map g q2
      simp only [Point.map]
      change (q ≫ p₁) ≫ g = (q ≫ p₂) ≫ g
      rw [Category.assoc, Category.assoc, hp1g]
    refine ⟨q1, ?_⟩
    change q1 ≫ diagOver = q
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (q1.left ≫ pullback.diagonal g.left) ≫ pullback.fst g.left g.left =
        q.left ≫ pullback.fst g.left g.left
      rw [Category.assoc, pullback.diagonal_fst, Category.comp_id]
      rfl
    · change (q1.left ≫ pullback.diagonal g.left) ≫ pullback.snd g.left g.left =
        q.left ≫ pullback.snd g.left g.left
      rw [Category.assoc, pullback.diagonal_snd, Category.comp_id]
      rw [hqeq]
      rfl
  have hdiag_dom : IsDominant (pullback.diagonal g.left) := by
    have h := HodgeAtoms.complexPoint_surjective_isDominant diagOver hdiag_surj
    simpa [diagOver] using h
  have hsep : IsSeparated g.left := inferInstance
  have hclosedImm : IsClosedImmersion (pullback.diagonal g.left) :=
    hsep.isClosedImmersion_diagonal
  have hclosed : IsClosed (Set.range (pullback.diagonal g.left)) :=
    hclosedImm.isClosedEmbedding.isClosed_range
  have hclosure : closure (Set.range (pullback.diagonal g.left)) = Set.univ :=
    dense_iff_closure_eq.mp hdiag_dom.denseRange
  have hrange : Set.range (pullback.diagonal g.left) = Set.univ := by
    rw [← hclosed.closure_eq, hclosure]
  have hsurj_diag : Function.Surjective (pullback.diagonal g.left) := by
    intro y
    have hy : y ∈ Set.range (pullback.diagonal g.left) := by rw [hrange]; trivial
    exact hy
  have hunivInj : AlgebraicGeometry.UniversallyInjective g.left := by
    rw [AlgebraicGeometry.UniversallyInjective.iff_diagonal]
    exact ⟨hsurj_diag⟩
  have hr : Stacks.AlgebraicGeometry.IsRadicial g.left :=
    (Stacks.AlgebraicGeometry.isRadicial_iff_universallyInjective (f := g.left)).mpr hunivInj
  have hpi : (Stacks.AlgebraicGeometry.functionFieldMap g.left).IsPurelyInseparable :=
    (Stacks.AlgebraicGeometry.isPurelyInseparable_functionFieldMap_iff_residueFieldMap g.left).mpr
      (hr.isPurelyInseparable_residueFieldMap _)
  let F := Z.left.functionField
  let E := X.left.functionField
  let φ := Stacks.AlgebraicGeometry.functionFieldMap g.left
  let : Algebra F E := φ.toAlgebra
  have hcharF : CharZero F := by
    let : Z.left.Over S := ⟨Z.hom⟩
    have : FaithfulSMul ℂ F := by
      rw [faithfulSMul_iff_algebraMap_injective]
      intro a b hab
      have hsub : algebraMap ℂ F (a - b) = 0 := by rw [map_sub, hab, sub_self]
      by_contra hne
      have hne' : a - b ≠ 0 := sub_ne_zero.mpr hne
      have h1 : algebraMap ℂ F (a - b) * algebraMap ℂ F (a - b)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hne', map_one]
      rw [hsub, zero_mul] at h1
      exact zero_ne_one h1
    exact Algebra.charZero_of_charZero ℂ F
  have hpi' : IsPurelyInseparable F E := by
    simpa [φ, RingHom.IsPurelyInseparable] using hpi
  have hsurjφ : Function.Surjective φ := by
    have hsurj_alg : Function.Surjective (algebraMap F E) :=
      (Stacks.isPurelyInseparable_iff_surjective_algebraMap_of_charZero F E).mp hpi'
    have hEq : algebraMap F E = φ := RingHom.algebraMap_toAlgebra φ
    rwa [hEq] at hsurj_alg
  have hbir : Stacks.AlgebraicGeometry.IsBirational g.left :=
    Stacks.AlgebraicGeometry.isBirational_of_surjective_functionFieldMap g.left hsurjφ
  have hN : Stacks.AlgebraicGeometry.IsNormal Z.left :=
    Stacks.AlgebraicGeometry.isNormal_of_smooth_over_field Z.hom
  have : Stacks.AlgebraicGeometry.IsNormal Z.left := hN
  have : IsNoetherian Z.left :=
    Stacks.AlgebraicGeometry.isNoetherian_of_isProper ℂ Z.hom
  have hloc : ∀ z : Z.left, ∃ U : Z.left.Opens, z ∈ U ∧ IsIso (g.left ∣_ U) := by
    intro z
    have : IsDomain (Z.left.presheaf.stalk z) := inferInstance
    have : IsIntegrallyClosed (Z.left.presheaf.stalk z) := inferInstance
    exact Stacks.AlgebraicGeometry.exists_isIso_restrict_of_finite_fiber_of_normal g.left hbir z
      (Set.Subsingleton.finite fun a ha b hb => hr.injective (ha.trans hb.symm))
  have hloc_prop : MorphismProperty.isomorphisms Scheme g.left :=
    AlgebraicGeometry.IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
      (P := MorphismProperty.isomorphisms Scheme) hloc
  have hIsoLeft : IsIso g.left :=
    (MorphismProperty.isomorphisms.iff g.left).mp hloc_prop
  have : IsIso g.left := hIsoLeft
  exact CategoryTheory.Over.isIso_of_isIso_left g

end HodgeAtoms
