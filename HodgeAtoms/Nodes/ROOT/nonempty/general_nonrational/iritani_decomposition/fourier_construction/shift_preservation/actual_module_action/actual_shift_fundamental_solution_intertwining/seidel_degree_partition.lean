module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.integral_homology_map_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.integral_homology_and_kronecker_pairing_public.integralHomologyMap.api
import StacksFrontier.AlgebraicGeometry.Morphisms.Misc.ClosedImmersionReducedLift
import Mathlib.AlgebraicGeometry.Noetherian

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open AlgebraicTopology AlgebraicTopology.Singular
namespace HodgeAtoms
open IntegralKronecker Stack

local notation "Pt" => Spec (CommRingCat.of ℂ)
local notation "pt₀" => Over.mk (𝟙 Pt)
local notation "H₂[" Y "]" => IntegralSingularHomology 2 (ComplexPoint Y)

private theorem seidelComponentMapZero {D Y : Over Pt} (g : D ⟶ Y)
    (y : Pt ⟶ Y.left) (h : g.left = D.hom ≫ y) (z : H₂[D]) :
    integralHomologyMap 2 (complexAnalytification.map g) z = 0 := by
  let F := (singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)
  let a : TopCat.of (ComplexPoint D) ⟶ TopCat.of Unit :=
    TopCat.ofHom (ContinuousMap.const _ ())
  by_cases hD : Nonempty (ComplexPoint D)
  · let x := Classical.choice hD
    let b : TopCat.of Unit ⟶ TopCat.of (ComplexPoint Y) :=
      TopCat.ofHom (ContinuousMap.const _ (x ≫ g))
    have he : complexAnalytification.map g = a ≫ b := by
      apply TopCat.ext
      intro w
      change w ≫ g = x ≫ g
      apply Over.OverMorphism.ext
      change w.left ≫ g.left = x.left ≫ g.left
      rw [h, ← Category.assoc, ← Category.assoc, Over.w w, Over.w x]
    have hz : IsZero (F.obj (TopCat.of Unit)) :=
      isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat 2
        (AddCommGrpCat.of ℤ) (TopCat.of Unit) (by decide)
    have hb : F.map b = 0 := hz.eq_of_src _ _
    rw [integralHomologyMap_def, he]
    change (F.map (a ≫ b)).hom z = 0
    rw [Functor.map_comp, hb, comp_zero]
    rfl
  · let : IsEmpty (ComplexPoint D) := not_nonempty_iff.mp hD
    have hz : IsZero (F.obj (TopCat.of (ComplexPoint D))) :=
      isZero_singularHomologyFunctor_of_totallyDisconnectedSpace AddCommGrpCat 2
        (AddCommGrpCat.of ℤ) (TopCat.of (ComplexPoint D)) (by decide)
    rw [integralHomologyMap_def]
    change (F.map (complexAnalytification.map g)).hom z = 0
    exact congrArg (fun l : F.obj (TopCat.of (ComplexPoint D)) ⟶
      F.obj (TopCat.of (ComplexPoint Y)) => l.hom z)
      (hz.eq_of_src (F.map (complexAnalytification.map g)) 0)

private theorem seidelComponentFactor {D C : Scheme.{0}} [AlgebraicGeometry.IsReduced D]
    [IrreducibleSpace D] {A : Scheme.{0}} (a : A ⟶ C) [IsClosedImmersion a]
    (i : D ⟶ C) (h : i (genericPoint D) ∈ Set.range a) :
    ∃ u : D ⟶ A, u ≫ a = i := by
  have hs : Set.range i ⊆ Set.range a := by
    rintro _ ⟨x, rfl⟩
    exact ((genericPoint_specializes x).map i.continuous).mem_closed
      a.isClosedEmbedding.isClosed_range h
  exact ⟨_, Stacks.AlgebraicGeometry.IsClosedImmersion.liftOfReduced_fac a i hs⟩

@[blueprint "HodgeAtoms.seidelDegreePartition"]
theorem seidelDegreePartition {D C Y : Over Pt}
    [AlgebraicGeometry.IsReduced D.left] [IrreducibleSpace D.left]
    {A B : Scheme.{0}} (a : A ⟶ C.left) (b : B ⟶ C.left)
    [IsClosedImmersion a] [IsClosedImmersion b]
    (hc : ∀ x : C.left, x ∈ Set.range a ∨ x ∈ Set.range b)
    (f g k : C ⟶ Y) (y : Pt ⟶ Y.left)
    (ha : a ≫ f.left = a ≫ g.left) (hb : b ≫ f.left = b ≫ k.left)
    (hg : b ≫ g.left = (b ≫ C.hom) ≫ y) (hk : a ≫ k.left = (a ≫ C.hom) ≫ y)
    (i : D ⟶ C) (z : H₂[D]) :
    integralHomologyMap 2 (complexAnalytification.map f)
        (integralHomologyMap 2 (complexAnalytification.map i) z) =
    integralHomologyMap 2 (complexAnalytification.map g)
        (integralHomologyMap 2 (complexAnalytification.map i) z) +
    integralHomologyMap 2 (complexAnalytification.map k)
        (integralHomologyMap 2 (complexAnalytification.map i) z) := by
  have comp (l : C ⟶ Y) : integralHomologyMap 2 (complexAnalytification.map l)
      (integralHomologyMap 2 (complexAnalytification.map i) z) =
      integralHomologyMap 2 (complexAnalytification.map (i ≫ l)) z := by
    rw [Functor.map_comp, integralHomologyMap_comp]
    rfl
  rw [comp, comp, comp]
  rcases hc (i.left (genericPoint D.left)) with h | h
  · obtain ⟨u, hu⟩ := seidelComponentFactor a i.left h
    have he : i ≫ f = i ≫ g := by
      apply Over.OverMorphism.ext
      change i.left ≫ f.left = i.left ≫ g.left
      rw [← hu, Category.assoc, Category.assoc, ha]
    have hz : (i ≫ k).left = D.hom ≫ y := by
      change i.left ≫ k.left = D.hom ≫ y
      rw [← hu, Category.assoc, hk, ← Category.assoc, ← Category.assoc, hu, Over.w]
    rw [he, seidelComponentMapZero _ y hz, add_zero]
  · obtain ⟨u, hu⟩ := seidelComponentFactor b i.left h
    have he : i ≫ f = i ≫ k := by
      apply Over.OverMorphism.ext
      change i.left ≫ f.left = i.left ≫ k.left
      rw [← hu, Category.assoc, Category.assoc, hb]
    have hz : (i ≫ g).left = D.hom ≫ y := by
      change i.left ≫ g.left = D.hom ≫ y
      rw [← hu, Category.assoc, hg, ← Category.assoc, ← Category.assoc, hu, Over.w]
    rw [he, seidelComponentMapZero _ y hz, zero_add]

end HodgeAtoms
