module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import TauCeti.CategoryTheory.Comma.Over
import StacksFrontier.AlgebraicGeometry.Artin.ContractionEtaleDescent

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)

/-- A surjective-on-points étale morphism hitting every complex point is surjective. -/
theorem seidelEtaleSurjective {X Y : Over S} [LocallyOfFiniteType Y.hom]
    (p : X ⟶ Y) [Etale p.left] (h : Function.Surjective (Point.map p)) :
    Surjective p.left := by
  haveI : JacobsonSpace Y.left := LocallyOfFiniteType.jacobsonSpace Y.hom
  refine ⟨fun y => ?_⟩
  by_contra hy
  have ho : IsClosed (Set.range p.left)ᶜ := (Stacks.AlgebraicGeometry.isOpenMap_of_etale p.left inferInstance).isOpen_range.isClosed_compl
  obtain ⟨z,hz,hzc⟩ := nonempty_inter_closedPoints (Z := (Set.range p.left)ᶜ)
    ⟨y,hy⟩ ho.isLocallyClosed
  let q := (pointEquivClosedPoint Y.hom).symm ⟨z,hzc⟩
  obtain ⟨u,hu⟩ := h (Over.homMk q.val q.property)
  have he := congrArg (fun r : ComplexPoint Y => r.left (IsLocalRing.closedPoint ℂ)) hu
  exact hz ⟨u.left (IsLocalRing.closedPoint ℂ), he.trans
    (congrArg Subtype.val ((pointEquivClosedPoint Y.hom).apply_symm_apply ⟨z,hzc⟩))⟩

/-- A bijection on complex points of locally finite type schemes which is étale is an isomorphism. -/
theorem seidelEtaleIso {X Y : Over S} [LocallyOfFiniteType Y.hom]
    (p : X ⟶ Y) [Etale p.left] (h : Function.Bijective (Point.map p)) :
    IsIso p.left := by
  haveI : Surjective p.left := seidelEtaleSurjective p h.2
  haveI : UniversallyInjective p.left := by
    apply (UniversallyInjective.iff_diagonal p.left).mpr
    let Z : Over S := Over.mk (pullback.fst p.left p.left ≫ X.hom)
    let a : Z ⟶ X := Over.homMk (pullback.fst p.left p.left)
    let b : Z ⟶ X := Over.homMk (pullback.snd p.left p.left) (by
      change pullback.snd p.left p.left ≫ X.hom = pullback.fst p.left p.left ≫ X.hom
      rw [← p.w, ← Category.assoc, ← Category.assoc, pullback.condition])
    let d : X ⟶ Z := Over.homMk (pullback.diagonal p.left) (by
      change pullback.diagonal p.left ≫ pullback.fst p.left p.left ≫ X.hom = _
      simp)
    haveI : LocallyOfFiniteType X.hom := by rw [← p.w]; infer_instance
    haveI : LocallyOfFiniteType Z.hom :=
      inferInstanceAs (LocallyOfFiniteType (pullback.fst p.left p.left ≫ X.hom))
    haveI : Etale d.left := inferInstanceAs (Etale (pullback.diagonal p.left))
    refine seidelEtaleSurjective d (fun z => ⟨z ≫ a,?_⟩)
    have hab : z ≫ a = z ≫ b := by
      apply h.1
      have e : a ≫ p = b ≫ p := Over.OverMorphism.ext pullback.condition
      change (z ≫ a) ≫ p = (z ≫ b) ≫ p
      rw [Category.assoc, Category.assoc, e]
    apply Over.OverMorphism.ext
    change (z.left ≫ pullback.fst p.left p.left) ≫ pullback.diagonal p.left = z.left
    apply pullback.hom_ext
    · simp
    · rw [Category.assoc, pullback.diagonal_snd]
      exact congrArg (fun m : ComplexPoint X => m.left) hab
  exact (isIso_iff_isOpenImmersion_and_surjective p.left).mpr
    ⟨(isOpenImmersion_iff_etale_and_universallyInjective p.left).mpr
      ⟨inferInstance, inferInstance⟩, inferInstance⟩

end HodgeAtoms
