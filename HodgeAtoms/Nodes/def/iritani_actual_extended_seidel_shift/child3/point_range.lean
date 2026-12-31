module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- A complex point in the scheme-theoretic map's set-theoretic range
lifts when the map is locally of finite type. -/
theorem exists_complexPoint_of_mem_range {X Y : Over S} (f : X ⟶ Y)
    [LocallyOfFiniteType f.left] (p : ComplexPoint Y)
    (hp : p.left (IsLocalRing.closedPoint ℂ) ∈ Set.range f.left) :
    ∃ q : ComplexPoint X, Point.map f q = p := by
  obtain ⟨x,hx⟩ := hp
  obtain ⟨w,_,_⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := f.left) (g := p.left) x (IsLocalRing.closedPoint ℂ) hx
  let P := pullback f.left p.left
  let a := pullback.fst f.left p.left
  let b := pullback.snd f.left p.left
  haveI : LocallyOfFiniteType b := inferInstanceAs (LocallyOfFiniteType (pullback.snd f.left p.left))
  haveI : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace (Y := Spec (CommRingCat.of ℂ)) b
  obtain ⟨z,_,hz⟩ := nonempty_inter_closedPoints (X := P) (Z := Set.univ)
    ⟨w,Set.mem_univ _⟩ isOpen_univ.isLocallyClosed
  let q : S ⟶ P := ((pointEquivClosedPoint b).symm ⟨z,hz⟩).1
  have hq : q ≫ b = 𝟙 S := ((pointEquivClosedPoint b).symm ⟨z,hz⟩).2
  have he : (q ≫ a) ≫ f.left = p.left := by
    have h : a ≫ f.left = b ≫ p.left := pullback.condition
    rw [Category.assoc, h, ← Category.assoc, hq, Category.id_comp]
  refine ⟨Over.homMk (q ≫ a) ?_,Over.OverMorphism.ext he⟩
  rw [← f.w, ← Category.assoc, he, p.w]

end HodgeAtoms
