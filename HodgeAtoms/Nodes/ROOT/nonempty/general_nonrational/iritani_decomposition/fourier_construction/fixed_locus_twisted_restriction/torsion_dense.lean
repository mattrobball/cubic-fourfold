module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.RingTheory.RootsOfUnity.Complex
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.split_torus_irreducible
import StacksFrontier.Topology.Dimension.DimensionLEOne
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

public section
open AlgebraicGeometry CategoryTheory TauCeti.SplitTorus
open scoped MonObj
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => Grp.X (groupScheme ℂ (ULift.{0} (Fin 1)))

/-- The acting rank-one complex torus has torsion sections of every positive order. -/
theorem bigJFixed_torsion_points (n : ℕ) (hn : n ≠ 0) :
    ∃ g : Over.mk (𝟙 S) ⟶ T, IsPrimitiveRoot g n := by
  let e := schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift.{0} (Fin 1))
  let c : ℂˣ →* (ULift.{0} (Fin 1) → ℂˣ) :=
    { toFun := fun z _ => z, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have inj : Function.Injective c := fun _ _ h => congrFun h ⟨0⟩
  have z := (Complex.isPrimitiveRoot_exp n hn).isUnit_unit hn
  have r := (z.map_of_injective inj).map_of_injective e.symm.injective
  have he : ((S).asOver S).hom = 𝟙 S := by
    change Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ)) = _
    rw [show CommRingCat.ofHom (algebraMap ℂ ℂ) = 𝟙 (CommRingCat.of ℂ) by ext; rfl,Spec.map_id]
  have h : ∃ g : Over.mk ((S).asOver S).hom ⟶ T, IsPrimitiveRoot g n := ⟨_,r⟩
  rw [he] at h
  exact h

/-- The torsion sections are Zariski dense in the acting rank-one complex torus. -/
theorem bigJFixed_torsion_dense :
    Dense {x : (T).left | ∃ g : Over.mk (𝟙 S) ⟶ T,
      IsOfFinOrder g ∧ g.left (IsLocalRing.closedPoint ℂ) = x} := by
  let D := {x : (T).left | ∃ g : Over.mk (𝟙 S) ⟶ T,
      IsOfFinOrder g ∧ g.left (IsLocalRing.closedPoint ℂ) = x}
  have inf : D.Infinite := by
    choose g hg using fun n => bigJFixed_torsion_points (n+1) (Nat.succ_ne_zero n)
    let f (n : ℕ) := (g n).left (IsLocalRing.closedPoint ℂ)
    have inj : Function.Injective f := by
      intro i j h
      have e : g i = g j := by
        apply Over.OverMorphism.ext
        exact Stack.eq_of_apply_closedPoint_eq_of_comp_eq_id (p := (T).hom)
          (Over.w (g i)) (Over.w (g j)) h
      exact Nat.succ.inj ((hg i).eq_orderOf.trans ((congrArg orderOf e).trans (hg j).eq_orderOf.symm))
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨i,rfl⟩
    exact ⟨g i,isOfFinOrder_iff_pow_eq_one.mpr ⟨i+1,Nat.succ_pos _,(hg i).pow_eq_one⟩,rfl⟩
  have : SmoothOfRelativeDimension 1 (T).hom := Stack.splitTorusGroup_smoothOfRelativeDimension 1
  have : GeometricallyIrreducible (T).hom := splitTorus_geometricallyIrreducible _
  have : IrreducibleSpace (T).left := GeometricallyIrreducible.irreducibleSpace_of_subsingleton (f := (T).hom)
  have : IsLocallyNoetherian (T).left := LocallyOfFiniteType.isLocallyNoetherian (T).hom
  have : IsNoetherian (T).left := {}
  have dim : topologicalKrullDim (T).left ≤ 1 := by
    rw [Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension (T).hom 1]
    simp
  apply dense_iff_closure_eq.mpr
  by_contra h
  exact inf ((Stacks.Topology.Dimension.finite_of_isClosed_of_ne_univ dim isClosed_closure h).subset
    subset_closure)

end HodgeAtoms
