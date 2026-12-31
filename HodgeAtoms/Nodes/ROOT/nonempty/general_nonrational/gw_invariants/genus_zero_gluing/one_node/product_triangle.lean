module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.coincidence_triangle
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_first
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.descent_raised
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_mono
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Pretriangulated AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

local notation "SDM" T:max => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Transport a distinguished triangle along a square over a functor isomorphic to the identity, keeping the
first map. -/
theorem exists_triangle_of_square {C : Type*} [Category* C] [HasShift C ℤ] [Limits.HasZeroObject C]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {P : C ⥤ C} (U : P ≅ 𝟭 C) {X Y A B Z Z' : C} (k : Z' ⟶ X) (v : X ⟶ Y) (L : P.obj X ⟶ A) (t : A ⟶ B)
    (R : P.obj Y ⟶ B) {a : Z ⟶ A} {b : B ⟶ Z⟦(1 : ℤ)⟧} (j : Z' ≅ Z) (hL : IsIso L) (hR : IsIso R)
    (hc : P.map v ≫ R = L ≫ t) (hj : j.hom ≫ a = k ≫ U.inv.app X ≫ L)
    (ht : Triangle.mk a t b ∈ distTriang _) : ∃ w, Triangle.mk k v w ∈ distTriang _ := by
  let l := asIso (U.inv.app X ≫ L)
  let r := asIso (U.inv.app Y ≫ R)
  refine ⟨r.hom ≫ b ≫ j.inv⟦(1 : ℤ)⟧', isomorphic_distinguished _ ht _
    (Triangle.isoMk _ _ j l r ?_ ?_ ?_)⟩
  · exact hj.symm
  · change v ≫ U.inv.app Y ≫ R = (U.inv.app X ≫ L) ≫ t
    rw [Category.assoc, ← hc, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ R) (U.inv.naturality v)
  · simp [← Functor.map_comp]

/-- **The cotangent triangle of a map to a product.** Let `B = D × Y` with `Y` a scheme smooth over a
field, and let `p : X ⟶ B` have components `q : X ⟶ D` and `t : X ⟶ Y`. Then the differential of
`t` and the natural map `L_{X/D} ⟶ L_{X/B}` are the first two maps of a distinguished triangle. -/
theorem exists_productCotangentTriangle {K : Type} [Field K]
    {X B D : StackInGroupoids.{0}} {Y : Scheme.{0}}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B) (hD : IsAlgebraicStack D)
    (hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of K)))) (y : Y ⟶ Spec (CommRingCat.of K)) [Smooth y]
    (d : StackInGroupoids.Hom D (schemeStack (Spec (CommRingCat.of K)))) (π : StackInGroupoids.Hom B D)
    (v : StackInGroupoids.Hom B (schemeStack Y))
    (sq : IsTwoCartesian v π (schemeStackMap y) d)
    (q : StackInGroupoids.Hom X D) (p : StackInGroupoids.Hom X B)
    (t : StackInGroupoids.Hom X (schemeStack Y))
    (e : ((𝟙 X.toSchPseudofunctor : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≫ q :
      X.toSchPseudofunctor ⟶ D.toSchPseudofunctor) ≅ p ≫ π)
    (et : Cell(X, schemeStack Y; p.vcomp v, t))
    (dt : Cell(X, schemeStack (Spec (CommRingCat.of K)); t.vcomp (schemeStackMap y), q.vcomp d))
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    (E : RelativeDmCotangentPresentation q) (F : RelativeDmCotangentPresentation p) :
    ∃ r, Triangle.mk
      (RelativeDmCotangentDescent (SDM Y) hX hS hD (schemeStackMap y) q t d dt A E).val
      ((dmDerivedPullbackIdentityIso X hX).inv.app (E.cotangentObject hX hD) ≫
        (RelativeDmCotangentDescent hX hX hD hB q p (𝟙 X.toSchPseudofunctor) π e E F).val) r ∈
      distTriang _ := by
  obtain ⟨G, F', T, j, hj⟩ := exists_productCotangentFirst hX hB hD y d π v sq p hS t et
    (dt ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      ((Bicategory.leftUnitor (B := SchPseudofunctor.{0}) q).symm ≪≫ e) d) A
  have ht : Triangle.mk T.first
      (relativeDmCotangentChangeBaseMap π _ T.chartComparison hX hB hD) T.transitivity ∈ distTriang _ := by
    apply (rotate_distinguished_triangle _).mpr
    apply (rotate_distinguished_triangle _).mpr
    have hd := T.distinguished
    rw [T.middle_eq, T.boundary_eq] at hd
    exact hd
  rw [relativeDmCotangentChangeBaseMap_eq_descent] at ht
  let c := e ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (p ≫ π)).symm
  let w := Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p ≪≫
    (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm
  have hL := isIso_relativeDmCotangentDescent_of_equiv hX hX hD hD q (p ≫ π)
    (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) (StackInGroupoids.Hom.isFiberwiseEquiv_id X)
    (Pseudofunctor.StrongTrans.id D.toSchPseudofunctor) (StackInGroupoids.Hom.isFiberwiseEquiv_id D) c E F'
  have hR := isIso_relativeDmCotangentDescent_of_equiv hX hX hB hB p p
    (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) (StackInGroupoids.Hom.isFiberwiseEquiv_id X)
    (Pseudofunctor.StrongTrans.id B.toSchPseudofunctor) (StackInGroupoids.Hom.isFiberwiseEquiv_id B) w F G
  refine exists_triangle_of_square (dmDerivedPullbackIdentityIso X hX) _ _ _ _ _ j hL hR ?_ ?_ ht
  · refine verticalCotangentCube hX hX hD hB hD hB (F := 𝟙 X.toSchPseudofunctor)
      (a := 𝟙 D.toSchPseudofunctor) (l := 𝟙 B.toSchPseudofunctor) (j := π) (b := π) (ρ := p ≫ π) (σ := p)
      e w c (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (p ≫ π))
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) π ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) π).symm) ?_ E F F' G
    exact verticalIdentityCube (D := SchPseudofunctor.{0}) q p π e
  · rw [hj]
    exact (descent_raised hX hD hD hS c (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) d) dt _ A E F').symm

end HodgeAtoms.Stack
