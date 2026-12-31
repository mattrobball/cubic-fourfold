module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.coefficient_comparison_paste

public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

public import Mathlib.CategoryTheory.CommSq

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.roof_paste
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.tensor_roof
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.tensor_face
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.triangle_comparison_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

namespace HodgeAtoms

attribute [local instance] HasDerivedCategory.standard _root_.Child1

set_option backward.isDefEq.respectTransparency false

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "F[" f "," hS "," hX "]" => unboundedTotalDirectImage (E[f,hS,hX])


open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] CategoryTheory.Sheaf.pullback_symmetric_monoidal
set_option cleanup.letToHave false
set_option quotPrecheck false
local notation "Der[" X "]" => DerivedCategory (Mod[X])

/-- The tensor coefficients on a common curve obey the triangle equation
over the overlap. It suffices to compare the target coefficients and to
normalize the three line maps at the same trace line. -/
theorem nodalTensorOverlap {P Z X R W : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P X)
    (a b : StackInGroupoids.Hom R P) (t : StackInGroupoids.Hom R W)
    (s d : StackInGroupoids.Hom W X)
    (c : Cell[R,Z;a.vcomp q,b.vcomp q])
    (before : Cell[R,X;a.vcomp p,t.vcomp s]) (after : Cell[R,X;b.vcomp p,t.vcomp d])
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z) (hX : IsDeligneMumford X)
    (hR : IsDeligneMumford R) (hW : IsDeligneMumford W)

    {E H : Der[Z]} {U V : Der[X]}
    (j : (K[q,hZ,hP]).obj E ≅ (K[p,hX,hP]).obj U)
    (w : (K[q,hZ,hP]).obj (E ⊗ H) ≅ (K[p,hX,hP]).obj (U ⊗ V))
    (δ : (K[s,hX,hW]).obj U ≅ (K[d,hX,hW]).obj U)
    (η : (K[s,hX,hW]).obj V ≅ (K[d,hX,hW]).obj V)
    (ω : (K[s,hX,hW]).obj (U ⊗ V) ≅ (K[d,hX,hW]).obj (U ⊗ V))
    {I J : Der[P]} (β : I ≅ J)
    (l : (K[q,hZ,hP]).obj H ⟶ I) (r : (K[p,hX,hP]).obj V ⟶ J) [IsIso r]
    (hw : w.hom ≫ Functor.OplaxMonoidal.δ (K[p,hX,hP]) U V ≫ ((K[p,hX,hP]).obj U ◁ r) =
      (Functor.OplaxMonoidal.δ (K[q,hZ,hP]) E H ≫ ((K[q,hZ,hP]).obj E ◁ l)) ≫ (j.hom ⊗ₘ β.hom))
    (hω : μ (K[s,hX,hW]) U V ≫ ω.hom = (δ.hom ⊗ₘ η.hom) ≫ μ (K[d,hX,hW]) U V) :
    let A := K[a,hP,hR]
    let B := K[b,hP,hR]
    let D := K[t,hW,hR]
    let y := l ≫ β.hom ≫ inv r
    let l₀ := dmEtaleDerivedTriangleComparison q a (b.vcomp q) c hP hZ hR
    let l₁ := dmEtaleDerivedTriangleComparison q b (b.vcomp q) (Iso.refl _) hP hZ hR
    let r₀ := dmEtaleDerivedTriangleComparison p a (t.vcomp s) before hP hX hR
    let r₁ := dmEtaleDerivedTriangleComparison p b (t.vcomp d) after hP hX hR
    let s₀ := dmEtaleDerivedTriangleComparison s t (t.vcomp s) (Iso.refl _) hW hX hR
    let s₁ := dmEtaleDerivedTriangleComparison d t (t.vcomp d) (Iso.refl _) hW hX hR

    ∀ {L : Der[R]} (x₀ : (K[b.vcomp q,hZ,hR]).obj H ⟶ L)
      (x₁ : (K[t.vcomp s,hX,hR]).obj V ⟶ L)
      (x₂ : (K[t.vcomp d,hX,hR]).obj V ⟶ L) [Mono x₂],
      (l₀.inv.app E ≫ A.map j.hom ≫ r₀.hom.app U) ≫
          (s₀.inv.app U ≫ D.map δ.hom ≫ s₁.hom.app U) =
        l₁.inv.app E ≫ B.map j.hom ≫ r₁.hom.app U →
      (l₀.inv.app H ≫ A.map y ≫ r₀.hom.app V) ≫ x₁ = x₀ →
      (l₁.inv.app H ≫ B.map y ≫ r₁.hom.app V) ≫ x₂ = x₀ →
      (s₀.inv.app V ≫ D.map η.hom ≫ s₁.hom.app V) ≫ x₂ = x₁ →
      (l₀.inv.app (E ⊗ H) ≫ A.map w.hom ≫ r₀.hom.app (U ⊗ V)) ≫
          (s₀.inv.app (U ⊗ V) ≫ D.map ω.hom ≫ s₁.hom.app (U ⊗ V)) =
        l₁.inv.app (E ⊗ H) ≫ B.map w.hom ≫ r₁.hom.app (U ⊗ V) := by
  intro A B D y l₀ l₁ r₀ r₁ s₀ s₁ L x₀ x₁ x₂ hmono hm hi hj hk
  have := dmEtaleDerivedTriangleComparison_isMonoidal q a (b.vcomp q) c hP hZ hR
  have := dmEtaleDerivedTriangleComparison_isMonoidal q b (b.vcomp q) (Iso.refl _) hP hZ hR
  have := dmEtaleDerivedTriangleComparison_isMonoidal p a (t.vcomp s) before hP hX hR
  have := dmEtaleDerivedTriangleComparison_isMonoidal p b (t.vcomp d) after hP hX hR
  have := dmEtaleDerivedTriangleComparison_isMonoidal s t (t.vcomp s) (Iso.refl _) hW hX hR
  have := dmEtaleDerivedTriangleComparison_isMonoidal d t (t.vcomp d) (Iso.refl _) hW hX hR

  let Q := K[b.vcomp q,hZ,hR]
  let S := K[t.vcomp s,hX,hR]
  let T := K[t.vcomp d,hX,hR]
  refine tensorOverlapOfLineFaces (μ Q E H) (μ S U V) (μ T U V)
    _ _ _ _ _ _ x₀ x₁ x₂ _ _ _ ?_ ?_ ?_ hm hi hj hk
  · exact monoidalRoofFaceTensor (F := K[q,hZ,hP]) (G := K[p,hX,hP]) (K := A)
      (P := Q) (A := S) l₀ r₀ j.hom β.hom l r w.hom hw
  · exact monoidalRoofFaceTensor (F := K[q,hZ,hP]) (G := K[p,hX,hP]) (K := B)
      (P := Q) (A := T) l₁ r₁ j.hom β.hom l r w.hom hw
  · exact monoidalFaceTensor (F := K[s,hX,hW]) (G := K[d,hX,hW]) (K := D)
      (P := S) (A := T) s₀ s₁ δ.hom η.hom ω.hom hω

end HodgeAtoms
