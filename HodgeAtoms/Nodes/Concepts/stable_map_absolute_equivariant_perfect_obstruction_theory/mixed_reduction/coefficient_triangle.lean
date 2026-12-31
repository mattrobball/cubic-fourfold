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


/-- Transport the restricted target marking through the chosen identification
of the coefficient object. In the coordinates of the three composite
pullbacks the marking says exactly that the three coefficient maps compose. -/
theorem markedCoefficientTriangle {P Z X R W : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P X)
    (a b : StackInGroupoids.Hom R P) (t : StackInGroupoids.Hom R W)
    (s d : StackInGroupoids.Hom W X)
    (c : Cell[R,Z;a.vcomp q,b.vcomp q])
    (before : Cell[R,X;a.vcomp p,t.vcomp s]) (after : Cell[R,X;b.vcomp p,t.vcomp d])
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z) (hX : IsDeligneMumford X)
    (hR : IsDeligneMumford R) (hW : IsDeligneMumford W)
    {E : DerivedCategory.{u + 1} (Mod[Z])} {U V : DerivedCategory.{u + 1} (Mod[X])}
    (j : (K[q,hZ,hP]).obj E ≅ (K[p,hX,hP]).obj U) (i : U ≅ V)
    (δ : (K[s,hX,hW]).obj U ≅ (K[d,hX,hW]).obj U)
    (δ' : (K[s,hX,hW]).obj V ≅ (K[d,hX,hW]).obj V) :
    let θ := dmDerivedPullbackSquareOfTwoCell q a q b c hZ hP hP hR
    let ca := dmDerivedPullbackSquareOfTwoCell p a s t before hX hP hW hR
    let cb := dmDerivedPullbackSquareOfTwoCell p b d t after hX hP hW hR
    let F := dmStackDerivedPullback p hX hP
    let A := dmStackDerivedPullback a hP hR
    let B := dmStackDerivedPullback b hP hR
    let D := dmStackDerivedPullback t hW hR
    let L := dmStackDerivedPullback s hX hW
    let K := dmStackDerivedPullback d hX hW
    let j' := j ≪≫ F.mapIso i
    let l₀ := dmEtaleDerivedTriangleComparison q a (b.vcomp q) c hP hZ hR
    let l₁ := dmEtaleDerivedTriangleComparison q b (b.vcomp q) (Iso.refl _) hP hZ hR
    let r₀ := dmEtaleDerivedTriangleComparison p a (t.vcomp s) before hP hX hR
    let r₁ := dmEtaleDerivedTriangleComparison p b (t.vcomp d) after hP hX hR
    let s₀ := dmEtaleDerivedTriangleComparison s t (t.vcomp s) (Iso.refl _) hW hX hR
    let s₁ := dmEtaleDerivedTriangleComparison d t (t.vcomp d) (Iso.refl _) hW hX hR
    (A.map j.hom ≫ ca.hom.app U) ≫ D.map δ.hom = θ.hom.app E ≫ B.map j.hom ≫ cb.hom.app U →
    L.map i.hom ≫ δ'.hom = δ.hom ≫ K.map i.hom →
    (l₀.inv.app E ≫ A.map j'.hom ≫ r₀.hom.app V) ≫
        (s₀.inv.app V ≫ D.map δ'.hom ≫ s₁.hom.app V) =
      l₁.inv.app E ≫ B.map j'.hom ≫ r₁.hom.app V := by
  intro θ ca cb F A B D L K j' l₀ l₁ r₀ r₁ s₀ s₁ eq hm
  have na : A.map (F.map i.hom) ≫ ca.hom.app V = ca.hom.app U ≫ D.map (L.map i.hom) :=
    ca.hom.naturality i.hom
  have nb : B.map (F.map i.hom) ≫ cb.hom.app V = cb.hom.app U ≫ D.map (K.map i.hom) :=
    cb.hom.naturality i.hom
  have ht : (A.map j'.hom ≫ ca.hom.app V) ≫ D.map δ'.hom =
      θ.hom.app E ≫ B.map j'.hom ≫ cb.hom.app V := by
    change (A.map (j.hom ≫ F.map i.hom) ≫ ca.hom.app V) ≫ D.map δ'.hom =
      θ.hom.app E ≫ B.map (j.hom ≫ F.map i.hom) ≫ cb.hom.app V
    rw [A.map_comp, B.map_comp, Category.assoc (A.map _), na, Category.assoc (B.map _), nb,
      Category.assoc, Category.assoc, ← D.map_comp, hm, D.map_comp]
    simpa only [Category.assoc] using congrArg (· ≫ D.map (K.map i.hom)) eq
  have hl : θ.hom.app E ≫ l₁.hom.app E = l₀.hom.app E :=
    dmPullbackSquare_triangle q a q b c hZ hP hP hR E
  have ha : ca.hom.app V ≫ s₀.hom.app V = r₀.hom.app V :=
    dmPullbackSquare_triangle p a s t before hX hP hW hR V
  have hb : cb.hom.app V ≫ s₁.hom.app V = r₁.hom.app V :=
    dmPullbackSquare_triangle p b d t after hX hP hW hR V
  apply (cancel_epi (l₀.hom.app E)).mp
  simp only [← ha, ← hb, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← hl, Category.assoc, Iso.hom_inv_id_app_assoc]
  simpa only [Category.assoc] using congrArg (· ≫ s₁.hom.app V) ht

end HodgeAtoms
