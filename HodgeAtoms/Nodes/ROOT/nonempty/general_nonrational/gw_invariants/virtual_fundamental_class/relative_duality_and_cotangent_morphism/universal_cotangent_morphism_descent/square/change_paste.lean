module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.compose_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.change_base_cell

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option backward.isDefEq.respectTransparency false

/-- When the two successive comparisons are invertible, so is a comparison
over any base arrow isomorphic to the composite. The upper boundary is
the literal composite of the two upper arrows. -/
theorem exists_isIso_comparison_of_composite
    {X S Y T Z W : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W} {w : StackInGroupoids.Hom W S}
    (s : TwoCartesianSquareAt f g k q) (t : TwoCartesianSquareAt q j i r)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := W.toSchPseudofunctor) (G := S.toSchPseudofunctor)) (j.vcomp g) w)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (A : DerivedCategory.{1} (DifferentialStackModules X))
    (hs : IsIso (nodalCartesianDerivedComparison s hX hS hY hT A))
    (ht : IsIso (nodalCartesianDerivedComparison t hY hT hZ hW
      ((dmStackDerivedPullback k hX hY).obj A))) :
    ∃ o : TwoCartesianSquareAt f w (i.vcomp k) r,
      IsIso (nodalCartesianDerivedComparison o hX hS hZ hW A) := by
  obtain ⟨p, hp⟩ := exists_cartesianSquareCell_hcomp s t
  obtain ⟨o, ho⟩ := exists_cartesianSquareCell_changeBase p e
  refine ⟨o, ?_⟩
  have H := nodalCartesianDerivedComparison_paste s t o (Iso.refl _) e
  have key := H (by
    rw [ho]
    apply Iso.ext
    simp only [Iso.trans_hom, Bicategory.whiskerRightIso_hom, Iso.refl_hom,
      Bicategory.id_whiskerRight, Category.id_comp, hp]
    rfl) hX hS hY hT hZ hW A
  rw [← key]
  refine IsIso.comp_isIso' (NatIso.inv_app_isIso _ _) (IsIso.comp_isIso' ?_
    (IsIso.comp_isIso' ht ?_))
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ hs
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ (NatIso.hom_app_isIso _ _)

end HodgeAtoms.Stack

