module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pasting_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.chart_public.isIsoRightAdjointSquareHcomp

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
set_option backward.isDefEq.respectTransparency false

/-- If a pasted comparison and the second comparison are invertible, then
pulling the first comparison back along the second base map makes it invertible. -/
theorem isIso_map_of_pastedComparison
    {X S Y T Z W : StackInGroupoids.{0}}
    {f : StackInGroupoids.Hom X S} {g : StackInGroupoids.Hom T S}
    {k : StackInGroupoids.Hom Y X} {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    (s : TwoCartesianSquareAt f g k q)
    (t : TwoCartesianSquareAt q j i r)
    (outer : TwoCartesianSquareAt f (j.vcomp g) (i.vcomp k) r)
    (he : (cartesianSquareCell outer).hom =
      Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{0})
        (cartesianSquareCell s).hom (cartesianSquareCell t).hom)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    (A : DerivedCategory.{1} (DifferentialStackModules X))
    (ho : IsIso (nodalCartesianDerivedComparison outer hX hS hZ hW A))
    (hi : IsIso (nodalCartesianDerivedComparison t hY hT hZ hW
      ((dmStackDerivedPullback k hX hY).obj A))) :
    IsIso ((dmStackDerivedPullback j hT hW).map
      (nodalCartesianDerivedComparison s hX hS hY hT A)) := by
  have hcomp := isIsoRightAdjointSquareHcomp (𝓑 := SchPseudofunctor.{0})
    (cartesianSquareCell s).hom (cartesianSquareCell t).hom
  have e := nodalCartesianDerivedComparison_pasting f hX hS s t outer
    (Iso.ext he) hY hT hZ hW A
  have cancel {a b c d z : DerivedCategory.{1} (DifferentialStackModules W)}
      {r : a ⟶ b} {t : b ⟶ z} {u : a ⟶ c} {v : c ⟶ d} {w : d ⟶ z}
      (h : r ≫ t = u ≫ v ≫ w) [IsIso r] [IsIso t] [IsIso u] [IsIso w] : IsIso v := by
    have : IsIso (u ≫ v ≫ w) := h ▸ inferInstanceAs (IsIso (r ≫ t))
    have : IsIso (v ≫ w) := IsIso.of_isIso_comp_left u _
    exact IsIso.of_isIso_comp_right v w
  refine @cancel _ _ _ _ _ _ _ _ _ _ e ho ?_ ?_ hi
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ (NatIso.hom_app_isIso _ _)
  · exact NatIso.hom_app_isIso _ _

end HodgeAtoms.Stack
