module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.algebraic_vector_bundle_total_space_zero_section
public import HodgeAtoms.Nodes.def.bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.Concepts.cartesian_bundle_section_stack.api
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.change_universal
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.def.chow.refined_gysin_geometry_exists.pullback_bundle

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A section lifted through the canonical section stack can also be realized
with the universal section specified by any bundle package. -/
theorem exists_bundleMap_of_projected_section {X Y : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {F : StackFiniteLocallyFreeModule X}
    (W : AlgebraicVectorBundleTotalSpaceZeroSection X hX r F) (q : StackInGroupoids.Hom Y X)
    (v : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      (F.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).obj (op ((map q).obj y)))
    (s : ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
      ((bundleSectionSheaf X F).obj ⋙ CategoryTheory.forget AddCommGrpCat).obj (op ((map q).obj y)))
    (hs : ∀ {y' y : Y.toSchPseudofunctor.CoGrothendieck} (l : y' ⟶ y),
      s y' = ((bundleSectionSheaf X F).obj ⋙ CategoryTheory.forget AddCommGrpCat).map
        ((map q).map l).op (s y))
    (hv : ∀ y, s y = ((bundleSectionSheaf_obj X F).symm ▸ v y)) :
    ∃ f : StackInGroupoids.Hom Y W.total, f.vcomp W.proj = q ∧
      ∀ y : Y.toSchPseudofunctor.CoGrothendieck,
        ∃ e : (map W.proj).obj ((map f).obj y) = (map q).obj y,
          W.universal.1 (op ((map f).obj y)) =
            (F.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map
              (eqToHom e).op (v y) := by
  let M := bundleSectionSheaf X F
  let A := F.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  have transport {a b c : X.toSchPseudofunctor.CoGrothendieck} (i : a = b) (j : b = c)
      (z : A.obj (op c)) :
      A.map (eqToHom i).op (A.map (eqToHom j).op z) = A.map (eqToHom (i.trans j)).op z := by
    subst i j
    simp
  have castMap {P Q : X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ AddCommGrpCat.{u}}
      (h : P = Q) {a b : X.toSchPseudofunctor.CoGrothendieck} (i : a = b)
      (z : (Q ⋙ CategoryTheory.forget AddCommGrpCat).obj (op b)) :
      cast (congrArg (fun D => (D ⋙ CategoryTheory.forget AddCommGrpCat).obj (op a)) h)
        ((P ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom i).op (h.symm ▸ z)) =
        (Q ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom i).op z := by
    subst h
    rfl
  obtain ⟨W₀, h₀⟩ := exists_algebraicVectorBundleTotalSpaceZeroSection_sec X hX r F W.rank_eq
  let f₀ : StackInGroupoids.Hom Y W₀.total := cartesianBundleSectionStack_lift M q s hs
  have hf : f₀.vcomp W₀.proj = q := cartesianBundleSectionStack_lift_proj M q s hs
  obtain ⟨u, -, hu, hsec⟩ := bundleTotal_changeUniversal W₀ W
  refine ⟨f₀.vcomp u, (strongTrans_vcomp_assoc f₀ u W.proj).trans
    ((congrArg (fun j => f₀.vcomp j) hu).trans hf), fun y => ?_⟩
  obtain ⟨i, hi⟩ := hsec ((map f₀).obj y)
  let j := ((cartesianBundleSectionStack_base_eq M f₀ y).trans
    (congrArg (fun G => G.obj y) (Pseudofunctor.CoGrothendieck.map_comp_eq f₀ W₀.proj))).symm
  let l := (cartesianBundleSectionStack_base_eq M f₀ y).trans
    (congrArg (fun q' => (map q').obj y) hf)
  have hl : cartesianBundleSectionStack_sec M f₀ y =
      (M.obj ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom l).op
        ((bundleSectionSheaf_obj X F).symm ▸ v y) := by
    rw [← hv y]
    exact cartesianBundleSectionStack_lift_sec M q s hs y
  have hval : W₀.universal.1 (op ((map f₀).obj y)) =
      A.map (eqToHom (j.trans l)).op (v y) := by
    refine (h₀ f₀ y).trans ?_
    erw [hl, castMap (bundleSectionSheaf_obj X F) l (v y)]
    exact transport j l (v y)
  refine ⟨i.trans (j.trans l), hi.trans ?_⟩
  exact (congrArg (A.map (eqToHom i).op) hval).trans (transport i (j.trans l) (v y))

end HodgeAtoms.Stack
