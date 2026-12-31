module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.lifted_zariski_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.zariski_mate_of_native
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_cell_of_zariski
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_scheme_base_reduction

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.square_of_triangles

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" =>
  ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))

open HodgeAtoms.SchemeEtaleZariski CategoryTheory.Sheaf

attribute [local instance] _root_.Child1
attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
set_option backward.isDefEq.respectTransparency false

set_option quotPrecheck false in
local notation "V[" X "]" => (schemeULiftModuleEquiv X).functor.mapDerivedCategory
local notation "D[" m "]" => Stacks.Duality.derivedPullback (schemeULiftMap m)
local notation "C[" a "," b "]" => Stacks.Duality.derivedPullbackCompIso (schemeULiftMap a) (schemeULiftMap b)

/-- The composition law for the comparison with native pullback suffices for
flat base change over a scheme, including the passage to the specified DM cell. -/
theorem dmSchemeBaseFlatBaseChange_of_pullback_comp
    (hcomp : ∀ {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C) (r : A ⟶ C)
      (w : a ≫ b = r) (K : DerivedCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1))),
      V[A].map ((liftedZariskiTriangle a b r w).inv.app K) ≫
          (zariskiULiftPullbackIso r).inv.app K =
        (zariskiULiftPullbackIso a).inv.app ((ringedToposTotalLeftPullback _ _ (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).obj K) ≫
          D[a].map ((zariskiULiftPullbackIso b).inv.app K) ≫
          C[a,b].hom.app (V[C].obj K) ≫
          eqToHom (congrArg (fun m : schemeULift A ⟶ schemeULift C =>
            (Stacks.Duality.derivedPullback m).obj (V[C].obj K))
            ((schemeULiftMap_comp a b).symm.trans (congrArg schemeULiftMap w))))
    {X : StackInGroupoids.{u}} {S0 W : Scheme.{u}}
    (f : StackInGroupoids.Hom X (schemeStack S0))
    (k : StackInGroupoids.Hom (schemeStack W) (schemeStack S0))
    (hX : IsDeligneMumford X)
    (hS0 : IsDeligneMumford (schemeStack S0))
    (hW : IsDeligneMumford (schemeStack W))
    (hV : IsDeligneMumford (twoFibreProductStack f k))
    (hfQCSeparated : IsRepresentableWith
      (fun _ _ q => IsQuasiCompactHom q ∧ IsSeparatedHom q) f)
    (hfScheme : IsRepresentableWith (fun Z _ _ => Functor.IsRepresentable Z) f)
    (hk : AlgebraicGeometry.Flat (yoneda.preimage
      (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj S0) k)))
    (E : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (O(X))))
    (hE : ∀ i : ℤ, ((DerivedCategory.homologyFunctor
      (SheafOfModules.{u + 1} (O(X))) i).obj E).IsQuasicoherent) :
    IsIso ((dmDerivedBaseChangeComparison f k hX hS0 hW hV).app E) := by
  let g := yoneda.preimage (homOfStrongTrans (X := yoneda.obj W) (Y := yoneda.obj S0) k)
  have : AlgebraicGeometry.Flat g := hk
  obtain ⟨T, a, K, ⟨ha, hs⟩, hK, h⟩ :=
    dmSchemeBaseChange_exists_scheme_square f k hX hS0 hW hV hfQCSeparated hfScheme
      g (schemeStackMap_preimage_homOfStrongTrans k) E hE
  apply h.mpr
  let p := pullback.fst a g
  let q := pullback.snd a g
  have sq : IsPullback p q a g := IsPullback.of_hasPullback a g
  refine schemeCell_isIso_of_liftedZariski a g p q sq.w (schemeNodalSquareCell sq) ?_ K hK
  refine zariskiMate_isIso_of_native a g p q sq _ ?_
  intro x
  have hp := hcomp p a _ sq.w x
  have hq := hcomp q g _ rfl x
  exact squareOfPullbackTriangles (N := D[q ≫ g]) V[pullback a g]
    (liftedZariskiTriangle p a _ sq.w) (liftedZariskiTriangle q g _ rfl)
    C[p,a] C[q,g]
    (congrArg (fun m => Stacks.Duality.derivedPullback m)
      ((schemeULiftMap_comp p a).symm.trans (congrArg schemeULiftMap sq.w)))
    (congrArg (fun m => Stacks.Duality.derivedPullback m) (schemeULiftMap_comp q g).symm)
    (congrArg (fun m => Stacks.Duality.derivedPullback m) (schemeULiftMap_isPullback sq).w)
    x (V[S0].obj x) ((zariskiULiftPullbackIso (q ≫ g)).inv.app x)
    _ _ _ _ hp hq

end HodgeAtoms.Stack
