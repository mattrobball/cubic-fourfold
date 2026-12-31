module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs

import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitComp.eSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitComp.rightDerivedPushforwardUnit_comp

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback pushforward derivedPushforwardCompIso derivedAdjunction)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n


set_option quotPrecheck false in
local notation "η[" f ", " M "]" =>
  ((DerivedCategory.Q (C := Scheme.Modules _)).map
    (((HomologicalComplex.singleMapHomologicalComplex (pushforward f)
      (ComplexShape.up ℤ) (-1 : ℤ)).app M).inv) ≫
    (Scheme.Modules.rightDerivedPushforwardUnit f).app
      ((CochainComplex.singleFunctor (Scheme.Modules _) (-1 : ℤ)).obj M))

/-- Reindexing along a ring isomorphism is induced by the sheaf unit. -/
theorem directImageReindex_affineUnitSheaf {X : Scheme.{u}} {B B' : Type u} [CommRing B] [CommRing B']
    (e : B ≃+* B') (j : Spec (CommRingCat.of B) ⟶ X) (j' : Spec (CommRingCat.of B') ⟶ X)
    (hw : Spec.map (CommRingCat.ofHom (e : B →+* B')) ≫ j = j') :
    let w := Spec.map (CommRingCat.ofHom (e : B →+* B'))
    let N' := (tilde.functor (CommRingCat.of B')).obj (ModuleCat.of B' (ULift.{u} B'))
    directImageReindex w j j' hw =
      R[j].map ((D[Spec (CommRingCat.of B), -1]).map (affineUnitSheaf e) ≫ η[w, N']) ≫
        (derivedPushforwardCompIso j' w j hw).inv.app _ := by
  intro w N'
  have ht := singleToPushforward_transpose w (-1) (affineUnitSheaf e) (affineUnitFrame w)
    (affineUnitFrame_eq_transpose_affineUnitSheaf e)
  unfold directImageReindex
  congr 2
  apply (derivedAdjunction w).homEquiv _ _ |>.symm.injective
  rw [Equiv.symm_apply_apply]
  exact ht.symm

end HodgeAtoms
