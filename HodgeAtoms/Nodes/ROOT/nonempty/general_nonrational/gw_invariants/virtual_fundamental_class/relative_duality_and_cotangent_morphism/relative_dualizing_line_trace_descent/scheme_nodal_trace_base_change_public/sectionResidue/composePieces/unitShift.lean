module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.degreeZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.unitShiftComm

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

set_option quotPrecheck false in
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "D[" X ", " n "]" => DerivedCategory.singleFunctor (Scheme.Modules X) n

/-- If a map out of a direct image along a map of affine schemes is given by a map of modules, then its
shift by one is given by the shift of that map. -/
theorem affineDirectImageUnit_shift {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B)
    {M : ModuleCat.{u} B} {N : ModuleCat.{u} A} {m m' n n' : ℤ} (hm : 1 + m' = m) (hn : 1 + n' = n)
    (σ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) m).obj ((ModuleCat.restrictScalars φ).obj M) ⟶
      (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj N)
    (κ : R[Spec.map (CommRingCat.ofHom φ)].obj ((D[Spec (CommRingCat.of B), m]).obj
        ((tilde.functor (CommRingCat.of B)).obj M)) ⟶
      (D[Spec (CommRingCat.of A), n]).obj ((tilde.functor (CommRingCat.of A)).obj N))
    (hκ : affineDirectImageUnit φ m M ≫ κ = tildeDerivedMap σ) :
    affineDirectImageUnit φ m' M ≫ shiftedPushforwardMap _ hm hn κ =
      tildeDerivedMap (shiftedSingleMap hm hn σ) := by
  rw [shiftedPushforwardMap_eq, affineDirectImageUnit_shift_comm_assoc,
    ← Category.assoc ((shiftFunctor _ (1 : ℤ)).map (affineDirectImageUnit φ m M))
      ((shiftFunctor _ (1 : ℤ)).map κ)
      (((DerivedCategory.singleFunctors (Scheme.Modules (Spec (CommRingCat.of A)))).shiftIso
        (1 : ℤ) n' n hn).hom.app ((tilde.functor (CommRingCat.of A)).obj N)),
    ← Functor.map_comp, hκ]
  exact tildeDerivedMap_shift_comm hm hn σ

end HodgeAtoms
