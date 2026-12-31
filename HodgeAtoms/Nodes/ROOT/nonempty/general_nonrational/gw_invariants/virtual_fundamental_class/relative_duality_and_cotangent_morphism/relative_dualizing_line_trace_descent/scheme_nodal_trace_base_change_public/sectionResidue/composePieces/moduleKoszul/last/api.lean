module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.defs
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.sectionResidue.composePieces.moduleKoszul.defs

public section

open CategoryTheory

namespace HodgeAtoms

universe u

/-- The Koszul cochain complex is the extension of the Koszul chain complex to the nonpositive degrees. -/
theorem koszulCochain_eq {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A) :
    koszulCochain r =
      (TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).extend
        ComplexShape.embeddingDownNat := by
  rfl

/-- The term isomorphism of the Koszul cochain complex is the extension isomorphism. -/
theorem koszulCochainXIso_eq {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    {k : ℕ} {n : ℤ} (h : -(k : ℤ) = n) :
    koszulCochainXIso r (k := k) (n := n) h =
      eqToIso (by rfl : (koszulCochain r).X n =
          ((TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).extend
            ComplexShape.embeddingDownNat).X n) ≪≫
        (TauCeti.koszulComplex (dotProductEquiv A (Fin c) r)).extendXIso
          ComplexShape.embeddingDownNat h := by
  rfl

/-- The top value of a map from the Koszul complex is evaluated on the top wedge through the
term isomorphism. -/
theorem koszulTopValue_eq {A : Type u} [CommRing A] {c : ℕ} (r : Fin c → A)
    {T : ModuleCat.{u} A}
    (q : koszulCochain r ⟶ (CochainComplex.singleFunctor (ModuleCat.{u} A) (-(c : ℤ))).obj T) :
    koszulTopValue r q =
      ((koszulCochainXIso r (k := c) (n := -(c : ℤ)) rfl).inv ≫
        q.f (-(c : ℤ)) ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-(c : ℤ)) T).hom)
        (exteriorPower.ιMulti A c (fun j ↦ Pi.single j 1)) := by
  rfl

end HodgeAtoms
