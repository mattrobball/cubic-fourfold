module
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso.two_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option quotPrecheck false
local notation "PB(" f "," E ")" => stackFiniteLocallyFree_pullback f E

/-- A cell from a two-step projection to a three-step projection
identifies the iterated ordinary bundles on the étale site. -/
theorem bigJFixed_three_pullbacks {P Q F G D : StackInGroupoids.{0}}
    (u : StackInGroupoids.Hom P F) (p : StackInGroupoids.Hom F D)
    (v : StackInGroupoids.Hom P Q) (w : StackInGroupoids.Hom Q G)
    (q : StackInGroupoids.Hom G D)
    (cell : @Iso _ Pseudofunctor.StrongTrans.homCategory (u.vcomp p) (v.vcomp (w.vcomp q)))
    (B : StackFiniteLocallyFreeModule D) :
    Nonempty (stackFiniteLocallyFree_toEtale (PB(u,PB(p,B))) ≅
      stackFiniteLocallyFree_toEtale (PB(v,PB(w,PB(q,B))))) := by
  obtain ⟨e⟩ := stackFiniteLocallyFree_pullback_pullback_iso_of_twoIso u p ((v.vcomp w).vcomp q)
    (cell ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) v w q).symm) B
  exact ⟨stackFiniteLocallyFree_toEtaleIso_of_carrierIso
    (e ≪≫ (stackFiniteLocallyFree_pullbackCompIso (v.vcomp w) q B).symm ≪≫
      (stackFiniteLocallyFree_pullbackCompIso v w (PB(q,B))).symm)⟩
end HodgeAtoms
