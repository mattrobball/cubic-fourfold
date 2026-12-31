module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract.api
import Mathlib.Tactic.Abel
public section
open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack


/-- The same retract separates the fixed part of an automorphism
and its inverse. The sign change on its complement is an involution. -/
theorem bigJFixed_node_invert {C : Type*} [Category* C] [Preadditive C]
    {Y X : C} (e : X ≅ X) (P : Retract Y X)
    (h : e.inv ≫ P.r = P.r) (k : P.i ≫ e.inv = P.i)
    (u : IsIso (e.inv - 𝟙 X + P.r ≫ P.i)) :
    bigJFixed_spectral_retract (e.hom - 𝟙 X) P := by
  have hr : e.hom ≫ P.r = P.r := by
    simpa only [Iso.hom_inv_id_assoc] using (congrArg (e.hom ≫ ·) h).symm
  have hi : P.i ≫ e.hom = P.i := by
    simpa only [Category.assoc,Iso.inv_hom_id,Category.comp_id] using (congrArg (· ≫ e.hom) k).symm
  refine (bigJFixed_spectral_retract_iff ..).mpr
    ⟨by rw [Preadditive.comp_sub,hi,Category.comp_id,sub_self],
     by rw [Preadditive.sub_comp,hr,Category.id_comp,sub_self],?_⟩
  let A := P.r ≫ P.i
  let v := A + A - 𝟙 X
  have ha : A ≫ A = A := by unfold A; rw [Category.assoc,P.retract_assoc]
  have hv : v ≫ v = 𝟙 X := by
    unfold v
    simp only [Preadditive.sub_comp,Preadditive.comp_sub,Preadditive.add_comp,
      Preadditive.comp_add,ha,Category.id_comp,Category.comp_id]
    abel
  have iv : IsIso v := ⟨v,hv,hv⟩
  have eq : (e.inv - 𝟙 X + A) ≫ e.hom ≫ v = e.hom - 𝟙 X + A := by
    have ah : A ≫ e.hom = A := by unfold A; rw [Category.assoc,hi]
    have ea : e.hom ≫ A = A := by unfold A; rw [← Category.assoc,hr]
    rw [← Category.assoc,Preadditive.add_comp,Preadditive.sub_comp,
      Iso.inv_hom_id,Category.id_comp,ah]
    unfold v
    simp only [Preadditive.sub_comp,Preadditive.comp_sub,Preadditive.add_comp,
      Preadditive.comp_add,ha,ea,Category.id_comp,Category.comp_id]
    abel
  rw [← eq]
  infer_instance
end HodgeAtoms.Stack
