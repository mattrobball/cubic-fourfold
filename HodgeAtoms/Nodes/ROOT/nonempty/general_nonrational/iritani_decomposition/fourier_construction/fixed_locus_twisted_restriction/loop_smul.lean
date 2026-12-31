module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.carrier_scalar
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.resolved_pot_localization.section_smul_laws
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.pullback_trans
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms
universe u

/-- A scalar on sections is preserved by conjugating a loop and pulling
the function along the comparison. -/
theorem bigJFixed_loop_smul {A : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule A)
    {x y : A.toSchPseudofunctor.CoGrothendieck} (e : x ≅ y)
    (a : x ⟶ x) (b : y ⟶ y) (h : a ≫ e.hom = e.hom ≫ b)
    (r : Γ(y.base, ⊤)) (s : Γ(x.base, ⊤)) (hr : e.hom.base.appTop.hom r = s)
    (hb : ∀ v, L.carrier.val.map b.op v = gammaSmul' L r v) :
    ∀ v, L.carrier.val.map a.op v = gammaSmul' L s v := by
  intro v
  let t := L.carrier.val.map e.inv.op v
  have ht : L.carrier.val.map e.hom.op t = v := by
    unfold t
    rw [← L.carrier.val.map_comp_apply,← op_comp,e.hom_inv_id,op_id,L.carrier.val.map_id]
    rfl
  refine (congrArg (fun w => L.carrier.val.map a.op w) ht.symm).trans ?_
  refine (L.carrier.val.map_comp_apply e.hom.op a.op t).symm.trans ?_
  rw [← op_comp,h,op_comp]
  exact (L.carrier.val.map_comp_apply b.op e.hom.op t).trans
    ((congrArg (fun z => L.carrier.val.map e.hom.op z) (hb t)).trans
    ((carrier_map_gammaSmul_id L e.hom r s hr t).trans (congrArg (gammaSmul' L s) ht)))

/-- A bundle identified with a pullback detects the scalar on the image loop. -/
theorem bigJFixed_bundle_smul {A B : StackInGroupoids.{u}} (p : StackInGroupoids.Hom A B)
    (L : StackFiniteLocallyFreeModule A) (N : StackFiniteLocallyFreeModule B)
    (e : L.carrier ≅ (stackFiniteLocallyFree_pullback p N).carrier)
    {z : A.toSchPseudofunctor.CoGrothendieck} (a : z ⟶ z) (r : Γ(z.base, ⊤))
    (h : ∀ t, L.carrier.val.map a.op t = gammaSmul' L r t) :
    ∀ t, N.carrier.val.map ((Pseudofunctor.CoGrothendieck.map p).map a).op t = gammaSmul' N r t := by
  let P := stackFiniteLocallyFree_pullback p N
  have hp : ∀ t, P.carrier.val.map a.op t = gammaSmul' P r t := by
    intro t
    let i := (SheafOfModules.evaluation _ (op z)).mapIso e
    apply (ConcreteCategory.bijective_of_isIso i.inv).1
    exact (PresheafOfModules.naturality_apply e.inv.val a.op t).trans
      ((h _).trans (carrierMap_gammaSmul' (D := P) (D' := L) e.inv r t).symm)
  intro t
  exact (hp t).trans (gammaSmul'_pullback p N z r t)
end HodgeAtoms
