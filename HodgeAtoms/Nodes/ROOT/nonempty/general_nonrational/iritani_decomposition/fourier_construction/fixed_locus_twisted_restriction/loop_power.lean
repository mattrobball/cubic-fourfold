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
local notation "M" => Pseudofunctor.CoGrothendieck.map

set_option backward.isDefEq.respectTransparency false

/-- A scalar action on sections iterates by taking powers of the scalar. -/
theorem bigJFixed_scalar_power {A : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule A)
    {z : A.toSchPseudofunctor.CoGrothendieck} (a : z ⟶ z) (r : Γ(z.base, ⊤))
    (h : ∀ s, L.carrier.val.map a.op s = gammaSmul' L r s) (m : ℕ)
    (s : L.carrier.val.obj (op z)) :
    (fun t => L.carrier.val.map a.op t)^[m] s = gammaSmul' L (r ^ m) s := by
  induction m with
  | zero => rw [pow_zero,gammaSmul'_one]; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply',ih,pow_succ']
    exact (h _).trans (gammaSmul'_mul L _ _ _)

/-- A power fixing all sections also fixes them after conjugation in the big site. -/
theorem bigJFixed_loop_power {A : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule A)
    {x y : A.toSchPseudofunctor.CoGrothendieck} (e : x ≅ y)
    (a : x ⟶ x) (b : y ⟶ y) (h : a ≫ e.hom = e.hom ≫ b) (m : ℕ)
    (hb : ∀ s, (fun t => L.carrier.val.map b.op t)^[m] s = s) :
    ∀ s, (fun t => L.carrier.val.map a.op t)^[m] s = s := by
  have hh : Function.Semiconj (fun t => L.carrier.val.map e.hom.op t)
      (fun t => L.carrier.val.map b.op t) (fun t => L.carrier.val.map a.op t) := by
    intro s
    exact (L.carrier.val.map_comp_apply b.op e.hom.op s).symm.trans (by
      rw [← op_comp,← h,op_comp,L.carrier.val.map_comp_apply])
  intro s
  let t := L.carrier.val.map e.inv.op s
  have ht : L.carrier.val.map e.hom.op t = s := by
    unfold t
    rw [← L.carrier.val.map_comp_apply,← op_comp,e.hom_inv_id,op_id,L.carrier.val.map_id]
    rfl
  exact (congrArg ((fun t => L.carrier.val.map a.op t)^[m]) ht.symm).trans
    (((hh.iterate_right m t).symm).trans ((congrArg (fun t => L.carrier.val.map e.hom.op t)
      (hb t)).trans ht))

/-- A power fixing the sections at the image point fixes the sections of any
bundle identified with the pullback. -/
theorem bigJFixed_pull_power {A B : StackInGroupoids.{u}} (p : StackInGroupoids.Hom A B)
    (L : StackFiniteLocallyFreeModule A) (N : StackFiniteLocallyFreeModule B)
    (e : L.carrier ≅ (stackFiniteLocallyFree_pullback p N).carrier)
    {z : A.toSchPseudofunctor.CoGrothendieck} (a : z ⟶ z) (m : ℕ)
    (h : ∀ s, (fun t => N.carrier.val.map ((M p).map a).op t)^[m] s = s) :
    ∀ s, (fun t => L.carrier.val.map a.op t)^[m] s = s := by
  let P := stackFiniteLocallyFree_pullback p N
  have hp : ∀ s, (fun t => P.carrier.val.map a.op t)^[m] s = s := by
    unfold P
    rw [stackFiniteLocallyFree_pullback_carrier_val]
    exact h
  have hh : Function.Semiconj (fun t => e.hom.val.app (op z) t)
      (fun t => L.carrier.val.map a.op t) (fun t => P.carrier.val.map a.op t) :=
    fun t => PresheafOfModules.naturality_apply e.hom.val a.op t
  let i := (SheafOfModules.evaluation _ (op z)).mapIso e
  intro s
  apply (ConcreteCategory.bijective_of_isIso i.hom).1
  exact (hh.iterate_right m s).trans (hp _)
end HodgeAtoms
