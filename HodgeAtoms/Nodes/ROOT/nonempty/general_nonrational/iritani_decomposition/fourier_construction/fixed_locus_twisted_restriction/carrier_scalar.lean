module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.quotient_weight
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.section_scalar

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms

universe u

open Opposite

set_option backward.isDefEq.respectTransparency false in
/-- A vertical scalar transition acts by the same scalar on every section. -/
theorem bigJFixed_carrier_scalar {A : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule A)
    {z : A.toSchPseudofunctor.CoGrothendieck} (a : z ⟶ z) (ha : a.base = 𝟙 z.base)
    (r : Γ(z.base, ⊤)) (h : bigJFixed_scalar_action L a ha r)
    (m : L.carrier.val.obj (op z)) :
    L.carrier.val.map a.op m = gammaSmul' L r m := by
  let v := (L.pullbackIso z).hom.app (op (Over.mk (𝟙 z))) m
  let w := (((Scheme.Modules.pullbackId z.base).hom.app (L.pullback z).obj).val.app (op ⊤)) v
  let s := (Scheme.Modules.unitHomEquivTop (L.pullback z).obj).symm w
  have hw : (((Scheme.Modules.pullbackId z.base).inv.app (L.pullback z).obj).val.app (op ⊤)) w = v :=
    congrArg (fun α => α.val.app (op ⊤) v)
      ((Scheme.Modules.pullbackId z.base).hom_inv_id_app (L.pullback z).obj)
  have hm : sectionOfUnitHom' L z s = m := by
    have hs : Scheme.Modules.unitHomEquivTop (L.pullback z).obj s = w :=
      Equiv.apply_symm_apply _ _
    rw [sectionOfUnitHom'_def]
    refine (congrArg ((L.pullbackIso z).inv.app (op (Over.mk (𝟙 z))))
      ((congrArg (((Scheme.Modules.pullbackId z.base).inv.app (L.pullback z).obj).val.app
        (op ⊤)) hs).trans hw)).trans ?_
    exact congrArg (fun α => α.app (op (Over.mk (𝟙 z))) m) (L.pullbackIso z).hom_inv_id
  rw [← hm]
  apply carrier_map_sectionOfUnitHom_of_trans_smul L a ha r
  rw [← bigJFixed_transition_hom L a _ ha, h, bigJFixed_transition_id]

end HodgeAtoms
