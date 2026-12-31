module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Along `a`, the descended map `hN` followed by `r` agrees with `c`: whisker the
identification of `a` followed by `hN` with `psi` by `r`, use `q ≫ r = eU.hom ≫ pP` at the
presheaf level, and reverse the identification of `a` followed by `c` with the map induced
by `pP`. -/
@[blueprint "glue_iso_descended_comp_r_mod"]
theorem descendedComp_mod_along {W : StackInGroupoids.{u}} {P N M U : Scheme.{u}}
    {a : StackInGroupoids.Hom (schemeStack P) W}
    {c : StackInGroupoids.Hom W (schemeStack M)} {pP : P ⟶ M}
    {hN : StackInGroupoids.Hom W (schemeStack N)}
    {ψN : StackInGroupoids.Hom (schemeStack P) (schemeStack N)}
    (ηN : Pseudofunctor.StrongTrans.Modification (a.vcomp hN) ψN)
    {eU : U ≅ P} {q : U ⟶ N} {r : N ⟶ M}
    (hqr : q ≫ r = eU.hom ≫ pP)
    (hmodp : Nonempty (Pseudofunctor.StrongTrans.Modification (a.vcomp c)
      (ofPresheafHom (yoneda.map pP))))
    (hψ : ψN = ofPresheafHom (yoneda.map (eU.inv ≫ q))) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp (hN.vcomp (ofPresheafHom (yoneda.map r)))) (a.vcomp c)) := by
  have step0' : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((a.vcomp hN).vcomp (ofPresheafHom (yoneda.map r)))
      (a.vcomp (hN.vcomp (ofPresheafHom (yoneda.map r))))) :=
    ⟨(Pseudofunctor.StrongTrans.associator a hN
      (ofPresheafHom (yoneda.map r))).hom.as⟩
  have step0 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.vcomp (hN.vcomp (ofPresheafHom (yoneda.map r))))
      ((a.vcomp hN).vcomp (ofPresheafHom (yoneda.map r)))) :=
    nonempty_modification_symm_stack (G := schemeStack M) step0'
  have step1 : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((a.vcomp hN).vcomp (ofPresheafHom (yoneda.map r)))
      (ψN.vcomp (ofPresheafHom (yoneda.map r)))) :=
    ⟨(Pseudofunctor.StrongTrans.whiskerRight ⟨ηN⟩ _).as⟩
  have hpres : yoneda.map (eU.inv ≫ q) ≫ yoneda.map r = yoneda.map pP := by
    rw [← yoneda.map_comp, Category.assoc, hqr, ← Category.assoc,
      Iso.inv_hom_id, Category.id_comp]
  have step2 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (ψN.vcomp (ofPresheafHom (yoneda.map r)))
      (ofPresheafHom (yoneda.map pP))) := by
    rw [hψ]
    exact nonempty_modification_trans
      ⟨(Pseudofunctor.ofPresheafMapComp (yoneda.map (eU.inv ≫ q))
        (yoneda.map r)).inv.as⟩
      (nonempty_modification_of_eq (congrArg ofPresheafHom hpres))
  have step3 : Nonempty (Pseudofunctor.StrongTrans.Modification
      (ofPresheafHom (yoneda.map pP)) (a.vcomp c)) :=
    nonempty_modification_symm_stack (G := schemeStack M) hmodp
  exact nonempty_modification_trans step0
    (nonempty_modification_trans step1
      (nonempty_modification_trans step2 step3))

end HodgeAtoms.Stack
