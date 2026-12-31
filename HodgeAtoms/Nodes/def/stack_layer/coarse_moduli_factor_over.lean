module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {X : StackOver S} (hX : IsSeparatedDMFiniteType X)
  {M A : Over (AlgSpace.ofScheme.obj S)}
  (π : StackOver.Hom X (StackOver.ofAlgSpace M))
  (hπ : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left π.left)
  (f : StackOver.Hom X (StackOver.ofAlgSpace A))

include hπ

/-- The coarse factorization is over the base by uniqueness of the coarse
factor of the structure map. -/
theorem coarseModuliFactorOver_existsUnique :
    ∃! g : M ⟶ A, Nonempty (Pseudofunctor.StrongTrans.Modification
      (π.left.vcomp (ofPresheafHom g.left.hom)) f.left) := by
  obtain ⟨fbar, hfmod, hfuniq⟩ := hπ.1 A.left f.left
  have hS := hπ.1 (AlgSpace.ofScheme.obj S) X.toBase
  have hMmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π.left.vcomp (ofPresheafHom M.hom.hom)) X.toBase) := by
    have hπcomm : π.left.vcomp (ofPresheafHom M.hom.hom) = X.toBase :=
      π.w
    rw [← hπcomm]
    exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
  have hcompmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π.left.vcomp (ofPresheafHom (fbar ≫ A.hom).hom)) X.toBase) := by
    obtain ⟨modf⟩ := hfmod
    have hfcomm : f.left.vcomp (ofPresheafHom A.hom.hom) = X.toBase := f.w
    rw [← hfcomm]
    have hhom : (fbar ≫ A.hom).hom = fbar.hom ≫ A.hom.hom := rfl
    rw [hhom]
    exact ⟨(Pseudofunctor.StrongTrans.whiskerLeft π.left
        (Pseudofunctor.ofPresheafMapComp fbar.hom A.hom.hom).hom).as.vcomp
      ((Pseudofunctor.StrongTrans.associator π.left (ofPresheafHom fbar.hom)
        (ofPresheafHom A.hom.hom)).inv.as.vcomp
        (Pseudofunctor.StrongTrans.whiskerRight ⟨modf⟩ (ofPresheafHom A.hom.hom)).as)⟩
  have hEq : fbar ≫ A.hom = M.hom := hS.unique hcompmod hMmod
  refine ⟨Over.homMk fbar hEq, ?_, ?_⟩
  · exact hfmod
  · intro g hg
    have hgleft : g.left = fbar := hfuniq g.left hg
    cases g with
    | mk gl gw =>
      subst hgleft
      rfl

/-- The coarse factor of a map over the base into an algebraic space, together
with its comparison to the original map. -/
@[blueprint "coarse_moduli_factor_over"]
def coarseModuliFactorOver :
    {g : M ⟶ A // Nonempty (Pseudofunctor.StrongTrans.Modification
      (π.left.vcomp (ofPresheafHom g.left.hom)) f.left)} :=
  let h := (coarseModuliFactorOver_existsUnique hX π hπ f).exists
  ⟨h.choose, h.choose_spec⟩

end HodgeAtoms.Stack
