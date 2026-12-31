module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.section_scalar
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

/-! # Laws of the action of functions on the sections of a bundle at a test -/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Z W : StackInGroupoids.{u}}

/-- Maps of bundles are linear for the functions on the test. -/
theorem carrierMap_gammaSmul' {D D' : StackFiniteLocallyFreeModule Z} (φ : D.carrier ⟶ D'.carrier)
    {x : Z.toSchPseudofunctor.CoGrothendieck} (r : Γ(x.base, ⊤)) (m : D.carrier.val.obj (op x)) :
    φ.val.app (op x) (gammaSmul' D r m) = gammaSmul' D' r (φ.val.app (op x) m) := by
  rw [gammaSmul'_def, gammaSmul'_def]
  exact (φ.val.app (op x)).hom.map_smul _ _

/-- The action of a product of functions is the composite of the actions. -/
theorem gammaSmul'_mul (D : StackFiniteLocallyFreeModule Z)
    {x : Z.toSchPseudofunctor.CoGrothendieck} (r s : Γ(x.base, ⊤)) (m : D.carrier.val.obj (op x)) :
    gammaSmul' D r (gammaSmul' D s m) = gammaSmul' D (r * s) m := by
  simp only [gammaSmul'_def]
  exact smul_smul _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The constant function one acts by the identity. -/
theorem gammaSmul'_one (D : StackFiniteLocallyFreeModule Z)
    {x : Z.toSchPseudofunctor.CoGrothendieck} (m : D.carrier.val.obj (op x)) :
    gammaSmul' D (1 : Γ(x.base, ⊤)) m = m := by
  rw [gammaSmul'_def]
  exact one_smul _ m

/-- A function with an inverse acts injectively. -/
theorem gammaSmul'_injective (D : StackFiniteLocallyFreeModule Z)
    {x : Z.toSchPseudofunctor.CoGrothendieck} {r s : Γ(x.base, ⊤)} (h : s * r = 1)
    {m n : D.carrier.val.obj (op x)} (hm : gammaSmul' D r m = gammaSmul' D r n) : m = n := by
  rw [← gammaSmul'_one D m, ← gammaSmul'_one D n, ← h, ← gammaSmul'_mul, ← gammaSmul'_mul, hm]

set_option backward.isDefEq.respectTransparency false in
/-- Functions act on the sections of a pulled back bundle as on the sections of the bundle. -/
theorem gammaSmul'_pullback (p : StackInGroupoids.Hom W Z) (D : StackFiniteLocallyFreeModule Z)
    (x : W.toSchPseudofunctor.CoGrothendieck) (r : Γ(x.base, ⊤))
    (m : D.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map p).obj x))) :
    gammaSmul' (stackFiniteLocallyFree_pullback p D) (a := x) r m =
      gammaSmul' D (a := (Pseudofunctor.CoGrothendieck.map p).obj x) r m := by
  rw [gammaSmul'_def, gammaSmul'_def]

end HodgeAtoms.Stack
