module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle

/-!
The value of the tautological inclusion on sections.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On global sections at a test point, the tautological inclusion is `tautologicalInclAtPoint` followed by the identity-pullback comparison and the comparison of the module at the point. -/
theorem stackTautologicalInclusion_val_app_apply {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (z : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) (s : (tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z).obj.val.obj (op ⊤)) :
    (stackTautologicalInclusion Y hY F hF).val.app (op z) s =
      (F.pullbackIso (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z)).inv.app (op (Over.mk (𝟙 _)))
        (((Scheme.Modules.pullbackId z.base).inv.app (F.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F) (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) z)).obj).val.app (op ⊤)
          ((tautologicalInclAtPoint Y hY F hF z).val.app (op ⊤) s)) := by rfl

end HodgeAtoms.Stack
