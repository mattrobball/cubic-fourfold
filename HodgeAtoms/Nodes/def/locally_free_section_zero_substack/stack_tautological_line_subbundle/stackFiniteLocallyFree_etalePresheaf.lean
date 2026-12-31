module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleGlobalSectionsRestrict
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etale_site_helpers
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section EtaleRestriction

variable {Y : StackInGroupoids.{u}}

/-- The presheaf of modules over `structurePresheaf Y` obtained by restricting a module sheaf
`M` on the big fppf site of `Y` to `Y_et`: an étale object `U` goes to the compatible sections
of `M` over `U`, a module over the global functions of `U`. -/
def stackFiniteLocallyFree_etalePresheaf (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid))) :
    PresheafOfModules.{u + 1}
      (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat) where
  obj U := ModuleCat.of (RingCat.of (globalFunctions U.unop.V.obj))
    (ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U.unop))
  map {U W} f :=
    ModuleCat.semilinearMapAddEquiv _ _ _ (etaleGlobalSectionsRestrict M f.unop)
  map_id U := by
    apply ModuleCat.hom_ext
    ext s
    apply Subtype.ext
    funext j
    show M.val.presheaf.map (etaleSiteHomToCoGroth (𝟙 U.unop) j).op (s.1 j) = s.1 j
    rw [etaleSiteHomToCoGroth_id]
    change M.val.presheaf.map (𝟙 (op (etaleElemToCoGroth U.unop j))) (s.1 j) = s.1 j
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp {U V W} f g := by
    apply ModuleCat.hom_ext
    ext s
    apply Subtype.ext
    funext j
    show M.val.presheaf.map (etaleSiteHomToCoGroth (g.unop ≫ f.unop) j).op
        (s.1 ((NatTrans.mapElements (g.unop ≫ f.unop).φ.hom).obj j)) =
      M.val.presheaf.map (etaleSiteHomToCoGroth g.unop j).op
        (M.val.presheaf.map
          (etaleSiteHomToCoGroth f.unop ((NatTrans.mapElements g.unop.φ.hom).obj j)).op
          (s.1 ((NatTrans.mapElements f.unop.φ.hom).obj
            ((NatTrans.mapElements g.unop.φ.hom).obj j))))
    rw [etaleSiteHomToCoGroth_comp]
    change M.val.presheaf.map
      ((etaleSiteHomToCoGroth f.unop ((NatTrans.mapElements g.unop.φ.hom).obj j)).op ≫
        (etaleSiteHomToCoGroth g.unop j).op) _ = _
    rw [CategoryTheory.Functor.map_comp]
    rfl

end EtaleRestriction

end HodgeAtoms.Stack
