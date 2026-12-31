module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleSiteHomToCoGroth
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etale_site_helpers
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section EtaleRestriction

variable {Y : StackInGroupoids.{u}}

/-- The semilinear restriction map on `ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U)` along a morphism `f : W ⟶ U` in
`Y_et`: reindex a section along `NatTrans.mapElements f.φ.hom` (`Functor.sectionsPrecomp`),
then apply the restriction maps of `M` along `etaleSiteHomToCoGroth f`, packaged as a natural
transformation, through `Functor.sectionsFunctor`. -/
def etaleGlobalSectionsRestrict (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
    {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ U) :
    ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U) →ₛₗ[globalFunctionsMap f.φ.hom]
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor M W) :=
  let τ : NatTrans.mapElements f.φ.hom ⋙ etaleSectionsFunctor M U ⋙ forget _ ⟶
      etaleSectionsFunctor M W ⋙ forget _ :=
    { app := fun j => ↾fun (x : M.val.obj (op (etaleElemToCoGroth U
          ((NatTrans.mapElements f.φ.hom).obj j)))) =>
        (M.val.presheaf.map (etaleSiteHomToCoGroth f j).op x :
          M.val.obj (op (etaleElemToCoGroth W j)))
      naturality := fun {j j'} g => by
        ext x
        have hnat : (etaleSiteHomToCoGroth f j).op ≫ (etaleElemHomToCoGroth W g).op =
            (etaleElemHomToCoGroth U ((NatTrans.mapElements f.φ.hom).map g)).op ≫
              (etaleSiteHomToCoGroth f j').op :=
          congrArg Quiver.Hom.op (etaleSiteHomToCoGroth_naturality f g)
        have h := congrArg (fun φ => M.val.presheaf.map φ x) hnat
        simp only [CategoryTheory.Functor.map_comp] at h
        exact h.symm }
  { toFun := fun s =>
      let t := (Functor.sectionsFunctor _).map τ
        (Functor.sectionsPrecomp (NatTrans.mapElements f.φ.hom)
          (⟨s.1, fun {_ _} g => s.2 g⟩ : (etaleSectionsFunctor M U ⋙ forget _).sections))
      ⟨t.val, t.property⟩
    map_add' := fun a b => by
      apply Subtype.ext
      funext j
      let k := (NatTrans.mapElements f.φ.hom).obj j
      let restrict := (M.val.map (etaleSiteHomToCoGroth f j).op).hom
      conv_rhs => rw [Submodule.coe_add, Pi.add_apply]
      change restrict ((a + b).1 k) = restrict (a.1 k) + restrict (b.1 k)
      rw [Submodule.coe_add, Pi.add_apply]
      exact restrict.map_add (a.1 k) (b.1 k)
    map_smul' := fun r s => by
      apply Subtype.ext
      funext j
      let k := (NatTrans.mapElements f.φ.hom).obj j
      let restrict := (M.val.map (etaleSiteHomToCoGroth f j).op).hom
      conv_rhs => rw [Submodule.coe_smul, Pi.smul_apply]
      change restrict ((r • s).1 k) =
        etaleGlobalEval W j (globalFunctionsMap f.φ.hom r) • restrict (s.1 k)
      rw [Submodule.coe_smul, Pi.smul_apply]
      change restrict (etaleGlobalEval U k r •
        (show M.val.obj (op (etaleElemToCoGroth U k)) from s.1 k)) = _
      refine (restrict.map_smul (etaleGlobalEval U k r) (s.1 k)).trans ?_
      have hr : (RingCat.Hom.hom
          ((TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.map
            (etaleSiteHomToCoGroth f j).op))
          (etaleGlobalEval U ((NatTrans.mapElements f.φ.hom).obj j) r) =
          etaleGlobalEval W j (globalFunctionsMap f.φ.hom r) := by
        change (Scheme.Γ.map (𝟙 j.1)).hom (r.1 ((NatTrans.mapElements f.φ.hom).obj j)) = _
        rw [CategoryTheory.Functor.map_id]
        exact (globalFunctionsMap_apply_val f.φ.hom r j).symm
      exact congrArg (fun x => x • restrict (s.1 k)) hr }

end EtaleRestriction

end HodgeAtoms.Stack
