module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_restrictOfTrans
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleGlobalSectionsRestrict
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_etale_global_sections.implementation
import StacksFrontier.AlgebraicGeometry.Spaces.SpacesEtaleGlobalSectionsFork

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Evaluate a Cartesian family at an initial element of a chart. Restriction is pullback
along the composite of the chart's fibre arrow and the arrow to the initial test. -/
theorem stackFiniteLocallyFree_etalePresheaf_initial {Z : StackInGroupoids.{u}}
    (obj : ∀ y : Z.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (tr : ∀ {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (hi : ∀ y, tr (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (obj y))
    (hc : ∀ {y'' y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      tr (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (tr g)) ≪≫ tr f) :
    let M := (stackFiniteLocallyFree_ofTrans (Z := Z) obj tr hi hc).carrier
    let P := stackFiniteLocallyFree_etalePresheaf M
    ∃ ev : ∀ (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor)
        (j : U.V.obj.Elements), IsInitial j →
        (P.obj (op U) ≃+ Γ((obj (etaleElemToCoGroth U j)).obj, ⊤)),
      (∀ U j i (ρ : (structurePresheaf Z.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat.{u + 1}).obj (op U)) (s : P.obj (op U)),
        ev U j i (ρ • s) =
          (show Γ((etaleElemToCoGroth U j).base, ⊤) from etaleGlobalEval U j ρ) • ev U j i s) ∧
      (∀ {W U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor} (f : W ⟶ U)
        (k : W.V.obj.Elements) (l : IsInitial k) (j : U.V.obj.Elements) (i : IsInitial j)
        (s : P.obj (op U)),
        let y := etaleElemToCoGroth U j
        let a := etaleSiteHomToCoGroth f k ≫
          etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k))
        ev W k l (P.map f.op s) =
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj a.base (obj y)).symm ≫
            (tr a).hom.hom).app ⊤ (a.base.pullbackSections (obj y).obj ⊤ (ev U j i s))) := by
  intro M P
  let ev (U : AlgebraicSpaceEtaleObject Z.toSchPseudofunctor) (j : U.V.obj.Elements)
      (i : IsInitial j) : P.obj (op U) ≃+ Γ((obj (etaleElemToCoGroth U j)).obj, ⊤) :=
    AddEquiv.mk' (Stacks.CategoryTheory.Functor.sectionsEquivObjOfIsInitial
      (etaleSectionsFunctor M U ⋙ CategoryTheory.forget _) i) (fun _ _ => rfl)
  refine ⟨ev, fun _ _ _ _ _ => rfl, ?_⟩
  intro W U f k l j i s y a
  let t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M U) := s
  let g := i.to ((NatTrans.mapElements f.φ.hom).obj k)
  let b := etaleElemHomToCoGroth U g
  let c := etaleSiteHomToCoGroth f k
  have hg : M.val.presheaf.map b.op (t.val j) =
      t.val ((NatTrans.mapElements f.φ.hom).obj k) := t.property g
  exact (congrArg (fun v => M.val.presheaf.map c.op v) hg.symm).trans
    (M.val.presheaf.map_comp_apply b.op c.op (t.val j)).symm

end HodgeAtoms.Stack
