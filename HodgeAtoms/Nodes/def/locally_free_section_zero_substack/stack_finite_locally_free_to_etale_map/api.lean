module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism of carriers maps the realization of a compatible family to the
realization of its componentwise image. -/
theorem stackFiniteLocallyFree_toEtaleMap_section {Y : StackInGroupoids.{u}}
    {M N : StackFiniteLocallyFreeModule Y} (δ : M.carrier ⟶ N.carrier)
    (W : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier W.unop))
    (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier W.unop))
    (h : ∀ j, δ.val.app (op (etaleElemToCoGroth W.unop j)) (s.1 j) = t.1 j) :
    (stackFiniteLocallyFree_toEtaleMap δ).val.app W
      (stackFiniteLocallyFree_toEtaleSection M W s) =
        stackFiniteLocallyFree_toEtaleSection N W t := by
  let R := structureSheaf Y.toSchPseudofunctor
  let φ := toSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)
  let A := PresheafOfModules.pullbackPushforwardAdjunction.{u + 1} (F := 𝟭 _) φ
  let B := PresheafOfModules.sheafificationAdjunction.{u + 1} (𝟙 R.obj)
  let d := stackFiniteLocallyFree_toEtalePresheafMap (M₀ := M) (M₁ := N) δ
  have ht : d.app W s = t := Subtype.ext (funext h)
  have hn := congrArg (fun k => k.app W s) ((A.comp B).unit.naturality d)
  exact hn.symm.trans (congrArg (stackFiniteLocallyFree_toEtaleSection N W) ht)

end HodgeAtoms.Stack
