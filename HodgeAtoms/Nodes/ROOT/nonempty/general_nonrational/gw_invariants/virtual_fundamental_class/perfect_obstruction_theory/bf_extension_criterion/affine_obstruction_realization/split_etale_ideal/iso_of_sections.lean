module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.associated_sheaf_modules_public.associatedSheafFunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.etale_affine_reduction

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A quasi-coherent module on the small étale site of an affine scheme is the associated
sheaf of its sections on the identity chart. Step of `split_square_zero_etale_ideal`. -/
theorem splitEtale_iso_associatedSheaf (U : Scheme.{u}) (hU : IsAffine U)
    (hT : IsTerminal (schemeEtaleObj U (𝟙 U)))
    (K : SheafOfModules.{u + 1} (structureSheaf (schemeStack U).toSchPseudofunctor))
    (hK : K.IsQuasicoherent)
    (M : ModuleCat.{u + 1} ((structureSheaf (schemeStack U).toSchPseudofunctor).obj.obj
      (op (schemeEtaleObj U (𝟙 U)))))
    (z : M ≅ (SheafOfModules.evaluation (structureSheaf (schemeStack U).toSchPseudofunctor)
      (op (schemeEtaleObj U (𝟙 U)))).obj K) :
    Nonempty (K ≅ (associatedSheafFunctor
      (structureSheaf (schemeStack U).toSchPseudofunctor) hT).obj M) := by
  let O := structureSheaf (schemeStack U).toSchPseudofunctor
  let ev := SheafOfModules.evaluation O (op (schemeEtaleObj U (𝟙 U)))
  let adj := associatedSheafAdjunction O hT
  let A := associatedSheafFunctor O hT
  obtain ⟨f, hf⟩ := (HodgeAtoms.affineEtaleTerminal_evaluation_bijective U hU K (A.obj M) hK).2
    (z.inv ≫ adj.unit.app M)
  replace hf : ev.map f = z.inv ≫ adj.unit.app M := hf
  let g : A.obj M ⟶ K := (adj.homEquiv M K).symm z.hom
  have hg : adj.unit.app M ≫ ev.map g = z.hom :=
    (adj.homEquiv_unit M K g).symm.trans ((adj.homEquiv M K).apply_symm_apply z.hom)
  have hfg : f ≫ g = 𝟙 K := by
    refine (HodgeAtoms.affineEtaleTerminal_evaluation_bijective U hU K K hK).1 ?_
    show ev.map (f ≫ g) = ev.map (𝟙 K)
    rw [ev.map_comp, ev.map_id, hf, Category.assoc, hg, z.inv_hom_id]
  have hgf : g ≫ f = 𝟙 (A.obj M) := by
    refine (adj.homEquiv M (A.obj M)).injective ?_
    have h : adj.unit.app M ≫ ev.map (g ≫ f) = adj.unit.app M ≫ ev.map (𝟙 (A.obj M)) := by
      rw [ev.map_comp, ev.map_id, hf, ← Category.assoc, hg, z.hom_inv_id_assoc]
      exact (Category.comp_id _).symm
    exact (adj.homEquiv_unit _ _ _).trans (h.trans (adj.homEquiv_unit _ _ _).symm)
  exact ⟨⟨f, g, hfg, hgf⟩⟩

end HodgeAtoms.Stack
