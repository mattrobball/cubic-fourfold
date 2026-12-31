module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms

/-- A direction through a projective bundle of a line agrees with the direction
defined by a second quotient if the composite module maps agree. -/
@[blueprint "projective_bundle_direction_composition"]
theorem projectiveBundleDirectionComposition {Y V Z : Scheme}
    (h : V ⟶ Y) (v : Z ⟶ V) (f : Z ⟶ Y) (hf : f = v ≫ h)
    (E : Y.Modules) (M : V.Modules) (F O : Z.Modules)
    [E.IsQuasicoherent] [M.IsQuasicoherent] [F.IsQuasicoherent] [O.IsQuasicoherent]
    [IsIso M.projectiveBundleπ] [IsIso O.projectiveBundleπ]
    (φ : (Scheme.Modules.pullback h).obj E ⟶ M)
    (ψ : (Scheme.Modules.pullback v).obj M ⟶ O)
    (α : (Scheme.Modules.pullback f).obj E ⟶ F) (q : F ⟶ O)
    [Epi φ] [Epi ψ] [Epi α] [Epi q]
    (heq : (Scheme.Modules.pullbackCongr hf).hom.app E ≫
      (Scheme.Modules.pullbackComp v h).inv.app E ≫
      (Scheme.Modules.pullback v).map φ ≫ ψ = α ≫ q) :
    v ≫ inv M.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap h E M φ =
      (inv O.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap (𝟙 Z) F O
        ((Scheme.Modules.pullbackId Z).hom.app F ≫ q)) ≫
        Scheme.Modules.projectiveBundleMap f E F α := by
  have hv : v ≫ inv M.projectiveBundleπ =
      inv O.projectiveBundleπ ≫ Scheme.Modules.projectiveBundleMap v M O ψ := by
    apply (cancel_mono M.projectiveBundleπ).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc,
      Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ, IsIso.inv_hom_id_assoc]
  rw [← Category.assoc, hv, Category.assoc, Category.assoc]
  apply congrArg (fun k => inv O.projectiveBundleπ ≫ k)
  refine (projectiveBundleMap_comp_pullback v h E M O φ ψ).trans ?_
  refine (projectiveBundleMap_congr_pullback hf _ (α ≫ q) heq).trans ?_
  refine (projectiveBundleMap_comp_pullback (𝟙 Z) f E F O α
    ((Scheme.Modules.pullbackId Z).hom.app F ≫ q) |>.trans ?_).symm
  apply projectiveBundleMap_congr_pullback (Category.id_comp f).symm
  rw [← Category.assoc ((Scheme.Modules.pullback (𝟙 Z)).map α),
    (Scheme.Modules.pullbackId Z).hom.naturality α]
  simp only [Category.assoc, Scheme.Modules.pseudofunctor_right_unitality_app_assoc,
    Scheme.Modules.pullbackCongr, eqToIso.hom, eqToHom_app, eqToHom_trans_assoc,
    eqToHom_refl, Category.id_comp]
  rfl

end HodgeAtoms
