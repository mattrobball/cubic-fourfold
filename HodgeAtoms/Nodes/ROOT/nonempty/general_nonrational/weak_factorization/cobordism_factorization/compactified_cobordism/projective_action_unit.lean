module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action_general
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.induced_projective_bundle_action.induced_projective_bundle_action_spec
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_of_pullback_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_congr_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_map_comp_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit.projective_bundle_section_of_base_change
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic

/-!
Unit law for the projective-bundle action induced by a coherent linearization.
The action map is `inducedProjectiveBundleActionGeneral`. Its comparison is the
canonical affine-chart formula inside that definition. The unit section is the
native left unitor inverse followed by the monoid unit, the same section used
for the unit field of a coherent linearization.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Let a group scheme `G` over a base scheme `S` act on an `S`-scheme `X`.
Let `E` be a coherent module on `X` with coherent linearization `L`. Assume the
unit composite of `L` is the identity on `E`. That composite is the native left unitor inverse,
the monoid unit, and the unit pullback of `L.hom`, reassociated by the native
pullback coherences, exactly the unit field of a coherent linearization.
Then the lift of the unit section to `P_X(E)` into the action pullback,
followed by the induced projective-bundle action, is the identity of `P_X(E)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_action_unit"]
theorem projectiveActionUnit
    {S : Scheme} {G : Over S} [GrpObj G]
    {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (hE : SheafOfModules.IsCoherent E)
    (L : @CoherentLinearizationGeneral S G inferInstance X p inferInstance E) :
    let a := (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p))
    let q := (Over.forget S).map (snd G (Over.mk p))
    let u := (Over.forget S).map ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ (Over.mk p)))
    let hua : u ≫ a = 𝟙 X := by
      change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
        ModObj.smul (M := G) (X := Over.mk p)).left) = 𝟙 X
      rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
      rfl
    let huq : u ≫ q = 𝟙 X := by
      change ((((λ_ (Over.mk p)).inv ≫ (η[G] ▷ Over.mk p)) ≫
        snd G (Over.mk p)).left) = 𝟙 X
      rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
      rfl
    ((Scheme.Modules.pullbackId X).inv.app E ≫
        (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
        (Scheme.Modules.pullbackComp u a).inv.app E ≫
        (Scheme.Modules.pullback u).map L.pullbackIso.hom ≫
        (Scheme.Modules.pullbackComp u q).hom.app E ≫
        (Scheme.Modules.pullbackCongr huq).hom.app E ≫
        (Scheme.Modules.pullbackId X).hom.app E = 𝟙 E) →
      letI : E.IsQuasicoherent :=
        (by
      letI : SheafOfModules.IsCoherent E := hE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)
      let P := E.projectiveBundle
      let π := E.projectiveBundleπ
      pullback.lift (𝟙 P) (π ≫ u)
          (by rw [Category.id_comp, Category.assoc, huq, Category.comp_id]) ≫
        inducedProjectiveBundleActionGeneral p E L = 𝟙 P := by
  extract_lets a q u hua huq
  intro hUnit
  let ℓ := L.pullbackIso
  change ((Scheme.Modules.pullbackId X).inv.app E ≫
    (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫
    (Scheme.Modules.pullbackComp u a).inv.app E ≫
    (Scheme.Modules.pullback u).map ℓ.hom ≫
    (Scheme.Modules.pullbackComp u q).hom.app E ≫
    (Scheme.Modules.pullbackCongr huq).hom.app E ≫
    (Scheme.Modules.pullbackId X).hom.app E = 𝟙 E) at hUnit
  expose_names
  have : E.IsQuasicoherent := (by
      letI : SheafOfModules.IsCoherent E := hE
      exact SheafOfModules.IsCoherent.isQuasicoherent E)
  obtain ⟨hqE, e, heSnd, heChart, hAction, _hOver, _hLChart⟩ :=
    inducedProjectiveBundleActionSpec p E hE L
  rw [hAction]
  have hπ : π = E.projectiveBundleπ := rfl
  simp only [hπ]
  let qE : ((Over.forget S).obj (G ⊗ Over.mk p)).Modules :=
    (Scheme.Modules.pullback q).obj E
  let ψ : (Scheme.Modules.pullback u).obj qE ⟶ E :=
    (Scheme.Modules.pullbackComp u q).hom.app E ≫
      (Scheme.Modules.pullbackCongr huq).hom.app E ≫
      (Scheme.Modules.pullbackId X).hom.app E
  have : Epi ψ := by
    have : IsIso ((Scheme.Modules.pullbackComp u q).hom.app E) := inferInstance
    have : IsIso ((Scheme.Modules.pullbackCongr huq).hom.app E) := inferInstance
    have : IsIso ((Scheme.Modules.pullbackId X).hom.app E) := inferInstance
    dsimp [ψ]
    infer_instance
  have hSec :=
    projectiveBundle_section_of_baseChange q u huq E hqE e heSnd heChart inferInstance
  have hsame : pullback.lift (𝟙 P) (E.projectiveBundleπ ≫ u)
      (by rw [Category.id_comp, Category.assoc, huq, Category.comp_id]) =
    pullback.lift (𝟙 E.projectiveBundle) (E.projectiveBundleπ ≫ u)
      (by rw [Category.id_comp, Category.assoc, huq, Category.comp_id]) := rfl
  let tail : (Scheme.Modules.pullback (u ≫ a)).obj E ⟶ E :=
    (Scheme.Modules.pullbackComp u a).inv.app E ≫
      (Scheme.Modules.pullback u).map ℓ.hom ≫ ψ
  have htail : (Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫ tail =
      (Scheme.Modules.pullbackId X).hom.app E := by
    apply (cancel_epi ((Scheme.Modules.pullbackId X).inv.app E)).1
    set_option backward.isDefEq.respectTransparency false in
    simpa [tail, ψ, Category.assoc, (Scheme.Modules.pullbackId X).inv_hom_id_app E] using hUnit
  have : Epi ℓ.hom := inferInstance
  have : IsIso ((Scheme.Modules.pullbackCongr hua.symm).hom.app E ≫ tail) := by
    rw [htail]
    infer_instance
  have : IsIso tail :=
    IsIso.of_isIso_comp_left ((Scheme.Modules.pullbackCongr hua.symm).hom.app E) tail
  have : Epi tail := inferInstance
  rw [hsame]
  calc
      pullback.lift (𝟙 E.projectiveBundle) (E.projectiveBundleπ ≫ u)
          (by rw [Category.id_comp, Category.assoc, huq, Category.comp_id]) ≫
        e.inv ≫ Scheme.Modules.projectiveBundleMap a E qE ℓ.hom
        = (pullback.lift (𝟙 E.projectiveBundle) (E.projectiveBundleπ ≫ u)
            (by rw [Category.id_comp, Category.assoc, huq, Category.comp_id]) ≫ e.inv) ≫
          Scheme.Modules.projectiveBundleMap a E qE ℓ.hom :=
          (Category.assoc _ _ _).symm
    _ = Scheme.Modules.projectiveBundleMap u qE E ψ ≫
          Scheme.Modules.projectiveBundleMap a E qE ℓ.hom :=
          congrArg (fun z => z ≫ Scheme.Modules.projectiveBundleMap a E qE ℓ.hom) hSec
    _ = Scheme.Modules.projectiveBundleMap (u ≫ a) E E tail := by
          set_option backward.isDefEq.respectTransparency false in
          simpa [tail] using projectiveBundleMap_comp_pullback u a E qE E ℓ.hom ψ
    _ = Scheme.Modules.projectiveBundleMap (𝟙 X) E E
          ((Scheme.Modules.pullbackId X).hom.app E) :=
          projectiveBundleMap_congr_pullback hua.symm tail
            ((Scheme.Modules.pullbackId X).hom.app E) htail
    _ = 𝟙 _ := (projectiveBundleMap_of_pullbackId E).2

end HodgeAtoms
