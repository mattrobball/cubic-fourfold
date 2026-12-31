module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.scheme_section_cotangent_pullback
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base.api

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry HodgeAtoms.Nodes.Concepts
open Scheme.Modules

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Compatible line identifications transport a marked differential to the
marked differential of the pulled-back function, on the common inverse image. -/
theorem markedCotangentTransition_d
    {S U M S' U' M' : Scheme.{u}}
    (π : U ⟶ M) (σ : S ⟶ U) (π' : U' ⟶ M') (σ' : S' ⟶ U')
    (f : S' ⟶ S) (φ : U' ⟶ U) (g : M' ⟶ M)
    (hπ : φ ≫ π = π' ≫ g) (hσ : σ' ≫ φ = f ≫ σ)
    {L : S.Modules} {L' : S'.Modules}
    (α : L ≅ gwMarkedSectionCotangentLine π σ)
    (α' : L' ≅ gwMarkedSectionCotangentLine π' σ')
    (u : (Scheme.Modules.pullback f).obj L ⟶ L')
    (hu : u ≫ α'.hom = (Scheme.Modules.pullback f).map α.hom ≫
      schemeSectionCotangentPullback π σ π' σ' f φ g hπ hσ)
    (V : U.Opens) (x : Γ(U, V)) (h : f ⁻¹ᵁ (σ ⁻¹ᵁ V) ≤ σ' ⁻¹ᵁ (φ ⁻¹ᵁ V)) :
    let Ω := (HodgeAtoms.schemeDifferentialPair π).1
    let Ω' := (HodgeAtoms.schemeDifferentialPair π').1
    u.app _ (f.pullbackSections L (σ ⁻¹ᵁ V)
      ((eqToHom (gwMarkedSectionCotangentLine_eq π σ).symm ≫ α.inv).app _
        (σ.pullbackSections Ω V ((HodgeAtoms.schemeDifferentialPair π).2.d x)))) =
      (eqToHom (gwMarkedSectionCotangentLine_eq π' σ').symm ≫ α'.inv).app _
        (σ'.pullbackSectionsLE Ω' (φ ⁻¹ᵁ V) _ h
          ((HodgeAtoms.schemeDifferentialPair π').2.d (φ.app V x))) := by
  intro Ω Ω'
  obtain ⟨δ, hδ, hd⟩ := schemeSectionCotangentPullback_factor_d π σ π' σ' f φ g hπ hσ
  let l := eqToHom (gwMarkedSectionCotangentLine_eq π σ).symm ≫ α.inv
  let l' := eqToHom (gwMarkedSectionCotangentLine_eq π' σ').symm ≫ α'.inv
  let c := (pullbackCompIsoOfCommSq (CommSq.mk hσ.symm)).hom.app Ω
  have H : (Scheme.Modules.pullback f).map l ≫ u =
      c ≫ (Scheme.Modules.pullback σ').map δ ≫ l' := by
    apply (cancel_mono α'.hom).mp
    rw [Category.assoc, hu, hδ]
    dsimp only [l, l', c, Ω]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← Functor.map_comp_assoc,
      Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
  have hc := pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE (CommSq.mk hσ.symm) Ω V
    (σ ⁻¹ᵁ V) le_rfl (φ ⁻¹ᵁ V) le_rfl (f ⁻¹ᵁ (σ ⁻¹ᵁ V)) le_rfl h
    ((HodgeAtoms.schemeDifferentialPair π).2.d x)
  simp only [Scheme.Hom.pullbackSectionsLE_self] at hc
  rw [← Scheme.Hom.pullbackSections_naturality]
  have HH := congrArg (fun m => m.app (f ⁻¹ᵁ (σ ⁻¹ᵁ V))
    (f.pullbackSections ((Scheme.Modules.pullback σ).obj Ω) (σ ⁻¹ᵁ V) (σ.pullbackSections Ω V
      ((HodgeAtoms.schemeDifferentialPair π).2.d x)))) H
  simp only [Hom.comp_app, ConcreteCategory.comp_apply] at HH
  erw [show c.app _ _ = _ from hc, Scheme.Hom.pullbackSectionsLE_naturality, hd] at HH
  exact HH

end HodgeAtoms.Stack
