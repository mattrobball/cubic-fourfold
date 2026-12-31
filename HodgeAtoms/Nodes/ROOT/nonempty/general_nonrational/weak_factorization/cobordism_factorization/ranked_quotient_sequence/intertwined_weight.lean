module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api

public section

open AlgebraicGeometry CategoryTheory
open Scheme.Modules

namespace HodgeAtoms

/-- A character equation passes along an equivariant map of sheaves: if `s : π^*E ⟶ L` intertwines
the linearization `lin` of `L` with the pullback of the linearization `ψ` of `E`, then the image
under `s` of the pullback of a section of `E` with a character has the pulled back character. -/
@[blueprint "HodgeAtoms.sectionCharacterEquation_intertwine"]
theorem sectionCharacterEquation_intertwine {P₁ P₂ X Y : Scheme} (a q : P₁ ⟶ X)
    (a₂ q₂ : P₂ ⟶ Y) (π : X ⟶ Y) (G : P₁ ⟶ P₂) (hjA : a ≫ π = G ≫ a₂) (hjQ : G ≫ q₂ = q ≫ π)
    (E : Y.Modules) (L : X.Modules) (ψ : (pullback a₂).obj E ⟶ (pullback q₂).obj E)
    (lin : (pullback a).obj L ⟶ (pullback q).obj L) (s : (pullback π).obj E ⟶ L)
    (hs : (pullback a).map s ≫ lin =
      ((pullbackComp a π).hom.app E ≫ (pullbackCongr hjA).hom.app E ≫
        (pullbackComp G a₂).inv.app E ≫ (pullback G).map ψ ≫ (pullbackComp G q₂).hom.app E ≫
        (pullbackCongr hjQ).hom.app E ≫ (pullbackComp q π).inv.app E) ≫ (pullback q).map s)
    (W : Y.Opens) (c : Γ(P₂, q₂ ⁻¹ᵁ W)) (v : Γ(E, W))
    (h : sectionCharacterEquation a₂ q₂ E ((pullback q₂).obj E) ψ (𝟙 _) W c v)
    (hle : q ⁻¹ᵁ (π ⁻¹ᵁ W) ≤ G ⁻¹ᵁ (q₂ ⁻¹ᵁ W)) :
    sectionCharacterEquation a q L ((pullback q).obj L) lin (𝟙 _) (π ⁻¹ᵁ W)
      (G.appLE (q₂ ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hle c)
      (s.app (π ⁻¹ᵁ W) (π.pullbackSections E W v)) := by
  obtain ⟨hle₂, h⟩ := (sectionCharacterEquation_iff ..).1 h
  rw [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] at h
  have hle₁ : q ⁻¹ᵁ (π ⁻¹ᵁ W) ≤ a ⁻¹ᵁ (π ⁻¹ᵁ W) := by
    intro p hp
    have h1 : G p ∈ a₂ ⁻¹ᵁ W := hle₂ (hle hp)
    change (a ≫ π) p ∈ W
    rw [hjA]
    exact h1
  refine (sectionCharacterEquation_iff ..).2 ⟨hle₁, ?_⟩
  rw [Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have haπ : q ⁻¹ᵁ (π ⁻¹ᵁ W) ≤ (a ≫ π) ⁻¹ᵁ W := hle₁
  have hGa : q ⁻¹ᵁ (π ⁻¹ᵁ W) ≤ (G ≫ a₂) ⁻¹ᵁ W := hle.trans (G.preimage_mono hle₂)
  have hGq : q ⁻¹ᵁ (π ⁻¹ᵁ W) ≤ (G ≫ q₂) ⁻¹ᵁ W := hle
  have hqπ : q ⁻¹ᵁ (π ⁻¹ᵁ W) ≤ (q ≫ π) ⁻¹ᵁ W := le_rfl
  have s1 : ((pullbackComp a π).hom.app E).app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
      (a.pullbackSectionsLE ((pullback π).obj E) (π ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hle₁
        (π.pullbackSectionsLE E W (π ⁻¹ᵁ W) le_rfl v)) =
      (a ≫ π).pullbackSectionsLE E W (q ⁻¹ᵁ (π ⁻¹ᵁ W)) haπ v := by
    rw [← Scheme.Hom.pullbackSectionsLE_comp π E W a (π ⁻¹ᵁ W) le_rfl hle₁ v,
      ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id_app,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have s2 : ((pullbackCongr hjA).hom.app E).app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
      ((a ≫ π).pullbackSectionsLE E W (q ⁻¹ᵁ (π ⁻¹ᵁ W)) haπ v) =
      (G ≫ a₂).pullbackSectionsLE E W (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hGa v :=
    Scheme.Hom.pullbackSectionsLE_congr (a ≫ π) E W _ haπ hjA v
  have s3 : ((pullbackComp G a₂).inv.app E).app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
      ((G ≫ a₂).pullbackSectionsLE E W (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hGa v) =
      G.pullbackSectionsLE ((pullback a₂).obj E) (q₂ ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hle
        (a₂.pullbackSectionsLE E W (q₂ ⁻¹ᵁ W) hle₂ v) :=
    Scheme.Hom.pullbackSectionsLE_comp a₂ E W G (q₂ ⁻¹ᵁ W) hle₂ hle v
  have s4 : ((pullback G).map ψ).app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
      (G.pullbackSectionsLE ((pullback a₂).obj E) (q₂ ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hle
        (a₂.pullbackSectionsLE E W (q₂ ⁻¹ᵁ W) hle₂ v)) =
      G.appLE (q₂ ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hle c •
        G.pullbackSectionsLE ((pullback q₂).obj E) (q₂ ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hle
          (q₂.pullbackSections E W v) := by
    rw [Scheme.Hom.pullbackSectionsLE_naturality, h, map_smulₛₗ]
  have s5 : ((pullbackComp G q₂).hom.app E).app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
      (G.pullbackSectionsLE ((pullback q₂).obj E) (q₂ ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hle
        (q₂.pullbackSections E W v)) =
      (G ≫ q₂).pullbackSectionsLE E W (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hGq v := by
    rw [← Scheme.Hom.pullbackSectionsLE_self q₂ E W v,
      ← Scheme.Hom.pullbackSectionsLE_comp q₂ E W G (q₂ ⁻¹ᵁ W) le_rfl hle v,
      ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id_app,
      Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  have s6 : ((pullbackCongr hjQ).hom.app E).app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
      ((G ≫ q₂).pullbackSectionsLE E W (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hGq v) =
      (q ≫ π).pullbackSectionsLE E W (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hqπ v :=
    Scheme.Hom.pullbackSectionsLE_congr (G ≫ q₂) E W _ hGq hjQ v
  have s7 : ((pullbackComp q π).inv.app E).app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
      ((q ≫ π).pullbackSectionsLE E W (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hqπ v) =
      q.pullbackSectionsLE ((pullback π).obj E) (π ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W)) le_rfl
        (π.pullbackSectionsLE E W (π ⁻¹ᵁ W) le_rfl v) :=
    Scheme.Hom.pullbackSectionsLE_comp π E W q (π ⁻¹ᵁ W) le_rfl le_rfl v
  have key : (((pullbackComp a π).hom.app E ≫ (pullbackCongr hjA).hom.app E ≫
        (pullbackComp G a₂).inv.app E ≫ (pullback G).map ψ ≫ (pullbackComp G q₂).hom.app E ≫
        (pullbackCongr hjQ).hom.app E ≫ (pullbackComp q π).inv.app E)).app (q ⁻¹ᵁ (π ⁻¹ᵁ W))
      (a.pullbackSectionsLE ((pullback π).obj E) (π ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hle₁
        (π.pullbackSectionsLE E W (π ⁻¹ᵁ W) le_rfl v)) =
      G.appLE (q₂ ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W)) hle c •
        q.pullbackSectionsLE ((pullback π).obj E) (π ⁻¹ᵁ W) (q ⁻¹ᵁ (π ⁻¹ᵁ W)) le_rfl
          (π.pullbackSectionsLE E W (π ⁻¹ᵁ W) le_rfl v) := by
    simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    rw [s1, s2, s3, s4]
    rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul,
      s5, s6, s7]
  rw [← Scheme.Hom.pullbackSectionsLE_self π E W v, ← Scheme.Hom.pullbackSectionsLE_naturality,
    ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, hs, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, key, Scheme.Modules.Hom.app_smul,
    Scheme.Hom.pullbackSectionsLE_naturality, Scheme.Hom.pullbackSectionsLE_self]

end HodgeAtoms
