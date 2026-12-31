module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import Mathlib.AlgebraicGeometry.AffineScheme

import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.pullback_sections_bijective

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

universe u

/-- Two global sections of a sheaf of modules on a scheme agree if their pullbacks along every
nonempty affine open `Spec Γ(W, U) ⟶ W` agree. -/
theorem section_eq_of_affine_open_pullback {W : Scheme.{u}} (M : W.Modules)
    (s t : Γ(M, ⊤))
    (h : ∀ (U : W.affineOpens) [Nontrivial Γ(W, U.1)],
      U.2.fromSpec.pullbackSectionsLE M ⊤ ⊤ le_top s =
        U.2.fromSpec.pullbackSectionsLE M ⊤ ⊤ le_top t) :
    s = t := by
  have hcover : (⊤ : W.Opens) ≤ ⨆ U : W.affineOpens, (U : W.Opens) := by
    rw [iSup_affineOpens_eq_top]
  apply TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf W.ringCatSheaf).obj M)
    (fun U : W.affineOpens => (U : W.Opens)) (⊤ : W.Opens)
    (fun U => homOfLE le_top) hcover s t
  intro U
  by_cases hnt : Nontrivial Γ(W, U.1)
  · have : Nontrivial Γ(W, U.1) := hnt
    have hj := h U
    have hpre : (⊤ : (Spec Γ(W, U.1)).Opens) ≤ U.2.fromSpec ⁻¹ᵁ U.1 := by
      rw [U.2.fromSpec_preimage_self]
    have hmap_s := Scheme.Hom.pullbackSectionsLE_map U.2.fromSpec M ⊤ ⊤ le_top
      (homOfLE (le_top : U.1 ≤ ⊤)) hpre s
    have hmap_t := Scheme.Hom.pullbackSectionsLE_map U.2.fromSpec M ⊤ ⊤ le_top
      (homOfLE (le_top : U.1 ≤ ⊤)) hpre t
    rw [← hmap_s, ← hmap_t] at hj
    have hinj : Function.Injective (U.2.fromSpec.pullbackSectionsLE M U.1 ⊤ hpre) := by
      intro a b hab
      have hcomp_a := Scheme.Hom.pullbackSectionsLE_comp U.1.ι M U.1 U.2.isoSpec.inv
        (⊤ : U.1.toScheme.Opens) (by simp) (W := (⊤ : (Spec Γ(W, U.1)).Opens)) le_top a
      have hcomp_b := Scheme.Hom.pullbackSectionsLE_comp U.1.ι M U.1 U.2.isoSpec.inv
        (⊤ : U.1.toScheme.Opens) (by simp) (W := (⊤ : (Spec Γ(W, U.1)).Opens)) le_top b
      have heq_a : U.2.fromSpec.pullbackSectionsLE M U.1 ⊤ hpre a =
          (U.2.isoSpec.inv ≫ U.1.ι).pullbackSectionsLE M U.1 ⊤
            (by simp [IsAffineOpen.isoSpec_inv_ι]) a := rfl
      have heq_b : U.2.fromSpec.pullbackSectionsLE M U.1 ⊤ hpre b =
          (U.2.isoSpec.inv ≫ U.1.ι).pullbackSectionsLE M U.1 ⊤
            (by simp [IsAffineOpen.isoSpec_inv_ι]) b := rfl
      rw [heq_a, heq_b] at hab
      have hcomp_eq := congrArg
        (((Scheme.Modules.pullbackComp U.2.isoSpec.inv U.1.ι).inv.app M).app ⊤) hab
      rw [hcomp_a, hcomp_b] at hcomp_eq
      have hbij1 := bijective_pullbackSectionsLE_top U.2.isoSpec.inv
        ((Scheme.Modules.pullback U.1.ι).obj M) le_top
      have hbij2 := Scheme.Modules.bijective_pullbackSectionsLE_ι M U.1 ⊤ rfl
      exact hbij2.1 (hbij1.1 hcomp_eq)
    exact hinj hj
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have : Subsingleton Γ(W, U.1) := hnt
    have hsub : Subsingleton Γ(M, U.1) := Module.subsingleton Γ(W, U.1) Γ(M, U.1)
    exact hsub.elim _ _

end HodgeAtoms
