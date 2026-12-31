module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- For a section `s` of `π : P ⟶ T`, evaluating the inverse of the pullback-composition
identification along `s` at a section over `U` is the iterated pullback of sections. -/
@[blueprint "HodgeAtoms.Stack.pullbackCompIsoId_section_apply"]
theorem pullbackCompIsoId_section_apply
    {T P : Scheme.{u}} (π : P ⟶ T) (s : T ⟶ P) (hs : s ≫ π = 𝟙 T) (F : T.Modules)
    (U : T.Opens) (hsU : U ≤ s ⁻¹ᵁ (π ⁻¹ᵁ U)) (m : Γ(F, U)) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCompIsoId hs).inv.app F) U m =
      s.pullbackSectionsLE ((Scheme.Modules.pullback π).obj F) (π ⁻¹ᵁ U) U hsU
        (π.pullbackSections F U m) := by
  have hid : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId T).inv.app F) U m =
      Scheme.Hom.pullbackSections (𝟙 T) F U m := by
    have h0 := Scheme.Hom.pullbackSections_id F U m
    have h := congrArg (fun k => Scheme.Modules.Hom.app k U
      (Scheme.Hom.pullbackSections (𝟙 T) F U m))
      ((Scheme.Modules.pullbackId T).hom_inv_id_app F)
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h
    exact (congrArg (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId T).inv.app F) U)
      h0.symm).trans h
  have hci : (Scheme.Modules.pullbackCompIsoId hs).inv.app F =
      (Scheme.Modules.pullbackId T).inv.app F ≫
        (Scheme.Modules.pullbackCongr hs).inv.app F ≫
        (Scheme.Modules.pullbackComp s π).inv.app F :=
    Scheme.Modules.pullbackCompIsoId_inv_app hs F
  have hcongr_inv : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hs).inv.app F)
        U (Scheme.Hom.pullbackSections (𝟙 T) F U m) =
      (s ≫ π).pullbackSectionsLE F U U
        (by rw [hs]; exact le_rfl) m := by
    have h1 := Scheme.Hom.pullbackSectionsLE_congr (s ≫ π) F U U
      (by rw [hs]; exact le_rfl) hs m
    have h2 := congrArg (fun k => Scheme.Modules.Hom.app k U
      ((s ≫ π).pullbackSectionsLE F U U (by rw [hs]; exact le_rfl) m))
      ((Scheme.Modules.pullbackCongr hs).hom_inv_id_app F)
    simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.id_app] at h2
    have h1' : Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hs).hom.app F) U
          ((s ≫ π).pullbackSectionsLE F U U (by rw [hs]; exact le_rfl) m) =
        Scheme.Hom.pullbackSections (𝟙 T) F U m := by
      have hLEid : Scheme.Hom.pullbackSectionsLE (𝟙 T) F U U
            (by
              have hpre : (𝟙 T : T ⟶ T) ⁻¹ᵁ U = U := by
                ext x
                rfl
              exact hpre.symm.le) m = Scheme.Hom.pullbackSections (𝟙 T) F U m := by
        have hpre : (𝟙 T : T ⟶ T) ⁻¹ᵁ U = U := by
          ext x
          rfl
        cases hpre
        exact Scheme.Hom.pullbackSectionsLE_self (𝟙 T) F U m
      rw [hLEid] at h1
      exact h1
    exact (congrArg (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hs).inv.app F)
      U) h1'.symm).trans h2
  rw [hci]
  have hc := Scheme.Hom.pullbackSectionsLE_comp π F U s
    (π ⁻¹ᵁ U) le_rfl (W := U) hsU m
  rw [Scheme.Hom.pullbackSectionsLE_self] at hc
  change Scheme.Modules.Hom.app ((Scheme.Modules.pullbackComp s π).inv.app F)
      U
      (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hs).inv.app F) U
        (Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId T).inv.app F) U m)) = _
  rw [hid, hcongr_inv]
  exact hc

end HodgeAtoms.Stack
