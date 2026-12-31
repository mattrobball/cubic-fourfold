module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Basic
import StacksFrontier.AlgebraicGeometry.PullbackSections.AffineGeneration
import TauCeti.AlgebraicGeometry.Modules.Sheaf

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Two module maps out of the pullback along `f` of `π_Y^* D` agree if, over an affine open
`U` of `T` into which `f ≫ π_Y` lands, they agree at the top on the iterated pullbacks of all
sections of `D` over `U`. -/
@[blueprint "tautological_o1_pullback_ext"]
theorem tautologicalO1_pullback_ext
    {T Y Z : Scheme.{u}} (D : QuasicoherentSheaf T)
    (πY : Y ⟶ T) (f : Z ⟶ Y) (U : T.affineOpens)
    (h : ⊤ ≤ f ⁻¹ᵁ (πY ⁻¹ᵁ U.1))
    {M : Z.Modules}
    (α β : (Scheme.Modules.pullback f).obj
      ((Scheme.Modules.pullback πY).obj D.obj) ⟶ M)
    (hαβ : ∀ m : Γ(D.obj, U.1),
      α.app ⊤ (f.pullbackSectionsLE ((Scheme.Modules.pullback πY).obj D.obj)
        (πY ⁻¹ᵁ U.1) ⊤ h (πY.pullbackSections D.obj U.1 m)) =
      β.app ⊤ (f.pullbackSectionsLE ((Scheme.Modules.pullback πY).obj D.obj)
        (πY ⁻¹ᵁ U.1) ⊤ h (πY.pullbackSections D.obj U.1 m))) :
    α = β := by
  haveI : D.obj.IsQuasicoherent := D.property
  have hUaff : IsAffineOpen U.1 := U.property
  -- On an affine open `W` of `Z`, the two composite maps out of `(f ≫ πY)^* D` agree:
  -- affine generation says they are determined by the pullbacks of sections over `U`, and
  -- those are restrictions of the top-level sections in the hypothesis.
  have key : ∀ (W : Z.Opens), IsAffineOpen W →
      ∀ y : Γ((Scheme.Modules.pullback (f ≫ πY)).obj D.obj, W),
      (((Scheme.Modules.pullbackComp f πY).inv.app D.obj) ≫ α).app W y =
        (((Scheme.Modules.pullbackComp f πY).inv.app D.obj) ≫ β).app W y := by
    intro W hWaff y
    have hWU : W ≤ f ⁻¹ᵁ (πY ⁻¹ᵁ U.1) := le_top.trans h
    have hWU' : W ≤ (f ≫ πY) ⁻¹ᵁ U.1 := le_top.trans h
    have aux : ∀ (φ : (Scheme.Modules.pullback f).obj
          ((Scheme.Modules.pullback πY).obj D.obj) ⟶ M) (a : Γ(D.obj, U.1)),
        (((Scheme.Modules.pullbackComp f πY).inv.app D.obj) ≫ φ).app W
            (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection (f ≫ πY) D.obj U.1 W hWU' a) =
          M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
            (φ.app ⊤ (f.pullbackSectionsLE ((Scheme.Modules.pullback πY).obj D.obj)
              (πY ⁻¹ᵁ U.1) ⊤ h (πY.pullbackSections D.obj U.1 a))) := by
      intro φ a
      have hPS : Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection (f ≫ πY) D.obj U.1 W hWU' a =
          (f ≫ πY).pullbackSectionsLE D.obj U.1 W hWU' a :=
        (congrArg (fun z => ((Scheme.Modules.pullback (f ≫ πY)).obj D.obj).presheaf.map
            (homOfLE hWU').op z)
          (Scheme.Hom.pullbackSections_apply (f ≫ πY) D.obj U.1 a).symm).trans
          (Scheme.Hom.pullbackSectionsLE_apply (f ≫ πY) D.obj U.1 W hWU' a).symm
      have hcomp := Scheme.Hom.pullbackSectionsLE_comp πY D.obj U.1 f
        (πY ⁻¹ᵁ U.1) le_rfl hWU a
      have hrestr := (Scheme.Hom.presheaf_map_pullbackSectionsLE f
        ((Scheme.Modules.pullback πY).obj D.obj) (πY ⁻¹ᵁ U.1) ⊤ h
        (homOfLE (le_top : W ≤ ⊤)) (πY.pullbackSections D.obj U.1 a)).symm
      calc (((Scheme.Modules.pullbackComp f πY).inv.app D.obj) ≫ φ).app W
            (Stacks.AlgebraicGeometry.Scheme.Modules.pullbackSection (f ≫ πY) D.obj U.1 W hWU' a)
          = φ.app W (f.pullbackSectionsLE ((Scheme.Modules.pullback πY).obj D.obj)
              (πY ⁻¹ᵁ U.1) W hWU (πY.pullbackSections D.obj U.1 a)) :=
            congrArg (fun z => φ.app W z)
              ((congrArg (fun z => ((Scheme.Modules.pullbackComp f πY).inv.app D.obj).app W z)
                hPS).trans
                (hcomp.trans (congrArg (fun z => f.pullbackSectionsLE
                    ((Scheme.Modules.pullback πY).obj D.obj) (πY ⁻¹ᵁ U.1) W hWU z)
                  (Scheme.Hom.pullbackSectionsLE_self πY D.obj U.1 a))))
        _ = M.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op
              (φ.app ⊤ (f.pullbackSectionsLE ((Scheme.Modules.pullback πY).obj D.obj)
                (πY ⁻¹ᵁ U.1) ⊤ h (πY.pullbackSections D.obj U.1 a))) :=
            (congrArg (fun z => φ.app W z) hrestr).trans
              (Scheme.Modules.Hom.naturality_apply φ (homOfLE (le_top : W ≤ ⊤)) _)
    have hlin : Stacks.AlgebraicGeometry.Scheme.Modules.sectionsLinearMap
          (((Scheme.Modules.pullbackComp f πY).inv.app D.obj) ≫ α) W =
        Stacks.AlgebraicGeometry.Scheme.Modules.sectionsLinearMap
          (((Scheme.Modules.pullbackComp f πY).inv.app D.obj) ≫ β) W := by
      apply Stacks.AlgebraicGeometry.Scheme.Modules.hom_ext_of_pullbackSection (f ≫ πY) D.obj hUaff hWaff hWU'
      intro a
      exact (aux α a).trans ((congrArg _ (hαβ a)).trans (aux β a).symm)
    have hy := LinearMap.congr_fun hlin y
    exact hy
  have hcomp : (((Scheme.Modules.pullbackComp f πY).inv.app D.obj) ≫ α) =
      (((Scheme.Modules.pullbackComp f πY).inv.app D.obj) ≫ β) := by
    apply Scheme.Modules.hom_ext
    intro V
    ext x
    apply Scheme.Modules.sections_ext_of_isAffineOpen
    intro W hWaff hWV
    rw [← Scheme.Modules.Hom.naturality_apply, ← Scheme.Modules.Hom.naturality_apply]
    exact key W hWaff _
  have hcancel := congrArg
    (fun ψ => (Scheme.Modules.pullbackComp f πY).hom.app D.obj ≫ ψ) hcomp
  have hid : (Scheme.Modules.pullbackComp f πY).hom.app D.obj ≫
      (Scheme.Modules.pullbackComp f πY).inv.app D.obj = 𝟙 _ :=
    Iso.hom_inv_id_app (Scheme.Modules.pullbackComp f πY) D.obj
  calc α = (Scheme.Modules.pullbackComp f πY).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp f πY).inv.app D.obj ≫ α :=
      ((congrArg (· ≫ α) hid).trans (Category.id_comp α)).symm.trans
        (Category.assoc _ _ _)
    _ = (Scheme.Modules.pullbackComp f πY).hom.app D.obj ≫
        (Scheme.Modules.pullbackComp f πY).inv.app D.obj ≫ β := hcancel
    _ = β := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ β) hid).trans (Category.id_comp β))

end HodgeAtoms
