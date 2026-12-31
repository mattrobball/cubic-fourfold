module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.relProjDegreeOneQuotient
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section

open AlgebraicGeometry CategoryTheory
open Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.ProjectiveBundles

namespace HodgeAtoms

/-- Under the identification of a line bundle `L` with the restriction of `𝒪(1)` for which `s` is
the restriction of the universal quotient, the image under `s` of a section `v` of `F` is the
restriction of the degree-one homogeneous coordinate `v`. -/
@[blueprint "HodgeAtoms.relProj_degreeOne_section"]
theorem relProj_degreeOne_section {X Y : Scheme.{0}} (F : QuasicoherentSheaf Y)
    (i : X ⟶ ((gradedSymmetricAlgebra Y).obj F).obj.relativeProj) (π : X ⟶ Y)
    (hp : i ≫ ((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToBase = π)
    (L : X.Modules)
    (e : L ≅ (pullback i).obj (((gradedSymmetricAlgebra Y).obj F).obj.relativeProjTwistingSheaf 1))
    (s : (pullback π).obj F.obj ⟶ L)
    (hs : s ≫ e.hom = (pullbackCongr hp).inv.app F.obj ≫
      (pullbackComp i _).inv.app F.obj ≫ (pullback i).map (Stack.relProjDegreeOneQuotient F))
    (W : Y.Opens) (v : Γ(F.obj, W))
    (hV : π ⁻¹ᵁ W ≤
      i ⁻¹ᵁ (((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToBase ⁻¹ᵁ W)) :
    e.inv.app (π ⁻¹ᵁ W)
        (i.pullbackSectionsLE (((gradedSymmetricAlgebra Y).obj F).obj.relativeProjTwistingSheaf 1)
          (((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToBase ⁻¹ᵁ W) (π ⁻¹ᵁ W) hV
          ((((gradedSymmetricAlgebra Y).obj F).obj.relativeProjToTwistingSheaf (j := 1)
              (n := (1 : ℤ)) rfl).app W
            ((gradedSymmetricAlgebraXOneIso F).inv.app W v))) =
      s.app (π ⁻¹ᵁ W) (π.pullbackSections F.obj W v) := by
  subst hp
  set A := ((gradedSymmetricAlgebra Y).obj F).obj with hA
  have hcongr : ((pullbackCongr (rfl : i ≫ A.relativeProjToBase = i ≫ A.relativeProjToBase)).inv.app
      F.obj).app ((i ≫ A.relativeProjToBase) ⁻¹ᵁ W)
      ((i ≫ A.relativeProjToBase).pullbackSections F.obj W v) =
      (i ≫ A.relativeProjToBase).pullbackSectionsLE F.obj W
        ((i ≫ A.relativeProjToBase) ⁻¹ᵁ W) le_rfl v := by
    have h := Scheme.Hom.pullbackSectionsLE_congr (i ≫ A.relativeProjToBase) F.obj W
      ((i ≫ A.relativeProjToBase) ⁻¹ᵁ W) le_rfl
      (rfl : i ≫ A.relativeProjToBase = i ≫ A.relativeProjToBase) v
    refine (congrArg _ ((Scheme.Hom.pullbackSectionsLE_self (i ≫ A.relativeProjToBase)
      F.obj W v).symm.trans h.symm)).trans ?_
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app]
    erw [Iso.hom_inv_id_app]
    rfl
  have hcomp : ((pullbackComp i A.relativeProjToBase).inv.app F.obj).app ((i ≫ A.relativeProjToBase) ⁻¹ᵁ W)
      ((i ≫ A.relativeProjToBase).pullbackSectionsLE F.obj W ((i ≫ A.relativeProjToBase) ⁻¹ᵁ W) le_rfl v) =
      i.pullbackSectionsLE ((pullback A.relativeProjToBase).obj F.obj)
        (A.relativeProjToBase ⁻¹ᵁ W) ((i ≫ A.relativeProjToBase) ⁻¹ᵁ W) hV
        (A.relativeProjToBase.pullbackSections F.obj W v) := by
    rw [← Scheme.Hom.pullbackSectionsLE_self A.relativeProjToBase F.obj W v]
    exact Scheme.Hom.pullbackSectionsLE_comp A.relativeProjToBase F.obj W i
      (A.relativeProjToBase ⁻¹ᵁ W) le_rfl hV v
  have hq : (Stack.relProjDegreeOneQuotient F).app (A.relativeProjToBase ⁻¹ᵁ W)
      (A.relativeProjToBase.pullbackSections F.obj W v) =
      (A.relativeProjToTwistingSheaf (j := 1) (n := (1 : ℤ)) rfl).app W
        ((gradedSymmetricAlgebraXOneIso F).inv.app W v) := by
    rw [Stack.relProjDegreeOneQuotient_def]
    exact projectiveBundle.universalQuotient_app_pullbackSections Y F.obj W v
  have key : e.hom.app ((i ≫ A.relativeProjToBase) ⁻¹ᵁ W) (s.app ((i ≫ A.relativeProjToBase) ⁻¹ᵁ W) ((i ≫ A.relativeProjToBase).pullbackSections F.obj W v)) =
      i.pullbackSectionsLE (A.relativeProjTwistingSheaf 1) (A.relativeProjToBase ⁻¹ᵁ W)
        ((i ≫ A.relativeProjToBase) ⁻¹ᵁ W) hV ((A.relativeProjToTwistingSheaf (j := 1) (n := (1 : ℤ)) rfl).app W
          ((gradedSymmetricAlgebraXOneIso F).inv.app W v)) := by
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, hs,
      Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, hcongr, hcomp, Scheme.Hom.pullbackSectionsLE_naturality, hq]
  rw [← key, ← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]

end HodgeAtoms
