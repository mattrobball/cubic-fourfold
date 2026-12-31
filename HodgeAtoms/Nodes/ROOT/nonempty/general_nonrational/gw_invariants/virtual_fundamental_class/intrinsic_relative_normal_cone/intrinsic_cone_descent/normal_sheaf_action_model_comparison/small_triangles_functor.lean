module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalPicardScaledArrowFrom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_triangles_model

public noncomputable section

open CategoryTheory Opposite
open Pseudofunctor.CoGrothendieck (ι)

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Any faithful functor from a category with a monoid-indexed family of endofunctors into a
linear Picard stack satisfying the unit and multiplication equations obeys the outer unit
triangle at the given scalar and object. -/
theorem normalPicard_outerUnitTriangle_of_functor
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    {𝒞 : Type*} [Category* 𝒞] {R : Type*} [Monoid R]
    (M : R → 𝒞 ⥤ 𝒞)
    (F : 𝒞 ⥤ P.CoGrothendieck) (hF : F.Faithful)
    (r : ∀ w : 𝒞, R → O.obj.obj (op (F.obj w).base))
    (c : ∀ (w : 𝒞) (q : R),
      F.obj ((M q).obj w) ≅
        ⟨(F.obj w).base, (L.scalar (F.obj w).base (r w q)).obj (F.obj w).fiber⟩)
    (u : 𝟭 𝒞 ≅ M 1)
    (a : ∀ p q : R, M (p * q) ≅ M q ⋙ M p)
    (s : R) (z : 𝒞)
    (h1 : r z 1 = 1)
    (hu_zs : ∃ h1s : r ((M s).obj z) 1 = 1,
      F.map (u.hom.app ((M s).obj z)) ≫ (c ((M s).obj z) 1).hom ≫
        eqToHom (congrArg (fun q => (⟨(F.obj ((M s).obj z)).base,
          (L.scalar (F.obj ((M s).obj z)).base q).obj (F.obj ((M s).obj z)).fiber⟩ :
            P.CoGrothendieck)) h1s) ≫
        (ι P (F.obj ((M s).obj z)).base).map
          ((L.scalarOne (F.obj ((M s).obj z)).base).hom.app (F.obj ((M s).obj z)).fiber) =
        𝟙 (F.obj ((M s).obj z)))
    (ha_z : ∃ (hm : r z (1 * s) = r z 1 * r z s)
      (hRes : r ((M s).obj z) 1 = O.obj.map (c z s).hom.base.op (r z 1)),
      (c z (1 * s)).hom ≫
        eqToHom (congrArg (fun q => (⟨(F.obj z).base,
          (L.scalar (F.obj z).base q).obj (F.obj z).fiber⟩ : P.CoGrothendieck)) hm) ≫
        (ι P (F.obj z).base).map ((L.scalarMul (F.obj z).base (r z 1) (r z s)).hom.app (F.obj z).fiber) =
        F.map ((a 1 s).hom.app z) ≫ (c ((M s).obj z) 1).hom ≫
          normalPicardScaledArrowFrom L (c z s).hom (r z 1) (r ((M s).obj z) 1) hRes) :
    (a 1 s).hom.app z ≫ u.inv.app ((M s).obj z) =
      eqToHom (congrArg (fun q => (M q).obj z) (one_mul s)) := by
  apply hF.map_injective
  rw [CategoryTheory.Functor.map_comp]
  obtain ⟨h1s, hUsRaw⟩ := hu_zs
  obtain ⟨hm, hRes, hA⟩ := ha_z
  have hUs :
      F.map (u.inv.app ((M s).obj z)) =
        (c ((M s).obj z) 1).hom ≫
          eqToHom (congrArg (fun q => (⟨(F.obj ((M s).obj z)).base,
            (L.scalar (F.obj ((M s).obj z)).base q).obj (F.obj ((M s).obj z)).fiber⟩ :
              P.CoGrothendieck)) h1s) ≫
          (ι P (F.obj ((M s).obj z)).base).map
            ((L.scalarOne (F.obj ((M s).obj z)).base).hom.app (F.obj ((M s).obj z)).fiber) := by
    have hinv : F.map (u.inv.app ((M s).obj z)) ≫ F.map (u.hom.app ((M s).obj z)) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp]
      have hcomp : u.inv.app ((M s).obj z) ≫ u.hom.app ((M s).obj z) = 𝟙 _ := by simp
      rw [hcomp, CategoryTheory.Functor.map_id]
    calc F.map (u.inv.app ((M s).obj z))
        = F.map (u.inv.app ((M s).obj z)) ≫ 𝟙 (F.obj ((M s).obj z)) :=
          (Category.comp_id _).symm
      _ = F.map (u.inv.app ((M s).obj z)) ≫ F.map (u.hom.app ((M s).obj z)) ≫
            (c ((M s).obj z) 1).hom ≫
            eqToHom (congrArg (fun q => (⟨(F.obj ((M s).obj z)).base,
              (L.scalar (F.obj ((M s).obj z)).base q).obj (F.obj ((M s).obj z)).fiber⟩ :
                P.CoGrothendieck)) h1s) ≫
            (ι P (F.obj ((M s).obj z)).base).map
              ((L.scalarOne (F.obj ((M s).obj z)).base).hom.app (F.obj ((M s).obj z)).fiber) := by
          rw [hUsRaw]
      _ = (F.map (u.inv.app ((M s).obj z)) ≫ F.map (u.hom.app ((M s).obj z))) ≫
            (c ((M s).obj z) 1).hom ≫
            eqToHom (congrArg (fun q => (⟨(F.obj ((M s).obj z)).base,
              (L.scalar (F.obj ((M s).obj z)).base q).obj (F.obj ((M s).obj z)).fiber⟩ :
                P.CoGrothendieck)) h1s) ≫
            (ι P (F.obj ((M s).obj z)).base).map
              ((L.scalarOne (F.obj ((M s).obj z)).base).hom.app (F.obj ((M s).obj z)).fiber) := by
          simp only [Category.assoc]
      _ = _ := by rw [hinv, Category.id_comp]
  have hC :
      F.map (eqToHom (congrArg (fun q => (M q).obj z) (one_mul s))) ≫ (c z s).hom =
        (c z (1 * s)).hom ≫
          eqToHom (congrArg (fun q => (⟨(F.obj z).base,
            (L.scalar (F.obj z).base q).obj (F.obj z).fiber⟩ : P.CoGrothendieck))
            (congrArg (r z) (one_mul s))) := by
    have hgen : ∀ (r1 r2 : R) (hr : r1 = r2),
        F.map (eqToHom (congrArg (fun q => (M q).obj z) hr)) ≫ (c z r2).hom =
          (c z r1).hom ≫
            eqToHom (congrArg (fun q => (⟨(F.obj z).base,
              (L.scalar (F.obj z).base q).obj (F.obj z).fiber⟩ : P.CoGrothendieck))
              (congrArg (r z) hr)) := by
      intro r1 r2 hr
      cases hr
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    exact hgen (1 * s) s (one_mul s)
  exact normalPicard_outerUnitTriangle_model L
    (r z 1) (r z s) (r z (1 * s)) (r ((M s).obj z) 1)
    h1 h1s hm (congrArg (r z) (one_mul s))
    (F.map ((a 1 s).hom.app z))
    (F.map (u.inv.app ((M s).obj z)))
    (F.map (eqToHom (congrArg (fun q => (M q).obj z) (one_mul s))))
    (c z s).hom (c z (1 * s)).hom (c ((M s).obj z) 1).hom
    hRes hUs hA hC

set_option backward.isDefEq.respectTransparency false in
/-- Any faithful functor from a category with a monoid-indexed family of endofunctors into a
linear Picard stack satisfying the unit, multiplication, and naturality equations obeys the inner
unit triangle at the given scalar and object. -/
theorem normalPicard_innerUnitTriangle_of_functor
    {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P)
    {𝒞 : Type*} [Category* 𝒞] {R : Type*} [Monoid R]
    (M : R → 𝒞 ⥤ 𝒞)
    (F : 𝒞 ⥤ P.CoGrothendieck) (hF : F.Faithful)
    (r : ∀ w : 𝒞, R → O.obj.obj (op (F.obj w).base))
    (c : ∀ (w : 𝒞) (q : R),
      F.obj ((M q).obj w) ≅
        ⟨(F.obj w).base, (L.scalar (F.obj w).base (r w q)).obj (F.obj w).fiber⟩)
    (u : 𝟭 𝒞 ≅ M 1)
    (a : ∀ p q : R, M (p * q) ≅ M q ⋙ M p)
    (s : R) (z : 𝒞)
    (hu_z : ∃ h1 : r z 1 = 1,
      F.map (u.hom.app z) ≫ (c z 1).hom ≫
        eqToHom (congrArg (fun q => (⟨(F.obj z).base,
          (L.scalar (F.obj z).base q).obj (F.obj z).fiber⟩ : P.CoGrothendieck)) h1) ≫
        (ι P (F.obj z).base).map ((L.scalarOne (F.obj z).base).hom.app (F.obj z).fiber) =
        𝟙 (F.obj z))
    (ha_z : ∃ (hm : r z (s * 1) = r z s * r z 1)
      (hRes : r ((M 1).obj z) s = O.obj.map (c z 1).hom.base.op (r z s)),
      (c z (s * 1)).hom ≫
        eqToHom (congrArg (fun q => (⟨(F.obj z).base,
          (L.scalar (F.obj z).base q).obj (F.obj z).fiber⟩ : P.CoGrothendieck)) hm) ≫
        (ι P (F.obj z).base).map ((L.scalarMul (F.obj z).base (r z s) (r z 1)).hom.app (F.obj z).fiber) =
        F.map ((a s 1).hom.app z) ≫ (c ((M 1).obj z) s).hom ≫
          normalPicardScaledArrowFrom L (c z 1).hom (r z s) (r ((M 1).obj z) s) hRes)
    (hnat_z : ∃ hRes_u : r ((M 1).obj z) s =
        O.obj.map (F.map (show (M 1).obj z ⟶ z from u.inv.app z)).base.op (r z s),
      F.map ((M s).map (show (M 1).obj z ⟶ z from u.inv.app z)) ≫ (c z s).hom =
        (c ((M 1).obj z) s).hom ≫
          normalPicardScaledArrowFrom L (F.map (show (M 1).obj z ⟶ z from u.inv.app z))
            (r z s) (r ((M 1).obj z) s) hRes_u) :
    (a s 1).hom.app z ≫ (M s).map (u.inv.app z) =
      eqToHom (congrArg (fun q => (M q).obj z) (mul_one s)) := by
  apply hF.map_injective
  rw [CategoryTheory.Functor.map_comp]
  obtain ⟨h1, hURaw⟩ := hu_z
  obtain ⟨hm, hRes, hA⟩ := ha_z
  obtain ⟨hRes_u, hNat⟩ := hnat_z
  let uinv : (M 1).obj z ⟶ z := u.inv.app z
  have hU :
      F.map uinv =
        (c z 1).hom ≫
          eqToHom (congrArg (fun q => (⟨(F.obj z).base,
            (L.scalar (F.obj z).base q).obj (F.obj z).fiber⟩ : P.CoGrothendieck)) h1) ≫
          (ι P (F.obj z).base).map ((L.scalarOne (F.obj z).base).hom.app (F.obj z).fiber) := by
    have hinv : F.map uinv ≫ F.map (u.hom.app z) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp]
      have hcomp : uinv ≫ u.hom.app z = 𝟙 _ := by dsimp [uinv]; simp
      rw [hcomp, CategoryTheory.Functor.map_id]
    calc F.map uinv
        = F.map uinv ≫ 𝟙 (F.obj z) := (Category.comp_id _).symm
      _ = F.map uinv ≫ F.map (u.hom.app z) ≫
            (c z 1).hom ≫
            eqToHom (congrArg (fun q => (⟨(F.obj z).base,
              (L.scalar (F.obj z).base q).obj (F.obj z).fiber⟩ : P.CoGrothendieck)) h1) ≫
            (ι P (F.obj z).base).map ((L.scalarOne (F.obj z).base).hom.app (F.obj z).fiber) := by
          rw [hURaw]
      _ = (F.map uinv ≫ F.map (u.hom.app z)) ≫
            (c z 1).hom ≫
            eqToHom (congrArg (fun q => (⟨(F.obj z).base,
              (L.scalar (F.obj z).base q).obj (F.obj z).fiber⟩ : P.CoGrothendieck)) h1) ≫
            (ι P (F.obj z).base).map ((L.scalarOne (F.obj z).base).hom.app (F.obj z).fiber) := by
          simp only [Category.assoc]
      _ = _ := by rw [hinv, Category.id_comp]
  have hC :
      F.map (eqToHom (congrArg (fun q => (M q).obj z) (mul_one s))) ≫ (c z s).hom =
        (c z (s * 1)).hom ≫
          eqToHom (congrArg (fun q => (⟨(F.obj z).base,
            (L.scalar (F.obj z).base q).obj (F.obj z).fiber⟩ : P.CoGrothendieck))
            (congrArg (r z) (mul_one s))) := by
    have hgen : ∀ (r1 r2 : R) (hr : r1 = r2),
        F.map (eqToHom (congrArg (fun q => (M q).obj z) hr)) ≫ (c z r2).hom =
          (c z r1).hom ≫
            eqToHom (congrArg (fun q => (⟨(F.obj z).base,
              (L.scalar (F.obj z).base q).obj (F.obj z).fiber⟩ : P.CoGrothendieck))
              (congrArg (r z) hr)) := by
      intro r1 r2 hr
      cases hr
      simp only [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp]
    exact hgen (s * 1) s (mul_one s)
  exact normalPicard_innerUnitTriangle_model L
    (r z s) (r z 1) (r z (s * 1)) (r ((M 1).obj z) s)
    h1 hm (congrArg (r z) (mul_one s))
    (F.map uinv)
    (F.map ((a s 1).hom.app z))
    (F.map ((M s).map uinv))
    (F.map (eqToHom (congrArg (fun q => (M q).obj z) (mul_one s))))
    (c z s).hom (c z 1).hom (c z (s * 1)).hom (c ((M 1).obj z) s).hom
    hRes hRes_u hU hA hNat hC

end HodgeAtoms.Stack
