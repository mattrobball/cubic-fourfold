module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.iso_subfunctor
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.pull_hom_frames

public noncomputable section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

/-- The free module with basis `I` on `X`. -/
local notation3 "fr[" X ", " I "]" => SheafOfModules.free (R := Scheme.ringCatSheaf X) I
/-- The identification of the pullback of the free module with the free module. -/
local notation3 "pf[" f ", " I "]" =>
  SheafOfModules.pullbackObjFreeIso (Scheme.Hom.toRingCatSheafHom f) I

variable {P : Scheme.{u}} (I : Type u) (V : P.Modules)

/-- The frames of the pullback of `V` to `T`, as sections over `T` of the sheaf of isomorphisms
from the free module to `V`. -/
def frameSectionEquiv (T : Over P) :
    (fr[T.left, I] ≅ (Scheme.Modules.pullback T.hom).obj V) ≃
      (isoSubfunctor fr[P, I] V).toFunctor.obj (op T) where
  toFun β := ⟨(pf[T.hom, I] ≪≫ β).hom,
    (mem_isoSubfunctor_iff _ _ T _).mpr (Iso.isIso_hom (pf[T.hom, I] ≪≫ β))⟩
  invFun v := pf[T.hom, I].symm ≪≫
    @asIso _ _ _ _ v.1 ((mem_isoSubfunctor_iff _ _ T v.1).mp v.2)
  left_inv β := Iso.ext (Iso.inv_hom_id_assoc pf[T.hom, I] β.hom)
  right_inv v := Subtype.ext (Iso.hom_inv_id_assoc pf[T.hom, I] v.1)

/-- The section of a frame is the frame read on the pullback of the free module. -/
theorem frameSectionEquiv_coe (T : Over P)
    (β : fr[T.left, I] ≅ (Scheme.Modules.pullback T.hom).obj V) :
    (frameSectionEquiv I V T β).1 = pf[T.hom, I].hom ≫ β.hom := (rfl)

/-- The frame of a section is the section read on the free module. -/
theorem frameSectionEquiv_symm_hom (T : Over P)
    (v : (isoSubfunctor fr[P, I] V).toFunctor.obj (op T)) :
    ((frameSectionEquiv I V T).symm v).hom = pf[T.hom, I].inv ≫ v.1 := (rfl)

/-- Restricting a section is pulling back the frame. -/
theorem frameSectionEquiv_symm_map {T T' : Over P} (l : T' ⟶ T)
    (v : (isoSubfunctor fr[P, I] V).toFunctor.obj (op T)) :
    ((frameSectionEquiv I V T').symm ((isoSubfunctor fr[P, I] V).toFunctor.map l.op v)).hom =
      pf[l.left, I].inv ≫ (Scheme.Modules.pullback l.left).map
          ((frameSectionEquiv I V T).symm v).hom ≫
        (Scheme.Modules.pullbackComp l.left T.hom).hom.app V ≫
          (Scheme.Modules.pullbackCongr (Over.w l)).hom.app V :=
  (frameSectionEquiv_symm_hom I V T' _).trans
    ((congrArg (fun k => pf[T'.hom, I].inv ≫ k) (isoSubfunctor_map_coe fr[P, I] V l v)).trans
      (freeIso_inv_comp_pullHom l.left T.hom T'.hom (Over.w l) I V v.1))

/-- Restricting sections commutes with changing the basis of the free module. -/
theorem frameSectionEquiv_map_change {T T' : Over P} (l : T' ⟶ T) (g : fr[T.left, I] ≅ fr[T.left, I])
    (g' : fr[T'.left, I] ≅ fr[T'.left, I])
    (hg : (Scheme.Modules.pullback l.left).map g.hom ≫ pf[l.left, I].hom =
      pf[l.left, I].hom ≫ g'.hom)
    (v : (isoSubfunctor fr[P, I] V).toFunctor.obj (op T)) :
    (isoSubfunctor fr[P, I] V).toFunctor.map l.op
        (frameSectionEquiv I V T (g.symm ≪≫ (frameSectionEquiv I V T).symm v)) =
      frameSectionEquiv I V T' (g'.symm ≪≫ (frameSectionEquiv I V T').symm
        ((isoSubfunctor fr[P, I] V).toFunctor.map l.op v)) :=
  Subtype.ext ((isoSubfunctor_map_coe fr[P, I] V l _).trans
    ((pullHom_change_basis l.left T.hom T'.hom (Over.w l) I V g g' hg v.1).trans
      (congrArg (fun k => pf[T'.hom, I].hom ≫ g'.inv ≫ pf[T'.hom, I].inv ≫ k)
        (isoSubfunctor_map_coe fr[P, I] V l v).symm)))

end HodgeAtoms.Stack
