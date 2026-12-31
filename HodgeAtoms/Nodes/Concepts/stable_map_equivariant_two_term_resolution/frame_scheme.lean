module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.torsor_affine
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_sections
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.gl_point_aut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.frame_quotient_equivalence.frame_transport

public section
universe u
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme.Modules
open Stacks.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The free module with basis `I` on `X`. -/
local notation3 "fr[" X ", " I "]" => SheafOfModules.free (R := Scheme.ringCatSheaf X) I
/-- The identification of the pullback of the free module with the free module. -/
local notation3 "pf[" f ", " I "]" =>
  SheafOfModules.pullbackObjFreeIso (Scheme.Hom.toRingCatSheafHom f) I

/-- If the sheaf of frames of `V` is represented by `U`, every frame of a pullback of `V` arises
from the universal one along exactly one map to `U`. -/
theorem existsUnique_frame_of_representableBy {P : Scheme.{u}} {I : Type u} (V : P.Modules)
    (U : Over P) (ρ : (isoSubfunctor fr[P, I] V).toFunctor.RepresentableBy U) (T : Over P)
    (β : fr[T.left, I] ≅ (Scheme.Modules.pullback T.hom).obj V) :
    ∃! l : T ⟶ U,
      pf[l.left, I].inv ≫ (Scheme.Modules.pullback l.left).map
          ((frameSectionEquiv I V U).symm (ρ.homEquiv (𝟙 U))).hom ≫
        (Scheme.Modules.pullbackComp l.left U.hom).hom.app V ≫
          (Scheme.Modules.pullbackCongr (Over.w l)).hom.app V = β.hom := by
  have key : ∀ l : T ⟶ U,
      ρ.homEquiv l = frameSectionEquiv I V T β ↔
      pf[l.left, I].inv ≫ (Scheme.Modules.pullback l.left).map
          ((frameSectionEquiv I V U).symm (ρ.homEquiv (𝟙 U))).hom ≫
        (Scheme.Modules.pullbackComp l.left U.hom).hom.app V ≫
          (Scheme.Modules.pullbackCongr (Over.w l)).hom.app V = β.hom := by
    intro l
    have h := frameSectionEquiv_symm_map I V l (ρ.homEquiv (𝟙 U))
    refine Iff.trans ?_ (Eq.congr h.symm rfl).symm
    refine Iff.trans ?_ (Iso.ext_iff (β := β)
      (α := (frameSectionEquiv I V T).symm
        ((isoSubfunctor fr[P, I] V).toFunctor.map l.op (ρ.homEquiv (𝟙 U)))))
    refine Iff.trans ?_ (Equiv.symm_apply_eq _).symm
    exact Eq.congr (ρ.homEquiv_eq l) rfl
  exact (existsUnique_congr key).mp (ρ.homEquiv.bijective.existsUnique _)

/-- The frames of a module `V` which is free of rank `r` near every point are represented by a
scheme `U` affine over the base: there is a frame of the pullback of `V` to `U` from which every
frame of a pullback of `V` arises along exactly one map to `U`. -/
theorem exists_isAffineHom_frameScheme {R : Type u} [CommRing R] (r : ℕ) {P : Scheme.{u}}
    (q : P ⟶ Spec (CommRingCat.of R)) (V : P.Modules)
    (loc : ∀ t : P, ∃ W : P.Opens, t ∈ W ∧
      Nonempty (fr[W.toScheme, ULift.{u} (Fin r)] ≅ (Scheme.Modules.pullback W.ι).obj V)) :
    ∃ (U : Over P) (_ : IsAffineHom U.hom)
      (ψ : fr[U.left, ULift.{u} (Fin r)] ≅ (Scheme.Modules.pullback U.hom).obj V),
      ∀ (T : Over P) (β : fr[T.left, ULift.{u} (Fin r)] ≅
        (Scheme.Modules.pullback T.hom).obj V),
        ∃! l : T ⟶ U,
          pf[l.left, ULift.{u} (Fin r)].inv ≫ (Scheme.Modules.pullback l.left).map ψ.hom ≫
            (Scheme.Modules.pullbackComp l.left U.hom).hom.app V ≫
              (Scheme.Modules.pullbackCongr (Over.w l)).hom.app V = β.hom := by
  have haff : IsAffineHom (TauCeti.GeneralLinear.groupScheme R r).X.hom := by
    have : IsAffine (TauCeti.GeneralLinear.groupScheme R r).X.left := by
      rw [TauCeti.GeneralLinear.groupScheme_X_left]; infer_instance
    exact isAffineHom_of_isAffine _
  obtain ⟨U, hU, ⟨ρ⟩⟩ := exists_isAffineHom_representableBy_of_simplyTransitive q
    (TauCeti.GeneralLinear.groupScheme R r).X
    (isoSubfunctor fr[P, ULift.{u} (Fin r)] V).toFunctor
    (fun T g v => frameSectionEquiv _ V T
      ((glPointAut R r g).symm ≪≫ (frameSectionEquiv _ V T).symm v))
    (isSheaf_isoSubfunctor _ _)
    (fun {T T'} a g v => frameSectionEquiv_map_change _ V a (glPointAut R r g) _
      (glPointAut_pullback R r (Over.homMk a.left (by simp) :
        Over.mk (T'.hom ≫ q) ⟶ Over.mk (T.hom ≫ q)) g) v)
    (fun T v v' => (existsUnique_congr fun g => Equiv.eq_symm_apply
      (y := (glPointAut R r (T := Over.mk (T.hom ≫ q)) g).symm ≪≫
        (frameSectionEquiv _ V T).symm v') (x := v) (frameSectionEquiv _ V T)).mp
        (existsUnique_symm_trans_eq (fun g => glPointAut R r g)
          (fun α => glPointAut_existsUnique R r (T := Over.mk (T.hom ≫ q)) α)
          ((frameSectionEquiv _ V T).symm v) ((frameSectionEquiv _ V T).symm v')))
    (fun t => (loc t).imp fun W h => ⟨h.1, h.2.map (frameSectionEquiv _ V (Over.mk W.ι))⟩)
  exact ⟨U, hU, (frameSectionEquiv _ V U).symm (ρ.homEquiv (𝟙 U)),
    existsUnique_frame_of_representableBy V U ρ⟩

end HodgeAtoms.Stack
