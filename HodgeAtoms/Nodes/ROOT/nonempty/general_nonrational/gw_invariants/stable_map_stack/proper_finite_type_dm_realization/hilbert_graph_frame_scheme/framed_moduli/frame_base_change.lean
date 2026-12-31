module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pushforward.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.base_change_iso_source
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.free_hom_ext

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.HilbertGraph

/-- When a frame of the pushforward of a line bundle on the target is carried to a frame of the
pushforward on a family, the base change map of the pushforward is an isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.frame_base_change"]
theorem isIso_pushforwardBaseChange_of_frames {C Sc Q B X : Scheme.{0}} {q : Q ⟶ B} {π : C ⟶ Sc}
    {t : Sc ⟶ B} (p : C ⟶ Q) (hp : p ≫ q = π ≫ t) [QuasiCompact π] [QuasiSeparated π]
    (O : InvertibleSheaf Q) (A : C.Modules) {m : ℕ}
    (coords : SheafOfModules.free (R := B.ringCatSheaf) (Fin m) ≅
      (Scheme.Modules.pushforward q).obj O.obj)
    (φ : SheafOfModules.free (R := Sc.ringCatSheaf) (Fin m) ≅
      (Scheme.Modules.pushforward π).obj A)
    (ψ : (Scheme.Modules.pullback p).obj O.obj ≅ A)
    (h : ∀ k, (Scheme.Modules.Hom.app (X := C) ψ.hom ⊤) (p.pullbackSectionsLE O.obj ⊤ ⊤
        p.preimage_top.ge ((Scheme.Modules.Hom.app (X := B) coords.hom ⊤)
          (TauCeti.SheafOfModules.freeBasis (R := B.sheaf) (Fin m) (op ⊤) k))) =
      (Scheme.Modules.Hom.app (X := Sc) φ.hom ⊤)
        (TauCeti.SheafOfModules.freeBasis (R := Sc.sheaf) (Fin m) (op ⊤) k))
    (κ : X ⟶ C) [IsIso κ] {π' : X ⟶ Sc} {p' : X ⟶ Q} (h₁ : κ ≫ π = π') (h₂ : κ ≫ p = p')
    (w : CommSq p' π' q t) :
    IsIso ((Scheme.Modules.pushforwardBaseChange w).app O.obj) := by
  let sq : CommSq (𝟙 C ≫ p) π q t := ⟨by rw [Category.id_comp, hp]⟩
  let ψ' : (Scheme.Modules.pullback (𝟙 C)).obj ((Scheme.Modules.pullback p).obj O.obj) ≅ A :=
    (Scheme.Modules.pullbackId C).app _ ≪≫ ψ
  let f₁ := (SheafOfModules.pullbackObjFreeIso t.toRingCatSheafHom (Fin m)).inv
  let coords' : (SheafOfModules.free (R := B.ringCatSheaf) (Fin m) : B.Modules) ≅
      (Scheme.Modules.pushforward q).obj O.obj := coords
  let f₂ := (Scheme.Modules.pullback t).map coords'.hom
  let β := (Scheme.Modules.pushforwardBaseChange sq).app O.obj
  let f₃ := (Scheme.Modules.pushforward π).map
    ((Scheme.Modules.pullbackComp (𝟙 C) p).inv.app O.obj ≫ ψ'.hom)
  have key : f₁ ≫ f₂ ≫ β ≫ f₃ = φ.hom := by
    refine freeHom_ext_basis _ _ fun k => ?_
    have h3 := baseChangeFrame_app_freeBasis (𝟙 C) p q π t sq O.obj A coords ψ'.hom
      (f₁ ≫ f₂ ≫ β ≫ f₃) rfl k
    refine h3.trans (Eq.trans ?_ (h k))
    exact congrArg (Scheme.Modules.Hom.app (X := C) ψ.hom ⊤) (pullbackId_app_pullbackSectionsLE _ _)
  have i₁ : IsIso f₁ := inferInstance
  have i₂ : IsIso f₂ := ((Scheme.Modules.pullback t).mapIso coords').isIso_hom
  have i₃ : IsIso f₃ := inferInstance
  have hφ : IsIso (f₁ ≫ f₂ ≫ β ≫ f₃) := by rw [key]; exact φ.isIso_hom
  have hφ₂ : IsIso (f₂ ≫ β ≫ f₃) := IsIso.of_isIso_comp_left f₁ _
  have hφ₃ : IsIso (β ≫ f₃) := IsIso.of_isIso_comp_left f₂ _
  have hβ : IsIso β := IsIso.of_isIso_comp_right β f₃
  have hq : ((Scheme.Modules.pullback (𝟙 C ≫ p)).obj O.obj).IsQuasicoherent :=
    InvertibleSheaf.isQuasicoherent_obj ((InvertibleSheaf.pullback (𝟙 C ≫ p)).obj O)
  exact isIso_pushforwardBaseChange_app_of_isIso_source sq κ h₁
    (by rw [Category.id_comp, h₂]) w O.obj hβ

end HodgeAtoms.HilbertGraph
