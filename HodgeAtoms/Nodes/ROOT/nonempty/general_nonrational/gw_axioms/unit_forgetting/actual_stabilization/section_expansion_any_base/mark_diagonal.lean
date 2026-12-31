module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import TauCeti.CategoryTheory.Preadditive.IsIso

public section

open CategoryTheory Limits MonoidalClosed AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The difference of the two trivializations gives a quotient nonvanishing
on both summands, since the two canonical sections agree. -/
theorem expansionSheaf_diagonalQuotient {X T : Scheme.{u}} (s : T ⟶ X)
    (I J : X.IdealSheafData) (L : InvertibleSheaf T)
    (a : (Scheme.Modules.pullback s).obj
      ((ihom (C := X.Modules) I.sheaf).obj (Scheme.Modules.unit X)) ≅ L.obj)
    (b : (Scheme.Modules.pullback s).obj
      ((ihom (C := X.Modules) J.sheaf).obj (Scheme.Modules.unit X)) ≅ L.obj)
    (hab : (Scheme.Modules.pullback s).map (idealDualSection I) ≫ a.hom =
      (Scheme.Modules.pullback s).map (idealDualSection J) ≫ b.hom) :
    let c := cokernel.π (expansionSheafMap X I J) ≫ eqToHom (expansionSheaf_def X I J).symm
    ∃ q : (Scheme.Modules.pullback s).obj (expansionSheaf X I J) ⟶ L.obj,
      Epi q ∧ IsIso ((Scheme.Modules.pullback s).map (biprod.inl ≫ c) ≫ q) ∧
        IsIso ((Scheme.Modules.pullback s).map (biprod.inr ≫ c) ≫ q) := by
  let F := Scheme.Modules.pullback s
  have : F.IsLeftAdjoint := ⟨_, ⟨Scheme.Modules.pullbackPushforwardAdjunction s⟩⟩
  let A := (ihom (C := X.Modules) I.sheaf).obj (Scheme.Modules.unit X)
  let B := (ihom (C := X.Modules) J.sheaf).obj (Scheme.Modules.unit X)
  let d : F.obj (A ⊞ B) ⟶ L.obj :=
    F.map biprod.fst ≫ a.hom - F.map biprod.snd ≫ b.hom
  have hd : F.map (expansionSheafMap X I J) ≫ d = 0 := by
    dsimp only [d]
    rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc, ← F.map_comp,
      ← F.map_comp, expansionSheafMap_def, biprod.lift_fst, biprod.lift_snd, hab, sub_self]
  let f := expansionSheafMap X I J
  let e := eqToIso (expansionSheaf_def X I J)
  let c := cokernel.π f ≫ e.inv
  let q := F.map e.hom ≫ (PreservesCokernel.iso F f).hom ≫ cokernel.desc (F.map f) d hd
  have hc : F.map c ≫ q = d := by
    dsimp only [c, q]
    rw [← Category.assoc, ← F.map_comp, Category.assoc, e.inv_hom_id, Category.comp_id,
      ← Category.assoc, PreservesCokernel.π_iso_hom, cokernel.π_desc]
  have hl : IsIso (F.map (biprod.inl ≫ c) ≫ q) := by
    rw [F.map_comp, Category.assoc, hc]
    dsimp only [d]
    rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp,
      biprod.inl_fst, biprod.inl_snd, F.map_id, F.map_zero, Category.id_comp, zero_comp, sub_zero]
    infer_instance
  refine ⟨q, epi_of_epi (F.map (biprod.inl ≫ c)) q, hl, ?_⟩
  change IsIso (F.map (biprod.inr ≫ c) ≫ q)
  rw [F.map_comp, Category.assoc, hc]
  dsimp only [d]
  rw [Preadditive.comp_sub, ← Category.assoc, ← Category.assoc, ← F.map_comp, ← F.map_comp,
    biprod.inr_fst, biprod.inr_snd, F.map_id, F.map_zero, Category.id_comp, zero_comp, zero_sub]
  infer_instance

end HodgeAtoms.Stack
