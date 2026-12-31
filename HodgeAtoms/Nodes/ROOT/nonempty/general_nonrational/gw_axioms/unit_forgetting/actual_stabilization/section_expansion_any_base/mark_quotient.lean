module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_dual_zero

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- On a test scheme mapping into the marking divisor, the expansion sheaf
surjects onto the pullback of the dual of its ideal. -/
theorem expansionSheaf_markQuotient {X T : Scheme.{u}} (s : T ⟶ X)
    (I J : X.IdealSheafData) (hJ : J.IsEffectiveCartier) (hs : J ≤ s.ker) :
    ∃ q : (Scheme.Modules.pullback s).obj (expansionSheaf X I J) ⟶
      (Scheme.Modules.pullback s).obj hJ.toInvertibleSheaf.dual.obj, Epi q ∧
        (Scheme.Modules.pullback s).map (biprod.inl ≫ cokernel.π (expansionSheafMap X I J) ≫
          eqToHom (expansionSheaf_def X I J).symm) ≫ q = 0 := by
  rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.dual_obj,
    hJ.toInvertibleSheaf_obj]
  let F := Scheme.Modules.pullback s
  have : F.IsLeftAdjoint := ⟨_, ⟨Scheme.Modules.pullbackPushforwardAdjunction s⟩⟩
  have : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  let A := (ihom (C := X.Modules) I.sheaf).obj (Scheme.Modules.unit X)
  let B := (ihom (C := X.Modules) J.sheaf).obj (Scheme.Modules.unit X)
  let k := F.map (biprod.snd : A ⊞ B ⟶ B)
  have hk : F.map (expansionSheafMap X I J) ≫ k = 0 := by
    dsimp only [k]
    rw [← F.map_comp, expansionSheafMap_def, biprod.lift_snd]
    exact idealDualSection_pullback_zero s J hJ hs
  let q := cokernel.desc (F.map (expansionSheafMap X I J)) k hk
  have : Epi k := by
    have : Epi (F.map (biprod.inr : B ⟶ A ⊞ B) ≫ k) := by
      dsimp only [k]
      rw [← F.map_comp, biprod.inr_snd, F.map_id]
      infer_instance
    exact epi_of_epi (F.map (biprod.inr : B ⟶ A ⊞ B)) k
  have : Epi q := by
    have : Epi (cokernel.π (F.map (expansionSheafMap X I J)) ≫ q) := by
      dsimp only [q]
      rw [cokernel.π_desc]
      infer_instance
    exact epi_of_epi (cokernel.π (F.map (expansionSheafMap X I J))) q
  let e := PreservesCokernel.iso F (expansionSheafMap X I J)
  let c := eqToIso (expansionSheaf_def X I J)
  have : Epi (e.hom ≫ q) := epi_comp e.hom q
  refine ⟨F.map c.hom ≫ e.hom ≫ q, epi_comp (F.map c.hom) (e.hom ≫ q), ?_⟩
  change F.map (biprod.inl ≫ cokernel.π (expansionSheafMap X I J) ≫ c.inv) ≫
    F.map c.hom ≫ e.hom ≫ q = 0
  rw [← Category.assoc, ← F.map_comp, Category.assoc, Category.assoc, c.inv_hom_id,
    Category.comp_id, F.map_comp, Category.assoc]
  dsimp only [e, q, k]
  rw [← Category.assoc (F.map (cokernel.π _)), PreservesCokernel.π_iso_hom,
    cokernel.π_desc, ← F.map_comp, biprod.inl_snd, F.map_zero]

end HodgeAtoms.Stack
