module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.affine_etale_exact
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.affine_etale_module_hom_ext
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono

public section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Let `d : C ⟶ M` and `e : M ⟶ N` be maps of modules on the étale site of a Deligne–Mumford
stack. If every affine étale chart has an étale cover on whose members the sections of
`C ⟶ M ⟶ N` are exact at `M` and surject onto those of `N`, then `C ⟶ M ⟶ N ⟶ 0` is exact. -/
theorem rightExact_of_affine_etaleCover {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    {C M N : DifferentialStackModules X} (d : C ⟶ M) (e : M ⟶ N)
    (h : ∀ U : AffineEtaleChart X,
      ∃ (I : Type u) (W : I → AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (g : ∀ k : I, W k ⟶ U.object),
        Presieve.ofArrows W g ∈ etalePrecoverage X.toSchPseudofunctor U.object ∧
        ∀ k : I, Function.Exact (d.val.app (op (W k))) (e.val.app (op (W k))) ∧
          Function.Surjective (e.val.app (op (W k)))) :
    Epi e ∧ ∃ w : d ≫ e = 0, (ShortComplex.mk _ _ w).Exact := by
  have hw : d ≫ e = 0 := by
    apply affineEtale_moduleHom_ext hX
    intro U s
    obtain ⟨I, W, g, hcov, hW⟩ := h U
    apply section_eq_of_etaleCover N W g hcov
    intro k
    have n1 := ConcreteCategory.congr_hom (e.val.naturality (g k).op) (d.val.app (op U.object) s)
    have n2 := ConcreteCategory.congr_hom (d.val.naturality (g k).op) s
    change N.val.map (g k).op (e.val.app (op U.object) (d.val.app (op U.object) s)) =
      N.val.map (g k).op 0
    exact (n1.symm.trans (congrArg (e.val.app (op (W k))) n2).symm).trans
      ((((hW k).1 _).mpr ⟨_, rfl⟩).trans (map_zero (N.val.map (g k).op).hom).symm)
  refine ⟨epi_of_etaleCover hX e fun U t => ?_, hw, ?_⟩
  · obtain ⟨I, W, g, hcov, hW⟩ := h U
    exact ⟨I, W, g, hcov, fun k => (hW k).2 _⟩
  · rw [(ShortComplex.mk _ _ hw).exact_iff_epi_kernel_lift]
    refine epi_of_etaleCover hX (kernel.lift e d hw) fun U t => ?_
    obtain ⟨I, W, g, hcov, hW⟩ := h U
    refine ⟨I, W, g, hcov, fun k => ?_⟩
    have ht0 : e.val.app (op (W k))
        ((kernel.ι e).val.app (op (W k)) ((kernel e).val.map (g k).op t)) = 0 :=
      congrArg (fun φ : kernel e ⟶ N => φ.val.app (op (W k)) ((kernel e).val.map (g k).op t))
        (kernel.condition e)
    obtain ⟨s, hs⟩ := ((hW k).1 _).mp ht0
    refine ⟨s, ?_⟩
    have hinj : Function.Injective ((kernel.ι e).val.app (op (W k))) := by
      have hmono : Mono (kernel.ι e).val := (SheafOfModules.forget _).map_mono (kernel.ι e)
      exact PresheafOfModules.injective_of_mono (kernel.ι e).val (op (W k))
    apply hinj
    exact (congrArg (fun φ : C ⟶ M => φ.val.app (op (W k)) s) (kernel.lift_ι e d hw)).trans hs

end HodgeAtoms
