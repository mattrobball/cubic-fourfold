module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_simultaneous
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_epi
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_motion.api
import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor_shift_comparison.divisorIndex
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_specialization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.specialized_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_dual
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.finite_projectors

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "G₁" => Grp.X T₀


open MonoidalClosed CategoryTheory.Limits
/-- The inverse conormal action has the prescribed scalars after testing
against normal vectors. We retain both square maps to avoid choosing a
trivialization of pullback by the identity. -/
theorem bigJFixed_normal_point (Y F : SmoothProjectiveComplexVariety)
    [ModObj (T₀).X Y.over] (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    {Wt : Finset ℤ} (V : Wt → FiniteLocallyFreeSheaf F.scheme)
    (hV : IsNormalWeightDecomposition Y F i Wt V) :
    ∀ t : 𝟙_ (Over S) ⟶ (T₀).X,
    let a := ((SemiCartesianMonoidalCategory.toUnit Y.over ≫ t) • (𝟙 Y.over)).left
    ∃ (ca : i.left ≫ a = 𝟙 _ ≫ i.left)
      (cb : i.left ≫ 𝟙 Y.scheme = 𝟙 _ ≫ i.left)
      (hC : Scheme.Modules.isFiniteLocallyFree F.scheme i.left.conormal.obj),
    let C : FiniteLocallyFreeSheaf F.scheme := ⟨i.left.conormal.obj, hC⟩
    let u := (Scheme.Modules.pullbackId F.scheme).inv.app C.obj
    ∃ (T : C.obj ⟶ C.obj)
      (v : ∀ j, (V j).obj ⟶ C.dual.obj) (p : ∀ j, C.dual.obj ⟶ (V j).obj),
      (T ≫ u ≫ conormalSquareMap ca = u ≫ conormalSquareMap cb) ∧
      (∀ j, v j ≫ p j = 𝟙 _) ∧ (∀ j k, j ≠ k → v j ≫ p k = 0) ∧
      (∑ j, p j ≫ v j = 𝟙 _) ∧
      (let r := fun j => (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫ (pre (v j)).app (𝟙_ F.scheme.Modules)
       ∀ j, T ≫ r j = r j ≫ Scheme.Modules.globalSectionsSmul (V j).dual.obj
        (F.over.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
          ((ClosedPointAction.pointsEquiv t).val ^ (-(j : ℤ)))))) := by
  intro t
  obtain ⟨hC, v, p, hv, ho, hs, h⟩ := bigJFixed_normal_simultaneous Y F i V hV
  obtain ⟨ca, cb, T, hT, hr⟩ := h t
  exact ⟨ca, cb, hC, T, v, p, hT, hv, ho, hs, hr⟩

end HodgeAtoms
