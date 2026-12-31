module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle.api
public import TauCeti.AlgebraicGeometry.Grassmannian.Points
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundleChild1.rational_fiber_image.chart_pullback_base_change

public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct

namespace HodgeAtoms

universe u

/-- At a point of the Grassmannian lying in a standard chart, the pullback of the
tautological rank-two bundle is identified with the tilde of the point's submodule,
compatibly with the ambient trivial bundle: the ambient isomorphism sends a pulled
constant section of `v` to `1 ⊗ v`, and the square with the inclusion commutes. -/
@[blueprint "tautological_chart_point_pullback_square"]
theorem tautologicalRankTwo_chartPoint_pullback_square
    {𝕜 : Type u} [Field 𝕜] {V : Type u} [AddCommGroup V] [Module 𝕜 V] [Module.Finite 𝕜 V]
    (hV : 2 ≤ Module.finrank 𝕜 V)
    {B : Type u} [CommRing B] [Algebra 𝕜 B]
    (N' : Module.Grassmannian B (B ⊗[𝕜] V) (Module.finrank 𝕜 V - 2))
    {a : Fin (Module.finrank 𝕜 V - 2) → V}
    (hmem : N' ∈ Module.Grassmannian.chart B (fun i ↦ (1 : B) ⊗ₜ[𝕜] a i)) :
    let S := Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle 𝕜 V hV
    let inc : S ⟶ (Scheme.Modules.pullback
        (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2))).obj
        (tilde (ModuleCat.of (CommRingCat.of 𝕜) V)) :=
      SheafOfModules.Submodule.ι _
    ∃ eSub : (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N')).obj S ≅
        tilde (ModuleCat.of (CommRingCat.of B) N'.toSubmodule),
      ∃ eT : (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N')).obj
          ((Scheme.Modules.pullback
            (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2))).obj
            (tilde (ModuleCat.of (CommRingCat.of 𝕜) V))) ≅
          tilde (ModuleCat.of (CommRingCat.of B) (B ⊗[𝕜] V)),
        eSub.hom ≫ tilde.map (ModuleCat.ofHom N'.toSubmodule.subtype) =
            (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N')).map inc ≫ eT.hom ∧
          ∀ v : V, eT.hom.app ⊤
            ((Module.Grassmannian.toSchemeHom N').pullbackSectionsLE
              ((Scheme.Modules.pullback
                (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2))).obj
                (tilde (ModuleCat.of (CommRingCat.of 𝕜) V)))
              ((Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)) ⁻¹ᵁ ⊤) ⊤ le_top
              ((Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2)).pullbackSections
                (tilde (ModuleCat.of (CommRingCat.of 𝕜) V)) ⊤
                ((tilde.toOpen (ModuleCat.of (CommRingCat.of 𝕜) V) ⊤).hom v))) =
            (tilde.toOpen (ModuleCat.of (CommRingCat.of B) (B ⊗[𝕜] V)) ⊤).hom
              ((1 : B) ⊗ₜ[𝕜] v) := by
  obtain ⟨sub, stalkMap, hSeq, hsub, hStalk, hι⟩ :=
    tautologicalRankTwoBundle_exists_sub_stalkMap hV
  have hι' : (eqToIso hSeq).inv ≫ sub.ι =
      (SheafOfModules.Submodule.ι _ :
        Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle 𝕜 V hV ⟶
        ((Scheme.Modules.pullback
          (Module.Grassmannian.toSpec 𝕜 V (Module.finrank 𝕜 V - 2))).obj
          (tilde (ModuleCat.of (CommRingCat.of 𝕜) V)))) := hι
  -- The chart-algebra map classified by `N'`, and its identification with `N'`.
  obtain ⟨g, hg⟩ : ∃ g : Module.Grassmannian.ChartAlgebra 𝕜 a →ₐ[𝕜] B,
      (Module.Grassmannian.chartHomEquiv 𝕜 a B g).val = N' :=
    ⟨(Module.Grassmannian.chartHomEquiv 𝕜 a B).symm ⟨N', hmem⟩,
      congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩
  have hmap : Module.Grassmannian.map g
      (Module.Grassmannian.chartHomEquiv 𝕜 a (Module.Grassmannian.ChartAlgebra 𝕜 a)
        (AlgHom.id 𝕜 _)).val = N' := by
    rw [← Module.Grassmannian.chartHomEquiv_comp a g (AlgHom.id 𝕜 _), AlgHom.comp_id]
    exact hg
  obtain ⟨eSub, eT, hsq, hnorm⟩ :=
    Nodes.Concepts.TautologicalRankTwoBundle.tautologicalGrassmannian_chart_pullback_baseChange
      𝕜 V (Module.finrank 𝕜 V - 2) sub stalkMap hStalk hsub a g
  subst hmap
  refine ⟨((Scheme.Modules.pullback _).mapIso (eqToIso hSeq)).symm ≪≫ eSub, eT, ?_, hnorm⟩
  simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Category.assoc]
  rw [hsq, ← CategoryTheory.Category.assoc,
    show ((Scheme.Modules.pullback _).mapIso (eqToIso hSeq)).inv =
      (Scheme.Modules.pullback _).map (eqToIso hSeq).inv from rfl]
  have key : (Scheme.Modules.pullback
        (Module.Grassmannian.toSchemeHom (Module.Grassmannian.map g
          (Module.Grassmannian.chartHomEquiv 𝕜 a (Module.Grassmannian.ChartAlgebra 𝕜 a)
            (AlgHom.id 𝕜 (Module.Grassmannian.ChartAlgebra 𝕜 a))).val))).map
        ((eqToIso hSeq).inv ≫ sub.ι) ≫ eT.hom =
      (Scheme.Modules.pullback
        (Module.Grassmannian.toSchemeHom (Module.Grassmannian.map g
          (Module.Grassmannian.chartHomEquiv 𝕜 a (Module.Grassmannian.ChartAlgebra 𝕜 a)
            (AlgHom.id 𝕜 (Module.Grassmannian.ChartAlgebra 𝕜 a))).val))).map
        (SheafOfModules.Submodule.ι _) ≫ eT.hom := by
    congr 1
    congr 1
  rw [show (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom (Module.Grassmannian.map g (Module.Grassmannian.chartHomEquiv 𝕜 a (Module.Grassmannian.ChartAlgebra 𝕜 a) (AlgHom.id 𝕜 (Module.Grassmannian.ChartAlgebra 𝕜 a))).val))).map ((eqToIso hSeq).inv ≫ sub.ι) =
      (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom (Module.Grassmannian.map g (Module.Grassmannian.chartHomEquiv 𝕜 a (Module.Grassmannian.ChartAlgebra 𝕜 a) (AlgHom.id 𝕜 (Module.Grassmannian.ChartAlgebra 𝕜 a))).val))).map (eqToIso hSeq).inv ≫
        (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom (Module.Grassmannian.map g (Module.Grassmannian.chartHomEquiv 𝕜 a (Module.Grassmannian.ChartAlgebra 𝕜 a) (AlgHom.id 𝕜 (Module.Grassmannian.ChartAlgebra 𝕜 a))).val))).map sub.ι from Functor.map_comp ..] at key
  exact key


end HodgeAtoms

