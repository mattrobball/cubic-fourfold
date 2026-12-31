module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.unit_inclusion
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.degree_map
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.graded_frame_sheaf.frame_section
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.local_normal_form.child1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.local_normal_form.child2
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.local_normal_form.child3
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.local_normal_form.child4
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian

@[expose] public section

open CategoryTheory TopologicalSpace Opposite Bundle
open TopologicalSpace.Opens
open scoped ContDiff Manifold

namespace HodgeAtoms

variable (d : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y]
variable (E : Y → Type) [∀ x, AddCommMonoid (E x)] [∀ x, Module ℂ (E x)]
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E]
  [VectorBundle ℂ ℂ E] [ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ)]

/-- For every natural number d, topological space Y with complex manifold charts modeled on Fin d → ℂ and IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y, and family E : Y → Type with additive commutative-monoid fibers, complex-module structures satisfying Module.finrank ℂ (E x) = 1 for every x : Y, fiber topologies, a topology on TotalSpace ℂ E, FiberBundle ℂ E, VectorBundle ℂ ℂ E, and ContMDiffVectorBundle ω ℂ E 𝓘(ℂ, Fin d → ℂ), for the canonical graded frame sheaf X_E, inclusion i_E, degree π_E and frame sections σ from graded_frame_sheaf, and every open U and local frame s over U, there is an isomorphism e of sheaves on U from O_Y^*|_U × Z_Y|_U to X_E|_U whose component on every open sends (u,n) locally on each constant-degree open piece to i_E(u)+n•σ_s. The component maps are glued by the existing sheaf operations; multiplication of σ_s by a locally constant integer section is defined on its constant-degree open pieces. The isomorphism carries u ↦ (u,0) to i_E and its composition with π_E is projection onto the integer factor. Thus every section locally has a unique unit-and-integer expression relative to s. -/
/- The premise `h_rank_one` below is required: `LocalFrame` itself only asserts that a section is nowhere zero, and does not impose a rank-one condition on the fibers. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.exponential_chern_class.frame_extension_class_well_defined.frame_extension_exists.local_normal_form"]
theorem gradedFrameSheaf_local_normal_form :
    (h_rank_one : ∀ x : Y, Module.finrank ℂ (E x) = 1) →
    ∀ (U : Opens Y) (s : LocalFrame d Y E U),
      let unitOnU := U.sheafRestrict.obj ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y))
      let integerOnU := U.sheafRestrict.obj
        ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
          (AddCommGrpCat.of (ULift.{0} ℤ)))
      let frameOnU := U.sheafRestrict.obj (gradedFrameSheaf d Y E)
      ∃ e : unitOnU ⨯ integerOnU ≅ frameOnU,
        (Limits.prod.lift (𝟙 unitOnU) (0 : unitOnU ⟶ integerOnU)) ≫ e.hom =
          U.sheafRestrict.map (gradedFrameUnitInclusion d Y E) ∧
        e.hom ≫ U.sheafRestrict.map (gradedFrameDegreeMap d Y E) = Limits.prod.snd ∧
        (let W : Opens Y := ((show Opens (TopCat.of Y) from U).isOpenEmbedding : Topology.IsOpenEmbedding (TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩).hom).isOpenMap.functor.obj (⊤ : Opens U)
         ∃ (h : W ≤ U) (t : LocalFrame d Y E W),
           (∀ z : W, t.toSection z = s.toSection ⟨z, h z.2⟩) ∧
           (Limits.prod.fst : unitOnU ⨯ integerOnU ⟶ unitOnU).hom.app (op ⊤)
             (e.inv.hom.app (op ⊤) (gradedFrameSection d Y E W t)) = 0 ∧
           (Limits.prod.snd : unitOnU ⨯ integerOnU ⟶ integerOnU).hom.app (op ⊤)
             (e.inv.hom.app (op ⊤) (gradedFrameSection d Y E W t)) =
             ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
               (AddCommGrpCat.of (ULift.{0} ℤ))).obj.map (Limits.terminal.from W).op
                 (((constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y))
                   AddCommGrpCat Limits.terminalIsTerminal).unit.app
                     (AddCommGrpCat.of (ULift.{0} ℤ))) (ULift.up 1))) ∧
        ∀ (x : (gradedFrameSheaf d Y E).obj.obj (op U)) (y : U),
          ∃ (W : Opens Y) (h : W ≤ U), y.1 ∈ W ∧
            ∃ (t : LocalFrame d Y E W),
              (∀ z : W, t.toSection z = s.toSection ⟨z, h z.2⟩) ∧
              ∃ (n : ℤ) (u : ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op W)),
                (gradedFrameSheaf d Y E).obj.map (homOfLE h).op x =
                  (gradedFrameUnitInclusion d Y E).hom.app (op W) u +
                    n • gradedFrameSection d Y E W t ∧
                (gradedFrameDegreeMap d Y E).hom.app (op W)
                    ((gradedFrameUnitInclusion d Y E).hom.app (op W) u +
                      n • gradedFrameSection d Y E W t) =
                  ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
                    (AddCommGrpCat.of (ULift.{0} ℤ))).obj.map
                      (Limits.terminal.from W).op
                        (((constantSheafAdj (Opens.grothendieckTopology (TopCat.of Y))
                          AddCommGrpCat Limits.terminalIsTerminal).unit.app
                            (AddCommGrpCat.of (ULift.{0} ℤ))) (ULift.up n)) ∧
                ∀ (m : ℤ) (v : ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y)).obj.obj (op W)),
                  (gradedFrameSheaf d Y E).obj.map (homOfLE h).op x =
                    (gradedFrameUnitInclusion d Y E).hom.app (op W) v +
                      m • gradedFrameSection d Y E W t →
                    n = m ∧ u = v := by
  intro h_rank_one U s
  let unitOnU := U.sheafRestrict.obj ((CategoryTheory.Sheaf.additiveUnitsFunctor _).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) Y))
  let integerOnU := U.sheafRestrict.obj
    ((constantSheaf (Opens.grothendieckTopology (TopCat.of Y)) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)))
  let frameOnU := U.sheafRestrict.obj (gradedFrameSheaf d Y E)
  obtain ⟨e0, he0_unit, he0_degree⟩ :=
    localNormalForm_existence d Y E h_rank_one U s
  obtain ⟨e, he_unit, he_degree, he_frame⟩ :=
    localNormalForm_normalization d Y E h_rank_one U s e0 he0_unit he0_degree
  have h_expression := localNormalForm_local_expression d Y E h_rank_one U s
  have h_unique := localNormalForm_uniqueness d Y E h_rank_one U s
  refine ⟨e, ?_⟩
  refine ⟨he_unit, ?_⟩
  refine ⟨he_degree, ?_⟩
  refine ⟨he_frame, ?_⟩
  intro x y
  obtain ⟨W, h, hy, t, ht, n, u, h_expr, h_degree⟩ := h_expression x y
  have h_unique_here := h_unique x y W h hy t ht n u h_expr
  exact ⟨W, h, hy, t, ht, n, u, h_expr, h_degree, h_unique_here⟩

end HodgeAtoms

end
