module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.inverse_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back

public section

open CategoryTheory CategoryTheory.Sheaf Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

variable {F X : StackInGroupoids.{u}} (i : StackInGroupoids.Hom F X)
  (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)

/-- Finitely many sections of `i⁻¹ O_X` are locally chart functions on one common chart, pulled back
along a point of the chart lying over a given point. -/
theorem exists_dmChartFunctions_data {n : ℕ}
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    (p : ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
      (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj (yoneda.obj Z))).obj.obj (op V))
    (α : Fin n → (dmConormalAmbientRing i hX hF).obj.obj (op V)) :
    ∃ R ∈ etaleTopology F.toSchPseudofunctor V, ∀ ⦃V' : AlgebraicSpaceEtaleObject
        F.toSchPseudofunctor⦄ (v : V' ⟶ V), R v →
      ∃ (W : SchemeChartEtaleObjectData X.toSchPseudofunctor) (π : W.object ⟶ Z)
        (q : ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
          (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj W.object))).obj.obj (op V'))
        (b : Fin n → Γ(W.U, ⊤)),
        ((inducedEtaleGeometricMorphism i hX hF).L.map ((presheafToSheaf
            (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
              (yoneda.map π))).hom.app (op V') q =
          ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
            (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj Z))).obj.map v.op p ∧
          ∀ k, cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF)
              (𝟙 (dmConormalAmbientRing i hX hF)) q (dmChartFunction W (b k)) =
            (dmConormalAmbientRing i hX hF).obj.map v.op (α k) := by
  induction n generalizing V with
  | zero =>
    obtain ⟨R, hR, h⟩ := dmPoint_lift_chart i hX hF Z p
    refine ⟨R, hR, fun V' v hv => ?_⟩
    obtain ⟨W, π, q, hq⟩ := h v hv
    exact ⟨W, π, q, Fin.elim0, hq, fun k => k.elim0⟩
  | succ n ih =>
    obtain ⟨R, hR, h⟩ := ih p (fun k => α k.succ)
    refine exists_covering_of_covering _ hR _ fun V₁ v₁ hv₁ => ?_
    obtain ⟨W₁, π₁, q₁, b₁, hq₁, hb₁⟩ := h v₁ hv₁
    obtain ⟨S, hS, hs⟩ := dmPoint_function_data i hX hF W₁.object q₁
      ((dmConormalAmbientRing i hX hF).obj.map v₁.op (α 0))
    refine ⟨S, hS, fun V' v hv => ?_⟩
    obtain ⟨W₂, π₂, q₂, b₀, hq₂, hb₀⟩ := hs v hv
    have hα : ∀ a : (dmConormalAmbientRing i hX hF).obj.obj (op V),
        (dmConormalAmbientRing i hX hF).obj.map (v ≫ v₁).op a =
          (dmConormalAmbientRing i hX hF).obj.map v.op
            ((dmConormalAmbientRing i hX hF).obj.map v₁.op a) := by
      intro a
      rw [op_comp, Functor.map_comp]
      rfl
    refine ⟨W₂, π₂ ≫ π₁, q₂, Fin.cons b₀ (fun k => (dmEtaleChartMap π₂).appTop (b₁ k)), ?_,
      fun k => ?_⟩
    · have e : ((inducedEtaleGeometricMorphism i hX hF).L.map ((presheafToSheaf
            (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
              (yoneda.map (π₂ ≫ π₁)))).hom.app (op V') q₂ =
          ((inducedEtaleGeometricMorphism i hX hF).L.map ((presheafToSheaf
            (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
              (yoneda.map π₁))).hom.app (op V')
            (((inducedEtaleGeometricMorphism i hX hF).L.map ((presheafToSheaf
              (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
                (yoneda.map π₂))).hom.app (op V') q₂) := by
        rw [yoneda.map_comp, Functor.map_comp, Functor.map_comp]
        rfl
      rw [e, hq₂]
      refine (NatTrans.naturality_apply ((inducedEtaleGeometricMorphism i hX hF).L.map
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map π₁))).hom v.op q₁).trans ?_
      erw [hq₁]
      rw [op_comp, Functor.map_comp]
      rfl
    · refine Fin.cases ?_ (fun k => ?_) k
      · rw [Fin.cons_zero, hα]
        exact hb₀
      · rw [Fin.cons_succ, hα, ← hb₁ k, ← dmChartFunction_map]
        exact (pulledBackRingSections_restrict (inducedEtaleGeometricMorphism i hX hF)
          (structureSheafCommRing X.toSchPseudofunctor) π₂ v q₁ q₂ hq₂.symm
          (dmChartFunction W₁ (b₁ k))).symm

/-- Finitely many sections of `i⁻¹ O_X` are locally chart functions on one common chart. -/
theorem exists_dmChartFunctions_cover {n : ℕ} (V : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (α : Fin n → (dmConormalAmbientRing i hX hF).obj.obj (op V)) :
    ∃ R ∈ etaleTopology F.toSchPseudofunctor V, ∀ ⦃V' : AlgebraicSpaceEtaleObject
        F.toSchPseudofunctor⦄ (v : V' ⟶ V), R v →
      ∃ (W : SchemeChartEtaleObjectData X.toSchPseudofunctor)
        (q : ((inducedEtaleGeometricMorphism i hX hF).L.obj ((presheafToSheaf
          (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj W.object))).obj.obj (op V'))
        (b : Fin n → Γ(W.U, ⊤)),
          ∀ k, cotangentPulledBackRingSections (inducedEtaleGeometricMorphism i hX hF)
              (𝟙 (dmConormalAmbientRing i hX hF)) q (dmChartFunction W (b k)) =
            (dmConormalAmbientRing i hX hF).obj.map v.op (α k) := by
  obtain ⟨S, hS, hloc⟩ := (ringedInverseImage_sections_locally_pulledBack
    (inducedEtaleGeometricMorphism i hX hF)
    (structureSheafCommRing X.toSchPseudofunctor)).1 V 0
  refine exists_covering_of_covering _ hS _ fun V₁ v₁ hv₁ => ?_
  obtain ⟨V₀, p₀, -, -⟩ := hloc v₁ hv₁
  obtain ⟨R, hR, h⟩ := exists_dmChartFunctions_data i hX hF V₀ p₀
    (fun k => (dmConormalAmbientRing i hX hF).obj.map v₁.op (α k))
  refine ⟨R, hR, fun V' v hv => ?_⟩
  obtain ⟨W, -, q, b, -, hb⟩ := h v hv
  refine ⟨W, q, b, fun k => (hb k).trans ?_⟩
  rw [op_comp, Functor.map_comp]
  rfl

end HodgeAtoms
