module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_of_map_to_line.api
import HodgeAtoms.Nodes.«def».geometry.ample_embedding_forward.generating_sections_projective_map
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
attribute [local instance] MvPolynomial.gradedAlgebra
namespace HodgeAtoms
local notation "B" => Spec (CommRingCat.of ℂ)
local notation "P" => Over.mk (ProjectiveSpace.toBase (Fin 2) B)

/-- Two sections of a line bundle without common zeros on a complex scheme give a map to the
projective line which pulls `O(1)` back to that line bundle. -/
theorem exists_map_to_projectiveLine_of_two_sections (X : Scheme.{0}) (f : X ⟶ B)
    (M : InvertibleSheaf X) (t : Fin 2 → Γ(M.obj, ⊤))
    (hcover : ∀ x : X, ∃ i, x ∈ M.obj.nonvanishingLocus (t i)) :
    ∃ g : X ⟶ (P).left, g ≫ (P).hom = f ∧
      LineBundleClass.pullback g (LineBundleClass.mk projectiveLineO1) =
        LineBundleClass.mk M := by
  letI : X.Over (Spec (.of ℂ)) := ⟨f⟩
  obtain ⟨j, hj, ⟨e⟩, -⟩ := generatingSectionsProjectiveMap ℂ X M 1 t hcover
  let j' : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) := j
  refine ⟨j' ≫ (standardProjectiveComparison 1).hom, ?_, ?_⟩
  · have h : (standardProjectiveComparison 1).hom ≫ (P).hom = Proj.projToSpec (Fin 2) ℂ := by
      change (standardProjectiveComparison 1).hom ≫
        ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) = Proj.projToSpec (Fin 2) ℂ
      unfold standardProjectiveComparison ProjectiveSpace.toBase
      exact IsPullback.isoPullback_hom_fst _
    exact (Category.assoc _ _ _).trans ((congrArg (fun k => j' ≫ k) h).trans hj)
  · rw [projectiveLineO1_eq_pullback]
    change LineBundleClass.pullback (j' ≫ (standardProjectiveComparison 1).hom)
      (LineBundleClass.mk ((InvertibleSheaf.pullback (standardProjectiveComparison 1).inv).obj
        (projectiveLineSerreTwist 1))) = LineBundleClass.mk M
    refine (congrArg (LineBundleClass.pullback (j' ≫ (standardProjectiveComparison 1).hom))
      (LineBundleClass.pullback_mk (standardProjectiveComparison 1).inv
        (projectiveLineSerreTwist 1)).symm).trans ?_
    refine (LineBundleClass.pullback_comp _ _ _).trans ?_
    have hc : (j' ≫ (standardProjectiveComparison 1).hom) ≫
        (standardProjectiveComparison 1).inv = j' := by
      exact (Category.assoc _ _ _).trans ((congrArg (fun k => j' ≫ k)
        (Iso.hom_inv_id _)).trans (Category.comp_id _))
    refine (congrArg (fun k => LineBundleClass.pullback k
      (LineBundleClass.mk (projectiveLineSerreTwist 1))) hc).trans ?_
    rw [LineBundleClass.pullback_mk, LineBundleClass.mk_eq_mk_iff,
      InvertibleSheaf.pullback_obj_obj]
    exact ⟨e.symm⟩

end HodgeAtoms
