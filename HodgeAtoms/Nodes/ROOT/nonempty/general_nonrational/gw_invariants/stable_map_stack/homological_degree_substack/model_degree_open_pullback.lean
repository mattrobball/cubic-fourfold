module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open
public import Hironaka.Scheme.ProjectiveBundle.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.descended_degree_open.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
import HodgeAtoms.Nodes.«def».concept.gw.finite_type_homological_degree_open.api.coe
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.arbitrary_base_stable_map_homological_degree_modelwise_assignment.api

public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- The degree open assigned by any finite-type model is the pullback of the descended open. -/
@[blueprint "model_degree_open_pullback"]
theorem modelDegreeOpen_pullback
    (Y : Scheme.{0}) (sY : Y ⟶ Spec (.of ℂ))
    [IsIntegral Y] [ConnectedSpace Y] [Smooth sY] [IsGrothendieckProjective sY] (n : ℕ)
    (S : Over (Spec (.of ℂ)))
    (ξ : (markedMapSlicePseudofunctor sY n).obj (LocallyDiscrete.mk (op S)))
    (γ : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (Over.mk sY)))
    (U : Over (Spec (.of ℂ))) (i : U ⟶ S)
    (m : FiniteTypeModelData sY n U
      (((markedMapSlicePseudofunctor sY n).map i.op.toLoc).toFunctor.obj ξ)) :
    letI := m.finiteType.1
    m.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y sY n m.T m.eta γ =
      i.left ⁻¹ᵁ markedMapDescendedDegreeOpen sY n S ξ γ := by
  let F := markedMapSlicePseudofunctor sY n
  have : LocallyOfFiniteType m.T.hom := m.finiteType.1
  rw [markedMapDescendedDegreeOpen_def]
  apply SetLike.ext
  intro x
  have compare (L : S.left.Opens) (hx : i.left x ∈ L) :
      let V := Over.mk (L.ι ≫ S.hom)
      let j : V ⟶ S := Over.homMk L.ι rfl
      ∀ mL : FiniteTypeModelData sY n V ((F.map j.op.toLoc).toFunctor.obj ξ),
        letI := mL.finiteType.1
        x ∈ m.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y sY n m.T m.eta γ ↔
          i.left x ∈ L.ι ''ᵁ (mL.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y sY n mL.T mL.eta γ) := by
    intro V j mL
    have : LocallyOfFiniteType mL.T.hom := mL.finiteType.1
    let W := Over.mk ((i.left ⁻¹ᵁ L).ι ≫ U.hom)
    let k : W ⟶ U := Over.homMk (i.left ⁻¹ᵁ L).ι rfl
    let l : W ⟶ V := Over.homMk (i.left ∣_ L) (by
      change (i.left ∣_ L) ≫ L.ι ≫ S.hom = _
      rw [morphismRestrict_ι_assoc, Over.w i]
      rfl)
    have hkl : l ≫ j = k ≫ i := Over.OverMorphism.ext (morphismRestrict_ι i.left L)
    let restrictModel (A : Over (Spec (.of ℂ))) (a : A ⟶ S)
        (ma : FiniteTypeModelData sY n A ((F.map a.op.toLoc).toFunctor.obj ξ))
        (b : W ⟶ A) (hb : b ≫ a = k ≫ i) :
        FiniteTypeModelData sY n W ((F.map (k ≫ i).op.toLoc).toFunctor.obj ξ) :=
      { T := ma.T
        finiteType := ma.finiteType
        eta := ma.eta
        phi := b ≫ ma.phi
        theta := (Cat.Hom.toNatIso (F.mapComp ma.phi.op.toLoc b.op.toLoc)).app ma.eta ≪≫
          (F.map b.op.toLoc).toFunctor.mapIso ma.theta ≪≫
          (Cat.Hom.toNatIso (F.mapComp a.op.toLoc b.op.toLoc).symm).app ξ ≪≫
          eqToIso (congrArg (fun f : W ⟶ S => (F.map f.op.toLoc).toFunctor.obj ξ) hb) }
    have h := (arbitraryBaseDescent Y sY n S ξ γ W (k ≫ i)).2
      (restrictModel U i m k rfl) (restrictModel V j mL l hkl)
    let z : W.left := ⟨x, hx⟩
    have hz : L.ι (l.left z) = i.left x := congrArg (fun f : W ⟶ S => f.left z) hkl
    rw [arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment_def,
      arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment_def] at h
    have he := Set.ext_iff.mp h z
    have hl : i.left x ∈ L.ι ''ᵁ (mL.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y sY n mL.T mL.eta γ) ↔
        l.left z ∈ mL.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y sY n mL.T mL.eta γ := by
      rw [← hz]
      exact L.mem_ι_image_iff
    rw [hl]
    have h₁ := Set.ext_iff.mp (coe_finiteTypeHomologicalDegreeOpen Y sY n m.T m.eta γ)
      (m.phi.left x)
    have h₂ := Set.ext_iff.mp (coe_finiteTypeHomologicalDegreeOpen Y sY n mL.T mL.eta γ)
      (mL.phi.left (l.left z))
    exact h₁.trans (he.trans h₂.symm)
  constructor
  · intro hx
    obtain ⟨L, hL, hxl, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := i.left x) (U := ⊤) (by simp)
    let V := Over.mk (L.ι ≫ S.hom)
    let j : V ⟶ S := Over.homMk L.ι rfl
    obtain ⟨mL⟩ := (arbitraryBaseDescent Y sY n S ξ γ V j).1 hL
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨L, TopologicalSpace.Opens.mem_iSup.mpr
      ⟨hL, TopologicalSpace.Opens.mem_iSup.mpr ⟨mL, (compare L hxl mL).mp hx⟩⟩⟩
  · intro hx
    obtain ⟨L, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨hL, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    obtain ⟨mL, hx⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact (compare L (L.ι_image_le _ hx) mL).mpr hx

end HodgeAtoms.Stack
