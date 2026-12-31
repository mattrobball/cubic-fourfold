module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.degree_object_property
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.arbitrary_base_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- Restricting a marked map to one of its descended degree loci gives that degree. -/
@[blueprint "homdeg_base_loci_partition_degree"]
theorem homdeg_base_loci_partition_degree
    (Y : AlgebraicGeometry.SmoothProjectiveComplexVariety) (n : ℕ) :
    let F := markedMapSlicePseudofunctor Y.structureMap n
    let degree := markedMapDegreeObjectProperty Y.structureMap n
    ∀ (S : Over (Spec (.of ℂ))) (ξ : F.obj (LocallyDiscrete.mk (op S))),
      let U := markedMapDescendedDegreeOpen Y.structureMap n S ξ
      ∀ γ,
        let Sγ := Over.mk ((U γ).ι ≫ S.hom)
        let j : Sγ ⟶ S := Over.homMk (U γ).ι rfl
        (degree γ).prop (LocallyDiscrete.mk (op Sγ)) ((F.map j.op.toLoc).toFunctor.obj ξ) := by
  dsimp only
  intro S ξ
  letI : IsIntegral Y.scheme := Y.isIntegral
  letI : ConnectedSpace Y.scheme := inferInstance
  letI : Smooth Y.structureMap := Y.smooth
  letI : IsGrothendieckProjective Y.structureMap :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smoothProjectiveComplexVariety_isGrothendieckProjective Y
  obtain ⟨loci, hClosed, hDisjoint, hCover, hModels, hRestrict⟩ :=
    HodgeAtoms.arbitraryBaseDescentGlues Y.scheme Y.structureMap n S ξ
  have hEq : ∀ γ, markedMapDescendedDegreeOpen Y.structureMap n S ξ γ = loci γ := by
    intro γ
    have chartAgreement (W : S.left.Opens) (hW : IsAffineOpen W) :
        let U₀ := Over.mk (W.ι ≫ S.hom)
        let i : U₀ ⟶ S := Over.homMk W.ι rfl
        ∀ (m : FiniteTypeModelData Y.structureMap n U₀
            (((markedMapSlicePseudofunctor Y.structureMap n).map i.op.toLoc).toFunctor.obj ξ)),
          letI := m.finiteType.1
          m.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen Y.scheme Y.structureMap n m.T m.eta γ =
            W.ι ⁻¹ᵁ loci γ := by
      intro U₀ i m
      letI := m.finiteType.1
      exact TopologicalSpace.Opens.ext (hModels U₀ i hW γ m)
    unfold markedMapDescendedDegreeOpen
    apply le_antisymm
    · refine iSup_le fun W => iSup_le fun hW => iSup_le fun m => ?_
      rw [chartAgreement W hW m]
      exact Scheme.Hom.image_preimage_le _ _
    · intro x hx
      obtain ⟨W, hW, hxW, -⟩ := exists_isAffineOpen_mem_and_subset hx
      let U₀ := Over.mk (W.ι ≫ S.hom)
      let i : U₀ ⟶ S := Over.homMk W.ι rfl
      obtain ⟨m⟩ := (arbitraryBaseDescent Y.scheme Y.structureMap n S ξ γ U₀ i).1 hW
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨W, ?_⟩
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨hW, ?_⟩
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨m, ?_⟩
      rw [chartAgreement W hW m]
      exact W.mem_ι_image_iff.mpr
        (show (⟨x, hxW⟩ : W) ∈ W.ι ⁻¹ᵁ loci γ from hx)
  intro γ
  let Sγ : Over (Spec (.of ℂ)) :=
    Over.mk ((markedMapDescendedDegreeOpen Y.structureMap n S ξ γ).ι ≫ S.hom)
  let j : Sγ ⟶ S := Over.homMk (markedMapDescendedDegreeOpen Y.structureMap n S ξ γ).ι rfl
  let ξγ := ((markedMapSlicePseudofunctor Y.structureMap n).map j.op.toLoc).toFunctor.obj ξ
  change markedMapDescendedDegreeOpen Y.structureMap n Sγ ξγ γ = ⊤
  unfold markedMapDescendedDegreeOpen
  apply TopologicalSpace.Opens.ext
  ext x
  constructor
  · intro _
    trivial
  · intro _
    obtain ⟨W, hW, hxW, -⟩ :=
      exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) (by simp)
    let V : Over (Spec (.of ℂ)) := Over.mk (W.ι ≫ Sγ.hom)
    let k : V ⟶ Sγ := Over.homMk W.ι rfl
    obtain ⟨m⟩ := (arbitraryBaseDescent Y.scheme Y.structureMap n Sγ ξγ γ V k).1 hW
    let q : V ⟶ S := k ≫ j
    have hcomp :
        ((markedMapSlicePseudofunctor Y.structureMap n).map k.op.toLoc).toFunctor.obj ξγ ≅
          ((markedMapSlicePseudofunctor Y.structureMap n).map q.op.toLoc).toFunctor.obj ξ := by
      simpa [q, ξγ] using
        (Cat.Hom.toNatIso
          ((markedMapSlicePseudofunctor Y.structureMap n).mapComp j.op.toLoc k.op.toLoc)).symm.app ξ
    let m' : FiniteTypeModelData Y.structureMap n V
        (((markedMapSlicePseudofunctor Y.structureMap n).map q.op.toLoc).toFunctor.obj ξ) :=
      { T := m.T
        finiteType := m.finiteType
        eta := m.eta
        phi := m.phi
        theta := m.theta ≪≫ hcomp }
    have hImage : q.left ⁻¹' (loci γ : Set S.left) = Set.univ := by
      rw [← hEq γ]
      ext z
      constructor
      · intro _
        simp
      · intro _
        change ((markedMapDescendedDegreeOpen Y.structureMap n S ξ γ).ι)
            ((k.left).base z) ∈
          (markedMapDescendedDegreeOpen Y.structureMap n S ξ γ : Set S.left)
        rw [← AlgebraicGeometry.Scheme.Opens.range_ι]
        exact ⟨(k.left).base z, rfl⟩
    have hAssignment :
        arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment
          Y.scheme Y.structureMap n S ξ γ V q m' = Set.univ := by
      rw [hModels V q hW γ m', hImage]
    letI : LocallyOfFiniteType m.T.hom := m.finiteType.1
    have hChart :
        m.phi.left ⁻¹ᵁ finiteTypeHomologicalDegreeOpen
          Y.scheme Y.structureMap n m.T m.eta γ =
        W.ι ⁻¹ᵁ (⊤ : Sγ.left.Opens) := by
      apply TopologicalSpace.Opens.ext
      simpa [finiteTypeHomologicalDegreeOpen,
        Stack.arbitraryBaseStableMapHomologicalDegreeModelwiseAssignment, m', hImage] using
        hModels V q hW γ m'
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨W, ?_⟩
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨hW, ?_⟩
    refine TopologicalSpace.Opens.mem_iSup.mpr ⟨m, ?_⟩
    rw [hChart]
    exact W.mem_ι_image_iff.mpr (by
      change (⟨x, hxW⟩ : ↑W) ∈ W.ι ⁻¹ᵁ (⊤ : Sγ.left.Opens)
      exact Set.mem_univ _)

end HodgeAtoms.Stack
