module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.fiber_neighborhood_retraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.neighborhood_retraction_open_restrict
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import Mathlib.AlgebraicGeometry.OpenImmersion
import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.Compactifications
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import Hironaka.Resolution.Algebraic.Kol07.Thm36.Assembly
import Hironaka.Resolution.Algebraic.Kol07.Thm36.AffineSpace
import StacksFrontier.AlgebraicGeometry.Morphisms.ImmersionsAndAffine.ProjectiveSpaceImmersion
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
import TauCeti.AlgebraicGeometry.Morphisms.Projective
import TauCeti.AlgebraicGeometry.SchemeTheoreticImage.Basic
import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.SchemePropertiesPermanence
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import StacksFrontier.AlgebraicGeometry.Spaces.ChowLemma.CoverSideConditions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_morphism_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.nodal_families
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms
attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'
local notation "B" => Spec (CommRingCat.of ℂ)

/-- An open immersion of complex schemes induces an open embedding on complex points:
the complex points of the source are the open-homeomorph image of the ambient complex
points lying over the opensRange, transported along the isomorphism with the open
subscheme. -/
theorem isOpenEmbedding_pointMap_of_isOpenImmersion {X Y : Over B} (f : X ⟶ Y)
    [IsOpenImmersion f.left] :
    Topology.IsOpenEmbedding (Point.map f) := by
  classical
  set U := f.left.opensRange with hUdef
  have hranges : Set.range f.left.base = Set.range U.ι.base := by
    rw [Scheme.Opens.range_ι, hUdef, Scheme.Hom.coe_opensRange]
  set e : X.left ≅ U.toScheme := IsOpenImmersion.isoOfRangeEq f.left U.ι hranges with hedef
  have efac : e.hom ≫ U.ι = f.left := IsOpenImmersion.isoOfRangeEq_hom_fac f.left U.ι hranges
  set eOver : X ≅ ComplexPoint.openScheme Y U :=
    Over.isoMk e (by
      show e.hom ≫ (U.ι ≫ Y.hom) = X.hom
      rw [← Category.assoc, efac]
      exact f.w) with heOverdef
  have hcompEq : eOver.hom ≫ ComplexPoint.openInclusion Y U = f := by
    apply Over.OverMorphism.ext
    show e.hom ≫ U.ι = f.left
    exact efac
  have hisoEmb : Topology.IsOpenEmbedding (Point.map eOver.hom) := by
    let h : ComplexPoint X ≃ₜ ComplexPoint (ComplexPoint.openScheme Y U) :=
      { toEquiv := Equiv.mk (Point.map eOver.hom) (Point.map eOver.inv)
          (fun x => by
            rw [← Point.map_comp_apply, eOver.hom_inv_id]
            exact Category.comp_id x)
          (fun x => by
            rw [← Point.map_comp_apply, eOver.inv_hom_id]
            exact Category.comp_id x)
        continuous_toFun := AlgebraicGeometry.Point.continuous_map _
        continuous_invFun := AlgebraicGeometry.Point.continuous_map _ }
    exact h.isOpenEmbedding
  have hmap : Point.map f =
      (fun z : {z : ComplexPoint Y // z ∈ AlgebraicGeometry.Point.overOpen U} => (z : ComplexPoint Y)) ∘
        (ComplexPoint.openHomeomorph Y U) ∘ (Point.map eOver.hom) := by
    funext x
    simp only [Function.comp_apply]
    rw [show ((ComplexPoint.openHomeomorph Y U (Point.map eOver.hom x) : ComplexPoint Y)) =
        Point.map (ComplexPoint.openInclusion Y U) (Point.map eOver.hom x) from
      ComplexPoint.openEquiv_coe Y U (Point.map eOver.hom x)]
    rw [← Point.map_comp_apply, hcompEq]
  rw [hmap]
  exact ((AlgebraicGeometry.Point.isOpen_overOpen U).isOpenEmbedding_subtypeVal.comp
    (ComplexPoint.openHomeomorph Y U).isOpenEmbedding).comp hisoEmb

private theorem isPullback_projectiveSpace_toBase_of_fst_snd {S T : Scheme} (f : S ⟶ T) (n : ℕ)
    (σ : ProjectiveSpace (Fin (n + 1)) S ⟶ ProjectiveSpace (Fin (n + 1)) T)
    (hσfst : σ ≫ ProjectiveSpace.toBase (Fin (n + 1)) T =
      ProjectiveSpace.toBase (Fin (n + 1)) S ≫ f)
    (hσsnd : σ ≫ pullback.snd (terminal.from T)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0, 0} ℤ)))) =
      pullback.snd (terminal.from S)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0, 0} ℤ))))) :
    IsPullback (ProjectiveSpace.toBase (Fin (n + 1)) S) σ f
      (ProjectiveSpace.toBase (Fin (n + 1)) T) := by
  refine ⟨⟨hσfst.symm⟩, ⟨PullbackCone.IsLimit.mk hσfst.symm
    (fun s => pullback.lift s.fst (s.snd ≫
      pullback.snd (terminal.from T)
        (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0, 0} ℤ)))))
      (Subsingleton.elim _ _))
    (fun s => pullback.lift_fst _ _ _)
    (fun s => by
      apply pullback.hom_ext
      · calc (pullback.lift s.fst (s.snd ≫ _) _ ≫ σ) ≫
              ProjectiveSpace.toBase (Fin (n + 1)) T
            = pullback.lift s.fst (s.snd ≫ _) _ ≫
              (ProjectiveSpace.toBase (Fin (n + 1)) S ≫ f) :=
              (Category.assoc _ _ _).trans (congrArg _ hσfst)
          _ = (pullback.lift s.fst (s.snd ≫ _) _ ≫
              pullback.fst (terminal.from S)
                (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0, 0} ℤ))))) ≫ f :=
              (Category.assoc _ _ _).symm
          _ = s.snd ≫ ProjectiveSpace.toBase (Fin (n + 1)) T := by
              rw [pullback.lift_fst]
              exact s.condition
      · calc (pullback.lift s.fst (s.snd ≫ _) _ ≫ σ) ≫
              pullback.snd (terminal.from T)
                (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0, 0} ℤ))))
            = pullback.lift s.fst (s.snd ≫ _) _ ≫
              pullback.snd (terminal.from S)
                (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0, 0} ℤ)))) :=
              (Category.assoc _ _ _).trans (congrArg _ hσsnd)
          _ = s.snd ≫ pullback.snd (terminal.from T)
                (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0, 0} ℤ)))) :=
              pullback.lift_snd _ _ _)
    (fun s m hm1 hm2 => by
      apply pullback.hom_ext
      · exact hm1.trans (pullback.lift_fst _ _ _).symm
      · calc m ≫ pullback.snd (terminal.from S)
              (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0, 0} ℤ))))
            = (m ≫ σ) ≫ pullback.snd (terminal.from T)
                (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0, 0} ℤ)))) :=
              (congrArg (m ≫ ·) hσsnd.symm).trans (Category.assoc m σ _)
          _ = s.snd ≫ pullback.snd (terminal.from T)
                (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0, 0} ℤ)))) := by
              rw [hm2]
          _ = pullback.lift s.fst (s.snd ≫
                pullback.snd (terminal.from T)
                  (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0, 0} ℤ))))) _ ≫
              pullback.snd (terminal.from S)
                (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{0, 0} ℤ)))) :=
              (pullback.lift_snd _ _ _).symm)⟩⟩

/-- A fibre of a projective prestable family over an affine base has a neighbourhood
retraction in the total curve: compactify the total curve schematically in a product of
projective spaces over `Spec ℂ`, apply the neighbourhood retraction for a reduced closed
fibre in a reduced projective scheme there, and restrict along the open embedding of
complex points. -/
@[blueprint "compactification_neighborhood_retraction"]
theorem exists_open_neighborhood_retraction_complexFiber
    {S C : Over B} [IsAffine S.left] [LocallyOfFiniteType S.hom]
    (π : C ⟶ S) [PrestableFamily π.left] [IsProjective π.left]
    [AlgebraicGeometry.IsReduced C.left]
    (b₀ : ComplexPoint S) :
    ∃ (U : Set (ComplexPoint C)) (_ : IsOpen U) (_ : Point.map π ⁻¹' {b₀} ⊆ U)
      (r : C(↥U, ↥(Point.map π ⁻¹' {b₀}))),
      ContinuousMap.Homotopic (⟨Subtype.val, continuous_subtypeVal⟩ : C(↥U, ComplexPoint C))
        ((⟨Subtype.val, continuous_subtypeVal⟩ :
          C(↥(Point.map π ⁻¹' {b₀}), ComplexPoint C)).comp r) := by
  classical
  obtain ⟨Cbar, hCbarProj, hCbarRed, jbar, hjbarOpen, -⟩ :
      ∃ (Cbar : Over B) (_ : AlgebraicGeometry.IsProjective Cbar.hom) (_ : AlgebraicGeometry.IsReduced Cbar.left)
        (jbar : C ⟶ Cbar) (_ : IsOpenImmersion jbar.left), True := by
    obtain ⟨P⟩ := (inferInstance : AlgebraicGeometry.IsProjective π.left).nonempty_presentation
    obtain ⟨k, iSabs, hiSabsImm, hiSabsOver⟩ :=
      @Stacks.AlgebraicGeometry.exists_immersion_projectiveSpace S.left (Spec (.of ℂ))
        (S.left ↘ Spec (.of ℂ)) _ (inferInstanceAs (LocallyOfFiniteType S.hom))
    haveI := hiSabsImm
    -- The projection from relative projective space over `S` to absolute projective space.
    set sndProj : ProjectiveSpace (Fin (P.ambientDimension + 1)) S.left ⟶
        ProjectiveSpace (Fin (P.ambientDimension + 1)) B :=
      pullback.lift (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) S.left ≫ S.hom)
        (pullback.snd (terminal.from S.left)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) (ULift.{0, 0} ℤ))))) (Subsingleton.elim _ _) with hsndProjdef
    have hsndProj_fst : sndProj ≫
        ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B =
        ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) S.left ≫ S.hom := by
      rw [hsndProjdef]
      exact pullback.lift_fst _ _ _
    have hsndProj_snd : sndProj ≫
        pullback.snd (terminal.from B)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) (ULift.{0, 0} ℤ)))) =
        pullback.snd (terminal.from S.left)
          (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) (ULift.{0, 0} ℤ)))) := by
      rw [hsndProjdef]
      exact pullback.lift_snd _ _ _
    have hsq : IsPullback (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) S.left)
        sndProj S.hom (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) :=
      isPullback_projectiveSpace_toBase_of_fst_snd S.hom P.ambientDimension sndProj
        hsndProj_fst hsndProj_snd
    set e_n : ProjectiveSpace (Fin (P.ambientDimension + 1)) S.left ≅
        pullback S.hom (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) :=
      hsq.isoPullback with he_ndef
    set e_n' : ProjectiveSpace (Fin (P.ambientDimension + 1)) S.left ≅
        pullback (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) S.hom :=
      hsq.flip.isoPullback
      with he_n'def
    set Tgt := pullback (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
      (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) with hTgtdef
    set mid : ProjectiveSpace (Fin (P.ambientDimension + 1)) S.left ⟶ Tgt :=
      e_n'.hom ≫ pullback.map (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) S.hom
        (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
        (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ))
        (𝟙 _) iSabs (𝟙 _) (by simp) (by simp [hiSabsOver]) with hmiddef
    haveI : (ProjectiveSpace (Fin (P.ambientDimension + 1)) B).IsSeparated :=
      ⟨by
        rw [show terminal.from (ProjectiveSpace (Fin (P.ambientDimension + 1)) B) =
            ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B ≫ terminal.from B from
          terminal.hom_ext _ _]
        infer_instance⟩
    haveI : QuasiSeparatedSpace ↥(ProjectiveSpace (Fin (P.ambientDimension + 1)) B) :=
      inferInstance
    haveI : (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ))).IsSeparated :=
      ⟨by
        rw [show terminal.from (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ))) =
            (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) ≫
              terminal.from (Spec (.of ℂ)) from terminal.hom_ext _ _]
        infer_instance⟩
    haveI : QuasiSeparatedSpace
        ↥(Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ))) := inferInstance
    haveI : _root_.AlgebraicGeometry.IsClosedImmersion
        (𝟙 (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)))) := inferInstance
    haveI : _root_.AlgebraicGeometry.IsClosedImmersion
        (𝟙 (ProjectiveSpace (Fin (P.ambientDimension + 1)) B)) := inferInstance
    haveI : AlgebraicGeometry.IsProjective
        (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) :=
      ⟨⟨P.ambientDimension, 𝟙 _, Category.id_comp _⟩⟩
    haveI : AlgebraicGeometry.IsProjective
        (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) :=
      ⟨⟨{ ambientDimension := k, immersion := 𝟙 (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ))), isClosedImmersion := inferInstanceAs (_root_.AlgebraicGeometry.IsClosedImmersion (𝟙 (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ))))), immersion_toBase := rfl }⟩⟩
    haveI : QuasiSeparatedSpace Tgt :=
      Stacks.AlgebraicGeometry.quasiSeparatedSpace_pullback _ _
    have hsqmap : IsPullback
        (pullback.snd (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) S.hom)
        (pullback.map (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) S.hom
          (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
          (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ))
          (𝟙 _) iSabs (𝟙 _) (by simp) (by simp [hiSabsOver]))
        iSabs (pullback.snd (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
          (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ))) := by
      refine ⟨⟨(Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _).symm⟩,
        ⟨PullbackCone.IsLimit.mk (Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _).symm
          (fun s => pullback.lift (s.snd ≫ pullback.fst
              (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
              (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)))
            s.fst (by
              rw [Category.assoc, pullback.condition, ← Category.assoc, ← s.condition,
                Category.assoc, hiSabsOver]
              rfl))
          (fun s => pullback.lift_snd _ _ _)
          (fun s => by
            apply pullback.hom_ext
            · simp only [Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_fst, Category.comp_id,
                pullback.lift_fst]
            · rw [Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_snd,
                ← Category.assoc, pullback.lift_snd]
              exact s.condition)
          (fun s m hm1 hm2 => by
            apply pullback.hom_ext
            · calc m ≫ pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) S.hom
                  = (m ≫ pullback.map (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) S.hom
                      (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
                      (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ))
                      (𝟙 _) iSabs (𝟙 _) (by simp) (by simp [hiSabsOver])) ≫
                    pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
                      (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) := by
                    rw [Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_fst, Category.comp_id]
                _ = s.snd ≫ pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
                      (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) := by
                    rw [hm2]
                _ = _ := (pullback.lift_fst _ _ _).symm
            · calc m ≫ pullback.snd (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) S.hom
                  = _ := hm1
              _ = _ := (pullback.lift_snd _ _ _).symm)⟩⟩
    haveI : IsImmersion mid := by
      rw [hmiddef]
      haveI : IsImmersion (pullback.map (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
          S.hom (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
          (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ))
          (𝟙 _) iSabs (𝟙 _) (by simp) (by simp [hiSabsOver])) :=
        MorphismProperty.of_isPullback hsqmap hiSabsImm
      infer_instance
    haveI : IsClosedImmersion P.immersion := P.isClosedImmersion
    set iTot : C.left ⟶ Tgt := P.immersion ≫ mid with hiTotdef
    haveI : IsImmersion iTot := by
      rw [hiTotdef]
      infer_instance
    haveI : CompactSpace C.left :=
      QuasiCompact.compactSpace_of_compactSpace π.left
    haveI : IsProper (pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
        (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) ≫
          ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) := by infer_instance
    haveI : QuasiSeparatedSpace Tgt :=
      Stacks.AlgebraicGeometry.quasiSeparatedSpace_pullback _ _
    haveI : QuasiCompact iTot := AlgebraicGeometry.quasiCompact_of_compactSpace _
    set CbarScheme := iTot.image with hCbarSchemeDef
    haveI : AlgebraicGeometry.IsProjective (pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
        (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ))) :=
      (isProjective_pullback_fst _ _).2 inferInstance
    haveI : AlgebraicGeometry.IsProjective (pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
        (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) ≫
          ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) :=
      projectiveMorphism_comp _ _ inferInstance inferInstance
    haveI : AlgebraicGeometry.IsProjective (iTot.imageι ≫
        (pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
          (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) ≫
            ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)) :=
      projective_closedImmersion_comp _ _ inferInstance inferInstance
    haveI : IsOpenImmersion iTot.toImage := by infer_instance
    refine ⟨Over.mk (iTot.imageι ≫
        (pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
          (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) ≫
            ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)),
      inferInstanceAs (AlgebraicGeometry.IsProjective (iTot.imageι ≫
        (pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
          (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) ≫
            ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B))),
      inferInstanceAs (AlgebraicGeometry.IsReduced iTot.image),
      Over.homMk iTot.toImage (by
        have hmidfst : mid ≫ pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
            (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) =
            sndProj :=
          calc mid ≫ pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
                (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ))
              = e_n'.hom ≫ pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
                S.hom := by
                rw [hmiddef, Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_fst, Category.comp_id]
            _ = sndProj := by
                rw [he_n'def]
                exact IsPullback.isoPullback_hom_fst hsq.flip
        calc iTot.toImage ≫ (iTot.imageι ≫ (pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
              (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) ≫
                ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B))
            = (iTot.toImage ≫ iTot.imageι) ≫ (pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
              (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) ≫
                ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) :=
              (Category.assoc _ _ _).symm
          _ = iTot ≫ (pullback.fst (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
              (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)) ≫
                ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B) := by
              rw [AlgebraicGeometry.Scheme.Hom.toImage_imageι]
          _ = P.immersion ≫ (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) S.left ≫
                S.hom) := by
              rw [hiTotdef, Category.assoc P.immersion mid _,
                ← Category.assoc mid (pullback.fst
                  (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B)
                  (Stacks.AlgebraicGeometry.ProjectiveSpace k (Spec (.of ℂ)) ↘ Spec (.of ℂ)))
                  (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) B),
                hmidfst, hsndProj_fst]
          _ = C.hom := by
              rw [← Category.assoc, P.immersion_toBase]
              exact π.w),
        (by show IsOpenImmersion iTot.toImage; infer_instance), trivial⟩
  haveI := hCbarProj
  haveI := hCbarRed
  haveI := hjbarOpen
  set Fover : Over B := Over.mk (pullback.snd π.left b₀.left) with hFdef
  set iF : Fover ⟶ C :=
    Over.homMk (pullback.fst π.left b₀.left) (by
      show pullback.fst π.left b₀.left ≫ C.hom = pullback.snd π.left b₀.left
      rw [← π.w, ← Category.assoc, pullback.condition, Category.assoc]
      simp [b₀.w]) with hiFdef
  have hFclosed : IsClosedImmersion (iF ≫ jbar).left := by
    have hproper : IsProper (iF.left ≫ jbar.left) := by
      haveI : IsProper ((iF.left ≫ jbar.left) ≫ Cbar.hom) := by
        rw [show (iF.left ≫ jbar.left) ≫ Cbar.hom = pullback.snd π.left b₀.left from by
          simp only [Category.assoc]
          rw [show jbar.left ≫ Cbar.hom = C.hom from jbar.w, ← π.w, ← Category.assoc,
            show iF.left = pullback.fst π.left b₀.left from rfl, pullback.condition,
            Category.assoc]
          simp [b₀.w]]
        infer_instance
      haveI : IsSeparated Cbar.hom := inferInstance
      exact IsProper.of_comp (iF.left ≫ jbar.left) Cbar.hom
    haveI : IsClosedImmersion b₀.left :=
      AlgebraicGeometry.isClosedImmersion_of_comp_eq_id S.hom b₀.left b₀.w
    haveI : IsClosedImmersion iF.left :=
      inferInstanceAs (IsClosedImmersion (pullback.fst π.left b₀.left))
    have hsurj : SurjectiveOnStalks (iF.left ≫ jbar.left) := inferInstance
    haveI := hsurj
    refine ⟨⟨?_, ?_⟩⟩
    · refine ⟨?_, ?_⟩
      · exact (Scheme.Hom.isOpenEmbedding jbar.left).isInducing.comp
          (IsClosedImmersion.isClosedEmbedding iF.left).isInducing
      · exact (Scheme.Hom.isOpenEmbedding jbar.left).injective.comp
          (IsClosedImmersion.isClosedEmbedding iF.left).injective
    · have hmap := Scheme.Hom.isClosedMap (iF.left ≫ jbar.left)
      rw [← Set.image_univ]
      exact hmap _ isClosed_univ
  haveI : IsClosedImmersion (iF ≫ jbar).left := hFclosed
  have hFRed : AlgebraicGeometry.IsReduced Fover.left :=
    (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.prestableFamily_geometricFiber_nodal
      π.left ℂ b₀.left).1
  haveI : AlgebraicGeometry.IsReduced Fover.left := hFRed
  obtain ⟨D⟩ := exists_neighborhoodDeformationRetractionData_range_complexPoint_closedImmersion
    (C := Cbar) (F := Fover) (iF ≫ jbar)
  have hrangeEq : Set.range (Point.map (iF ≫ jbar)) =
      Point.map jbar '' Set.range (Point.map iF) := by
    have hcomp : Point.map (iF ≫ jbar) = Point.map jbar ∘ Point.map iF :=
      funext fun y => Point.map_comp_apply iF jbar y
    rw [hcomp, Set.range_comp]
  rw [hrangeEq] at D
  obtain ⟨U, hUopen, hNU, r, Hhom⟩ :=
    exists_open_retraction_homotopy_of_isOpenEmbedding
      (isOpenEmbedding_pointMap_of_isOpenImmersion jbar) D
  have hpreEq : Set.range (Point.map iF) = Point.map π ⁻¹' {b₀} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hEq : iF ≫ π =
          Over.homMk (pullback.snd π.left b₀.left) (Category.comp_id _) ≫ b₀ := by
        apply Over.OverMorphism.ext
        show pullback.fst π.left b₀.left ≫ π.left = pullback.snd π.left b₀.left ≫ b₀.left
        exact pullback.condition
      have hpt : Point.map (iF ≫ π) y = b₀ := by
        rw [hEq, Point.map_comp_apply]
        have huniq : Point.map (Over.homMk (pullback.snd π.left b₀.left) (Category.comp_id _) :
            Fover ⟶ Over.mk (𝟙 B)) y = 𝟙 (Over.mk (𝟙 B)) := by
          apply Over.OverMorphism.ext
          show y.left ≫ pullback.snd π.left b₀.left = 𝟙 (Spec (.of ℂ))
          exact y.w
        rw [huniq]
        exact Category.id_comp b₀
      rw [Set.mem_preimage, Set.mem_singleton_iff, ← Point.map_comp_apply]
      exact hpt
    · intro hx
      have hxEq : Point.map π x = b₀ := hx
      have hleft : x.left ≫ π.left = b₀.left := congrArg Over.Hom.left hxEq
      refine ⟨Over.homMk (pullback.lift x.left (𝟙 (Spec (.of ℂ)))
          (hleft.trans (Category.id_comp _).symm)) (pullback.lift_snd _ _ _), ?_⟩
      apply Over.OverMorphism.ext
      show pullback.lift x.left (𝟙 (Spec (.of ℂ)))
          (hleft.trans (Category.id_comp _).symm) ≫ pullback.fst π.left b₀.left = x.left
      exact pullback.lift_fst _ _ _
  rw [← hpreEq]
  exact ⟨U, hUopen, hNU, r, Hhom⟩
end HodgeAtoms
