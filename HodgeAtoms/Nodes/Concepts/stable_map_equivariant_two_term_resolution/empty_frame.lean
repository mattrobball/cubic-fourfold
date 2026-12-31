module
public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.constant_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.def.chow.represented_slice_comparison
import HodgeAtoms.Nodes.def.chow.equivariant_chow_mixed_functoriality_public.cartesian_transport

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits HodgeAtoms.HilbertGraph
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- When a slice stack is fibrewise equivalent to the presheaf represented by a quasi-affine scheme, every action on its extension admits a quasi-affine equivariant frame torsor affine over the stack. -/
theorem frameAtlasOfSlice {S : Scheme.{0}} (D : Grp (Over S))
    [IsAffineHom D.X.hom] [Smooth D.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S))
    (P : Over S) [P.left.IsQuasiAffine]
    (f : F.StrongTrans (Pseudofunctor.ofPresheaf.{1} (yoneda.obj P)))
    (hf : ∀ U : Over S, (f.app ⟨op U⟩).toFunctor.IsEquivalence) :
    let M := StackOver.ofSlice F hG hs
    ∀ {T : Over S} [GrpObj T] (a : DmStackGroupAction (G := T) M.X M.toBase),
    ∃ p : SmoothAtlas M.X.toSchPseudofunctor, p.U.IsQuasiAffine ∧
      IsRepresentableWith affineOverTest p.map ∧
      Nonempty (EquivariantFrameClassifyingMap (M := M) a p) := by
  intro M T _ a
  let H := Pseudofunctor.ofPresheaf.{1} (yoneda.obj P)
  have hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩) := fun U => inferInstance
  have hHS : H.IsStack (Scheme.fppfTopology.over S) :=
    (Pseudofunctor.isStack_ofPresheaf_iff _ _).mpr
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  obtain ⟨k,hk⟩ := ofSlice_ofPresheaf_equiv_schemeStack P hHG hHS rfl
  obtain ⟨e,he,_,_⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv
    (StackOver.ofSliceMap hG hHG hs hHS f)
    (StackOver.ofSliceMap_isFiberwiseEquiv hG hHG hs hHS f hf)
  exact frameAtlasOfSchemelike (M := M) a D (V := P.left) (k.left.vcomp e.left) (hk.comp he)

local notation "Base" => Spec (CommRingCat.of ℂ)

/-- For negative polarization degree or degree zero with at most two markings, the stable map stack admits an equivariant frame torsor via its empty scheme presentation. -/
theorem stableEmptyFrame (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over Base)) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β)
    (N : ℕ) (j : Y.over ⟶ (standardProjectiveO1 N).1) [IsClosedImmersion j.left] :
    let H := (InvertibleSheaf.pullback j.left).obj (standardProjectiveO1 N).2
    letI := ComplexPoint.secondCountableTopology Y.over
    let Ttop := TopCat.of (ComplexPoint Y.over)
    let d := ((Ttop.singularKronecker ℤ 2
      ((cochainModelComparison ℤ Ttop 2).hom
        (algebraicLineBundleFirstChernClass Y.over (TopologicalSpace.dim Y.scheme) H))).hom
      (HodgeAtoms.IntegralKronecker.homologyComparison Ttop 2 β))
    letI := degreeStableMapProperty_isClosed Y n β
    let M := stableMapDMRealization Y n β
    (d < 0 ∨ d = 0 ∧ n ≤ 2) →
    ∃ p : SmoothAtlas M.X.toSchPseudofunctor, p.U.IsQuasiAffine ∧
      IsRepresentableWith affineOverTest p.map ∧
      Nonempty (EquivariantFrameClassifyingMap (M := M) act.descendedAction p) := by
  intro H Ttop d M hempty
  have hG := homologicalDegreeComponent_isGroupoid.{0} Y n β
  have hs := homologicalDegreeComponent_isStack.{0} Y n β
  obtain ⟨f,hf⟩ := (homologicalDegreeComponent_emptyCase.{0} Y n β hG hs N j hempty).2.1
  have : IsEmpty (⊥_ Scheme.{0}) := AlgebraicGeometry.initial_isEmpty
  have : (Over.mk (initial.to Base)).left.IsQuasiAffine :=
    inferInstanceAs (⊥_ Scheme.{0}).IsQuasiAffine
  exact frameAtlasOfSlice T hG hs (Over.mk (initial.to Base)) f hf act.descendedAction

end HodgeAtoms
