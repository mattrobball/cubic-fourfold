module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.TensorProduct.Closure
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.tensor_analytification_isomorphism.child1.slice_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.tensor_analytification_isomorphism.child1.bridge
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pullback.Presentation
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open TopologicalSpace.Opens
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- For a smooth complex scheme with its analytification map and holomorphic-function
comparison, the oplax tensor comparison of pullback is an isomorphism for every pair of
algebraic invertible sheaves. Projectivity is not needed for this comparison. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.tensor_analytification_isomorphism.child1"]
theorem tensorAnalytificationComparisonIsIso
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (ha : ∀ z, a z = Point.underlying (Point.map (𝟙 Y) z))
    [hSite : (Opens.map a).IsContinuous
      (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (ComplexPoint Y))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))))
    (hφ : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U))
      (z : ComplexPoint Y) (hz : a z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op ((Opens.map a).obj U))
        (φ.hom.app (op U) s) ⟨z, hz⟩ =
          Point.evaluate U s (Point.map (𝟙 Y) z))
    [hWeakSource : HasWeakSheafify
      (Opens.grothendieckTopology Y.left) AddCommGrpCat]
    [hLocallySource : (Opens.grothendieckTopology Y.left).WEqualsLocallyBijective
      AddCommGrpCat]
    [hWeakTarget : HasWeakSheafify
      (Opens.grothendieckTopology (ComplexPoint Y)) AddCommGrpCat]
    [hLocallyTarget : (Opens.grothendieckTopology (ComplexPoint Y)).WEqualsLocallyBijective
      AddCommGrpCat]
    [hSheafifySource : HasSheafify
      (Opens.grothendieckTopology Y.left) AddCommGrpCat]
    [hSheafifyTarget : HasSheafify
      (Opens.grothendieckTopology (ComplexPoint Y)) AddCommGrpCat]
    [hAdj : (PresheafOfModules.pushforward φ.hom).IsRightAdjoint]
    [hSheafAdj : (SheafOfModules.pushforward φ).IsRightAdjoint] :
    let F := SheafOfModules.pullback φ
    letI : MonoidalCategory (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf)) :=
        TauCeti.SheafOfModules.monoidalCategory Y.left.sheaf
    letI : MonoidalCategory (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)))) :=
        TauCeti.SheafOfModules.monoidalCategory (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
    letI : MonoidalCategory (PresheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf Y.left.sheaf).obj) :=
        TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf Y.left.sheaf
    letI : MonoidalCategory (PresheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))).obj) :=
        TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf
          (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
    letI : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf
      (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)))).LaxMonoidal :=
        TauCeti.SheafOfModules.forgetLaxMonoidal (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))
    letI : F.OplaxMonoidal := SheafOfModules.pullbackOplaxMonoidal φ
    letI : (SheafOfModules.pushforward φ).LaxMonoidal :=
      SheafOfModules.pushforwardLaxMonoidal φ
    ∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left),
      IsIso (CategoryTheory.Functor.OplaxMonoidal.δ F L.obj M.obj) := by
  intro F L M
  haveI : TauCeti.SheafOfModules.IsInvertible L.obj := L.property
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  have hU : (Opens.grothendieckTopology (ComplexPoint Y)).CoversTop
      (fun i ↦ (Opens.map a).obj (t.X i)) := by
    have ht := (Opens.coversTop_iff _ _).mp t.coversTop
    apply (Opens.coversTop_iff _ _).mpr
    change IsOpenCover ((Opens.map a).obj ∘ t.X)
    change iSup ((Opens.map a).obj ∘ t.X) = ⊤
    rw [← Opens.map_iSup, ht.iSup_eq_top, Opens.map_top]
  refine SheafOfModules.isIso_of_coversTop (R := TauCeti.SheafOfModules.ringCatSheaf
    (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))) hU fun i ↦ ?_
  let V := t.X i
  let U := (Opens.map a).obj V
  haveI : CategoryTheory.RepresentablyFlat (Opens.map a) := instRepresentablyFlatOpensCarrierMap a
  haveI : CategoryTheory.Limits.PreservesFiniteLimits (Opens.map a) :=
    CategoryTheory.preservesFiniteLimits_of_flat (Opens.map a)
  haveI : CategoryTheory.Limits.PreservesFiniteLimits (Over.post (X := V) (Opens.map a)) := inferInstance
  haveI : CategoryTheory.RepresentablyFlat (Over.post (X := V) (Opens.map a)) :=
    CategoryTheory.flat_of_preservesFiniteLimits _
  haveI : (Over.post (X := V) (Opens.map a)).IsContinuous
      ((Opens.grothendieckTopology Y.left).over V)
      ((Opens.grothendieckTopology (ComplexPoint Y)).over U) :=
    Functor.isContinuous_of_coverPreserving
      (compatiblePreservingOfFlat _ _)
      ((coverPreserving_opens_map a).overPost V)
  have hFinal : (Over.post (X := V) (Opens.map a)).Final := by
    refine ⟨fun W ↦ ?_⟩
    have hT : Limits.IsTerminal (StructuredArrow.mk
        (f := (Over.homMk (homOfLE W.hom.le) :
          W ⟶ (Over.post (X := V) (Opens.map a)).obj (Over.mk (𝟙 V))))) :=
      Limits.IsTerminal.ofUniqueHom
        (fun C ↦ StructuredArrow.homMk (Over.homMk C.right.hom (by apply Subsingleton.elim))
          (by ext; apply Subsingleton.elim))
        (fun C m ↦ by ext; apply Subsingleton.elim)
    have : Limits.HasTerminal (StructuredArrow W (Over.post (X := V) (Opens.map a))) :=
      hT.hasTerminal
    exact isConnected_of_hasTerminal _
  let ψ_V : (TauCeti.SheafOfModules.ringCatSheaf (Y.left.sheaf.over V)) ⟶
      ((Over.post (X := V) (Opens.map a)).sheafPushforwardContinuous RingCat
        ((Opens.grothendieckTopology Y.left).over V)
        ((Opens.grothendieckTopology (ComplexPoint Y)).over U)).obj
        (TauCeti.SheafOfModules.ringCatSheaf ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)).over U)) :=
    ((Opens.grothendieckTopology Y.left).overPullback RingCat V).map φ
  haveI : (PresheafOfModules.pushforward ψ_V.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  haveI : (SheafOfModules.pushforward ψ_V).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward ψ_V
  letI : MonoidalCategory (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf (Y.left.sheaf.over V))) :=
    TauCeti.SheafOfModules.monoidalCategory (Y.left.sheaf.over V)
  letI : MonoidalCategory (SheafOfModules
      (TauCeti.SheafOfModules.ringCatSheaf ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)).over U))) :=
    TauCeti.SheafOfModules.monoidalCategory ((TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y)).over U)
  letI : (SheafOfModules.pullback ψ_V).OplaxMonoidal := SheafOfModules.pullbackOplaxMonoidal ψ_V
  letI : (SheafOfModules.pushforward ψ_V).LaxMonoidal := SheafOfModules.pushforwardLaxMonoidal ψ_V
  have hfree : IsIso (Functor.OplaxMonoidal.δ (SheafOfModules.pullback ψ_V)
      (SheafOfModules.free PUnit) (M.obj.over V)) :=
    TauCeti.SheafOfModules.isIso_pullback_δ_free ψ_V PUnit (M.obj.over V)
  have hV : IsIso (Functor.OplaxMonoidal.δ (SheafOfModules.pullback ψ_V)
      (L.obj.over V) (M.obj.over V)) :=
    sliceIso (t.iso i).symm hfree
  exact bridge Y d a ha φ hφ V L.obj M.obj hV

end HodgeAtoms
