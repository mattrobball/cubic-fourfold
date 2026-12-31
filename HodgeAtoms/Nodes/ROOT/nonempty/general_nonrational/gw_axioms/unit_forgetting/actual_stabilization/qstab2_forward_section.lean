module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.stabilization_models_public.extraMarkGeometricFiberDescription
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_forward_section.qstab2ForwardSectionConstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_forward_section.qstab2ForwardSectionFiberData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_forward_section.qstab2ForwardSectionBaseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import Hironaka.AnalyticSpace.KSpace
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Curves.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Separated
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.Ideal.AssociatedGraded
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- The forward first-mark stabilization and its section, with its fiber and base-change properties. -/
@[blueprint "qstab2_forward_section"]
theorem qstab2ForwardSection
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk Y.structureMap)))
    (n : ℕ) (h : β ≠ 0 ∨ 4 ≤ n + 1) :
    let sY := Y.structureMap
    let Stable (S : Over (Spec (.of ℂ))) (m : ℕ) :=
      ((degreeStableMapProperty Y m β).prop
        (LocallyDiscrete.mk (op S))).FullSubcategory
    let curve (S : Over (Spec (.of ℂ))) (m : ℕ) : Stable S m ⥤ Over S.left :=
      ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
        PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver
    let Section (S : Over (Spec (.of ℂ))) (m : ℕ) :=
      StructuredArrow (Over.mk (𝟙 S.left)) (curve S m)
    let inclusion (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Stable S m ⥤ MarkedMapObject sY S.hom m := ObjectProperty.ι _
    let proj (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Section S m ⥤ Stable S m := StructuredArrow.proj _ _
    let sectionCurve (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Section S m ⥤ Over S.left := proj S m ⋙ curve S m
    let underlying {S : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable S m) := η.obj.of.obj
    ∃ (Φ : ∀ S, Stable S (n + 1) ⥤ Section S n)
      (ρ : ∀ S, curve S (n + 1) ⟶ Φ S ⋙ sectionCurve S n),
      (∀ S (η : Stable S (n + 1)),
        IsForgottenMarkFiberContraction (underlying η) (underlying ((Φ S).obj η).right)
          0 ((ρ S).app η).left (Over.w ((ρ S).app η))) ∧
      (∀ S (η : Stable S (n + 1)),
        let ξδ := (Φ S).obj η
        let G := underlying ξδ.right
        let F := underlying η
        let r : F.curve.total ⟶ G.curve.total := ((ρ S).app η).left
        let δ : S.left ⟶ G.curve.total := ξδ.hom.left
        r ≫ G.map = F.map ∧
        (∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i) ∧
        δ = F.curve.marking 0 ≫ r ∧
        ∀ (K : Type) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ S.left),
          let C' := (F.pullback t).curve
          let C := (G.pullback t).curve
          let rₜ : C'.total ⟶ C.total :=
            pullback.map F.curve.toBase t G.curve.toBase t r (𝟙 _) (𝟙 _)
              (by
                have hr : r ≫ G.curve.toBase = F.curve.toBase := Over.w ((ρ S).app η)
                exact (Category.comp_id F.curve.toBase).trans hr.symm)
              (by simp)
          let δₜ : Spec (.of K) ⟶ C.total :=
            pullback.lift (t ≫ δ) (𝟙 _)
              (by
                have hs : δ ≫ G.curve.toBase = 𝟙 S.left := Over.w ξδ.hom
                calc
                  (t ≫ δ) ≫ G.curve.toBase = t ≫ (δ ≫ G.curve.toBase) :=
                    Category.assoc t δ G.curve.toBase
                  _ = t ≫ 𝟙 S.left := congrArg (fun f : S.left ⟶ S.left => t ≫ f) hs
                  _ = t := Category.comp_id t
                  _ = 𝟙 _ ≫ t := (Category.id_comp t).symm)
          ExtraMarkGeometricFiberDescription C' C rₜ δₜ 0 Fin.succ
            (fun E {_Z} _ _ => (F.pullback t).IsContractedComponent E)) ∧
      (∀ (S T : Over (Spec (.of ℂ))) (a : T ⟶ S),
        ∃ (PS : Stable S (n + 1) ⥤ Stable T (n + 1))
          (PT : Stable S n ⥤ Stable T n)
          (PD : Section S n ⥤ Section T n)
          (hPS : PS ⋙ inclusion T (n + 1) =
            inclusion S (n + 1) ⋙ markedMapPull sY (n + 1) a)
          (hPT : PT ⋙ inclusion T n =
            inclusion S n ⋙ markedMapPull sY n a)
          (hPD : PD ⋙ proj T n = proj S n ⋙ PT)
          (χ : PS ⋙ Φ T ≅ Φ S ⋙ PD),
          let pS := fun η : Stable S (n + 1) =>
            eqToHom (congrArg (fun f => (f.obj η).of.obj.curve.total) hPS) ≫
              pullback.fst (underlying η).curve.toBase a.left
          let pD := fun D : Section S n =>
            eqToHom (congrArg (fun f => (f.obj D).obj.of.obj.curve.total) hPD) ≫
              eqToHom (congrArg (fun f => (f.obj D.right).of.obj.curve.total) hPT) ≫
              pullback.fst (underlying D.right).curve.toBase a.left
          (∀ D, (PD.obj D).hom.left ≫ pD D = a.left ≫ D.hom.left) ∧
          ∀ η, ((ρ T).app (PS.obj η)).left ≫
              ((sectionCurve T n).map (χ.hom.app η)).left ≫ pD ((Φ S).obj η) =
            pS η ≫ ((ρ S).app η).left) := by
  let sY := Y.structureMap
  let Stable (S : Over (Spec (.of ℂ))) (m : ℕ) :=
    ((degreeStableMapProperty Y m β).prop
      (LocallyDiscrete.mk (op S))).FullSubcategory
  let curve (S : Over (Spec (.of ℂ))) (m : ℕ) : Stable S m ⥤ Over S.left :=
    ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
      PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver
  let Section (S : Over (Spec (.of ℂ))) (m : ℕ) :=
    StructuredArrow (Over.mk (𝟙 S.left)) (curve S m)
  let inclusion (S : Over (Spec (.of ℂ))) (m : ℕ) :
      Stable S m ⥤ MarkedMapObject sY S.hom m := ObjectProperty.ι _
  let proj (S : Over (Spec (.of ℂ))) (m : ℕ) :
      Section S m ⥤ Stable S m := StructuredArrow.proj _ _
  let sectionCurve (S : Over (Spec (.of ℂ))) (m : ℕ) :
      Section S m ⥤ Over S.left := proj S m ⋙ curve S m
  let underlying {S : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable S m) := η.obj.of.obj
  obtain ⟨Φ, ρ, hContraction, hData⟩ := qstab2ForwardSectionConstruction Y β n h
  have hFiber := qstab2ForwardSectionFiberData Y β n h Φ ρ hContraction hData
  have hBaseChange := qstab2ForwardSectionBaseChange Y β n h Φ ρ hContraction hData
  refine ⟨Φ, ρ, hContraction, ?_, hBaseChange⟩
  intro S η
  rcases hData S η with ⟨hmap, hmarks, hsection⟩
  exact ⟨hmap, hmarks, hsection, hFiber S η⟩

end HodgeAtoms.Stack
