module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory
open scoped Manifold ContDiff MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "pull" => fun {A B : TopCat} (f : A ⟶ B) (q : ℕ) =>
  (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) f q).hom
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- The base classes in the actual slice family map to their blowdown pullbacks. -/
@[blueprint "kirwan_basis_images_base"]
theorem kirwanBasisImagesBase
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X,I]))) :
    let c := actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ
    let φ : Bl[X,I] ⟶ X := Over.homMk I.blowUpπ rfl
    ∀ q i, (kirwanMapXTilde h q).hom (c.1 q i) =
      pull (TopCat.ofHom (Point.continuousMap φ)) q (bX q i) := by
  classical
  letI := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint (masterBlowup X I)) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint (masterBlowup X I)) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul (masterBlowup X I)
  letI : MulAction ℂˣ (ComplexPoint X) :=
    { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  letI : ContinuousSMul ℂˣ (ComplexPoint X) := ⟨continuous_snd⟩
  let φhat : masterBlowup X I ⟶ X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S) :=
    masterBlowupBlowdown X I
  let φW : masterBlowup X I ⟶ X := φhat ≫ fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))
  have hφ : ∀ (t : ℂˣ) (w : ComplexPoint (masterBlowup X I)),
      Point.continuousMap φW (t • w) = t • Point.continuousMap φW w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map φW (t • w) = Point.map φW w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        φhat ≫ fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)) =
      w ≫ φhat ≫ fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S))
    have he : g.action.smul ≫ φhat = ((T).X ◁ φhat) ≫ a.smul :=
      (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)) =
        snd (T).X (X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)) ≫
          fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)) := by
      change projectiveLineScalingProductMorphism X lineAction ≫
          fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)) = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
            (g.action.smul ≫ φhat) ≫ fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)) := by
          simp only [Category.assoc]
      _ = _ := by
          rw [he]
          simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  have hc1 : ∀ q i, (actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).1 q i =
      pull (borelApproximationMap (Point.continuousMap φW) hφ q ≫
        finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q) q (bX q i) :=
    fun q i => actualSliceFamily_fst_apply X hX I r hr hcodim g h bX bZ hUnitX hUnitZ q i hφ
  have hsliceFst :
      (CartesianMonoidalCategory.lift (𝟙 X) (toUnit X ≫ scalingActionEndpoint (0 : Fin 2)) :
        X ⟶ X ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)) ≫
        fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)) = 𝟙 X := by
    apply Over.OverMorphism.ext
    rw [lift_fst]
  have hOver : g.special ≫ φW = (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X) := by
    calc g.special ≫ φW
        = (g.special ≫ masterBlowupBlowdown X I) ≫
            fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)) := by
          rw [Category.assoc]
      _ = ((Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X) ≫
            CartesianMonoidalCategory.lift (𝟙 X)
              (toUnit X ≫ scalingActionEndpoint (0 : Fin 2))) ≫
            fst X (Over.mk (ProjectiveSpace.toBase (Fin 2) S)) := by
          rw [g.special_over]
      _ = (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X) := by
          rw [Category.assoc, hsliceFst, Category.comp_id]
  have hψcomp : (Point.continuousMap φW).comp (Point.continuousMap g.special) =
      Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X) := by
    apply ContinuousMap.ext
    intro x
    change Point.map φW (Point.map g.special x) =
      Point.map (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X) x
    change (x ≫ g.special) ≫ φW = x ≫ (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X)
    rw [Category.assoc x g.special φW, hOver]
  show ∀ q i, (kirwanMapXTilde h q).hom
      ((actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).1 q i) =
    pull (TopCat.ofHom (Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))) q (bX q i)
  intro q i
  calc (kirwanMapXTilde h q).hom
        ((actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).1 q i)
      = (kirwanMapXTilde h q).hom
          (pull (borelApproximationMap (Point.continuousMap φW) hφ q ≫
            finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q) q (bX q i)) := by
        rw [hc1]
    _ = pull (TopCat.ofHom ((Point.continuousMap φW).comp (Point.continuousMap g.special))) q
          (bX q i) :=
        kirwanMapXTilde_pullback h q (fun _ _ => rfl) (Point.continuousMap φW) (bX q i) hφ
    _ = pull (TopCat.ofHom (Point.continuousMap (Over.homMk I.blowUpπ rfl : Bl[X,I] ⟶ X))) q
          (bX q i) := by
        rw [hψcomp]

end HodgeAtoms
