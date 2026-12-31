module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.degree_tensor_additive.curve_degree_laws
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import Other.AlgebraicGeometry.SmoothProjectiveVariety

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry (LineBundleClass)

/-- Intersection of an invertible sheaf on a smooth connected projective surface with an
integral curve: invariant under isomorphism, additive for tensor products, and homogeneous
for tensor powers. `L·C` is the intersection number of the class of `L`. The zero power is the structure
sheaf, and that sheaf meets the curve in degree `0`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.degree_tensor_additive"]
theorem degreeTensorAdditive
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (C : Scheme) [IsIntegral C]
    (f : C ⟶ Spec ↧ℂ)
    (i : C ⟶ S.scheme) [IsClosedImmersion i]
    (_hOver : i ≫ S.structureMap = f)
    (_hC : topologicalKrullDim C = 1) :
    letI : C.Over (Spec ↧ℂ) := ⟨f⟩
    let dot (L : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme) : ℤ :=
      LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk L)
    let tensorPow := fun (L : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme) (a : ℕ) ↦
      TauCeti.tensorPow L a
    (∀ (L L' : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme),
      Nonempty (L.obj ≅ L'.obj) → dot L = dot L') ∧
    (∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme),
      dot (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M) = dot L + dot M) ∧
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme) (a : ℕ),
      dot (tensorPow L a) = (a : ℤ) * dot L) ∧
    (∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme),
      tensorPow L 0 = CategoryTheory.MonoidalCategoryStruct.tensorUnit (TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme)) ∧
    dot (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial S.scheme) = 0 := by
  letI : C.Over (Spec ↧ℂ) := ⟨f⟩
  haveI : IsProper i := (Iff.mp (AlgebraicGeometry.IsClosedImmersion.iff_isProper_and_mono i) inferInstance).1
  haveI : IsProper S.structureMap := inferInstance
  haveI : IsProper f := by
    have hComp : IsProper (i ≫ S.structureMap) := inferInstance
    rw [_hOver] at hComp
    exact hComp
  haveI : IsProper (C ↘ Spec ↧ℂ) := by
    have hComp : IsProper (i ≫ S.structureMap) := inferInstance
    rw [_hOver] at hComp
    exact hComp
  haveI : C.IsCurveOver ℂ := ⟨_hC⟩
  have hDot : ∀ L : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme,
      LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk L) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L) := by
    intro L
    exact TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_mk ℂ i L
  have hIsoPull : ∀ (L L' : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme),
      Nonempty (L.obj ≅ L'.obj) →
        Nonempty (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L).obj ≅
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L').obj) := by
    intro L L' h
    obtain ⟨e⟩ := h
    have hmap : (Scheme.Modules.pullback i).obj L.obj ≅ (Scheme.Modules.pullback i).obj L'.obj :=
      (Scheme.Modules.pullback i).mapIso e
    exact ⟨hmap⟩
  have hTensorIso : ∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme),
      Nonempty (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M)).obj ≅
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L)
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj M)).obj) := by
    intro L M
    let iso := TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackTensorProductIso i L M
    exact ⟨{ hom := iso.hom.hom, inv := iso.inv.hom, hom_inv_id := CategoryTheory.ObjectProperty.isoHom_inv_id_hom iso, inv_hom_id := CategoryTheory.ObjectProperty.isoInv_hom_id_hom iso }⟩
  have hPowIso : ∀ (L : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme) (a : ℕ),
      Nonempty (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
        (TauCeti.tensorPow L a)).obj ≅
        (TauCeti.tensorPow ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L) a).obj) := by
    intro L a
    let iso := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).mapTensorPowIso L a
    exact ⟨{ hom := iso.hom.hom, inv := iso.inv.hom, hom_inv_id := CategoryTheory.ObjectProperty.isoHom_inv_id_hom iso, inv_hom_id := CategoryTheory.ObjectProperty.isoInv_hom_id_hom iso }⟩
  have hCurveLaws := curveDegreeLaws C
  obtain ⟨hEulerDef, hEulerIso, hEulerAdd, hEulerPow, hPowZero, hEulerTriv⟩ := hCurveLaws
  have hAdd : ∀ (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf S.scheme),
      LineBundleClass.intersectionNumber ℂ i
          (LineBundleClass.mk (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M)) =
        LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk L) +
          LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk M) := by
    intro L M
    rw [hDot (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M), hDot L, hDot M]
    have h1 : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L M)) =
        TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
          (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L)
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj M)) := by
      exact TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree_congr ℂ (hTensorIso L M).some
    rw [h1, hEulerAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp
    intro L L' h
    have e : TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L) =
          TauCeti.AlgebraicGeometry.InvertibleSheaf.eulerDegree ℂ
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback i).obj L') :=
      hEulerIso _ _ (hIsoPull L L' h)
    rw [hDot L, hDot L', e]
  · dsimp
    exact hAdd
  · dsimp
    intro L a
    have hpow : ∀ (b : ℕ), LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk (TauCeti.tensorPow L b)) = (b : ℤ) * LineBundleClass.intersectionNumber ℂ i (LineBundleClass.mk L) := by
      intro b
      induction b with
      | zero =>
        rw [TauCeti.tensorPow_zero, TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorUnit]
        simp [TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_one ℂ i]
      | succ n ih =>
        have hm : TauCeti.AlgebraicGeometry.LineBundleClass.mk (TauCeti.tensorPow L (n + 1)) =
            TauCeti.AlgebraicGeometry.LineBundleClass.mk
              (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct (TauCeti.tensorPow L n) L) := by
          rw [TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow,
            TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorProduct,
            TauCeti.AlgebraicGeometry.LineBundleClass.mk_tensorPow, pow_succ]
        rw [hm, hAdd (TauCeti.tensorPow L n) L, ih]
        push_cast
        ring
    exact hpow a
  · intro L
    exact TauCeti.tensorPow_zero L
  · dsimp
    exact TauCeti.AlgebraicGeometry.LineBundleClass.intersectionNumber_one ℂ i
