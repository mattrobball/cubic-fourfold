module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.actual_slice_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.kirwanMapX.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction
public import Mathlib.CategoryTheory.Action.Concrete

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped Manifold ContDiff MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

/-- The composite of the fibre inclusion at `λ = 0`, the finite Borel map of the
infinity-component inclusion, the finite Borel map of `pr₁ ∘ φ̂`, and the finite model
projection is the identity on `X`, whenever `pr₁ ∘ φ̂` is a left inverse of the
infinity-component inclusion on complex points. -/
theorem baseKirwanFibreCompId {X : Over S} {I : X.left.IdealSheafData}
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ)⟩)
    (q : ℕ) :
    letI : ModObj (Grp.X T) W[X,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    letI : MulAction ℂˣ (ComplexPoint X) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X)
    ∀ (hfix : ∀ (t : ℂˣ) (x : ComplexPoint X),
        Point.continuousMap g.infinityComponent (t • x) =
          t • Point.continuousMap g.infinityComponent x)
      (hφ : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
        Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline) (t • w) =
          t • Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline) w)
      (hpt : ∀ x : ComplexPoint X,
        Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)
          (Point.continuousMap g.infinityComponent x) = x),
      (((TopCat.ofHom
          { toFun := fun x => TauCeti.BalancedProduct.mk ℂˣ
              (E := ((Units.nonZeroSubMul ℂ (Fin (q + 1) → ℂ))))
              ⟨Pi.single 0 1, by
                change Pi.single 0 1 ≠ (0 : Fin (q + 1) → ℂ); simp⟩ x
            continuous_toFun := continuous_quotient_mk'.comp
              (continuous_const.prodMk continuous_id) } :
          TopCat.of (ComplexPoint X) ⟶ borelApproximation (ComplexPoint X) q) ≫
        borelApproximationMap (Point.continuousMap g.infinityComponent) hfix q) ≫
      (borelApproximationMap
        (Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)) hφ q ≫
        finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q)) =
      𝟙 (TopCat.of (ComplexPoint X)) := by
  intro hfix hφ hpt
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  have hfin : ∀ (e : Units.nonZeroSubMul ℂ (Fin (q + 1) → ℂ)) (y : ComplexPoint X),
      finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q
        (TauCeti.BalancedProduct.mk ℂˣ e y) = y :=
    fun e y => TauCeti.MulAction.orbitRelQuotientLift_mk (x := (e, y))
  apply ConcreteCategory.hom_ext
  intro x
  change finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q
    (borelApproximationMap
      (Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)) hφ q
      (borelApproximationMap (Point.continuousMap g.infinityComponent) hfix q
        (TauCeti.BalancedProduct.mk ℂˣ
          ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (q + 1) → ℂ); simp⟩ x))) = x
  rw [borelApproximationMap_mk, borelApproximationMap_mk, hfin, hpt]

/-- The base Kirwan restriction sends the base slice class `c_i` to its basis class on `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.base_kirwan_images.base_basis"]
theorem baseKirwanBasisImages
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
    ∀ q i, (kirwanMapX g q).hom (c.1 q i) = bX q i := by
  intro c q i
  show (kirwanMapX g q).hom
    ((actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).1 q i) = bX q i
  letI : ModObj (Grp.X T) W[X,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ Grp.X T) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI := complexPoint_continuousSMul W[X,I]
  letI : MulAction ℂˣ (ComplexPoint X) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X))
  letI := trivialTorusAction_continuousSMul (ComplexPoint X)
  have hφ : ∀ (t : ℂˣ) (w : ComplexPoint W[X,I]),
      Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline) (t • w) =
        t • Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline) w := by
    let lineAction := projectiveLineChartAction (k := ℂ) (index := Fin 1)
    let a := projectiveLineScalingProductAction X lineAction
    intro t w
    change Point.map (masterBlowupBlowdown X I ≫ fst X Pline) (t • w) =
      Point.map (masterBlowupBlowdown X I ≫ fst X Pline) w
    change (lift (ClosedPointAction.pointsEquiv.symm t) w ≫ g.action.smul) ≫
        masterBlowupBlowdown X I ≫ fst X Pline =
      w ≫ masterBlowupBlowdown X I ≫ fst X Pline
    have he : g.action.smul ≫ masterBlowupBlowdown X I =
        ((T).X ◁ masterBlowupBlowdown X I) ≫ a.smul :=
      (g.blowdown_equivariant).smul_hom
    have ha : a.smul ≫ fst X Pline = snd (T).X (X ⊗ Pline) ≫ fst X Pline := by
      change projectiveLineScalingProductMorphism X lineAction ≫ fst X Pline = _
      rw [projectiveLineScalingProductMorphism_def]
      exact lift_fst _ _
    calc
      _ = lift (ClosedPointAction.pointsEquiv.symm t) w ≫
          (g.action.smul ≫ masterBlowupBlowdown X I) ≫ fst X Pline := by
        simp only [Category.assoc]
      _ = _ := by
        rw [he]
        simp only [Category.assoc, ha, whiskerLeft_snd_assoc, lift_snd_assoc]
  have hfix0 : ∀ (t : ℂˣ) (x : ComplexPoint X),
      t • Point.map g.infinityComponent x = Point.map g.infinityComponent x := by
    intro t x
    let Z := Over.mk (I.subschemeι ≫ X.hom)
    let incl : X ⟶ (X ⨿ Bl[X,I]) ⨿ Z := Limits.coprod.inl ≫ Limits.coprod.inl
    let components := Limits.coprod.desc (Limits.coprod.desc g.infinityComponent g.special)
      g.centerComponent
    have hclosed : IsClosedImmersion components.left := g.fixed_closed
    have hmono : Mono components := Over.mono_of_mono_left components
    have hincl : incl ≫ components = g.infinityComponent := by
      simp [incl, components, Limits.coprod.inl_desc]
    have hfixed := (g.fixed_universal X g.infinityComponent).mpr
      ⟨incl, hincl, fun f hf => (cancel_mono components).mp (hf.trans hincl.symm)⟩
    change (Grp.X T ◁ g.infinityComponent) ≫ ModObj.smul (M := Grp.X T) (X := W[X,I]) =
      snd (Grp.X T) X ≫ g.infinityComponent at hfixed
    change lift (ClosedPointAction.pointsEquiv.symm t) (x ≫ g.infinityComponent) ≫
      ModObj.smul (M := Grp.X T) (X := W[X,I]) = x ≫ g.infinityComponent
    simpa only [Category.assoc, lift_whiskerLeft_assoc, lift_snd_assoc] using
      congrArg (fun f => lift (ClosedPointAction.pointsEquiv.symm t) x ≫ f) hfixed
  have hfix : ∀ (t : ℂˣ) (x : ComplexPoint X),
      Point.continuousMap g.infinityComponent (t • x) =
        t • Point.continuousMap g.infinityComponent x := by
    intro t x
    exact (hfix0 t x).symm
  have hcompS : g.infinityComponent ≫ (masterBlowupBlowdown X I ≫ fst X Pline) = 𝟙 X := by
    rw [← Category.assoc, g.infinity_over]
    exact lift_fst _ _
  have hpt : ∀ x : ComplexPoint X,
      Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)
        (Point.continuousMap g.infinityComponent x) = x := by
    intro x
    change Point.map (masterBlowupBlowdown X I ≫ fst X Pline)
      (Point.map g.infinityComponent x) = x
    change ((x ≫ g.infinityComponent) ≫ (masterBlowupBlowdown X I ≫ fst X Pline)) = x
    rw [Category.assoc x g.infinityComponent (masterBlowupBlowdown X I ≫ fst X Pline),
      hcompS, Category.comp_id]
  have hk := kirwanMapX_hom_apply g q
    ((actualSliceFamily X hX I r hr hcodim g h bX bZ hUnitX hUnitZ).1 q i) hfix
  have hc := actualSliceFamily_fst_apply X hX I r hr hcodim g h bX bZ hUnitX hUnitZ q i hφ
  rw [hk, hc]
  have hcomp : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        ((TopCat.ofHom
          { toFun := fun x => TauCeti.BalancedProduct.mk ℂˣ
              (E := ((Units.nonZeroSubMul ℂ (Fin (q + 1) → ℂ))))
              ⟨Pi.single 0 1, by
                change Pi.single 0 1 ≠ (0 : Fin (q + 1) → ℂ); simp⟩ x
            continuous_toFun := continuous_quotient_mk'.comp
              (continuous_const.prodMk continuous_id) } :
            TopCat.of (ComplexPoint X) ⟶ borelApproximation (ComplexPoint X) q) ≫
          borelApproximationMap (Point.continuousMap g.infinityComponent) hfix q) q).hom
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (borelApproximationMap
          (Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)) hφ q ≫
          finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q) q).hom (bX q i)) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        (((TopCat.ofHom
          { toFun := fun x => TauCeti.BalancedProduct.mk ℂˣ
              (E := ((Units.nonZeroSubMul ℂ (Fin (q + 1) → ℂ))))
              ⟨Pi.single 0 1, by
                change Pi.single 0 1 ≠ (0 : Fin (q + 1) → ℂ); simp⟩ x
            continuous_toFun := continuous_quotient_mk'.comp
              (continuous_const.prodMk continuous_id) } :
            TopCat.of (ComplexPoint X) ⟶ borelApproximation (ComplexPoint X) q) ≫
          borelApproximationMap (Point.continuousMap g.infinityComponent) hfix q) ≫
        (borelApproximationMap
          (Point.continuousMap (masterBlowupBlowdown X I ≫ fst X Pline)) hφ q ≫
          finiteModelProjection (ComplexPoint X) (fun _ _ => rfl) q)) q).hom (bX q i) := by
    conv_rhs => rw [TopCat.singularCohomologyMap_comp]
    rfl
  rw [hcomp]
  have hTop := baseKirwanFibreCompId g q hfix hφ hpt
  rw [hTop]
  have hid := TopCat.singularCohomologyMap_id (R := ModuleCat.of ℂ ℂ) (k := ℂ)
    (M := ModuleCat.of ℂ ℂ) (TopCat.of (ComplexPoint X)) q
  rw [hid]
  rfl

end HodgeAtoms
