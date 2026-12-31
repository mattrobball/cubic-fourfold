module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf.api
public import Mathlib.Geometry.Manifold.Diffeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_core_is_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.complex_point_map_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.scalar_pullback_bundle_diffeomorph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.pullback_frame_coordinate_unit

import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.Basic
import all TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
public import HodgeAtoms.Nodes.def.projective_variety
import Mathlib.RingTheory.RegularLocalRing.Defs

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens
open scoped Manifold ContDiff Bundle

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate change of the evaluated line bundle of an invertible sheaf is the evaluated
coordinate of one chosen frame in the other. -/
theorem generalAnalyticLineBundle_coordChange_eq {K : Type} [NontriviallyNormedField K]
    (Y : Over (Spec ↧K))
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (i j : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).I)
    (y : Point K Y) :
    (generalAnalyticLineBundle Y N).coordChange i j y =
      Point.evaluate
        ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i ⊓
          (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X j)
        (Scheme.Modules.trivializationCoordinate N.obj
          ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso j)
          (infLERight _ _)
          (N.obj.presheaf.map (infLELeft _ _).op
            (Scheme.Modules.trivializationGenerator N.obj
              ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).iso i))))
        y • ContinuousLinearMap.id K K := by
  classical
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj
  have h := Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul N.obj
    (t.iso i) (t.iso j) (infLELeft (t.X i) (t.X j)) (infLERight (t.X i) (t.X j))
  obtain ⟨_, _, hlimit⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator N.obj
    (t.iso j) (infLERight (t.X i) (t.X j))
    (N.obj.presheaf.map (infLELeft (t.X i) (t.X j)).op
      (Scheme.Modules.trivializationGenerator N.obj (t.iso i)))
  have hc : Scheme.Modules.trivializationCoordinate N.obj (t.iso j) (infLERight (t.X i) (t.X j))
      (N.obj.presheaf.map (infLELeft (t.X i) (t.X j)).op
        (Scheme.Modules.trivializationGenerator N.obj (t.iso i))) =
      (h.exists.choose : Γ(Y.left, t.X i ⊓ t.X j)) :=
    (hlimit _ (Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      N.obj (t.iso j) (infLERight (t.X i) (t.X j)) _)).trans
      (hlimit _ h.exists.choose_spec).symm
  rw [hc, generalAnalyticLineBundle_eq]
  rfl

/-- Changing a rank-one frame multiplies the evaluated coordinate of a section by the evaluated
change of frame. -/
theorem evaluate_frameCoordinate_change {R : Type} [CommRing R] [IsLocalRing R]
    {X : Over (Spec ↧R)} (N : X.left.Modules)
    {V₁ V₂ A : X.left.Opens}
    (e₁ : SheafOfModules.free (R := X.left.ringCatSheaf.over V₁) PUnit ≅ N.over V₁)
    (e₂ : SheafOfModules.free (R := X.left.ringCatSheaf.over V₂) PUnit ≅ N.over V₂)
    (h₁ : A ⟶ V₁) (h₂ : A ⟶ V₂) (q : Γ(N, A)) (z : Point R X)
    (hz : z ∈ Point.overOpen A) :
    Point.evaluate A (Scheme.Modules.trivializationCoordinate N e₂ h₂ q) z =
      Point.evaluate (V₁ ⊓ V₂)
        (Scheme.Modules.trivializationCoordinate N e₂ (infLERight V₁ V₂)
          (N.presheaf.map (infLELeft V₁ V₂).op (Scheme.Modules.trivializationGenerator N e₁))) z *
      Point.evaluate A (Scheme.Modules.trivializationCoordinate N e₁ h₁ q) z := by
  let l : A ⟶ V₁ ⊓ V₂ := homOfLE (le_inf h₁.le h₂.le)
  let x := N.presheaf.map (infLELeft V₁ V₂).op (Scheme.Modules.trivializationGenerator N e₁)
  have hx : N.presheaf.map h₁.op (Scheme.Modules.trivializationGenerator N e₁) =
      N.presheaf.map l.op x := by
    simp only [x]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  have hc := Scheme.Modules.trivializationCoordinate_map N e₂ (infLERight V₁ V₂) l x
  rw [show l ≫ infLERight V₁ V₂ = h₂ from Subsingleton.elim _ _] at hc
  have hq := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator N e₁ h₁ q
  have hmul (a b : Γ(X.left, A)) :
      Point.evaluate A (a * b) z = Point.evaluate A a z * Point.evaluate A b z := by
    simp only [← Point.evaluationHom_apply A ⟨z, hz⟩, map_mul]
  have hres := Point.evaluate_res (show A ≤ V₁ ⊓ V₂ from l.le)
    (Scheme.Modules.trivializationCoordinate N e₂ (infLERight V₁ V₂) x) z hz
  calc
    _ = Point.evaluate A (Scheme.Modules.trivializationCoordinate N e₁ h₁ q *
          X.left.presheaf.map l.op
            (Scheme.Modules.trivializationCoordinate N e₂ (infLERight V₁ V₂) x)) z := by
      congr 1
      conv_lhs => rw [hq, LinearEquiv.map_smul, hx, hc, smul_eq_mul]
    _ = _ := by
      rw [hmul, mul_comm]
      exact congrArg (· * _) hres.symm

set_option backward.isDefEq.respectTransparency false in
/-- The evaluated coordinate, in a frame of `f^* M`, of the pullback of a section `s` of `M` is the
value of the coordinate of `s` at the image point times the evaluated coordinate of the pulled-back
generator. -/
theorem evaluate_pullbackFrameCoordinate {X Y : Over (Spec ↧ℂ)} (f : X ⟶ Y) (M : Y.left.Modules)
    {V U : Y.left.Opens}
    (e : SheafOfModules.free (R := Y.left.ringCatSheaf.over V) PUnit ≅ M.over V)
    (hU : U ⟶ V) (s : Γ(M, U)) {V' A : X.left.Opens}
    (e' : SheafOfModules.free (R := X.left.ringCatSheaf.over V') PUnit ≅
      ((Scheme.Modules.pullback f.left).obj M).over V')
    (hA : A ⟶ f.left ⁻¹ᵁ U) (hA' : A ⟶ V') (z : ComplexPoint X) (hz : z ∈ Point.overOpen A) :
    Point.evaluate A (Scheme.Modules.trivializationCoordinate _ e' hA'
      (((Scheme.Modules.pullback f.left).obj M).presheaf.map hA.op
        (((Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app M).app U s))) z =
      Point.evaluate U (Scheme.Modules.trivializationCoordinate M e hU s) (Point.map f z) *
      Point.evaluate (f.left ⁻¹ᵁ V ⊓ V')
        (Scheme.Modules.trivializationCoordinate _ e' (infLERight (f.left ⁻¹ᵁ V) V')
          (((Scheme.Modules.pullback f.left).obj M).presheaf.map (infLELeft (f.left ⁻¹ᵁ V) V').op
            (((Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app M).app V
              (Scheme.Modules.trivializationGenerator M e)))) z := by
  let N := (Scheme.Modules.pullback f.left).obj M
  let u := (Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app M
  let gen := Scheme.Modules.trivializationGenerator M e
  let a := Scheme.Modules.trivializationCoordinate M e hU s
  let hUV : f.left ⁻¹ᵁ U ⟶ f.left ⁻¹ᵁ V := (Opens.map f.left.base).map hU
  let q : Γ(N, f.left ⁻¹ᵁ V ⊓ V') := N.presheaf.map (infLELeft (f.left ⁻¹ᵁ V) V').op (u.app V gen)
  let l : A ⟶ f.left ⁻¹ᵁ V ⊓ V' := homOfLE (le_inf (hA.le.trans hUV.le) hA'.le)
  have hs : s = a • M.presheaf.map hU.op gen :=
    Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator M e hU s
  have hnat : u.app U (M.presheaf.map hU.op gen) = N.presheaf.map hUV.op (u.app V gen) :=
    ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map u).naturality_apply hU.op gen
  have hsec : N.presheaf.map hA.op (u.app U s) =
      X.left.presheaf.map hA.op (f.left.app U a) • N.presheaf.map l.op q := by
    conv_lhs => rw [hs]
    have hsm : u.app U (a • M.presheaf.map hU.op gen) =
        (show Γ(N, f.left ⁻¹ᵁ U) from
          f.left.app U a • (show Γ(N, f.left ⁻¹ᵁ U) from u.app U (M.presheaf.map hU.op gen))) :=
      Scheme.Modules.Hom.app_smul u a _
    rw [hsm, hnat, Scheme.Modules.map_smul]
    congr 1
    simp only [q]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp]
    rfl
  have hc := Scheme.Modules.trivializationCoordinate_map N e' (infLERight (f.left ⁻¹ᵁ V) V') l q
  rw [show l ≫ infLERight (f.left ⁻¹ᵁ V) V' = hA' from Subsingleton.elim _ _] at hc
  have hmul (b c : Γ(X.left, A)) :
      Point.evaluate A (b * c) z = Point.evaluate A b z * Point.evaluate A c z := by
    simp only [← Point.evaluationHom_apply A ⟨z, hz⟩, map_mul]
  have hres₁ := Point.evaluate_res (show A ≤ f.left ⁻¹ᵁ U from hA.le) (f.left.app U a) z hz
  have hres₂ := Point.evaluate_res (show A ≤ f.left ⁻¹ᵁ V ⊓ V' from l.le)
    (Scheme.Modules.trivializationCoordinate N e' (infLERight (f.left ⁻¹ᵁ V) V') q) z hz
  calc
    _ = Point.evaluate A (X.left.presheaf.map hA.op (f.left.app U a) *
          X.left.presheaf.map l.op
            (Scheme.Modules.trivializationCoordinate N e' (infLERight (f.left ⁻¹ᵁ V) V') q)) z := by
      congr 1
      change Scheme.Modules.trivializationCoordinate N e' hA' (N.presheaf.map hA.op (u.app U s)) = _
      rw [hsec, LinearEquiv.map_smul, hc, smul_eq_mul]
    _ = _ := by
      rw [hmul, Point.evaluate_map f U a z]
      exact congrArg₂ (· * ·) hres₁.symm hres₂.symm

set_option backward.isDefEq.respectTransparency false in
/-- The value at a point of the holomorphic section realizing an algebraic section does not change
when the algebraic section is restricted to a smaller open containing the point. -/
theorem holomorphicSectionSheaf_realized_res
    (Y : Over (Spec ↧ℂ)) (d : ℕ) [SmoothOfRelativeDimension d Y.hom]
    (hT2 : T2Space (ComplexPoint Y)) (hsc : SecondCountableTopology (ComplexPoint Y))
    {ι : Type} (Z : VectorBundleCore ℂ (ComplexPoint Y) ℂ ι)
    (hZ : ContMDiffVectorBundle ω ℂ Z.Fiber 𝓘(ℂ, Fin d → ℂ))
    (a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    [(Opens.map a).IsContinuous (Opens.grothendieckTopology Y.left)
      (Opens.grothendieckTopology (ComplexPoint Y))]
    (φ : Y.left.ringCatSheaf ⟶
      ((Opens.map a).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left) (Opens.grothendieckTopology (ComplexPoint Y))).obj
          ((sheafCompose (Opens.grothendieckTopology (ComplexPoint Y))
            (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint Y))))
    (P : Y.left.Modules)
    (T : P ⟶ (SheafOfModules.pushforward.{0} φ).obj
      (@holomorphicSectionSheaf d (ComplexPoint Y) inferInstance inferInstance inferInstance
        hT2 hsc ℂ inferInstance inferInstance inferInstance ι Z hZ))
    {U' U : Y.left.Opens} (i : U' ⟶ U) (s : Γ(P, U)) (z : ComplexPoint Y)
    (hz' : a z ∈ U') (hz : a z ∈ U) :
    TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
        (T.val.app (op U') (P.presheaf.map i.op s)) ⟨z, hz'⟩ =
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
        (T.val.app (op U) s) ⟨z, hz⟩ := by
  have h := ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map T).naturality_apply
    i.op s
  exact congrArg (fun r => TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Z.Fiber
    (U := op ((Opens.map a).obj U')) r ⟨z, hz'⟩) h

/-- For every algebraic invertible sheaf `L` on `Y`, under the bundle realizations of `L^an` and `(f^* L)^an` as holomorphic section sheaves of the evaluated line bundles, the frame-characterized comparison isomorphism `(f^* L)^an ≅ (f^an)^*(L^an)` is induced by a holomorphic isomorphism of total spaces from the pullback bundle `(Point.map f)^* E_L` to `E_{f^* L}` over the identity of `X(ℂ)`, which sends the pulled-back value of each realized local section to the realized value of its image. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pullback_analytification_natural_isomorphism.holomorphy"]
theorem pullbackAnalytification_holomorphic
    (X : Over (Spec ↧ℂ))
    (Y : Over (Spec ↧ℂ))
    (d : ℕ)
    (e : ℕ)
    [SmoothOfRelativeDimension d X.hom]
    (hX : «def.projective_variety» X.left X.hom)
    (aX : TopCat.of (ComplexPoint X) ⟶ X.left.toTopCat)
    (haX : ∀ z, aX z = Point.underlying (Point.map (𝟙 X) z))
    [hSiteX : (Opens.map aX).IsContinuous (Opens.grothendieckTopology X.left) (Opens.grothendieckTopology (ComplexPoint X))]
    (φX : X.left.ringCatSheaf ⟶
      ((Opens.map aX).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology X.left) (Opens.grothendieckTopology (ComplexPoint X))).obj
          ((sheafCompose (Opens.grothendieckTopology (ComplexPoint X)) (forget₂ CommRingCat RingCat)).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X))))
    (hφX : ∀ (U : X.left.Opens) (s : Γ(X.left, U))
      (z : ComplexPoint X) (hz : aX z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op ((Opens.map aX).obj U))
        (φX.hom.app (op U) s) ⟨z, hz⟩ = Point.evaluate U s (Point.map (𝟙 X) z))
    [hAdjX : (SheafOfModules.pushforward.{0} φX).IsRightAdjoint]
    [SmoothOfRelativeDimension e Y.hom]
    (hY : «def.projective_variety» Y.left Y.hom)
    (aY : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat)
    (haY : ∀ z, aY z = Point.underlying (Point.map (𝟙 Y) z))
    [hSiteY : (Opens.map aY).IsContinuous (Opens.grothendieckTopology Y.left) (Opens.grothendieckTopology (ComplexPoint Y))]
    (φY : Y.left.ringCatSheaf ⟶
      ((Opens.map aY).sheafPushforwardContinuous RingCat
        (Opens.grothendieckTopology Y.left) (Opens.grothendieckTopology (ComplexPoint Y))).obj
          ((sheafCompose (Opens.grothendieckTopology (ComplexPoint Y)) (forget₂ CommRingCat RingCat)).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) (ComplexPoint Y))))
    (hφY : ∀ (U : Y.left.Opens) (s : Γ(Y.left, U))
      (z : ComplexPoint Y) (hz : aY z ∈ U),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin e → ℂ) _ (op ((Opens.map aY).obj U))
        (φY.hom.app (op U) s) ⟨z, hz⟩ = Point.evaluate U s (Point.map (𝟙 Y) z))
    [hAdjY : (SheafOfModules.pushforward.{0} φY).IsRightAdjoint]
    (f : X ⟶ Y)
    (F : Opens (ComplexPoint Y) ⥤ Opens (ComplexPoint X))
    (hF : ∀ V : Opens (ComplexPoint Y),
      ((F.obj V : Opens (ComplexPoint X)) : Set (ComplexPoint X)) =
        Point.map f ⁻¹' (V : Set (ComplexPoint Y)))
    [hSiteF : F.IsContinuous (Opens.grothendieckTopology (ComplexPoint Y)) (Opens.grothendieckTopology (ComplexPoint X))]
    (φF : ((sheafCompose (Opens.grothendieckTopology (ComplexPoint Y)) (forget₂ CommRingCat RingCat)).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) (ComplexPoint Y))) ⟶
      (F.sheafPushforwardContinuous RingCat (Opens.grothendieckTopology (ComplexPoint Y)) (Opens.grothendieckTopology (ComplexPoint X))).obj
        ((sheafCompose (Opens.grothendieckTopology (ComplexPoint X)) (forget₂ CommRingCat RingCat)).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X))))
    (hφF : ∀ (V : Opens (ComplexPoint Y)) (t : (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin e → ℂ) (ComplexPoint Y)).obj.obj (op V))
      (z : ComplexPoint X) (hz : z ∈ F.obj V) (hz' : Point.map f z ∈ V),
      TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) _ (op (F.obj V)) (φF.hom.app (op V) t) ⟨z, hz⟩ =
        TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin e → ℂ) _ (op (V)) t ⟨Point.map f z, hz'⟩)
    [hAdjF : (SheafOfModules.pushforward.{0} φF).IsRightAdjoint]
    (η : (Scheme.Modules.pullback f.left ⋙ SheafOfModules.pullback.{0} φX) ≅
      (SheafOfModules.pullback.{0} φY ⋙ SheafOfModules.pullback.{0} φF))
    (hη : (∀ (L : Y.left.Modules) (U : Y.left.Opens) (s : Γ(L, U)) (V : Opens (ComplexPoint X))
      (h₁ : V ≤ (Opens.map aX).obj (f.left ⁻¹ᵁ U)) (h₂ : V ≤ F.obj ((Opens.map aY).obj U)),
      (η.hom.app L).val.app (op V)
        (((SheafOfModules.pullback.{0} φX).obj ((Scheme.Modules.pullback f.left).obj L)).val.map (homOfLE h₁).op
          (((Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app L ≫
            (Scheme.Modules.pushforward f.left).map
              ((SheafOfModules.pullbackPushforwardAdjunction.{0} φX).unit.app
                ((Scheme.Modules.pullback f.left).obj L))).val.app (op U) s)) =
      ((SheafOfModules.pullback.{0} φF).obj ((SheafOfModules.pullback.{0} φY).obj L)).val.map (homOfLE h₂).op
        (((SheafOfModules.pullbackPushforwardAdjunction.{0} φY).unit.app L ≫
          (SheafOfModules.pushforward.{0} φY).map
            ((SheafOfModules.pullbackPushforwardAdjunction.{0} φF).unit.app
              ((SheafOfModules.pullback.{0} φY).obj L))).val.app (op U) s)))
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (hT2Y : T2Space (ComplexPoint Y))
    (hscY : SecondCountableTopology (ComplexPoint Y))
    (hEY : ContMDiffVectorBundle ω ℂ (generalAnalyticLineBundle Y L).Fiber 𝓘(ℂ, Fin e → ℂ))
    (eY : (SheafOfModules.pullback.{0} φY).obj L.obj ≅
      @holomorphicSectionSheaf e (ComplexPoint Y) inferInstance inferInstance
        inferInstance hT2Y hscY ℂ inferInstance inferInstance inferInstance
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).I (generalAnalyticLineBundle Y L) hEY)
    (heY : ∀ (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).I) (U : Y.left.Opens) (hU : U ≤ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).X i)
      (s : Γ(L.obj, U)) (z : ComplexPoint Y) (hz : aY z ∈ U),
      ((generalAnalyticLineBundle Y L).localTriv i (⟨z,
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin e → ℂ) ℂ (generalAnalyticLineBundle Y L).Fiber
          (((SheafOfModules.pullbackPushforwardAdjunction.{0} φY).unit.app L.obj ≫ (SheafOfModules.pushforward.{0} φY).map eY.hom).val.app (op U) s)
          ⟨z, hz⟩⟩ :
          Bundle.TotalSpace ℂ (generalAnalyticLineBundle Y L).Fiber)).2 =
        Point.evaluate U (Scheme.Modules.trivializationCoordinate L.obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj).iso i)
          (homOfLE hU) s) (Point.map (𝟙 Y) z))
    (hT2X : T2Space (ComplexPoint X))
    (hscX : SecondCountableTopology (ComplexPoint X))
    (hEX : ContMDiffVectorBundle ω ℂ (generalAnalyticLineBundle X ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber 𝓘(ℂ, Fin d → ℂ))
    (eX : (SheafOfModules.pullback.{0} φX).obj ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).obj ≅
      @holomorphicSectionSheaf d (ComplexPoint X) inferInstance inferInstance
        inferInstance hT2X hscX ℂ inferInstance inferInstance inferInstance
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).obj).I (generalAnalyticLineBundle X ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)) hEX)
    (heX : ∀ (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).obj).I) (U : X.left.Opens) (hU : U ≤ (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).obj).X i)
      (s : Γ(((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).obj, U)) (z : ComplexPoint X) (hz : aX z ∈ U),
      ((generalAnalyticLineBundle X ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).localTriv i (⟨z,
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ (generalAnalyticLineBundle X ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber
          (((SheafOfModules.pullbackPushforwardAdjunction.{0} φX).unit.app ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).obj ≫ (SheafOfModules.pushforward.{0} φX).map eX.hom).val.app (op U) s)
          ⟨z, hz⟩⟩ :
          Bundle.TotalSpace ℂ (generalAnalyticLineBundle X ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber)).2 =
        Point.evaluate U (Scheme.Modules.trivializationCoordinate ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).obj ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L).obj).iso i)
          (homOfLE hU) s) (Point.map (𝟙 X) z)) :
    ∃ Φ : Diffeomorph ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ)) ((𝓘(ℂ, Fin d → ℂ)).prod 𝓘(ℂ))
        (Bundle.TotalSpace ℂ ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ (generalAnalyticLineBundle Y L).Fiber)) (Bundle.TotalSpace ℂ (generalAnalyticLineBundle X ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber) ω,
      (∀ p, (Φ p).proj = p.proj) ∧
      ∀ (U : Y.left.Opens) (s : Γ(L.obj, U)) (z : ComplexPoint X)
        (hzY : aY (Point.map f z) ∈ U) (hzX : z ∈ (F.obj ((Opens.map aY).obj U))),
        Φ (⟨z, TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin e → ℂ) ℂ (generalAnalyticLineBundle Y L).Fiber
          (((SheafOfModules.pullbackPushforwardAdjunction.{0} φY).unit.app L.obj ≫ (SheafOfModules.pushforward.{0} φY).map eY.hom).val.app (op U) s)
          ⟨Point.map f z, hzY⟩⟩ :
            Bundle.TotalSpace ℂ ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ (generalAnalyticLineBundle Y L).Fiber)) =
          (⟨z, TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ (generalAnalyticLineBundle X ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber
          (((η.inv.app L.obj ≫ eX.hom).val.app (op (F.obj ((Opens.map aY).obj U)))) (((SheafOfModules.pullbackPushforwardAdjunction.{0} φY).unit.app L.obj ≫
              (SheafOfModules.pushforward.{0} φY).map
                ((SheafOfModules.pullbackPushforwardAdjunction.{0} φF).unit.app
                  ((SheafOfModules.pullback.{0} φY).obj L.obj))).val.app (op U) s))
          ⟨z, hzX⟩⟩ :
            Bundle.TotalSpace ℂ (generalAnalyticLineBundle X ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L)).Fiber) := by
  classical
  have : AlgebraicGeometry.IsIntegral X.left := hX.1
  have : AlgebraicGeometry.IsIntegral Y.left := hY.1
  have : IsProjective X.hom := hX.2
  have : IsProjective Y.hom := hY.2
  have hfhol : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω
      (Point.map f : ComplexPoint X → ComplexPoint Y) :=
    (complex_point_map_holomorphic (d := d) (e := e) f).1
  let L' := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback f.left).obj L
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L.obj
  let t' := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L'.obj
  let Zc := generalAnalyticLineBundle Y L
  let Wc := generalAnalyticLineBundle X L'
  have hZc : Zc.IsContMDiff 𝓘(ℂ, Fin e → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic Y L).1 e
  have hWc : Wc.IsContMDiff 𝓘(ℂ, Fin d → ℂ) ω :=
    (algebraicLineBundleCore_isHolomorphic X L').1 d
  have hPull : ContMDiffVectorBundle ω ℂ
      ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ Zc.Fiber)
      𝓘(ℂ, Fin d → ℂ) := (algebraicLineBundleCore_isHolomorphic Y L).2 X f d
  let N := (Scheme.Modules.pullback f.left).obj L.obj
  let u := (Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app L.obj
  let cc (i : t.I) (j : t'.I) : Γ(X.left, f.left ⁻¹ᵁ t.X i ⊓ t'.X j) :=
    Scheme.Modules.trivializationCoordinate N (t'.iso j) (infLERight (f.left ⁻¹ᵁ t.X i) (t'.X j))
      (N.presheaf.map (infLELeft (f.left ⁻¹ᵁ t.X i) (t'.X j)).op
        (u.app (t.X i) (Scheme.Modules.trivializationGenerator L.obj (t.iso i))))
  let coeff (i : t.I) (j : t'.I) (z : ComplexPoint X) : ℂ :=
    Point.evaluate (f.left ⁻¹ᵁ t.X i ⊓ t'.X j) (cc i j) z
  have hmapid (z : ComplexPoint X) : Point.map (𝟙 X) z = z := Category.comp_id z
  have hmapidY (z : ComplexPoint Y) : Point.map (𝟙 Y) z = z := Category.comp_id z
  have hsmooth : ∀ i j, ContMDiffOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, ℂ) ω (coeff i j)
      ((Point.map f) ⁻¹' Zc.baseSet i ∩ Wc.baseSet j) := by
    intro i j
    let Ω : X.left.Opens := f.left ⁻¹ᵁ t.X i ⊓ t'.X j
    let V : Opens (ComplexPoint X) := (Opens.map aX).obj Ω
    let raw := ConcreteCategory.hom (φX.hom.app (op Ω)) (cc i j)
    have hmd : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω
        (TauCeti.holomorphicStructureSheaf.toFun 𝓘(ℂ, Fin d → ℂ) (ComplexPoint X) (op V) raw) := by
      simpa [TauCeti.holomorphicStructureSheaf.toFun] using
        (show C^ω⟮𝓘(ℂ, Fin d → ℂ), V; ℂ⟯ from raw).contMDiff
    have hsec : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ) ω (fun z : V => coeff i j z.1) :=
      hmd.congr fun z => ((hφX Ω (cc i j) z.1 z.2).trans
        (congrArg (Point.evaluate Ω (cc i j)) (hmapid z.1))).symm
    intro z hz
    have hzV : z ∈ V := by
      change aX z ∈ Ω
      rw [haX, hmapid]
      simp only [Zc, Wc, generalAnalyticLineBundle_eq] at hz
      exact ⟨hz.1, hz.2⟩
    apply ContMDiffAt.contMDiffWithinAt
    rw [← contMDiffAt_subtype_iff (U := V) (x := ⟨z, hzV⟩)]
    exact hsec ⟨z, hzV⟩
  have hne : ∀ i j x, Point.map f x ∈ Zc.baseSet i → x ∈ Wc.baseSet j → coeff i j x ≠ 0 := by
    intro i j x hi hj
    let Ω : X.left.Opens := f.left ⁻¹ᵁ t.X i ⊓ t'.X j
    have hpt (q : ↥(Spec ↧ℂ)) : x.left q = x.underlying := by
      have hq : q = IsLocalRing.closedPoint ℂ := Subsingleton.elim _ _
      rw [hq]
      rfl
    simp only [Zc, Wc, generalAnalyticLineBundle_eq] at hi hj
    have hunit := pullbackFrameCoordinate_isUnit x.left f.left L.obj (t.iso i)
      (fun q => by rw [hpt]; exact hi) (t'.iso j)
    have hxΩ : x ∈ Point.overOpen Ω := ⟨hi, hj⟩
    have hbo : x ∈ Point.overOpen (X.left.basicOpen (cc i j)) := by
      have hpre : x.left ⁻¹ᵁ X.left.basicOpen (cc i j) = x.left ⁻¹ᵁ Ω := by
        rw [Scheme.preimage_basicOpen]
        exact Scheme.basicOpen_of_isUnit _ hunit
      let q0 : ↥(Spec ↧ℂ) := IsLocalRing.closedPoint ℂ
      have hq : q0 ∈ x.left ⁻¹ᵁ Ω := by
        change x.left q0 ∈ Ω
        rw [hpt]
        exact hxΩ
      rw [← hpre] at hq
      have hmem : x.left q0 ∈ X.left.basicOpen (cc i j) := hq
      rw [hpt] at hmem
      exact hmem
    exact ((Point.mem_overOpen_basicOpen_iff_isUnit_evaluate (cc i j) x hxΩ).mp hbo).ne_zero
  have hcompat : ∀ i i' j j' x, Point.map f x ∈ Zc.baseSet i → Point.map f x ∈ Zc.baseSet i' →
      x ∈ Wc.baseSet j → x ∈ Wc.baseSet j' → ∀ v : ℂ,
      Wc.coordChange j j' x (coeff i j x * v) =
        coeff i' j' x * Zc.coordChange i i' (Point.map f x) v := by
    intro i i' j j' x hi hi' hj hj' v
    let U₀ : Y.left.Opens := t.X i ⊓ t.X i'
    let A : X.left.Opens := f.left ⁻¹ᵁ U₀ ⊓ (t'.X j ⊓ t'.X j')
    let hAU : A ⟶ f.left ⁻¹ᵁ U₀ := homOfLE inf_le_left
    let hAj : A ⟶ t'.X j := homOfLE (inf_le_right.trans inf_le_left)
    let hAj' : A ⟶ t'.X j' := homOfLE (inf_le_right.trans inf_le_right)
    let s₀ : Γ(L.obj, U₀) := L.obj.presheaf.map (infLELeft (t.X i) (t.X i')).op
      (Scheme.Modules.trivializationGenerator L.obj (t.iso i))
    let q : Γ(N, A) := N.presheaf.map hAU.op (u.app U₀ s₀)
    have hxA : x ∈ Point.overOpen A := by
      simp only [Zc, Wc, generalAnalyticLineBundle_eq] at hi hi' hj hj'
      exact ⟨⟨hi, hi'⟩, hj, hj'⟩
    have hfx : Point.map f x ∈ Point.overOpen U₀ := by
      simp only [Zc, generalAnalyticLineBundle_eq] at hi hi'
      exact ⟨hi, hi'⟩
    have k1 : Point.evaluate A (Scheme.Modules.trivializationCoordinate N (t'.iso j) hAj q) x =
        Point.evaluate U₀ (Scheme.Modules.trivializationCoordinate L.obj (t.iso i)
          (infLELeft (t.X i) (t.X i')) s₀) (Point.map f x) * coeff i j x :=
      evaluate_pullbackFrameCoordinate f L.obj (t.iso i) (infLELeft (t.X i) (t.X i')) s₀
        (t'.iso j) hAU hAj x hxA
    have k1' : Point.evaluate A (Scheme.Modules.trivializationCoordinate N (t'.iso j') hAj' q) x =
        Point.evaluate U₀ (Scheme.Modules.trivializationCoordinate L.obj (t.iso i')
          (infLERight (t.X i) (t.X i')) s₀) (Point.map f x) * coeff i' j' x :=
      evaluate_pullbackFrameCoordinate f L.obj (t.iso i') (infLERight (t.X i) (t.X i')) s₀
        (t'.iso j') hAU hAj' x hxA
    have k2 := evaluate_frameCoordinate_change N (t'.iso j) (t'.iso j') hAj hAj' q x hxA
    have hone : Point.evaluate U₀ (Scheme.Modules.trivializationCoordinate L.obj (t.iso i)
        (infLELeft (t.X i) (t.X i')) s₀) (Point.map f x) = 1 := by
      simp only [s₀]
      rw [Scheme.Modules.trivializationCoordinate_map_trivializationGenerator]
      exact (Point.evaluationHom_apply U₀ ⟨_, hfx⟩ 1).symm.trans
        (map_one (Point.evaluationHom U₀ ⟨_, hfx⟩).hom)
    rw [hone, one_mul] at k1
    rw [k1] at k2
    have key := k2.symm.trans k1'
    refine (congrArg (fun T : ℂ →L[ℂ] ℂ => T (coeff i j x * v))
      (generalAnalyticLineBundle_coordChange_eq X L' j j' x)).trans ?_
    refine Eq.trans ?_ (congrArg (fun T : ℂ →L[ℂ] ℂ => coeff i' j' x * T v)
      (generalAnalyticLineBundle_coordChange_eq Y L i i' (Point.map f x))).symm
    exact (mul_assoc _ _ _).symm.trans ((congrArg (· * v) key).trans
      ((congrArg (· * v) (mul_comm _ _)).trans (mul_assoc _ _ _)))
  obtain ⟨Φ, hΦ⟩ := pullbackBundle_diffeomorph_of_scalarCoefficients X Y f d e hfhol Zc Wc
    coeff hsmooth hne hcompat
  refine ⟨Φ, ?_, ?_⟩
  · intro p
    exact congrArg Prod.fst (hΦ (Zc.indexAt (Point.map f p.proj)) (Wc.indexAt p.proj) p
      (Zc.mem_baseSet_at _) (Wc.mem_baseSet_at _))
  · intro U s z hzY hzX
    let i := Zc.indexAt (Point.map f z)
    let j := Wc.indexAt z
    have hi : Point.map f z ∈ Zc.baseSet i := Zc.mem_baseSet_at _
    have hj : z ∈ Wc.baseSet j := Wc.mem_baseSet_at _
    have hazX : aX z = z.underlying := by rw [haX, hmapid]
    have hazY : aY (Point.map f z) = (Point.map f z).underlying := by rw [haY, hmapidY]
    have hzU : f.left z.underlying ∈ U := by
      have h : (Point.map f z).underlying ∈ U := hazY ▸ hzY
      exact h
    let U₀ : Y.left.Opens := U ⊓ t.X i
    let sU : Γ(L.obj, U₀) := L.obj.presheaf.map (infLELeft U (t.X i)).op s
    let A : X.left.Opens := f.left ⁻¹ᵁ U₀ ⊓ t'.X j
    let hAU₀ : A ⟶ f.left ⁻¹ᵁ U₀ := homOfLE inf_le_left
    let hAU : A ⟶ f.left ⁻¹ᵁ U := homOfLE (inf_le_left.trans fun _ hx => hx.1)
    let hAj : A ⟶ t'.X j := homOfLE inf_le_right
    let q : Γ(N, A) := N.presheaf.map hAU₀.op (u.app U₀ sU)
    have hzA : z ∈ Point.overOpen A := by
      have hi' : Point.map f z ∈ Point.overOpen (t.X i) := by
        have h := hi; simp only [Zc, generalAnalyticLineBundle_eq] at h; exact h
      have hj' : z ∈ Point.overOpen (t'.X j) := by
        have h := hj; simp only [Wc, generalAnalyticLineBundle_eq] at h; exact h
      exact ⟨⟨hzU, hi'⟩, hj'⟩
    have hq : q = N.presheaf.map hAU.op (u.app U s) := by
      have hnat : u.app U₀ sU =
          N.presheaf.map ((Opens.map f.left.base).map (infLELeft U (t.X i))).op (u.app U s) :=
        ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map u).naturality_apply
          (infLELeft U (t.X i)).op s
      have hcomp : ((Opens.map f.left.base).map (infLELeft U (t.X i))).op ≫ hAU₀.op = hAU.op :=
        Subsingleton.elim _ _
      simp only [q]
      rw [hnat, ← hcomp, N.presheaf.map_comp]
      rfl
    have hkey : Point.evaluate A (Scheme.Modules.trivializationCoordinate N (t'.iso j) hAj q) z =
        Point.evaluate U₀ (Scheme.Modules.trivializationCoordinate L.obj (t.iso i)
          (homOfLE inf_le_right) sU) (Point.map f z) * coeff i j z :=
      evaluate_pullbackFrameCoordinate f L.obj (t.iso i) (homOfLE inf_le_right) sU
        (t'.iso j) hAU₀ hAj z hzA
    let TY := (SheafOfModules.pullbackPushforwardAdjunction.{0} φY).unit.app L.obj ≫
      (SheafOfModules.pushforward.{0} φY).map eY.hom
    let TX := (SheafOfModules.pullbackPushforwardAdjunction.{0} φX).unit.app L'.obj ≫
      (SheafOfModules.pushforward.{0} φX).map eX.hom
    have hzU₀Y : aY (Point.map f z) ∈ U₀ := ⟨hzY, by
      rw [hazY]
      have h := hi; simp only [Zc, generalAnalyticLineBundle_eq] at h; exact h⟩
    have hRes := holomorphicSectionSheaf_realized_res Y e hT2Y hscY Zc hEY aY φY L.obj TY
      (infLELeft U (t.X i)) s (Point.map f z) hzU₀Y hzY
    have hRcoord : (Zc.localTriv i (⟨Point.map f z,
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin e → ℂ) ℂ Zc.Fiber
          (TY.val.app (op U) s) ⟨Point.map f z, hzY⟩⟩ : Bundle.TotalSpace ℂ Zc.Fiber)).2 =
        Point.evaluate U₀ (Scheme.Modules.trivializationCoordinate L.obj (t.iso i)
          (homOfLE inf_le_right) sU) (Point.map f z) :=
      (congrArg (fun v : Zc.Fiber (Point.map f z) =>
        (Zc.localTriv i (⟨Point.map f z, v⟩ : Bundle.TotalSpace ℂ Zc.Fiber)).2) hRes.symm).trans
        ((heY i U₀ inf_le_right sU (Point.map f z) hzU₀Y).trans
          (congrArg (Point.evaluate U₀ _) (hmapidY _)))
    have hzAX : aX z ∈ A := by
      rw [hazX]
      exact hzA
    have hzfU : aX z ∈ f.left ⁻¹ᵁ U := by
      rw [hazX]
      exact hzU
    have hXcoord := heX j A inf_le_right q z hzAX
    have hXres := holomorphicSectionSheaf_realized_res X d hT2X hscX Wc hEX aX φX L'.obj TX
      hAU (u.app U s) z hzAX hzfU
    let V₀ : Opens (ComplexPoint X) := F.obj ((Opens.map aY).obj U)
    have h₁ : V₀ ≤ (Opens.map aX).obj (f.left ⁻¹ᵁ U) := by
      intro w hw
      have hw' : w ∈ ((F.obj ((Opens.map aY).obj U) : Opens (ComplexPoint X)) :
          Set (ComplexPoint X)) := hw
      rw [hF] at hw'
      have h2 : aY (Point.map f w) ∈ U := hw'
      rw [haY, hmapidY] at h2
      change aX w ∈ f.left ⁻¹ᵁ U
      rw [haX, hmapid]
      exact h2
    have hηs := hη L.obj U s V₀ h₁ le_rfl
    let B := ((SheafOfModules.pullbackPushforwardAdjunction.{0} φY).unit.app L.obj ≫
      (SheafOfModules.pushforward.{0} φY).map
        ((SheafOfModules.pullbackPushforwardAdjunction.{0} φF).unit.app
          ((SheafOfModules.pullback.{0} φY).obj L.obj))).val.app (op U) s
    let Q := (SheafOfModules.pullback.{0} φF).obj ((SheafOfModules.pullback.{0} φY).obj L.obj)
    have hid : Q.val.map (homOfLE (le_refl V₀)).op B = B :=
      ConcreteCategory.congr_hom (Q.val.presheaf.map_id (op V₀)) B
    let P := (SheafOfModules.pullback.{0} φX).obj ((Scheme.Modules.pullback f.left).obj L.obj)
    let x := ((Scheme.Modules.pullbackPushforwardAdjunction f.left).unit.app L.obj ≫
      (Scheme.Modules.pushforward f.left).map
        ((SheafOfModules.pullbackPushforwardAdjunction.{0} φX).unit.app
          ((Scheme.Modules.pullback f.left).obj L.obj))).val.app (op U) s
    have hinv : (η.inv.app L.obj).val.app (op V₀) B = P.val.map (homOfLE h₁).op x := by
      have h := congrArg (fun k => k.val.app (op V₀) (P.val.map (homOfLE h₁).op x))
        (η.hom_inv_id_app L.obj)
      exact (congrArg ((η.inv.app L.obj).val.app (op V₀)) (hid.symm.trans hηs.symm)).trans h
    have hS : TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Wc.Fiber
        ((η.inv.app L.obj ≫ eX.hom).val.app (op V₀) B) ⟨z, hzX⟩ =
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Wc.Fiber
          (TX.val.app (op (f.left ⁻¹ᵁ U)) (u.app U s)) ⟨z, hzfU⟩ := by
      have h1 : (η.inv.app L.obj ≫ eX.hom).val.app (op V₀) B =
          eX.hom.val.app (op V₀) ((η.inv.app L.obj).val.app (op V₀) B) := rfl
      rw [h1, hinv]
      have hn := ((SheafOfModules.forget _ ⋙ PresheafOfModules.toPresheaf _).map
        eX.hom).naturality_apply (homOfLE h₁).op x
      exact congrArg (fun r => TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Wc.Fiber
        (U := op V₀) r ⟨z, hzX⟩) hn
    have hSfinal : TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Wc.Fiber
        (TX.val.app (op A) q) ⟨z, hzAX⟩ =
        TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Wc.Fiber
          ((η.inv.app L.obj ≫ eX.hom).val.app (op V₀) B) ⟨z, hzX⟩ :=
      (congrArg (fun r => TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Wc.Fiber
        (TX.val.app (op A) r) ⟨z, hzAX⟩) hq).trans (hXres.trans hS.symm)
    let p : Bundle.TotalSpace ℂ ((Point.continuousMap f : ComplexPoint X → ComplexPoint Y) *ᵖ
        Zc.Fiber) := ⟨z, TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin e → ℂ) ℂ Zc.Fiber
          (TY.val.app (op U) s) ⟨Point.map f z, hzY⟩⟩
    have hΦp := hΦ i j p hi hj
    have hproj : (Φ p).proj = z := congrArg Prod.fst hΦp
    have hsrc₁ : Φ p ∈ (Wc.localTriv j).source :=
      (Wc.mem_localTriv_source j _).mpr (by rw [hproj]; exact hj)
    have hsrc₂ : (⟨z, TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin d → ℂ) ℂ Wc.Fiber
        ((η.inv.app L.obj ≫ eX.hom).val.app (op V₀) B) ⟨z, hzX⟩⟩ :
        Bundle.TotalSpace ℂ Wc.Fiber) ∈ (Wc.localTriv j).source :=
      (Wc.mem_localTriv_source j _).mpr hj
    refine (Wc.localTriv j).toOpenPartialHomeomorph.injOn hsrc₁ hsrc₂ ?_
    refine hΦp.trans (Prod.ext rfl ?_)
    change coeff i j z * (Zc.localTriv i (⟨Point.map f z,
      TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin e → ℂ) ℂ Zc.Fiber
        (TY.val.app (op U) s) ⟨Point.map f z, hzY⟩⟩ : Bundle.TotalSpace ℂ Zc.Fiber)).2 = _
    rw [hRcoord, mul_comm, ← hkey]
    exact (hXcoord.trans (congrArg (Point.evaluate A _) (hmapid z))).symm.trans
      (congrArg (fun v : Wc.Fiber z =>
        (Wc.localTriv j (⟨z, v⟩ : Bundle.TotalSpace ℂ Wc.Fiber)).2) hSfinal)

end HodgeAtoms
