module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.near_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape.api
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
set_option backward.isDefEq.respectTransparency false
open Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
/-- One shaped fibre forces every output to meet the chosen fixed component. -/
theorem bigJFixed_mark_factor :
    ∀ (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over],
      letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      letI : MulAction ℂˣ (ComplexPoint Y.over) :=
        MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
      letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
      letI : ModObj (T').X Y.over := liftedTorusModObj Y.over
      ∀ (F₀ : SmoothProjectiveComplexVariety) (i₀ : F₀.over ⟶ Y.over) [IsClosedImmersion i₀.left],
        IsTorusFixedComponent Y F₀ i₀ →
    ∀ b : {b : T' ⟶ T' // TauCeti.GroupScheme.IsIsogeny b},
    letI : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
    let A := TargetPresheafAction.ofModObj T' Y.over
    let periodic := fun (W : Over S) {k} (M : MarkedMapObject Y.over.hom W.hom k) =>
      ∀ g : Over.mk (𝟙 S) ⟶ (T').X, IsOfFinOrder g →
        ∃ z : M.of.obj.curve ≅ M.of.obj.curve, IsOfFinOrder (End.of z.hom.hom) ∧
          z.hom.hom ≫ M.of.obj.map = M.of.obj.map ≫
            (A.act W (SemiCartesianMonoidalCategory.toUnit W ≫ g)).hom
    ∀ (U : Over S) [PreconnectedSpace U.left] {m : ℕ}
      (F : MarkedMapObject Y.over.hom U.hom (m+1))
      (r : Over.mk (𝟙 S) ⟶ U)
      (g : Σ k : ℕ, effectiveNumericalCurveClasses F₀.over.hom × (Fin m → Fin k) ×
        (Fin k → effectiveNumericalCurveClasses Y.over.hom)),
      periodic U F → IsBigJFixedShape Y F₀ i₀ ((markedMapPull Y.over.hom _ r).obj F) g →
      ∀ s : Over.mk (𝟙 S) ⟶ U,
      let ξ := (markedMapPull Y.over.hom _ s).obj F
      ∃ q : ComplexPoint F₀.over, ξ.of.obj.curve.marking (Fin.last m) ≫
        ξ.of.obj.map ≫ pullback.fst _ _ = (Point.map i₀ q).left := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have factor := bigJFixed_fixed_factor Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro A periodic U _ m F r g per h s ξ
  let C := F.of.obj.curve
  let a := Fin.last m
  let k := C.marking a
  let f : U ⟶ Y.over := Over.homMk (k ≫ F.of.obj.map ≫ pullback.fst _ _) (by
    rw [Category.assoc,Category.assoc,pullback.condition,← Category.assoc F.of.obj.map,
      F.of.obj.w,← Category.assoc,C.marking_comp_toBase,Category.id_comp])
  have fixed : f ∈ (fixedPointFunctor (T').X Y.over).obj (op U) := by
    apply bigJFixed_torsion_family
    intro l hl
    obtain ⟨e,_,he⟩ := per l hl
    have ev := schemeTargetAction_point T' Y.over U
      (SemiCartesianMonoidalCategory.toUnit U ≫ l) (k ≫ F.of.obj.map) (𝟙 U) f
      (by rw [Category.assoc,F.of.obj.w,C.marking_comp_toBase]; rfl) (Category.assoc ..)
    rw [Category.id_comp] at ev
    apply Over.OverMorphism.ext
    rw [← ev,Category.assoc k,← Category.assoc F.of.obj.map,← he,← Category.assoc,
      ← Category.assoc,e.hom.marking_comp_hom]
    exact Category.assoc ..
  have val (t : Over.mk (𝟙 S) ⟶ U) :
      let X := (markedMapPull Y.over.hom _ t).obj F
      X.of.obj.curve.marking a ≫ X.of.obj.map ≫ pullback.fst _ _ = t.left ≫ f.left := by
    intro X
    have mk : X.of.obj.curve.marking a ≫ pullback.fst C.toBase t.left = t.left ≫ k :=
      C.pullback_marking_fst _ _
    erw [HilbertGraph.markedMapPull_map_fst Y.over.hom _ t F,← Category.assoc,mk,Category.assoc]
  have hit : (f.left ⁻¹' Set.range i₀.left).Nonempty := by
    obtain ⟨B,j,_,_,_,_,map,out,_⟩ := (IsBigJFixedShape_iff Y F₀ i₀ _ g).mp h
    have E := (val r).symm
    erw [← out,Category.assoc,map] at E
    exact ⟨r.left (IsLocalRing.closedPoint ℂ),_,
      (congrArg (fun u : S ⟶ Y.over.left => u (IsLocalRing.closedPoint ℂ)) E).symm⟩
  obtain ⟨q,hq⟩ := factor U f fixed hit
  exact ⟨s ≫ q,(val s).trans (by rw [← hq]; exact (Category.assoc ..).symm)⟩
end HodgeAtoms
