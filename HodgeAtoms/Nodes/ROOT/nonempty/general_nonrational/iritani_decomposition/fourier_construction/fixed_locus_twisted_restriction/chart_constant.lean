module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_shape
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_singleton
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_orbit
import Mathlib.Tactic.Choose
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
/-- All fibres on a connected star chart have the same ordered shapes. -/
theorem bigJFixed_chart_constant :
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
    let moving := fun (V : Over S) (s : Over.mk (𝟙 S) ⟶ V) {n : ℕ}
        (Q : MarkedMapObject Y.over.hom V.hom (n+1)) =>
      let Z := (markedMapPull Y.over.hom _ s).obj Q
      let z := Z.of.obj.curve.marking (Fin.last n) (IsLocalRing.closedPoint ℂ)
      periodic V Q ∧ connectedComponentIn ((Z.of.obj.map ≫ pullback.fst _ _) ⁻¹'
        Set.range i₀.left) z = {z}
    ∀ (U : Over S) [ConnectedSpace U.left] [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsLocallyNoetherian U.left]
      {m : ℕ} (G : MarkedMapObject Y.over.hom U.hom (m+1))
      (d : BigJFixedStarFamily i₀ (B := U) G) (s : Over.mk (𝟙 S) ⟶ U),
    (∀ j, moving U s (d.arm j)) →
    ∀
    (_cover : ∀ z, z ∈ Set.range d.left ∨ ∃ j, z ∈ Set.range (d.right j))
    (_dis : ∀ j k, j ≠ k → Disjoint (Set.range (d.right j)) (Set.range (d.right k)))
    (_meet : ∀ j, Set.range (d.right j) ∩ Set.range d.left =
      Set.range (d.centre.of.obj.curve.marking (d.slot j).castSucc ≫ d.left))
    (e : ({w : Fin d.slots // w ∉ Set.range d.slot} ⊕ (Σ j, Fin (d.count j))) ≃ Fin m)
    (_left : ∀ w, d.centre.of.obj.curve.marking w.val.castSucc ≫ d.left =
        G.of.obj.curve.marking (e (.inl w)).castSucc)
    (_right : ∀ j a, (d.arm j).of.obj.curve.marking (Fin.castSucc a) ≫ d.right j =
        G.of.obj.curve.marking (e (.inr ⟨j,a⟩)).castSucc),
    ∀ (v : Over.mk (𝟙 S) ⟶ U)
      (g : Σ t : ℕ, effectiveNumericalCurveClasses F₀.over.hom × (Fin m → Fin t) ×
        (Fin t → effectiveNumericalCurveClasses Y.over.hom)),
    IsBigJFixedShape Y F₀ i₀ ((markedMapPull Y.over.hom _ v).obj G) g ↔
      IsBigJFixedShape Y F₀ i₀ ((markedMapPull Y.over.hom _ s).obj G) g := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have thin := fun (U : Over S) [PreconnectedSpace U.left] [IsLocallyNoetherian U.left] {m : ℕ} =>
    bigJFixed_arm_singleton Y F₀ i₀ hfix b U (m := m)
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro A periodic moving U _ _ _ _ m G d s h cover dis meet e left right v g
  obtain ⟨σ,shape⟩ := bigJFixed_chart_shape Y F₀ i₀ G d cover dis meet e left right
  obtain ⟨d₀,β,hβ,_,all⟩ := bigJFixed_chart_degree F₀ U d.centre d.stable s
  have hd := fun j => bigJFixed_chart_degree Y U (d.arm j) (d.stableArm j) s
  choose deg βj hb htop using hd
  have orbit (r : Over.mk (𝟙 S) ⟶ U) :=
    bigJFixed_shape_orbit Y F₀ i₀ _ d₀ σ (Function.extend d.slot deg (fun _ => 0))
      (shape r d₀ deg ⟨β,hβ,all r⟩ (fun j => ⟨βj j,hb j,(htop j).2 r⟩) (thin U G d s h r)) g
  exact (orbit v).trans (orbit s).symm
end HodgeAtoms
