module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stationary_near
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.near_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.framed_moduli.pullback_stable_degree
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

/-- Isolation of periodic arms persists throughout a connected star chart. -/
theorem bigJFixed_arm_singleton :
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
    ∀ (U : Over S) [PreconnectedSpace U.left] [IsLocallyNoetherian U.left]
      {m : ℕ} (G : MarkedMapObject Y.over.hom U.hom (m+1))
      (d : BigJFixedStarFamily i₀ (B := U) G) (s : Over.mk (𝟙 S) ⟶ U),
    (∀ j, moving U s (d.arm j)) →
    ∀ (v : Over.mk (𝟙 S) ⟶ U) (j : d.I),
      let Q := (markedMapPull Y.over.hom _ v).obj (d.arm j)
      let z := Q.of.obj.curve.marking (Fin.last _) (IsLocalRing.closedPoint ℂ)
      connectedComponentIn ((Q.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left) z = {z} := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have lift := fun (U : Over S) [PreconnectedSpace U.left] [IsLocallyNoetherian U.left] {n : ℕ} =>
    bigJFixed_stationary_near Y F₀ i₀ hfix b U (n := n)
  have isolated := fun U {n : ℕ} => bigJFixed_near_component Y F₀ i₀ hfix b U (n := n)
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro A periodic moving U _ _ m G d s h v j Q z
  by_contra ne
  apply isolated U (d.arm j) s (Fin.last _) (h j).2
  refine lift U (d.arm j) v (Fin.last _) (d.stableArm j) (h j).1 ?_ ne
  have eq : Q.of.obj.curve.marking (Fin.last _) ≫ Q.of.obj.map ≫ pullback.fst _ _ =
      v.left ≫ d.centre.of.obj.curve.marking (d.slot j).castSucc ≫
        d.centre.of.obj.map ≫ pullback.fst _ _ ≫ i₀.left := by
    have mk : Q.of.obj.curve.marking (Fin.last _) ≫
        pullback.fst (d.arm j).of.obj.curve.toBase v.left =
        v.left ≫ (d.arm j).of.obj.curve.marking (Fin.last _) :=
      (d.arm j).of.obj.curve.pullback_marking_fst _ _
    erw [HilbertGraph.markedMapPull_map_fst Y.over.hom _ v (d.arm j),
      ← Category.assoc,mk,Category.assoc,← d.mapArm j,← Category.assoc _ (d.right j),
      ← d.attach j,Category.assoc _ d.left,d.map]
  exact ⟨_,(congrArg (fun f : S ⟶ Y.over.left => f (IsLocalRing.closedPoint ℂ)) eq).symm⟩
end HodgeAtoms
