module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.local_shapes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mark_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_constant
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
/-- Ordered shapes persist between any two complex fibres of a connected affine family. -/
theorem bigJFixed_connected_shapes :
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
    ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [ConnectedSpace (Spec (.of R))] (base : Spec (.of R) ⟶ S) [LocallyOfFiniteType base]
      (m₀ : ℕ) (F : MarkedMapObject Y.over.hom base (m₀+1)),
    let n := m₀ + 1
    let fib := fun r : Over.mk (𝟙 S) ⟶ Over.mk base => (markedMapPull Y.over.hom n r).obj F
    F.of.obj.IsStableMap → periodic (Over.mk base) F →
      (∀ u, let ξ := fib u
      ∀ (Q' : Over S) [IsIntegral Q'.left] [UniversallyOpen Q'.hom]
        (j : Q'.left ⟶ ξ.of.obj.curve.total) (_ : j ≫ ξ.of.obj.curve.toBase = Q'.hom)
        (_ : ξ.of.obj.curve.marking (Fin.last m₀) (IsLocalRing.closedPoint ℂ) ∈ Set.range j)
        (f : Q' ⟶ Y.over), j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
        f ∈ (fixedPointFunctor (T').X Y.over).obj (op Q')) →
    ∀ (r t : Over.mk (𝟙 S) ⟶ Over.mk base)
        (g : Σ k : ℕ, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin k) ×
          (Fin k → effectiveNumericalCurveClasses Y.over.hom)),
    IsBigJFixedShape Y F₀ i₀ (fib r) g → IsBigJFixedShape Y F₀ i₀ (fib t) g := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have chart := bigJFixed_local_shapes Y F₀ i₀ hfix b
  have hit := fun (U : Over S) [PreconnectedSpace U.left] {m : ℕ} =>
    bigJFixed_mark_factor Y F₀ i₀ hfix b U (m := m)
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro A periodic R _ _ conn base ft m F n fib st per germ r t g hr
  let U := Over.mk base
  have : ConnectedSpace U.left := conn
  have : LocallyOfFiniteType U.hom := ft
  refine bigJFixed_smooth_constant U (fun u => IsBigJFixedShape Y F₀ i₀ (fib u) g) ?_ r t hr
  intro u
  obtain ⟨V,_,_,v,sm,s,eq,h⟩ := chart R base m F u st per (hit U F r g per hr u) (germ u)
  exact ⟨V,v,sm,s,eq,fun z => h z g⟩
end HodgeAtoms
