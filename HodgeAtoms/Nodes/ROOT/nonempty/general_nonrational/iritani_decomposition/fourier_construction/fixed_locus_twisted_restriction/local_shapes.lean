module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.local_star
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_constant
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.shape_iso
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
/-- The set of ordered shapes is constant on a smooth chart about a stationary output. -/
theorem bigJFixed_local_shapes :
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
      (m₀ : ℕ) (F : MarkedMapObject Y.over.hom base (m₀+1))
      (r : Over.mk (𝟙 S) ⟶ Over.mk base),
    let n := m₀ + 1
    let ξ := (markedMapPull Y.over.hom n r).obj F
    F.of.obj.IsStableMap → periodic (Over.mk base) F →
      (∃ q : ComplexPoint F₀.over, ξ.of.obj.curve.marking (Fin.last m₀) ≫
        ξ.of.obj.map ≫ pullback.fst _ _ = (Point.map i₀ q).left) →
      (∀ (Q' : Over S) [IsIntegral Q'.left] [UniversallyOpen Q'.hom]
        (j : Q'.left ⟶ ξ.of.obj.curve.total) (_ : j ≫ ξ.of.obj.curve.toBase = Q'.hom)
        (_ : ξ.of.obj.curve.marking (Fin.last m₀) (IsLocalRing.closedPoint ℂ) ∈ Set.range j)
        (f : Q' ⟶ Y.over), j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
        f ∈ (fixedPointFunctor (T').X Y.over).obj (op Q')) →
    ∃ (V : Over S) (_ : ConnectedSpace V.left) (_ : IsAffine V.left)
      (v : V ⟶ Over.mk base), Smooth v.left ∧
      ∃ s : Over.mk (𝟙 S) ⟶ V, s ≫ v = r ∧
      ∀ (t : Over.mk (𝟙 S) ⟶ V)
        (g : Σ k : ℕ, effectiveNumericalCurveClasses F₀.over.hom × (Fin m₀ → Fin k) ×
          (Fin k → effectiveNumericalCurveClasses Y.over.hom)),
      IsBigJFixedShape Y F₀ i₀ ((markedMapPull Y.over.hom n (t ≫ v)).obj F) g ↔
        IsBigJFixedShape Y F₀ i₀ ξ g := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have star := bigJFixed_local_star Y F₀ i₀ hfix b
  have const := fun (U : Over S) [ConnectedSpace U.left] [LocallyOfFiniteType U.hom]
      [QuasiCompact U.hom] [IsLocallyNoetherian U.left] {m : ℕ} =>
    bigJFixed_chart_constant Y F₀ i₀ hfix b U (m := m)
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro A periodic R _ _ _ base _ m F r n ξ stable per hit germ
  obtain ⟨V,conn,aff,v,sm,s,sv,d,_,moving,_⟩ := star R base m F r stable per hit germ
  refine ⟨V,conn,aff,v,sm,s,sv,?_⟩
  have : LocallyOfFiniteType V.hom := by
    rw [← Over.w v]
    exact inferInstanceAs (LocallyOfFiniteType (v.left ≫ base))
  have : QuasiCompact V.hom := (quasiCompact_iff_compactSpace V.hom).mpr inferInstance
  have : IsLocallyNoetherian V.left := LocallyOfFiniteType.isLocallyNoetherian V.hom
  obtain ⟨cover,dis,meet,_⟩ := bigJFixed_star_ranges d
  obtain ⟨e,left,right⟩ := bigJFixed_star_inputs d
  intro t g
  let G := (markedMapPull Y.over.hom n v).obj F
  have cmp (u : Over.mk (𝟙 S) ⟶ V) :
      IsBigJFixedShape Y F₀ i₀ ((markedMapPull Y.over.hom n (u ≫ v)).obj F) g ↔
        IsBigJFixedShape Y F₀ i₀ ((markedMapPull Y.over.hom n u).obj G) g := by
    let p := (markedMapPullComp Y.over.hom n v u).app F
    exact ⟨bigJFixed_shape_iso Y F₀ i₀ p.hom g,bigJFixed_shape_iso Y F₀ i₀ p.inv g⟩
  have c := const V G d s moving cover dis meet e left right t g
  have h := (cmp t).trans (c.trans (cmp s).symm)
  rw [sv] at h
  exact h
end HodgeAtoms
