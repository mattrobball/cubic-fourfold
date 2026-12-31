module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.component_mark
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.thin_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.motion_iff
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

open Stack
open AlgebraicTopology.Singular TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
/-- On a component projection the isolated-arm test is precisely
nonnilpotence of the output cap and factorization of the actual evaluation. -/
theorem bigJFixed_arm_selected :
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
    ∀ (hT : IsSplitTorusOver T') (n : ℕ)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (j : Fin n),
    let X := stableMapEquivariantChowStack Y T' hT n β (𝟙 T')
    ∀ {Z : StackOver S} {p : StackOver.Hom Z X.toStackOver}
      {c : ConnectedComponents (StackPoints Z.X)} (I : FixedComponentLocalizationInclusion X p c),
    let Q := trivialEquivariantDMStack I.stack I.isDM 1
    ∀ (L : StackFiniteLocallyFreeModule (stackActionQuotient T' X.stack X.action).X),
      IsStableMapQuotientMarkedLine Y T' hT n β (𝟙 T') j L →
    let pt := Over.mk (𝟙 S)
    let q := (yonedaGrp.obj T').singleObjSection.toFunctor.obj (op pt)
    let fam := fun x : I.stack.val.obj ⟨op pt⟩ =>
      (show MarkedMapObject Y.over.hom (𝟙 S) n from
        ((I.equivariant.app ⟨q⟩).toFunctor.obj x).obj)
    ∀ w : I.stack.val.obj ⟨op pt⟩,
    ∀ A : MarkedMapObject Y.over.hom (𝟙 S) n, (fam w ≅ A) →
    let x := A.of.obj.curve.marking j (IsLocalRing.closedPoint ℂ)
    let f := I.component.left.vcomp (p.left.vcomp (stableMapMarkedEvaluationOver Y T' hT n β (𝟙 T') j).left)
    let v := (inclFibre (F := I.stack.val) S (𝟙 S)).obj w
    connectedComponentIn ((A.of.obj.map ≫ pullback.fst _ _) ⁻¹' Set.range i₀.left) x = {x} ↔
      (¬ IsNilpotent (localizedEquivariantChernCap Q
        (stackFiniteLocallyFree_pullback (stackActionQuotientMap T' Q.stack X.stack
          Q.action X.action I.equivariant).left L) 1)) ∧
      ∃ l : S ⟶ F₀.scheme, l ≫ i₀.left = ((f.app ⟨op S⟩).toFunctor.obj v).down.as := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have motion := bigJFixed_motion_iff Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro hT n β j X Z₀ p c I Q₀ L hL pt q fam w A e x f v
  have mark := bigJFixed_component_mark Y hT n β I pt w j
  constructor
  · intro h
    obtain ⟨thin,mem,l,hl⟩ := bigJFixed_thin_iso i₀ e.inv j h
    exact ⟨(motion hT n β j I L hL w mem).mp thin,l,hl.trans mark.symm⟩
  · rintro ⟨hn,l,hl⟩
    have eq : l ≫ i₀.left = (fam w).of.obj.curve.marking j ≫
        (fam w).of.obj.map ≫ pullback.fst _ _ := hl.trans mark
    have hit := congrArg (fun t : S ⟶ Y.scheme => t (IsLocalRing.closedPoint ℂ)) eq
    have h := (motion hT n β j I L hL w ⟨l (IsLocalRing.closedPoint ℂ),hit⟩).mpr hn
    exact (bigJFixed_thin_iso i₀ e.hom j h).1
end HodgeAtoms
