module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_factor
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

/-- The stationary family is the postcomposition of a stable marked
map to the fixed component, with the original source and markings. -/
theorem bigJFixed_central_marked :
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
    ∀ (B : Over S) [IsLocallyNoetherian B.left] [ConnectedSpace B.left] {n : ℕ}
      (F : MarkedMapObject Y.over.hom B.hom n) (r : Over.mk (𝟙 S) ⟶ B),
    let ξ := (markedMapPull Y.over.hom n r).obj F
    let A := TargetPresheafAction.ofModObj T' Y.over
    F.of.obj.IsStableMap →
    (∀ g : Over.mk (𝟙 S) ⟶ (T').X, IsOfFinOrder g →
      ∃ z : F.of.obj.curve ≅ F.of.obj.curve, IsOfFinOrder (End.of z.hom.hom) ∧
        z.hom.hom ≫ F.of.obj.map = F.of.obj.map ≫
          (A.act B (SemiCartesianMonoidalCategory.toUnit B ≫ g)).hom) →
    Set.range (ξ.of.obj.map ≫ pullback.fst _ _) ⊆ Set.range i₀.left →
    let u := pullback.map F₀.over.hom B.hom Y.over.hom B.hom i₀.left (𝟙 B.left) (𝟙 S)
      (by simp only [Category.comp_id, Over.w]) (by simp)
    ∃ (P : MarkedMapObject F₀.over.hom B.hom n)
      (hu : u ≫ pullback.snd Y.over.hom B.hom = pullback.snd F₀.over.hom B.hom),
      P.of.obj.IsStableMap ∧ P.of.obj.postcomp u hu = F.of.obj := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have factor := bigJFixed_central_factor Y F₀ i₀ hfix b
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro B _ _ n F r ξ A st per incl u
  obtain ⟨g,hg⟩ := factor B F r st per incl
  let C := F.of.obj.curve
  have w : g ≫ F₀.over.hom = C.toBase ≫ B.hom := by
    rw [← Over.w i₀,← Category.assoc,hg,Category.assoc,pullback.condition,← Category.assoc,F.of.obj.w]
  let f := pullback.lift g C.toBase w
  let P : PrestableMap (pullback.snd F₀.over.hom B.hom) n := ⟨C,f,pullback.lift_snd ..⟩
  have hu : u ≫ pullback.snd Y.over.hom B.hom = pullback.snd F₀.over.hom B.hom := by
    simp [u]
  have eq : P.postcomp u hu = F.of.obj := by
    have e : f ≫ u = F.of.obj.map := by
      apply pullback.hom_ext
      · simp [f,u,hg]
      · rw [Category.assoc,hu,pullback.lift_snd,F.of.obj.w]
    have hw := (P.postcomp u hu).w
    change (⟨F.of.obj.curve, f ≫ u, hw⟩ : PrestableMap (pullback.snd Y.over.hom B.hom) n) = F.of.obj
    suffices ∀ (t : C.total ⟶ pullback Y.over.hom B.hom)
        (ht : t = F.of.obj.map) (wt : t ≫ pullback.snd _ _ = C.toBase),
        (⟨C,t,wt⟩ : PrestableMap (pullback.snd Y.over.hom B.hom) n) = F.of.obj from
      this _ e hw
    intro t ht wt
    subst t
    rfl
  exact ⟨⟨⟨P,F.of.property⟩⟩,hu,
    PrestableMap.IsStableMap.of_postcomp (F := P) u hu (by rw [eq]; exact st),eq⟩
end HodgeAtoms
