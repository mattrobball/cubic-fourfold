module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.central_specialization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.factor_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationMapHelpers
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

/-- A periodic stable family on a connected locally Noetherian base
factors through the chosen fixed component as soon as one complex
fibre has image contained in it. -/
theorem bigJFixed_central_factor :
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
    ∃ t : F.of.obj.curve.total ⟶ F₀.scheme,
      t ≫ i₀.left = F.of.obj.map ≫ pullback.fst _ _ := by
  intro Y act
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let : ModObj (T').X Y.over := liftedTorusModObj Y.over
  intro F₀ i₀ hi hfix b
  have factor := bigJFixed_fixed_factor Y F₀ i₀ hfix b
  obtain ⟨_,equiv,_⟩ := (isTorusFixedComponent_iff Y F₀ i₀).mp hfix
  have hf : i₀ ∈ (fixedPointFunctor (T).X Y.over).obj (op F₀.over) := equiv.smul_hom.symm
  have hf' : i₀ ∈ (fixedPointFunctor (T').X Y.over).obj (op F₀.over) := by
    change i₀ ∈ (@fixedPointFunctor _ (T').X _ Y.over (liftedTorusModObj Y.over)).obj _
    rw [liftedTorusModObj_def]
    exact bigJFixed_fixed_restrict _ i₀ hf
  have hi' := bigJFixed_fixed_restrict b.val.hom.hom _ hf'
  let : ModObj (T').X Y.over := CategoryTheory.Mod.scalarRestriction b.val.hom.hom Y.over
  intro B _ _ n F r ξ A st per incl
  let C := F.of.obj.curve
  let U := Over.mk (C.toBase ≫ B.hom)
  let p : U ⟶ B := Over.homMk C.toBase rfl
  let m : U ⟶ Y.over := Over.homMk (F.of.obj.map ≫ pullback.fst _ _) (by
    rw [Category.assoc,pullback.condition,← Category.assoc,F.of.obj.w]; rfl)
  have eq : ξ.of.obj.map ≫ pullback.fst _ _ = pullback.fst C.toBase r.left ≫ m.left :=
    HilbertGraph.markedMapPull_map_fst Y.over.hom n r F
  have stable := HilbertGraph.markedMapPull_isStableMap Y.over.hom n r F st
  have fixed : m ∈ (fixedPointFunctor (T').X Y.over).obj (op U) := by
    refine bigJFixed_central_specialization Y.over B F r m rfl stable ?_ per
    obtain ⟨g,hg⟩ := bigJFixed_factor_map Y F₀ i₀ ξ incl
    let k := PreservesPullback.iso (Over.forget S) p r
    have hk : k.hom ≫ pullback.fst C.toBase r.left = (pullback.fst p r).left :=
      PreservesPullback.iso_hom_fst _ _ _
    let h := pullback.fst p r ≫ m
    have fac : (k.hom ≫ g) ≫ i₀.left = h.left := by
      erw [Category.assoc,hg,eq,← Category.assoc,hk]
      rfl
    let v : pullback p r ⟶ F₀.over := Over.homMk (k.hom ≫ g)
      (by rw [← Over.w i₀,← Category.assoc,fac,Over.w])
    have hv : v ≫ i₀ = h := Over.OverMorphism.ext fac
    change h ∈ _
    rw [← hv]
    exact (fixedPointFunctor (T').X Y.over).map v.op hi'
  have conn : ConnectedSpace U.left :=
    Stacks.AlgebraicGeometry.connectedSpace_of_universallyClosed_geometricallyConnected C.toBase
  have : Subsingleton (Over.mk (𝟙 S)).left := inferInstanceAs (Subsingleton S)
  have : Nonempty (Over.mk (𝟙 S)).left := ⟨IsLocalRing.closedPoint ℂ⟩
  have : ConnectedSpace ξ.of.obj.curve.total :=
    GeometricallyConnected.connectedSpace_of_subsingleton ξ.of.obj.curve.toBase
  have meet : (m.left ⁻¹' Set.range i₀.left).Nonempty := by
    obtain ⟨x⟩ := (inferInstance : Nonempty ξ.of.obj.curve.total)
    rw [eq] at incl
    exact ⟨pullback.fst C.toBase r.left x,incl ⟨x,rfl⟩⟩
  obtain ⟨t,ht⟩ := factor U m fixed meet
  exact ⟨t.left,congrArg Over.Hom.left ht⟩
end HodgeAtoms
