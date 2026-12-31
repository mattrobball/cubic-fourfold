module
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.stable_map_universal_square_mono_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.natural.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapRelativeEquivariantInputs
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapMixedProjectionTest

public import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_hom_descent
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_target_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dm_stack_derived_pullback_degree
import all HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow
import all HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapRelativeEquivariantInputs
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.equivariantRelativeArrows
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.stableMapMixedProjectionTest
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.local_fibre
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.absolute_square
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open scoped MonoidalCategory MonObj
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
attribute [local instance 2000] SheafOfModules.instAbelian
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

/-- A local candidate for the projection on a torus torsor. Only its
kernel pair equation, local fibre triangle and local rigidity are required. -/
def MixedLocalFibre {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {W E L K : DerivedCategory (DifferentialStackModules X)}
    (u : W ⟶ L) (φ : E ⟶ K) (r : L ⟶ K) : Prop :=
  let S := Spec (CommRingCat.of ℂ)
  let pt := Over.mk (𝟙 S)
  IsDmSmallQcoh hX E ∧ IsDmSmallQcoh hX K ∧
  ∃ (n : ℕ) (f : StackInGroupoids.Hom X (schemeStack S)) (P : StackOver S)
    (hP : IsDeligneMumford P.X) (q : StackOver.Hom P ⟨X, f⟩),
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin n))
    let B := quotientStackOver T.X pt
    let F := dmStackDerivedPullback q.left hX hP
    ∃ (z : StackOver.Hom ⟨X, f⟩ B) (a : StackOver.Hom (schemeOverStack pt) B)
      (p : StackOver.Hom P (schemeOverStack pt))
      (_ : IsTwoCartesian q.left p.left z.left a.left)
      (w : F.obj W ⟶ F.obj E),
      DmKernelPairArrowEquation q.left hP hX w ∧
      (∀ {V} (g : W ⟶ V), IsIso (F.map g) → IsIso g) ∧
      let t := w ≫ F.map (biprod.inl : E ⟶ E ⊞ L) + F.map u ≫ F.map (biprod.inr : L ⟶ E ⊞ L)
      (∀ v : F.obj W ⟶ F.obj W, v ≫ t = t → IsIso v) ∧
      ∃ δ : F.obj K ⟶ (F.obj W)⟦(1 : ℤ)⟧,
        Triangle.mk t (F.map (biprod.desc φ (-r))) δ ∈ distTriang (DerivedCategory (DifferentialStackModules P.X))

/-- Descend the projection by the torsor equalizer, then recognize the fibre
by conservative pullback without descending a boundary map. -/
theorem MixedLocalFibre_distinguished {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    {W E L K : DerivedCategory (DifferentialStackModules X)}
    (u : W ⟶ L) (φ : E ⟶ K) (r : L ⟶ K) (h : MixedLocalFibre hX u φ r) :
    ∃ (i : W ⟶ E) (δ : K ⟶ W⟦(1 : ℤ)⟧),
      Triangle.mk (biprod.lift i u) (biprod.desc φ (-r)) δ ∈ distTriang (DerivedCategory (DifferentialStackModules X)) := by
  unfold MixedLocalFibre at h
  obtain ⟨hE, hK, n, f, P, hP, q, z, a, p, cart, w, hw, reflect, rigid, δ, hd⟩ := h
  let F := dmStackDerivedPullback q.left hX hP
  obtain ⟨cs, ht⟩ := (dmStackDerivedPullback_isTriangulated_isLE q.left hX hP).1
  obtain ⟨i, hi⟩ := ((torusTorsorDerivedHomDescent n q hP hX W E hE z a p cart).2 w).mpr hw
  have he : F.map (biprod.lift i u) =
      w ≫ F.map (biprod.inl : E ⟶ E ⊞ L) + F.map u ≫ F.map (biprod.inr : L ⟶ E ⊞ L) := by
    change F.map i = w at hi
    rw [biprod.lift_eq, F.map_add, F.map_comp, F.map_comp, hi]
  have hl : Triangle.mk (F.map (biprod.lift i u)) (F.map (biprod.desc φ (-r))) δ ∈ distTriang _ := by
    rw [he]
    exact hd
  refine ⟨i, distinguished_of_local_fibre F _ _ ?_ reflect ?_ δ hl⟩
  · apply (torusTorsorDerivedHomDescent n q hP hX W K hK z a p cart).1
    change F.map _ = F.map _
    rw [F.map_comp, F.map_zero]
    exact comp_distTriang_mor_zero₁₂ _ hl
  · intro v hv
    rw [he] at hv
    exact rigid v hv

section
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))

/-- A relative theory on the mixed universal curve, compatible base presentations,
and the projection and fibre calculation on the cover. -/
def MixedLocalSquare {B : Scheme.{0}} (Y : Over B) [Smooth Y.hom] (n : ℕ)
    (curveDim : ℤ) (moduli : StackOver B)
    (Φ : moduli.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    {base : StackOver S} (hN : IsDeligneMumford moduli.X) (hbase : IsAlgebraicStack base.X)
    (fl : StackInGroupoids.Hom moduli.X base.X)
    (E : RelativePerfectObstructionTheory fl hN hbase) : Prop :=
  let hB₀ := (schemeStack_isDeligneMumford B).isAlgebraicStack
  let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
  let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
  let pp : StackInGroupoids.Hom moduli.X BB.X :=
    Pseudofunctor.StrongTrans.vcomp Φ (sliceExtensionMap p₀)
  let qq : StackInGroupoids.Hom CC.X BB.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
  ∃ (D : StableMapRelativePOTData (U := twoFibreProductStack pp qq) Y.hom curveDim
        moduli pp qq (TauCeti.Stack.twoFiberProduct.fst pp qq)
        (TauCeti.Stack.twoFiberProduct.snd pp qq) (twoFibreProductComm pp qq)
        (fun _ F => IsMixedStableMapTargetMap Y n Φ p₀ mp F))
      (_ : D.b = BB.toBase)
      (hf : moduli.toBase = pp.vcomp D.b)
      (pres : RelativeDmCotangentPresentation moduli.toBase)
      (trans : StackCotangentTransitivityForComposite pp D.b D.hM D.hB hB₀
        D.pot.presentation (hf ▸ pres))
      (e : StackInGroupoids.Hom base.X (schemeStack B))
      (_ : ∀ V, (e.app V).toFunctor.IsEquivalence)
      (he : moduli.toBase = fl.vcomp e)
      (trans₂ : StackCotangentTransitivityForComposite fl e hN hbase hB₀
        E.presentation (he ▸ pres)),
      have transport : ∀ {g g' : StackInGroupoids.Hom moduli.X (schemeStack B)}
          (eqn : g = g') (P : RelativeDmCotangentPresentation g),
          (eqn ▸ P : RelativeDmCotangentPresentation g').cotangentObject hN hB₀ =
            P.cotangentObject hN hB₀ := by
        intro g g' eqn P
        cases eqn
        rfl
      ∃ u : DerivedCategory.Q.obj E.resolution ⟶
          (hf ▸ pres : RelativeDmCotangentPresentation (pp.vcomp D.b)).cotangentObject D.hM hB₀,
        MixedLocalFibre D.hM u D.pot.morphism
          (relativeDmCotangentChangeBaseMap D.b _ trans.chartComparison D.hM D.hB hB₀) ∧
        E.morphism = u ≫ eqToHom (transport hf pres) ≫
          eqToHom (transport he pres).symm ≫
          relativeDmCotangentChangeBaseMap e _ trans₂.chartComparison hN hbase hB₀

/-- Complete the local relative model to the prescribed global absolute arrow. -/
theorem mixedLocalSquare_arrow {B : Scheme.{0}} (Y : Over B) [Smooth Y.hom] (n : ℕ)
    (curveDim : ℤ) (moduli : StackOver B)
    (Φ : moduli.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    {base : StackOver S} (hN : IsDeligneMumford moduli.X) (hbase : IsAlgebraicStack base.X)
    (fl : StackInGroupoids.Hom moduli.X base.X)
    (E : RelativePerfectObstructionTheory fl hN hbase)
    (h : MixedLocalSquare Y n curveDim moduli Φ p₀ mp hBG hBS hCG hCS (base := base) hN hbase fl E) :
    IsStableMapSquareObstructionArrow Y n curveDim moduli Φ p₀ mp hBG hBS hCG hCS (base := base) hN hbase fl E := by
  unfold MixedLocalSquare at h
  obtain ⟨D, hb, hf, pres, trans, e, heq, he, trans₂, u, hl, hu⟩ := h
  obtain ⟨i, δ, hd⟩ := MixedLocalFibre_distinguished _ _ _ _ hl
  obtain ⟨abs, j, _, hj, _, _⟩ := stableMapAbsolute_of_fibreSquare _ D.b moduli.toBase hf
    D.hM D.hB (schemeStack_isDeligneMumford B).isAlgebraicStack D.pot pres trans i u δ hd
  refine ⟨D, hb, hf, pres, trans, abs, j, e, heq, he, trans₂, ?_⟩
  intro transport
  let t := eqToHom (transport hf pres) ≫ eqToHom (transport he pres).symm ≫
    relativeDmCotangentChangeBaseMap e _ trans₂.chartComparison hN hbase
      (schemeStack_isDeligneMumford B).isAlgebraicStack
  exact hu.trans ((congrArg (fun z => z ≫ t) hj.symm).trans (Category.assoc j.hom abs.morphism t))

/-- The associated target with its natural family and a relative model on a torsor. -/
def MixedLocalStage (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)))
    (base : StackOver S) {s : ℤ} (smooth : SmoothAlgebraicStackOfDimension base s)
    (f : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)) base)
    (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) : Prop :=
  let M := stableMapEquivariantChowStack X T hT n β ρ
  let q := stackActionQuotientForget GTor(r) M.stack M.action
  let B := a.pair.quotient.left
  let bm := (StackOver.twoFibreProductSnd q a.classifying).left
  ∃ (_ : Smooth Y.hom)
    (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (_ : Nonempty ((Φ ≫ sliceToBase (stableMapSlicePseudofunctor Y.hom n)) ≅ bm))
    (_ : IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ)
    (p₀ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n B ≅
      forgetfulMorphism Y.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B)),
    MixedLocalSquare Y n ((n : ℤ) - 3 + s)
      (StackOver.mk (a.mixed q).X bm) Φ p₀ mp hBG hBS hCG hCS hM.1 smooth.1 f.left E

/-- Pass from the local model of the natural family to the mixed obstruction arrow. -/
theorem mixedLocalStage_arrow (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (hM : IsSeparatedDMFiniteType (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)))
    (base : StackOver S) {s : ℤ} (smooth : SmoothAlgebraicStackOfDimension base s)
    (f : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (stableMapEquivariantChowStack X T hT n β ρ).stack
      (stableMapEquivariantChowStack X T hT n β ρ).action)) base)
    (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1)
    (h : MixedLocalStage X T hT ρ n β a Y cover hM base smooth f E) :
    IsMixedStableMapObstructionArrow X T hT ρ n β a Y cover hM base smooth f E := by
  obtain ⟨hs, Φ, hΦ, hn, p₀, mp, hBG, hBS, hCG, hCS, hl⟩ := h
  exact ⟨hs, Φ, hΦ, hn, p₀, mp, hBG, hBS, hCG, hCS,
    mixedLocalSquare_arrow _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hl⟩

end

/-- Test projection descent on the actual torsor, before passage to an absolute theory. -/
def stableMapLocalProjectionTest
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (r : ℕ) (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let hT' : IsSplitTorusOver T' := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let M := X.toStackOver
    let act : DmStackGroupAction (G := T'.X) M.X M.toBase :=
      (torusStableMapPostcompositionAction Y T' hT' n β).descendedAction
    let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let hS := (schemeStack_isDeligneMumford S).isAlgebraicStack
    let hGX := groupSchemeActionProduct_isDeligneMumford T' M X.isDM.1
    let hGS := (groupSchemeActionProduct_isDeligneMumford T' base (schemeStack_isDeligneMumford S)).isAlgebraicStack
    let q := stackActionQuotientForget T' X.stack X.action
    let _D := absoluteEdidinGrahamMixedSpaces q
    ∀ (actS : DmStackGroupAction (G := T'.X) base.X base.toBase)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (_E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T'.X.hom)), Prop := by
  intro S T' hT' X M act base hS hGX hGS q D actS m E
  exact
    ∀ (E' : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T'.X.hom))
      (e : E'.E ≅ E.E) (marked : E'.underlying.presentation = E.underlying.presentation),
      IsEquivariantDerivedHom X.isDM.1 act E'.sourceDescent E.sourceDescent e.hom →
      E'.underlying.morphism ≫ eqToHom (congrArg (fun P : RelativeDmCotangentPresentation M.toBase =>
        P.cotangentObject X.isDM.1 hS) marked) = e.hom ≫ E.underlying.morphism →
      (∀ (j : ℤ) (r₁ r₀ : ℕ), E'.underlying.HasRanks r₁ r₀ →
      ∀ A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons j) 0 r₁ r₀,
        IsAbsoluteMixedObstructionDescent X E' A →
        ∀ a : EdidinGrahamStablePair (K := ℂ) r j M.chowDimension,
          letI := a.pair.torsorObject.act
          let actU := ModObj.smul (M := T'.X) (X := a.pair.torsorObject.E)
          let actY := (ρ.hom.hom ▷ Y.over) ≫ ModObj.smul (M := T.X) (X := Y.over)
          ∀ (Z : Over a.pair.quotient.left)
            (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z),
            IsAlgebraicAssociatedBundle actU actY a.pair.torsorObject.π Z cover →
            MixedLocalStage Y T hT ρ n β a Z cover ((X.comparisons j).mixedDM a)
              (a.mixed D.baseAction) (A.stageBase a) (A.diagram.stage a) (A.stage a))

/-- The torsor test implies the projection criterion for all equivariant markings. -/
theorem mixedProjection_of_local
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (r : ℕ) (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    ∀ s m E, stableMapLocalProjectionTest Y T hT r ρ n β s m E →
      stableMapMixedProjectionTest Y T hT r ρ n β s m E := by
  dsimp only
  intro s m E h
  unfold stableMapLocalProjectionTest at h
  unfold stableMapMixedProjectionTest
  dsimp only at h ⊢
  intro E' e marked he hm j i k hr A hA a Z cover ha
  exact mixedLocalStage_arrow Y T hT ρ n β a Z cover _ _ _ _ _
    (h E' e marked he hm j i k hr A hA a Z cover ha)

/-- Retain the original relative square, both linearizations and both equivariant arrows
while replacing the universal test by a consequence. -/
theorem stableMapRelativeEquivariantInputs_mono
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (act : TorusStableMapPostcompositionAction Y T hT n β)
    (hS : IsAlgebraicStack (schemeStack (Spec (.of ℂ))))
    (Q Q' : let S := Spec (CommRingCat.of ℂ)
         let M := stableMapDMRealization Y n β
         let base : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
         let hM := (stableMapDMRealization_properties.{0} Y n β).2.2.2.1
         let hGX := groupSchemeActionProduct_isDeligneMumford T M hM
         let hGY := (groupSchemeActionProduct_isDeligneMumford T base
           (schemeStack_isDeligneMumford S)).isAlgebraicStack
         ∀ (a : DmStackGroupAction (G := T.X) base.X base.toBase)
           (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act.descendedAction a),
           EquivariantPerfectObstructionTheory (X := M) (Y := base) m hM hS hGX hGY
             (inferInstance : Flat T.X.hom) → Prop)
    (h : ∀ a m E, Q a m E → Q' a m E)
    (given : stableMapRelativeEquivariantInputs Y T hT n β act hS Q) :
    stableMapRelativeEquivariantInputs Y T hT n β act hS Q' := by
  unfold stableMapRelativeEquivariantInputs at given ⊢
  refine stableMapUniversalSquareWith_mono_slice Y n β ?_ given
  intro hBG hBS hCG hCS g q _ _ hex
  obtain ⟨D, hb, hall⟩ := hex
  refine ⟨D, hb, ?_⟩
  intro hf pF trans S M base hGX hGY transport
  obtain ⟨a, ha, m, arrows⟩ := hall hf pF trans
  refine ⟨a, ha, m, ?_⟩
  unfold equivariantRelativeArrows at arrows ⊢
  obtain ⟨ht, dE, dL, hφ, hr, test⟩ := arrows
  exact ⟨ht, dE, dL, hφ, hr, fun abs pot mark j hj hi =>
    h a m pot (test abs pot mark j hj hi)⟩

end HodgeAtoms
