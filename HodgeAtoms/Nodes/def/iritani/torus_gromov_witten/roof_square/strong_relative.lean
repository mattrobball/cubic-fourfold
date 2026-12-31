module

public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.pot_cube
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.square.api
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.strong_slice
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.reindex
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.target_cube.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_square.forget_base.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square.cartesian_slice_comparison

public noncomputable section

open CategoryTheory Limits Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open CategoryTheory.Pseudofunctor (CoGrothendieck)

namespace HodgeAtoms.Stack

attribute [local instance] stableMapObjectProperty_isClosed smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "SpecC" => Spec (CommRingCat.of ℂ)

/-- Choose inclusions and the Cartesian map of the two bundled restrictions together. -/
theorem exists_sliceRestriction_stackMap {W B : Scheme.{0}} (b : W ⟶ B)
    (P : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0,1}) :
    let A := (Over.forget W).op.toPseudofunctor.comp P
    let D := (Over.forget B).op.toPseudofunctor.comp P
    ∀ (hA : ∀ V, IsGroupoid (A.obj ⟨V⟩)) (sA : A.IsStack (Scheme.fppfTopology.over W))
      (hD : ∀ V, IsGroupoid (D.obj ⟨V⟩)) (sD : D.IsStack (Scheme.fppfTopology.over B)),
      let M := StackOver.ofSlice A hA sA
      let N := StackOver.ofSlice D hD sD
      ∃ (i : A ⟶ (Over.forget W).op.toPseudofunctor.comp (sliceExtension A))
      (j : D ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension D)),
      IsSliceInclusion.{1,0,0,1} A i ∧ IsSliceInclusion.{1,0,0,1} D j ∧
      ∃ (f : StackInGroupoids.Hom M.X N.X)
        (e : (f ≫ N.toBase : M.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅
          M.toBase ≫ schemeStackMap b),
        IsTwoCartesianWithCell N.toBase (schemeStackMap b) f M.toBase e ∧
        Nonempty (i ≫ (Over.forget W).op.toPseudofunctor.whiskerLeft f ≅
          reindexSliceRestriction b P (sliceExtension D) j) := by
  intro A D hA sA hD sD M N
  obtain ⟨i,hi⟩ := exists_isSliceInclusion A
  obtain ⟨j,hj⟩ := exists_isSliceInclusion D
  obtain ⟨f,e,hf⟩ := exists_sliceRestriction_baseChange b P hA sA hD sD i j hi hj
  exact ⟨i,j,hi,hj,f,e,hf⟩

section
attribute [local irreducible] sliceExtension

/-- Pass from the comparison on a given slice to the relative theories
using the two Cartesian restrictions and their compatible target cube. -/
theorem stableMapRelativePOTData_of_slice {B B' : Scheme.{0}}
    (Y : Over B) (Y' : Over B') (b : B' ⟶ B) (u : Y'.left ⟶ Y.left)
    (sq : IsPullback u Y'.hom Y.hom b) (n : ℕ) :
    let A := stableMapSlicePseudofunctor Y'.hom n
    let D := stableMapSlicePseudofunctor Y.hom n
    ∀ (α : sliceExtension A ⟶ sliceExtension D)
      (i : A ⟶ (Over.forget B').op.toPseudofunctor.comp (sliceExtension A))
      (k : D ⟶ (Over.forget B).op.toPseudofunctor.comp (sliceExtension D))
      (_hi : IsSliceInclusion.{1,0,0,1} A i)
      (_hk : IsSliceInclusion.{1,0,0,1} D k)
      (a : A ⟶ (Over.map b).op.toPseudofunctor.comp D)
      (_hα : i ≫ (Over.forget B').op.toPseudofunctor.whiskerLeft α ≅ a ≫ reindexSliceToRestriction b k),
      ∀ [Smooth Y.hom] [Smooth Y'.hom] (curveDim curveDim' : ℤ)
        {X X' : StackOver SpecC} (_hX' : IsSeparatedDMFiniteType X')
        (bm : StackInGroupoids.Hom X.X (schemeStack B))
        (bm' : StackInGroupoids.Hom X'.X (schemeStack B'))
    (Φ₁ : X.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀₁ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
    (Φ₂ : X'.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y'.hom n))
    (p₀₂ : stableMapSlicePseudofunctor Y'.hom n ⟶ prestableCurveStack n B')
    (mp₂ : liftStrongTrans.{1} p₀₂ ≫ markedCurveStackLiftToFamilies n B' ≅ forgetfulMorphism Y'.hom n)
      (γ : a ≫ reindexSliceToRestriction b p₀₁ ≅ p₀₂)
      (_hγ : ∀ (T : Over B') (x : A.obj ⟨op T⟩),
        let y := (a.app ⟨op T⟩).toFunctor.obj x
        ∃ w : y.obj.of.obj.curve.total ⟶ x.obj.of.obj.curve.total,
          HEq ((MarkedCurveSections.familyHom ((γ.hom.as.app ⟨op T⟩).toNatTrans.app x)).left.hom ≫
            ((mp₂.hom.as.app ⟨op T⟩).toNatTrans.app x).hom.iso.hom.1.left.hom)
            (((mp₁.hom.as.app ⟨op ((Over.map b).obj T)⟩).toNatTrans.app y).hom.iso.hom.1.left.hom ≫
              yoneda.map w) ∧
          y.obj.of.obj.map ≫ pullback.fst Y.hom ((Over.map b).obj T).hom =
            w ≫ x.obj.of.obj.map ≫ pullback.fst Y'.hom T.hom ≫ u)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    (hBG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid ((prestableCurveStack n B').obj ⟨V⟩))
    (hBS' : (prestableCurveStack n B').IsStack (Scheme.fppfTopology.over B'))
    (hCG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B').obj ⟨V⟩))
    (hCS' : ((universalPrestableCurve.{0} n).over B').IsStack (Scheme.fppfTopology.over B'))
    (τ : StackInGroupoids.Hom X'.X X.X) (_l : (τ ≫ Φ₁ : X'.X.toSchPseudofunctor ⟶ sliceExtension D) ≅ Φ₂ ≫ α)
    (t : (τ ≫ bm : X'.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅ bm' ≫ schemeStackMap b)
    (_hjFlat : IsRepresentableWith (HoldsViaSome @Flat) (schemeStackMap b))
    (_sqT : IsTwoCartesianWithCell bm (schemeStackMap b) τ bm' t),
  let moduli : StackOver B := ⟨X.X, bm⟩
  let moduli' : StackOver B' := ⟨X'.X, bm'⟩
  let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
  let pp₁ : StackInGroupoids.Hom moduli.X BB.X :=
    Pseudofunctor.StrongTrans.vcomp Φ₁ (sliceExtensionMap p₀₁)
  let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
  let qq : StackInGroupoids.Hom CC.X BB.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
  let BB' := StackOver.ofSlice (prestableCurveStack n B') hBG' hBS'
  let pp₂ : StackInGroupoids.Hom moduli'.X BB'.X :=
    Pseudofunctor.StrongTrans.vcomp Φ₂ (sliceExtensionMap p₀₂)
  let CC' := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B') hCG' hCS'
  let qq' : StackInGroupoids.Hom CC'.X BB'.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B')
  ∀ (D₁ : StableMapRelativePOTData (U := twoFibreProductStack pp₁ qq) Y.hom curveDim
        moduli pp₁ qq (TauCeti.Stack.twoFiberProduct.fst pp₁ qq)
        (TauCeti.Stack.twoFiberProduct.snd pp₁ qq) (twoFibreProductComm pp₁ qq)
        (fun _ F => IsMixedStableMapTargetMap Y n Φ₁ p₀₁ mp₁ F))
     (D₂ : StableMapRelativePOTData (U := twoFibreProductStack pp₂ qq') Y'.hom curveDim'
        moduli' pp₂ qq' (TauCeti.Stack.twoFiberProduct.fst pp₂ qq')
        (TauCeti.Stack.twoFiberProduct.snd pp₂ qq') (twoFibreProductComm pp₂ qq')
        (fun _ F => IsMixedStableMapTargetMap Y' n Φ₂ p₀₂ mp₂ F)),
    D₁.b = BB.toBase → D₂.b = BB'.toBase →
    ∃ (i : StackInGroupoids.Hom BB'.X BB.X)
      (_ : IsRepresentableWith (HoldsViaSome @Flat) i)
      (_ : (i ≫ BB.toBase : BB'.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅
        BB'.toBase ≫ schemeStackMap b)
      (e : (τ ≫ pp₁ : X'.X.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor) ≅ pp₂ ≫ i),
      IsTwoCartesianWithCell pp₁ i τ pp₂ e ∧
      D₁.pot.IsBaseChangeCompatible D₂.pot τ i e := by
  intro A D α i k hi hk a hα _ _ curveDim curveDim' X X' hX' bm bm' Φ₁ p₀₁ mp₁ Φ₂ p₀₂ mp₂ γ hγ hBG hBS hCG hCS
    hBG' hBS' hCG' hCS' τ l t hjFlat sqT moduli moduli' BB pp₁ CC qq BB' pp₂ CC' qq' D₁ D₂ hb₁ hb₂
  let C := universalPrestableCurve.{0} n
  have H := stableMapRelativePOTData_of_cube (X := X) (X' := X') Y Y' b u sq n curveDim curveDim' hX' bm bm'
    Φ₁ p₀₁ mp₁ Φ₂ p₀₂ mp₂ hBG hBS hCG hCS hBG' hBS' hCG' hCS' τ t hjFlat sqT
    D₁ D₂ hb₁ hb₂
  refine (exists_sliceRestriction_stackMap b (markedCurveStack.{0} n) hBG' hBS' hBG hBS).elim
    fun j hj' => hj'.elim fun o ho' => ho'.2.2.elim fun g hg => hg.elim fun w hw => ?_
  refine (exists_sliceRestriction_stackMap b C.data.curve hCG' hCS' hCG hCS).elim
    fun iC hi' => hi'.elim fun kC hk' => hk'.2.2.elim fun c hc => hc.elim fun v hv => ?_
  have hg₁ := H g c w v
  have hg₂ := hg₁ hw.1 hv.1
  let cg : Pseudofunctor.StrongTrans (sliceExtension (C.over B')) (sliceExtension (C.over B)) := c
  let gg : Pseudofunctor.StrongTrans (sliceExtension (prestableCurveStack n B'))
      (sliceExtension (prestableCurveStack n B)) := g
  have cube₀ := mixedTargetCube_of_slice b Y' Y u n Φ₂ Φ₁ p₀₂ p₀₁ mp₂ mp₁ D₂.F D₁.F
    D₂.valid.1 D₁.valid.1 τ α cg gg l a γ
  have cube := cube₀
    hγ
    hi hk ho'.1 ho'.2.1 hk'.1 hk'.2.1 hα hw.2.some hv.2.some
  refine cube.elim fun E hE => hE.elim fun d hd => ?_
  have hg₃ := hg₂ E d
  exact hg₃ hd

end

/-- The change of target on stable maps is compatible with the relative
obstruction data of mixed families on a Cartesian square of parameters. -/
theorem stableMapStrongBaseChange_relative {B B' : Scheme.{0}}
    (Y : Over B) (Y' : Over B') (b : B' ⟶ B) (u : Y'.left ⟶ Y.left)
    (sq : IsPullback u Y'.hom Y.hom b) (n : ℕ) :
    let P := stableMapObjectProperty Y'.hom n
    let Q := stableMapObjectProperty Y.hom n
    let A := P.fullsubcategory
    let D := Q.fullsubcategory
    ∃ α : sliceExtension A ⟶ sliceExtension D,
      (let X := sliceExtensionTotalComparison A
      let Z := CoGrothendieck.map α ⋙ sliceExtensionTotalComparison D
      ∃ r : Z ⋙ CoGrothendieck.forget D ≅ X ⋙ CoGrothendieck.forget A ⋙ Over.map b,
      (∀ x, (r.hom.app x).left ≫ (sliceExtensionTotalComparisonProjection A).hom.app x =
        (sliceExtensionTotalComparisonProjection D).hom.app ((CoGrothendieck.map α).obj x)) ∧
      ∃ e : ∀ x, (Z.obj x).fiber.obj.of.obj.curve.total ≅ (X.obj x).fiber.obj.of.obj.curve.total,
      (∀ {x y} (f : x ⟶ y), markedMapTotalCurveMap Q (Z.map f) ≫ (e y).hom =
        (e x).hom ≫ markedMapTotalCurveMap P (X.map f)) ∧
      ∀ x, (e x).hom ≫ (X.obj x).fiber.obj.of.obj.curve.toBase =
          (Z.obj x).fiber.obj.of.obj.curve.toBase ≫ (r.hom.app x).left ∧
        (∀ a, (Z.obj x).fiber.obj.of.obj.curve.marking a ≫ (e x).hom =
          (r.hom.app x).left ≫ (X.obj x).fiber.obj.of.obj.curve.marking a) ∧
        (Z.obj x).fiber.obj.of.obj.map ≫ pullback.fst Y.hom (Z.obj x).base.hom =
          (e x).hom ≫ (X.obj x).fiber.obj.of.obj.map ≫ pullback.fst Y'.hom (X.obj x).base.hom ≫ u) ∧
      ∀ [Smooth Y.hom] [Smooth Y'.hom] (curveDim curveDim' : ℤ)
        {X X' : StackOver SpecC} (_hX' : IsSeparatedDMFiniteType X')
        (bm : StackInGroupoids.Hom X.X (schemeStack B))
        (bm' : StackInGroupoids.Hom X'.X (schemeStack B'))
    (Φ₁ : X.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (p₀₁ : stableMapSlicePseudofunctor Y.hom n ⟶ prestableCurveStack n B)
    (mp₁ : liftStrongTrans.{1} p₀₁ ≫ markedCurveStackLiftToFamilies n B ≅ forgetfulMorphism Y.hom n)
    (Φ₂ : X'.X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y'.hom n))
    (p₀₂ : stableMapSlicePseudofunctor Y'.hom n ⟶ prestableCurveStack n B')
    (mp₂ : liftStrongTrans.{1} p₀₂ ≫ markedCurveStackLiftToFamilies n B' ≅ forgetfulMorphism Y'.hom n)
    (hBG : ∀ V : (Over B)ᵒᵖ, IsGroupoid ((prestableCurveStack n B).obj ⟨V⟩))
    (hBS : (prestableCurveStack n B).IsStack (Scheme.fppfTopology.over B))
    (hCG : ∀ V : (Over B)ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B).obj ⟨V⟩))
    (hCS : ((universalPrestableCurve.{0} n).over B).IsStack (Scheme.fppfTopology.over B))
    (hBG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid ((prestableCurveStack n B').obj ⟨V⟩))
    (hBS' : (prestableCurveStack n B').IsStack (Scheme.fppfTopology.over B'))
    (hCG' : ∀ V : (Over B')ᵒᵖ, IsGroupoid (((universalPrestableCurve.{0} n).over B').obj ⟨V⟩))
    (hCS' : ((universalPrestableCurve.{0} n).over B').IsStack (Scheme.fppfTopology.over B'))
    (τ : StackInGroupoids.Hom X'.X X.X) (_l : (τ ≫ Φ₁ : X'.X.toSchPseudofunctor ⟶ sliceExtension D) ≅ Φ₂ ≫ α)
    (t : (τ ≫ bm : X'.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅ bm' ≫ schemeStackMap b)
    (_hjFlat : IsRepresentableWith (HoldsViaSome @Flat) (schemeStackMap b))
    (_sqT : IsTwoCartesianWithCell bm (schemeStackMap b) τ bm' t),
  let moduli : StackOver B := ⟨X.X, bm⟩
  let moduli' : StackOver B' := ⟨X'.X, bm'⟩
  let BB := StackOver.ofSlice (prestableCurveStack n B) hBG hBS
  let pp₁ : StackInGroupoids.Hom moduli.X BB.X :=
    Pseudofunctor.StrongTrans.vcomp Φ₁ (sliceExtensionMap p₀₁)
  let CC := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B) hCG hCS
  let qq : StackInGroupoids.Hom CC.X BB.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B)
  let BB' := StackOver.ofSlice (prestableCurveStack n B') hBG' hBS'
  let pp₂ : StackInGroupoids.Hom moduli'.X BB'.X :=
    Pseudofunctor.StrongTrans.vcomp Φ₂ (sliceExtensionMap p₀₂)
  let CC' := StackOver.ofSlice ((universalPrestableCurve.{0} n).over B') hCG' hCS'
  let qq' : StackInGroupoids.Hom CC'.X BB'.X :=
    sliceExtensionMap ((universalPrestableCurve.{0} n).projectionOver B')
  ∀ (D₁ : StableMapRelativePOTData (U := twoFibreProductStack pp₁ qq) Y.hom curveDim
        moduli pp₁ qq (TauCeti.Stack.twoFiberProduct.fst pp₁ qq)
        (TauCeti.Stack.twoFiberProduct.snd pp₁ qq) (twoFibreProductComm pp₁ qq)
        (fun _ F => IsMixedStableMapTargetMap Y n Φ₁ p₀₁ mp₁ F))
     (D₂ : StableMapRelativePOTData (U := twoFibreProductStack pp₂ qq') Y'.hom curveDim'
        moduli' pp₂ qq' (TauCeti.Stack.twoFiberProduct.fst pp₂ qq')
        (TauCeti.Stack.twoFiberProduct.snd pp₂ qq') (twoFibreProductComm pp₂ qq')
        (fun _ F => IsMixedStableMapTargetMap Y' n Φ₂ p₀₂ mp₂ F)),
    D₁.b = BB.toBase → D₂.b = BB'.toBase →
    ∃ (i : StackInGroupoids.Hom BB'.X BB.X)
      (_ : IsRepresentableWith (HoldsViaSome @Flat) i)
      (_ : (i ≫ BB.toBase : BB'.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor) ≅
        BB'.toBase ≫ schemeStackMap b)
      (e : (τ ≫ pp₁ : X'.X.toSchPseudofunctor ⟶ BB.X.toSchPseudofunctor) ≅ pp₂ ≫ i),
      IsTwoCartesianWithCell pp₁ i τ pp₂ e ∧
      D₁.pot.IsBaseChangeCompatible D₂.pot τ i e := by
  intro P Q A D
  refine (exists_isSliceInclusion A).elim fun i hi => ?_
  refine (exists_isSliceInclusion D).elim fun k hk => ?_
  refine (stableMapSliceBaseChange_forgetful Y'.hom b Y.hom u sq n).elim fun a ha => ?_
  refine ha.elim fun e he => ?_
  refine (stableMapStrongBaseChange_of_slice Y'.hom b Y.hom u n a e he.1 he.2.1 i k hi hk).elim
    fun α hα => ⟨α, hα.2, ?_⟩
  intro _ _ curveDim curveDim' X X' hX' bm bm' Φ₁ p₀₁ mp₁ Φ₂ p₀₂ mp₂
  refine (he.2.2 p₀₂ p₀₁ mp₂ mp₁).elim fun γ hγ => ?_
  exact stableMapRelativePOTData_of_slice Y Y' b u sq n α i k hi hk a hα.1.some
    curveDim curveDim' (X := X) (X' := X') hX' bm bm' Φ₁ p₀₁ mp₁ Φ₂ p₀₂ mp₂ γ
    (fun T x => ⟨(e ⟨T,x⟩).hom, hγ T x, (he.2.1 ⟨T,x⟩).2.2⟩)

end HodgeAtoms.Stack
