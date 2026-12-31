module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.chart_point
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.scheme_section
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.eval_witness
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.mark_descent
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.twist_low
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell_public.stackTwoFibreProductCartesianSquare
import HodgeAtoms.Nodes.def.stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.def.stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.def.chow.edidin_graham_equivariant_chow_group_public.mixed.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms stableMapObjectProperty_isClosed
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)


private theorem mixedPrincipal_fiber_descent {r : ℕ} {v d : ℤ}
    (a : EdidinGrahamStablePair (K := ℂ) r v d)
    {Q : StackOver S} (q : StackOver.Hom Q (quotientStackOver (GTor(r)).X (Over.mk (𝟙 S))))
    (Y : Over a.pair.quotient.left) (n : ℕ) (i : Fin n)
    (Φ : (a.mixed q).X.toSchPseudofunctor ⟶ sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    {D : StackInGroupoids.{0}} (c : StackInGroupoids.Hom D (schemeStack a.pair.quotient.left))
    (ε : StackInGroupoids.Hom (a.mixed q).X D)
    (yr : StackInGroupoids.Hom D (schemeStack Y.left))
    (τ : StackInGroupoids.Hom (a.mixed q).X (a.mixed q).X) :
    let b := (StackOver.twoFibreProductSnd q a.classifying).left
    let p := (a.principalProjection q).left
    τ.vcomp b = b →
    (∃ e : Pseudofunctor.StrongTrans.Modification (ε.vcomp c) b, ∀ U, IsIso (e.app U)) →
    (∀ x : (a.principalCover q).X.toSchPseudofunctor.CoGrothendieck,
      let z := (map p).obj x
      let y := (map ε).obj ((map τ).obj z)
      let l := (Φ.app ⟨op x.base⟩).toFunctor.obj z.fiber
      let ζ := l.val.fiber.obj.of.obj
      ((c.app ⟨op x.base⟩).toFunctor.obj y.fiber).down.as =
        x.fiber.snd.down.as ≫ a.pair.torsorObject.π.left →
      ((map yr).obj y).fiber.down.as =
        eqToHom l.property.symm ≫ ζ.curve.marking i ≫ ζ.map ≫ pullback.fst Y.hom l.val.base.hom) →
    ∀ (V : Scheme.{0}) (x : (a.mixed q).X.toSchPseudofunctor.obj ⟨op V⟩),
      let l := (Φ.app ⟨op V⟩).toFunctor.obj x
      let ζ := l.val.fiber.obj.of.obj
      ((yr.app ⟨op V⟩).toFunctor.obj ((ε.app ⟨op V⟩).toFunctor.obj ((τ.app ⟨op V⟩).toFunctor.obj x))).down.as =
        eqToHom l.property.symm ≫ ζ.curve.marking i ≫ ζ.map ≫ pullback.fst Y.hom l.val.base.hom := by
  intro b p hτ hd hm V t
  let G := GTor(r)
  let π := a.pair.torsorObject.π
  let _ := a.pair.torsorObject.act
  have _ : IsFppfGTorsor (G := G.X) π := a.pair.torsorObject.isTorsor
  have _ : Flat π.left := IsFppfGTorsor.isFlat (G := G.X) (π := π)
  have _ : Surjective π.left := IsFppfGTorsor.isSurjective (G := G.X) (π := π)
  let q' := TauCeti.Stack.twoFiberProduct.snd.{1,0} b (schemeStackMap π.left)
  have hc : IsTwoCartesian (A := (a.principalCover q).X) p q' b (schemeStackMap π.left) :=
    ⟨stackTwoFibreProductCartesianSquare b (schemeStackMap π.left),rfl,HEq.rfl,HEq.rfl⟩

  refine mixedPrincipal_mark_descent hc (τ.vcomp (ε.vcomp yr)) Y.hom n i Φ ?_ ⟨V,t⟩
  intro x
  apply hm x
  let x₀ := (map p).obj x
  let x' := (map τ).obj x₀
  refine hd.elim fun d _ => ?_
  have h₁ := Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj a.pair.quotient.left) (X := op x.base) ((d.app ⟨op x.base⟩).toNatTrans.app x'.fiber)
  have h₂ := congrArg (fun k : StackInGroupoids.Hom (StackOver.twoFibreProduct q a.classifying).X (schemeStack a.pair.quotient.left) =>
    ((k.app ⟨op x.base⟩).toFunctor.obj x₀.fiber).down.as) hτ
  exact h₁.trans (h₂.trans (Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj a.pair.quotient.left) (X := op x.base) x.fiber.iso.hom))

/-- A single change of the mixed moduli space aligns the chosen evaluation
chart with the natural family at every marking. -/
theorem mixedEvaluationChart_alignment (X : SmoothProjectiveComplexVariety) (T : Grp (Over S))
    (hT : IsSplitTorusOver T) [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : GTor(r) ⟶ T) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    {v d : ℤ} (a : EdidinGrahamStablePair (K := ℂ) r v d)
    (Y : Over a.pair.quotient.left)
    (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (Φ : (a.mixed (stackActionQuotientForget GTor(r) (stableMapEquivariantChowStack X T hT n β ρ).stack
          (stableMapEquivariantChowStack X T hT n β ρ).action)).X.toSchPseudofunctor ⟶
        sliceExtension (stableMapSlicePseudofunctor Y.hom n))
    (h : IsNaturalMixedStableMap X T hT ρ n β a Y cover Φ)
    (hr : r = 1 ∨ r = 2)
    (yr₁ : StackOver.Hom
      (a.mixed (stackActionQuotientForget _ (schemeActionEquivariantChowStack T X.over ρ).stack
        (schemeActionEquivariantChowStack T X.over ρ).action))
      (Rep ((Over.map a.pair.quotient.hom).obj Y)))
    (hyr₁Equiv : ∀ V, ((yr₁.left.app V).toFunctor).IsEquivalence)
    (P₁ : Over S) [AlgebraicGeometry.IsIntegral P₁.left] [IsProper P₁.hom]
    (πP : P₁ ⟶ (Over.map a.pair.quotient.hom).obj Y)
    (ΔP : (Over.map a.pair.quotient.hom).obj Y ⟶ P₁)
    (hret : ΔP ≫ πP = 𝟙 _) :
    let G := GTor(r)
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let Z := schemeActionEquivariantChowStack T X.over ρ
    let q := stackActionQuotientForget G M.stack M.action
    let b := (StackOver.twoFibreProductSnd q a.classifying).left
    let z := (StackOver.twoFibreProductFst q a.classifying).left
    ∀ rep : Z.stack.val = Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over),
      MixedAssociatedBundleQuotientChart a Z.stack Z.action X.over ((Over.map a.pair.quotient.hom).obj Y) rep cover yr₁ →
      ∃ τ : StackOver.Hom (StackOver.twoFibreProduct q a.classifying) (StackOver.twoFibreProduct q a.classifying), τ.left.vcomp b = b ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := (StackOver.twoFibreProduct q a.classifying).X.toSchPseudofunctor)
          (G := (stackActionQuotient G M.stack M.action).X.toSchPseudofunctor)) (τ.left.vcomp z) z) ∧
        τ.left.IsFiberwiseEquiv ∧ ∀ i : Fin n,
          let ε := stackActionMixedQuotientMapAlong G M.stack M.action a.classifying Z.stack Z.action
            (stableMapChowEvaluation X T hT n β ρ i)
          ∀ (V : Scheme.{0}) (x : (StackOver.twoFibreProduct q a.classifying).X.toSchPseudofunctor.obj ⟨op V⟩),
            let l := (Φ.app ⟨op V⟩).toFunctor.obj x
            let ζ := l.val.fiber.obj.of.obj
            ((yr₁.left.app ⟨op V⟩).toFunctor.obj ((ε.left.app ⟨op V⟩).toFunctor.obj ((τ.left.app ⟨op V⟩).toFunctor.obj x))).down.as =
              eqToHom l.property.symm ≫ ζ.curve.marking i ≫ ζ.map ≫ pullback.fst Y.hom l.val.base.hom := by
  intro G M Z q b z rep hchart
  have hs := mixedSchemeChart_section a Z.stack Z.action X.over ((Over.map a.pair.quotient.hom).obj Y) rep cover yr₁ hchart
  refine hs.elim fun ρy hy => ?_
  have hw := mixedAlignedEvaluationWitness X T ρ a Y yr₁ hyr₁Equiv P₁ πP ΔP hret ρy hy.1 M.stack M.action
  refine hw.elim fun σ hσ => ?_
  have hm := mixedEvaluationChart_point X T hT ρ n β a Y cover Φ h
  refine hm.elim fun θ hθ => ?_
  have ht := mixedAlignedProjection a M.stack M.action
    (mixedProjectionTwist_lowRank X T hT ρ hr n β a) σ θ hσ.1 hθ.1
  refine ht.elim fun τ hτ => ⟨τ,hτ.1,hτ.2.1,hτ.2.2.1,?_⟩
  intro i ε
  let f := stableMapChowEvaluation X T hT n β ρ i
  let p := (a.principalProjection q).left
  let c := (StackOver.twoFibreProductSnd (stackActionQuotientForget G Z.stack Z.action) a.classifying).left
  refine mixedPrincipal_fiber_descent a q Y n i Φ c ε.left yr₁.left τ.left hτ.1
    (stackActionMixedQuotientMapAlong_snd G M.stack M.action a.classifying Z.stack Z.action f) ?_
  intro x x₀ y l ζ hb
  let x' := (map τ.left).obj x₀
  let u : x.base ⟶ a.pair.torsorObject.E.left := x.fiber.snd.down.as
  refine (hy.2 y u hb).elim fun s hs => ?_
  refine (hτ.2.2.2 x₀).elim fun j hj => (hσ.2 f x').elim fun e he => ?_
  let P := stackActionQuotientSlicePresentation G M.stack M.action
  let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let χ := actionQuotientUnderlyingTestMarking G M.stack M.action
  let ψ := actionQuotientUnderlyingTestMarking G Z.stack Z.action
  let cy := (map (a.toQuotient (stackActionQuotientForget G Z.stack Z.action)).left).obj y
  have hm' := mixedAlignedTotalMap (G := G) (A := M.action) (B := Z.action) f W χ.val
    (fun t => ⟨_,χ.property t⟩) j.hom rfl hj.1 e.hom he.1 (ψ.val.hom.app cy)
    ⟨_,ψ.property cy⟩ (θ.app x₀) (σ.app x') (ρy.app y) hj.2 he.2
  exact hm'.elim fun m h'' => hθ.2 rep x i _ m _ s (ψ.val.app cy) _ h''.1 h''.2 hs.1 hs.2.1 hs.2.2

end HodgeAtoms
