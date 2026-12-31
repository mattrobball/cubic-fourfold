module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.is_absolute_mixed_obstruction_descent
public import HodgeAtoms.Nodes.Concepts.is_presented_cochain_pullback_iso
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import Mathlib.CategoryTheory.Monoidal.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.change.equivariant_virtual_fundamental_class_public.tequivariantVirtualFundamentalClass

public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_obstruction_theory_descent
public import HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
import all HodgeAtoms.Nodes.Concepts.is_natural_stable_map_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.is_stable_map_absolute_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_mixed_stable_map_obstruction_arrow
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_tangent_chern_class.twist_square
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonoidalCategory MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- For a restricted postcomposition action, the absolute marking and the
identification on each associated target give the natural theory. -/
theorem stableMapNatural_of_absolute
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
    let D := absoluteEdidinGrahamMixedSpaces q
    ∀ (actS : DmStackGroupAction (G := T'.X) base.X base.toBase)
      (_hs : actS.smul = groupSchemeActionProjectionPseudofunctor T'.X base)
      (m : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
      (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) m X.isDM.1 hS hGX hGS (inferInstance : Flat T'.X.hom))
      (r₁ r₀ : ℕ), E.underlying.HasRanks r₁ r₀ →
      IsStableMapAbsoluteObstructionArrow Y n β (M := M) X.isDM.1 hS E.underlying →
      (∀ (j : ℤ) (a : EdidinGrahamStablePair (K := ℂ) r j M.chowDimension),
        ∃ (O : a.pair.quotient.left → a.pair.quotient.left.Opens), (⨆ x, O x) = ⊤ ∧
          ∀ x, ∃ s : (O x).toScheme ⟶ a.pair.torsorObject.E.left,
            s ≫ a.pair.torsorObject.π.left = (O x).ι) →
      (∀ (j : ℤ) (r₁ r₀ : ℕ), E.underlying.HasRanks r₁ r₀ →
      ∀ A : EdidinGrahamCompatibleObstructionTheories D (X.comparisons j) 0 r₁ r₀,
        IsAbsoluteMixedObstructionDescent X E A →
        ∀ a : EdidinGrahamStablePair (K := ℂ) r j M.chowDimension,
          letI := a.pair.torsorObject.act
          let actU := ModObj.smul (M := T'.X) (X := a.pair.torsorObject.E)
          let actY := (ρ.hom.hom ▷ Y.over) ≫ ModObj.smul (M := T.X) (X := Y.over)
          ∀ (Z : Over a.pair.quotient.left)
            (cover : a.pair.torsorObject.E ⊗ Y.over ⟶ (Over.map a.pair.quotient.hom).obj Z),
            IsAlgebraicAssociatedBundle actU actY a.pair.torsorObject.π Z cover →
            IsMixedStableMapObstructionArrow Y T hT ρ n β a Z cover ((X.comparisons j).mixedDM a)
              (a.mixed D.baseAction) (A.stageBase a) (A.diagram.stage a) (A.stage a)) →
      IsNaturalStableMapObstructionTheory Y T hT ρ n β E := by
  intro S T' hT' X M act base hS hGX hGS q D actS hs m E r₁ r₀ hr ha hl hm
  let : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  refine ⟨ha, ⟨r₁, r₀, hr⟩, fun j i k hk => ⟨?_, ?_⟩⟩
  · obtain ⟨A, _, hd, _⟩ :=
      stableMapMixedObstructionTheoryDescent Y T hT r ρ n β actS hs m E i k hk j
    exact ⟨A, hd⟩
  · intro A hA a
    let := a.pair.torsorObject.act
    refine ⟨?_, hm j i k hk A hA a⟩
    obtain ⟨O, hO, sect⟩ := hl j a
    choose s he using sect
    let U := a.pair.torsorObject
    have := fppfTorsor_isAffineHom (G := T'.X) U.π
    exact exists_algebraicAssociatedBundle_of_sections (G := T'.X) U.π Y.over O hO
      (fun x => Over.homMk (s x) (by rw [← Over.w U.π, reassoc_of% (he x)]; rfl))
      (fun x => Over.OverMorphism.ext (he x))

end HodgeAtoms
