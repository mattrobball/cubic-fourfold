module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_repull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_moving
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_positive_witness
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (St A).obj ⟨op S⟩
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2


local notation "YS(" Y ")" => (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),
  schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver S₀)


local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "I₁" => ULift.{0} (Fin 1)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ I₁
local notation "G₀" => splitTorusOver Ground I₁
local notation "ρ" => splitTorusOverSpecIso ℂ I₁
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "up[" κ "]" => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ I₁) κ

local notation "PB" => stackFiniteLocallyFree_pullback


attribute [local instance] smallEtaleHasDerivedCategory
open CategoryTheory.Bicategory

/-- At any marked slot, including the outgoing node, the specified arm line and
its transported weight give the survivor on the ordering cover. -/
theorem bigJFixed_survivor_positive (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver Torus) [ModObj (Torus).X Y.over] (m : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let n := m+1
    let U := stableMapEquivariantChowStack Y Torus hT n β (𝟙 Torus)
    ∀ {D : StackOver S₀} (ev : StackOver.Hom D U.toStackOver)
      {c : ConnectedComponents (StackPoints D.X)} (I : FixedComponentLocalizationInclusion U ev c)
      (parts : BigJAssembly.Arm I.stack I.isDM m) (σ : Torus ⟶ Torus),
    (let B₁ := I.stack
     let hX := I.isDM
     let X := OnBase B₁
     let Q := trivialEquivariantDMStack B₁ hX 1
     let ambient := stableMapEquivariantChowStack Y Torus hT n β (𝟙 Torus)
     let M := ambient.toStackOver
     let act := (torusStableMapPostcompositionAction Y Torus hT n β).descendedAction
     let base : StackOver S₀ := ⟨schemeStack S₀, 𝟙 (schemeStack S₀).toSchPseudofunctor⟩
     let hS := (schemeStack_isDeligneMumford S₀).isAlgebraicStack
     let hGX := groupSchemeActionProduct_isDeligneMumford Torus M ambient.isDM.1
     let hGS := (groupSchemeActionProduct_isDeligneMumford Torus base (schemeStack_isDeligneMumford S₀)).isAlgebraicStack
     letI _conn : ConnectedSpace (StackPoints X.X) := bigJFixed_cap_connected I.isComponent
     ∃ (actS : DmStackGroupAction (G := (Torus).X) base.X base.toBase)
     (_ : actS.smul = groupSchemeActionProjectionPseudofunctor (Torus).X base)
     (mu : EquivariantDmStackMorphism M.X base.X M.toBase base.toBase M.toBase act actS)
     (E : EquivariantPerfectObstructionTheory (X := M) (Y := base) mu ambient.isDM.1 hS hGX hGS
     (inferInstance : Flat (Torus).X.hom))
     (r₁ r₀ : ℕ) (x : LocalizedEquivariantChow Q)
     (lines : Fin n → StackFiniteLocallyFreeModule (stackActionQuotient Torus ambient.stack ambient.action).X)
     (coh : CoherentFixedComponentContribution 1 B₁ hX ambient.stack rfl ambient.isDM.1 hS
     ambient.action (degreeStableMapStrictSliceAction Y Torus hT n β) act hGX I.equivariant
     E.underlying.presentation E.underlying.morphism E.sourceDescent.descentIso Q x),
     IsMarkedNaturalStableMapObstructionTheory Y Torus hT (𝟙 Torus) n β E ∧
     E.underlying.HasRanks r₁ r₀ ∧ (r₀ : ℤ) - r₁ = gwVirtualDimension Y n β ∧
     (∀ i, IsStableMapQuotientMarkedLine Y Torus hT n β (𝟙 Torus) i (lines i)) ∧
     let pull := (stackActionQuotientMap Torus B₁ ambient.stack Q.action ambient.action I.equivariant).left
     BigJAssembly.ArmComparison E.sourceDescent coh σ
     (fun i => stackFiniteLocallyFree_pullback pull (lines i)) parts) →
    ∀ {P : PrestableTheory Y n β} (mdl : P.CurveModel) {Q : StackOver S₀}
      {H K : StackInGroupoids.{0}} (inc : StackInGroupoids.Hom Q.X H)
      (pK : StackInGroupoids.Hom H K) (projA : StackInGroupoids.Hom K (OnBase I.stack).X)
      (p : StackOver.Hom Q (OnBase I.stack))
      (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory p.left ((inc.vcomp pK).vcomp projA)),
    let W := groupSchemeActionProduct (G₀).X Q
    let j : St W.X ⟶ St Q.X := groupSchemeActionProjectionPseudofunctor (G₀).X Q
    let fst : St W.X ⟶ St (schemeStack (G₀).X.left) := actFst (G := (G₀).X) Q.toBase
    ∀ (w : St Q.X ⟶ St W.X)
    (_ : w ≫ₛ fst = Q.toBase ≫ₛ schemeStackMap (MonObj.one (X := (G₀).X)).left)
    (_ : w ≫ₛ j = Pseudofunctor.StrongTrans.id (St Q.X))
    {L : Over S₀} [GrpObj L]
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (δ : (Torus).X ⟶ L) (_ : (schemeTargetAction Torus Y.over).choose.smul =
      (groupSchemeActionProductChangeGroup δ YS(Y)).vcomp aY.smul)
    (t₀ : St W.X ⟶ St (schemeStack L.left))
    (_ : fst ≫ₛ schemeStackMap (((ρ).hom.hom.hom ≫ σ.hom.hom).left ≫ δ.left) = t₀)
    (s : St Q.X ⟶ St W.X) (us : s ≫ j ≅ 𝟙 (St Q.X)),
    ∀ (g : StackOver.Hom Q (stableMapDMRealization Y n β))
      (_ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St Q.X)
        (G := St (stableMapDMRealization Y n β).X)) (p.left.vcomp (I.component.left.vcomp ev.left)) g.left),
    ∀ V : (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St Q.X) (G := St P.B))
      (g.left.vcomp P.p) (g.left.vcomp P.p)) → Prop,
    bigJFixed_section_loops (Y := Y) (k := n) (β := β) (Q := Q) (W := W.X) j w (s := s) us aY t₀ g P V →
    ∀ (f₀ : St Q.X ⟶ St (schemeStack (G₀).X.left)) (_ : s ≫ₛ fst = f₀),
    ∀ u, V u → ∀ (i : Fin n) (κ : Fin 1 →₀ ℤ), up[κ] = parts.weight i →
    BigJFixedSurvivor (g.left.vcomp P.p) u mdl.b i
      (PB inc (PB pK (PB projA (parts.line i))))
      (fun R x => (Scheme.Γ.map ((ap(f₀,Spec R)).obj x).down.as.op) (splitTorusMonomial Ground κ)) := by
  intro n U D ev c I parts σ arms P mdl Q H K inc pK projA p hp W j fst w hw hw' L _ aY δ ha
    t₀ hg s us g he V hV f₀ hf u hu i κ hκ
  let _conn : ConnectedSpace (StackPoints (OnBase I.stack).X) := bigJFixed_cap_connected I.isComponent
  refine arms.elim fun actS h => h.elim fun hs h => h.elim fun mu h => h.elim fun E h => ?_
  refine h.elim fun r₁ h => h.elim fun r₀ h => h.elim fun x h => h.elim fun lines h =>
    h.elim fun coh h => ?_
  have hL := h.2.2.2.1
  have hcmp := h.2.2.2.2
  have laws := BigJAssembly.ArmComparison.moving E.sourceDescent coh σ _ hcmp
  refine laws.elim fun θ h => h.2.elim fun desc h => ?_
  obtain ⟨a,_,hc,dec⟩ := h.2.2.2.1
  refine bigJFixed_survivor_repull inc pK projA p.left hp (parts.line i) ?_
  exact bigJFixed_survivor_twist Y hT n β i I.stack I.equivariant (lines i) (hL i)
    parts.hd (parts.line i) (a i) (dec i) mdl p w hw hw' aY δ ha σ t₀ hg s us g
    (whiskerLeftIso (B := SchPseudofunctor.{0}) p.left I.overEvaluation ≪≫ he)
    V hV f₀ κ ((hc i).trans (congrArg (fun χ => ch χ) hκ.symm)) hf u hu
end HodgeAtoms.Stack
