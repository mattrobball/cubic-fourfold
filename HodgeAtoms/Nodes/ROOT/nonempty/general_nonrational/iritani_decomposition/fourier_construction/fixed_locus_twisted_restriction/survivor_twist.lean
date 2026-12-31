module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_parameter
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_unique
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import TauCeti.CategoryTheory.Monoidal.Cartesian.Mon
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_parameter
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

/-- The ordinary line of a quotient twist survives on the ordering cover
with the character transported to the common section. -/
theorem bigJFixed_survivor_twist (Y : SmoothProjectiveComplexVariety)
    (hT : IsSplitTorusOver Torus) [ModObj (Torus).X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (i₀ : Fin n) :
    let X := stableMapEquivariantChowStack Y Torus hT n β (𝟙 Torus)
    ∀ (F : FppfSliceStack S₀),
    let A := trivialCoherentAction (yonedaGrp.obj Torus) F.val
    ∀ (α : A.action ⟶ X.action.action),
    let Q₁ := stackActionQuotient Torus X.stack X.action
    let q := (stackActionQuotientMap Torus F X.stack A X.action α).left
    ∀ (L₁ : StackFiniteLocallyFreeModule Q₁.X), IsStableMapQuotientMarkedLine Y Torus hT n β (𝟙 Torus) i₀ L₁ →
    let i : St (OnBase F).X ⟶ St (stableMapDMRealization Y n β).X := (coherentActionUnderlyingMap Torus F A X.stack X.action α).left
    ∀ {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Torus) F F A (𝟙 _) d)
      (E : StackFiniteLocallyFreeModule (OnBase F).X) (χ : ULift.{0} (Fin 1) →₀ ℤ),
    let p := (trivialActionQuotientProjection Torus F d hd).left
    let r := (stackActionQuotientForget Torus F A).left
    Nonempty ((PB q L₁).carrier ≅ (stackFiniteLocallyFree_tensor (PB p E)
      (PB r (torusCharacterLine (ρ).symm χ))).carrier) →
    ∀ {P : PrestableTheory Y n β} (m : P.CurveModel) {Q : StackOver S₀}
      (p : StackOver.Hom Q (OnBase F)),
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
    (σ : Torus ⟶ Torus) (t₀ : St W.X ⟶ St (schemeStack L.left))
    (_ : fst ≫ₛ schemeStackMap (((ρ).hom.hom.hom ≫ σ.hom.hom).left ≫ δ.left) = t₀)
    (s : St Q.X ⟶ St W.X) (us : s ≫ j ≅ 𝟙 (St Q.X)),
    ∀ (g : StackOver.Hom Q (stableMapDMRealization Y n β))
      (_ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St Q.X)
        (G := St (stableMapDMRealization Y n β).X)) (p.left.vcomp i) g.left),
    ∀ V : (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St Q.X) (G := St P.B))
      (g.left.vcomp P.p) (g.left.vcomp P.p)) → Prop,
    bigJFixed_section_loops (Y := Y) (k := n) (β := β) (Q := Q) (W := W.X) j w (s := s) us aY t₀ g P V →
    ∀ (f₀ : St Q.X ⟶ St (schemeStack (G₀).X.left)) (κ : Fin 1 →₀ ℤ)
      (_ : σ ≫ ch χ = ch up[κ]) (_ : s ≫ₛ fst = f₀),
    ∀ u, V u → BigJFixedSurvivor (g.left.vcomp P.p) u m.b i₀
      (stackFiniteLocallyFree_pullback p.left E)
      (fun R x => (Scheme.Γ.map ((ap(f₀,Spec R)).obj x).down.as.op) (splitTorusMonomial Ground κ)) := by
  intro X F A α Q₁ q L₁ hL i d hd E χ p₀ r h P m Q p W j fst w hw hw' L _ aY δ ha σ t₀ hg s us
    g he V hV f₀ κ hc hf v hVv
  let := degreeStableMapProperty_isClosed Y n β
  have H := bigJFixed_survivor_label Y hT n β i₀ F α L₁ hL hd E χ h m
  refine H.elim fun a k => k.elim fun hG k => k.elim fun hS k => k.elim fun N k => ?_
  have hi := bigJFixed_survivor_action Torus F X.stack A (degreeStableMapCoherentAction Y Torus hT n β)
    a α k.1
  have key := bigJFixed_survivor_family Y hT n β a N i₀ k.2.1 χ k.2.2.1 m p w hw hw'
    aY δ ha σ t₀ hg s us
  dsimp only at key
  have eq : (coherentActionUnderlyingMap Torus F A X.stack (degreeStableMapCoherentAction Y Torus hT n β) a).left =
      i := congrArg (fun x => x.left) hi
  erw [eq] at key
  exact key g he E k.2.2.2 V hV f₀ κ hc hf v hVv

end HodgeAtoms.Stack
