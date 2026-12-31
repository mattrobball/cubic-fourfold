module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reweight_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_mark
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option quotPrecheck false
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "up[" κ "]" => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) κ
local notation "dn[" b "]" => Finsupp.embDomain (Equiv.ulift.toEmbedding : ULift.{0} (Fin 1) ↪ Fin 1) b
local notation "tw(" Q "," π "," E "," b ")" => stackFiniteLocallyFree_tensor (PB π E)
    (PB (stackActionQuotientForget Tgrp (Q).stack (Q).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm b))


local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "Ground" => Spec (CommRingCat.of ℂ)
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

open MarkedCurveSections CategoryTheory.Bicategory
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "G₀" => splitTorusOver Ground (ULift.{0} (Fin 1))
local notation "ρ" => (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom
local notation "mon(" Q "," z "," κ ")" => fun R u =>
    (Scheme.Γ.map ((((Q).toBase.vcomp (schemeStackMap (Over.Hom.left z))).app
      ⟨op (Spec R)⟩).toFunctor.obj u).down.as.op) (splitTorusMonomial Ground κ)

/-- The ambient and surviving weights agree at any marking of the glued family. -/
theorem bigJFixed_positive_match (Y : SmoothProjectiveComplexVariety)
    (hTor : IsSplitTorusOver Tgrp) [ModObj (Tgrp).X Y.over] (k : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (z₀ : Over.mk (𝟙 Ground) ⟶ (G₀).X)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z₀.left.op) (splitTorusMonomial Ground v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (cover τ δ : Tgrp ⟶ Tgrp) (hc : τ ≫ δ = cover)
    (aY : DmStackGroupAction (G := (Tgrp).X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (ha : (schemeTargetAction Tgrp Y.over).choose.smul =
      (groupSchemeActionProductChangeGroup δ.hom.hom
        (⟨schemeStack Y.scheme,schemeStackMap Y.structureMap⟩ : StackOver Ground)).vcomp aY.smul) :
    let U := stableMapEquivariantChowStack Y Tgrp hTor k β (𝟙 Tgrp)
    ∀ {D : StackOver Ground} (ev : StackOver.Hom D U.toStackOver)
      {c : ConnectedComponents (StackPoints D.X)} (I : FixedComponentLocalizationInclusion U ev c),
    let F := I.stack
    let Z := trivialEquivariantDMStack F I.isDM 1
    let i₀ := (coherentActionUnderlyingMap Tgrp F Z.action U.stack U.action I.equivariant).left
    ∀ {d : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F Z.action (𝟙 _) d)
      {P : PrestableTheory Y k β} (curve : P.CurveModel)
      {Q : StackOver Ground} (_gp : GeometricPoint Q.X) (g : StackOver.Hom Q (OnBase F)),
    let G := G₀
    let W := groupSchemeActionProduct G.X Q
    let fst := actFst (G := G.X) Q.toBase
    let j := groupSchemeActionProjectionPseudofunctor G.X Q
    ∀ (u₀ : StackInGroupoids.Hom Q.X W.X)
    (_ : u₀.vcomp fst = Q.toBase.vcomp (schemeStackMap (MonObj.one (X := G.X)).left))
    (_ : u₀.vcomp j = Pseudofunctor.StrongTrans.id (St Q.X))
    (sQ : StackInGroupoids.Hom Q.X W.X)
    (_ : sQ.vcomp fst = Q.toBase.vcomp (schemeStackMap z₀.left))
    (hq : sQ.vcomp j = Pseudofunctor.StrongTrans.id (St Q.X))
    (x : StackOver.Hom Q (stableMapDMRealization Y k β)) (_c : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := St Q.X)
      (G := St (stableMapDMRealization Y k β).X)) (g.left.vcomp i₀) x.left),
    let tgt := fst.vcomp (schemeStackMap ((ρ).left ≫ cover.hom.hom.left))
    let us := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ hq
    ∀ V, @bigJFixed_section_loops Y k β Q W.X j u₀ sQ us (Tgrp).X inferInstance aY tgt x P V →
    ∀ v, V v →
    let π := (trivialActionQuotientProjection Tgrp F d hd).left
    let pull := (stackActionQuotientMap Tgrp F U.stack Z.action U.action I.equivariant).left
    ∀ (i : Fin k) (L : StackFiniteLocallyFreeModule (Quo[U]).X),
    IsStableMapQuotientMarkedLine Y Tgrp hTor k β (𝟙 Tgrp) i L →
    ∀ (B : StackFiniteLocallyFreeModule Q.X) (χ : Wt),
    BigJFixedSurvivor (x.left.vcomp P.p) v curve.b i B (mon(Q,z₀,dn[χ])) →
    ∀ (E : StackFiniteLocallyFreeModule (OnBase F).X) (a b : Wt),
    τ ≫ ch a = ch b → Nonempty ((PB pull L).carrier ≅ tw(Z,π,E,a).carrier) →
    b = χ ∧ Nonempty ((PB g.left E).carrier ≅ B.carrier) := by
  intro U D ev comp I F Z i₀ d hd P curve Q gp g G W fst j u₀ hu hu' sQ hs hq x c tgt us V hV
    v hv π pull i L hL B χ hB E a b he dec
  have ht : ((ρ) ≫ τ.hom.hom).left ≫ δ.hom.hom.left = (ρ).left ≫ cover.hom.hom.left := by
    change (((ρ) ≫ τ.hom.hom) ≫ δ.hom.hom).left = ((ρ) ≫ cover.hom.hom).left
    rw [Category.assoc,show τ.hom.hom ≫ δ.hom.hom = cover.hom.hom from
      congrArg (fun u => u.hom.hom) hc]
  have h := bigJFixed_survivor_twist Y hTor k β i F I.equivariant L hL hd E a dec curve
    g u₀ hu hu' aY δ.hom.hom ha τ tgt (congrArg (fun f => fst.vcomp (schemeStackMap f)) ht)
    sQ us x c V hV _ dn[b] (he.trans (congrArg (fun w => ch w) (bigJFixed_up_down b).symm)) hs v hv
  obtain ⟨eq,e⟩ := bigJFixed_survivor_compare gp z₀ hz _ v curve.b i _ B dn[b] dn[χ] h hB
  exact ⟨(bigJFixed_up_down b).symm.trans ((congrArg (fun w => up[w]) eq).trans
    (bigJFixed_up_down χ)),e⟩
end HodgeAtoms.Stack
