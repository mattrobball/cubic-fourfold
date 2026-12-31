module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twist_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.reweight_line
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_twist
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_mark
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial.api
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.positive_collect
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_connected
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

/-- At the same section loop as the glued family, the original marked lines
reweight to the prescribed central and arm factors of the positive cap. -/
theorem bigJFixed_positive_lines (Y : SmoothProjectiveComplexVariety)
    (hTor : IsSplitTorusOver Tgrp) [ModObj (Tgrp).X Y.over] (h : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (z₀ : Over.mk (𝟙 Ground) ⟶ (G₀).X)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z₀.left.op) (splitTorusMonomial Ground v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (cover τ δ : Tgrp ⟶ Tgrp) (hτ : TauCeti.GroupScheme.IsIsogeny τ) (hc : τ ≫ δ = cover)
    (aY : DmStackGroupAction (G := (Tgrp).X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (ha : (schemeTargetAction Tgrp Y.over).choose.smul =
      (groupSchemeActionProductChangeGroup δ.hom.hom
        (⟨schemeStack Y.scheme,schemeStackMap Y.structureMap⟩ : StackOver Ground)).vcomp aY.smul) :
    let k := h+1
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
    ∀ (L : Fin k → StackFiniteLocallyFreeModule (Quo[U]).X),
    (∀ l, IsStableMapQuotientMarkedLine Y Tgrp hTor k β (𝟙 Tgrp) l (L l)) →
    let M := fun l => PB pull (L l)
    ∀ (X R : AffineEquivariantDMStack ℂ 1) {A : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom (Quo[X]).X Q.X) (πQ : StackInGroupoids.Hom (Quo[R]).X A)
    (inc : StackInGroupoids.Hom Q.X A)
    (i : X.action.action ⟶ R.action.action) (f : X.action.action ⟶ Z.action.action)
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc)
      ((equivariantQuotientMap X R i).vcomp πQ))
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
      ((equivariantQuotientMap X Z f).vcomp π)),
    ∀ {m : ℕ} (σ : Fin h → Fin m) (free : Finset (Fin m))
    (C : Fin (m+1) → StackFiniteLocallyFreeModule A)
    (B : Fin h → StackFiniteLocallyFreeModule A) (χ : Fin h → Wt),
    (∀ l, σ l ∈ free → B l = C (σ l).castSucc ∧ χ l = 0) →
    (∀ l x t, ((B l).pullback x).rank t = 1) →
    (∀ x t, ((C (Fin.last m)).pullback x).rank t = 1) →
    (∀ l : Fin h, BigJFixedSurvivor (x.left.vcomp P.p) v curve.b l.castSucc
      (PB inc (B l)) (mon(Q,z₀,dn[χ l]))) →
    BigJFixedSurvivor (x.left.vcomp P.p) v curve.b (Fin.last h)
      (PB inc (C (Fin.last m))) (fun _ _ => 1) →
    let eu := fun E a => localizedEquivariantChowCap Z (characterWeightEulerFactor Z (PB π E) 1 a)
    ∃ L₀ : Fin (h+1) → StackFiniteLocallyFreeModule (Quo[Z]).X,
    (∀ l x t, ((L₀ l).pullback x).rank t = 1) ∧
    let pb := fun l => PB (equivariantQuotientMap X Z f) (L₀ l)
    let p := equivariantQuotientMap X R i
    (∀ l : Fin h, σ l ∈ free →
      Nonempty ((pb l.castSucc).carrier ≅ (PB p (PB πQ (C (σ l).castSucc))).carrier)) ∧
    Nonempty ((pb (Fin.last h)).carrier ≅ (PB p (PB πQ (C (Fin.last m)))).carrier) ∧
    (∀ l : Fin h, σ l ∉ free →
      Nonempty ((pb l.castSucc).carrier ≅ (PB p tw(R,πQ,B l,χ l)).carrier)) ∧
    ∀ l, ∃ E a b, τ ≫ ch a = ch b ∧ localizedEquivariantChernCap Z (M l) 1 = eu E a ∧
      localizedEquivariantChernCap Z (L₀ l) 1 = eu E b := by
  intro k U D ev comp I F Z i₀ d hd P curve Q gp g G W fst j u₀ hu hu' sQ hs hq x c tgt us V hV
    v hv π pull L hL M X R A q πQ inc i f sq sf m σ free C B χ hfree hB hC surv last
  let _conn : ConnectedSpace (StackPoints (OnBase F).X) := bigJFixed_cap_connected I.isComponent
  have hm := bigJFixed_positive_match Y hTor k β z₀ hz cover τ δ hc aY ha ev I hd curve gp g
    u₀ hu hu' sQ hs hq x c V hV v hv
  refine bigJFixed_positive_collect F I.isDM hd τ hτ X R q πQ inc g.left i f sq sf σ free
    C B χ hfree hB hC M ?_ (fun l => hm l.castSucc (L _) (hL _) _ _ (surv l)) ?_
  · intro l
    exact stackFiniteLocallyFree_pullback_rank pull (L l) 1
      (isStableMapQuotientMarkedLine_rank_one Y Tgrp hTor k β (𝟙 Tgrp) l (L l) (hL l))
  · refine hm (Fin.last h) (L _) (hL _) (PB inc (C (Fin.last m))) 0 ?_
    refine (congrArg (BigJFixedSurvivor (x.left.vcomp P.p) v curve.b (Fin.last h)
      (PB inc (C (Fin.last m)))) ?_).mpr last
    funext T y
    simp only [Finsupp.embDomain_zero,Finsupp.coe_zero,splitTorusMonomial_zero_eq_one,map_one]
    rfl
end HodgeAtoms.Stack
