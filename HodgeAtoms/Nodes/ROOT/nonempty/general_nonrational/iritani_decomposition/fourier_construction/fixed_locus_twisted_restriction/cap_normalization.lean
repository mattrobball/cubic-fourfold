module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_explicit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_assembly
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_euler_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_product
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_matching_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_product_unit
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.descent
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.commute_cap
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms
open HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "FLF[" M "]" => SheafOfModules.isFiniteLocallyFree
  (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor _))) M
local notation "EtaleOf" E:max =>
  (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
    (stackFiniteLocallyFree_toEtale E)
local notation "Eu[" X ", " π ", " E ", " n ", " χ "]" =>
  localizedEquivariantChowCap X
    (characterWeightEulerFactor X (stackFiniteLocallyFree_pullback π E) n χ)

open CategoryTheory.Pretriangulated

local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators 1))
  (LocalizedEquivariantChow X)
set_option cleanup.letToHave false

/-- For a normalized ordered component, the Euler solution and all marked,
normal and arm caps transport to the same functional as on the full tower. -/
theorem bigJFixed_cap_normalization
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (OnBase G))
    {desc' : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc')
    (g : StackOver.Hom (OnBase G) (OnBase F))
    {m : ℕ} (free : Finset (Fin m)) (k₀ : Fin m → ℕ) (j : ℕ)
    (Q₀ : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hQ : IsSeparatedDMFiniteType (OnBase Q₀))
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) Q₀ Q₀
      (trivialCoherentAction (yonedaGrp.obj Tgrp) Q₀.val) (𝟙 _) dQ)
    (inc : StackOver.Hom (OnBase G) (OnBase Q₀)) (properInc : IsProperMorphismDMStacks hg hQ inc)
    (l : ℤ) (ξ : rationalChowGroup (OnBase G).X l) :
    let X := trivialEquivariantDMStack G hg 1
    let Y := OnBase G
    let q := (trivialActionQuotientProjection Tgrp G desc' hd).left
    let Q := trivialEquivariantDMStack Q₀ hQ 1
    let πQ := (trivialActionQuotientProjection Tgrp Q₀ dQ hdQ).left
    ∀ (inc₀ : X.action.action ⟶ Q.action.action)
      (hi : IsProperMorphismDMStacks X.isDM Q.isDM
        (coherentActionUnderlyingMap Tgrp X.stack X.action Q.stack Q.action inc₀)),
    @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc.left)
      ((equivariantQuotientMap X Q inc₀).vcomp πQ) →
    let incl := localizedEquivariantChowPushforward X Q inc₀ hi
    let p := equivariantQuotientMap X Q inc₀
    let _y := localizedHomogeneousChowClass X l (trivialEquivariantChowLift 1 G hg hd l ξ)
    let xQ := chowProperPushforward ℂ l hg hQ inc properInc ξ
    let yQ := localizedHomogeneousChowClass Q l (trivialEquivariantChowLift 1 Q₀ hQ hdQ l xQ)
    ∀ (VQ : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[Q]).X)
      (UQ RQ : Fin m → StackFiniteLocallyFreeModule (Quo[Q]).X) (e : Fin m → ℕ)
      (φ : Fin (m+1) → EndCap[Q]) (DQ : Fin m → EndCap[Q]) (uQ : Fin m → (EndCap[Q])ˣ)
      (nil : ∀ i ∉ free, IsNilpotent (φ i.castSucc))
      (zQ : rationalChowGroup (OnBase Q₀).X l →+ LocalizedEquivariantChow Q),
    (∀ i, φ i = localizedEquivariantChernCap Q (VQ i) 1) →
    (∀ i ∉ free, DQ i = localizedEquivariantChernCap Q (RQ i) (e i)) →
    (∀ i ∉ free, (uQ i : EndCap[Q]) = localizedEquivariantChernCap Q (UQ i) 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((UQ i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((RQ i).pullback x).rank t = e i) →
    let V₀ := fun i => stackFiniteLocallyFree_pullback p (VQ i)
    let U := fun i => stackFiniteLocallyFree_pullback p (UQ i)
    let R := fun i => stackFiniteLocallyFree_pullback p (RQ i)
    ∀ u' : Fin m → (EndCap[X])ˣ,
    (∀ i ∉ free, IsNilpotent (localizedEquivariantChernCap X (V₀ i.castSucc) 1)) →
    (∀ i ∉ free, (u' i : EndCap[X]) = localizedEquivariantChernCap X (U i) 1) →
    (∀ i x, ∀ t : x.base, ((VQ i).pullback x).rank t = 1) →
    let Z := trivialEquivariantDMStack F hF 1
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
    ∀ (π : StackInGroupoids.Hom (stackActionQuotient T Z.stack Z.action).X (OnBase F).X)
      (_hπ : ∃ (d₀ : _) (hd₀ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) d₀),
        HEq π (trivialActionQuotientProjection Tgrp F d₀ hd₀).left),
      ∀ {d : _} (hdF : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) d)
        (proper : IsProperMorphismDMStacks hg hF g),
      let image := chowProperPushforward ℂ l hg hF g proper ξ
      let lift := fun b => localizedHomogeneousChowClass Z l (trivialEquivariantChowLift 1 F hF hdF l b)
    ∀ (f : X.action.action ⟶ Z.action.action)
      (hf : IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap T X.stack X.action Z.stack Z.action f)),
    @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
      ((equivariantQuotientMap X Z f).vcomp π) →
    ∀ {b : ℕ} (σ : Fin b → Fin m)
    (_uniq : ∀ i ∈ free, ∃! a, σ a = i)
    (k : Fin b → ℕ) (_hk : ∀ a, σ a ∈ free → k₀ (σ a) = k a)
    {H : Type*} [AddCommMonoid H] (test : LocalizedEquivariantChow Z →+ H)
    (tower : LocalizedEquivariantChow Q →+ H)
    (L₀ : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X)
    (A₀ : Fin b → StackFiniteLocallyFreeModule (Quo[Q]).X)
    (_hl : ∀ i x, ∀ t : x.base, ((L₀ i).pullback x).rank t = 1)
    (_ha : ∀ i x, ∀ t : x.base, ((A₀ i).pullback x).rank t = 1),
    let push := localizedEquivariantChowPushforward X Z f hf
    let pb := fun i => stackFiniteLocallyFree_pullback (equivariantQuotientMap X Z f) (L₀ i)
    let br := fun i => stackFiniteLocallyFree_pullback (equivariantQuotientMap X Q inc₀) (A₀ i)
    (∀ x, test (push x) = tower (incl x)) →
    (∀ i : Fin b, σ i ∈ free → ((pb i.castSucc).carrier ≅ (V₀ (σ i).castSucc).carrier)) →
    ((pb (Fin.last b)).carrier ≅ (V₀ (Fin.last m)).carrier) →
    (∀ i : Fin b, σ i ∉ free → ((pb i.castSucc).carrier ≅ (br i).carrier)) →
    let all := (List.ofFn fun a => localizedEquivariantChernCap Z (L₀ a) 1 ^
      Fin.snoc (α := fun _ => ℕ) k j a).reverse.prod
    let other := (List.ofFn fun a => if σ a ∈ free then 1 else
      localizedEquivariantChernCap Q (A₀ a) 1 ^ k a).prod
    ∀ (corr : LocalizedEquivariantChow Z → LocalizedEquivariantChow Z)
      (v : rationalChowGroup (OnBase F).X l → H),
    (∀ x, RestrictedMovingEulerCorrection 1 F hF E desc Z π x (corr x)) →
    (∀ x, v x = test (all (corr (lift x)))) →
    ∀ testQ : LocalizedEquivariantChow Q →+ H,
    (∀ x, testQ x = tower (other x)) →
    (∀ V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
        (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F)
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
        (groupSchemeActionTriple_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
        E desc,
        (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) →
        ∀ (B : ℤ → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
          (ρ : ℤ → (Fin 1 →₀ ℤ) → ℕ) (support : List (Fin 1 →₀ ℤ)),
          0 ∉ support → (∀ l χ x, ∀ t : x.base, ((B l χ).pullback x).rank t = ρ l χ) →
          (∀ l χ, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
            (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B l χ)) ≅
            (moduleWeightSubsheaf 1 F hF.1 (V.complex.X l) (V.quasicoherent l) (V.lin l)
              (Multiplicative.ofAdd χ)).dual)) →
    let a := g.left
    ∃ L : List (Fin 1 →₀ ℤ), L.Nodup ∧ 0 ∉ L ∧ support ⊆ L ∧
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    let D₁ := fun i => stackFiniteLocallyFree_pullback a (B (-1) i)
    let D₀ := fun i => stackFiniteLocallyFree_pullback a (B 0 i)
    ∃ (B₁ B₀ : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase Q₀).X)
    (c₁ c₀ : (Fin 1 →₀ ℤ) → ℕ)
    (_ : ∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = c₁ i)
    (_ : ∀ i x, ∀ t : x.base, ((B₀ i).pullback x).rank t = c₀ i),
    let C₁ := fun i => stackFiniteLocallyFree_pullback inc.left (B₁ i)
    let C₀ := fun i => stackFiniteLocallyFree_pullback inc.left (B₀ i)
    let pq := fun (W : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase Q₀).X) (ranks : (Fin 1 →₀ ℤ) → ℕ) =>
      (L.map fun i => Eu[Q, πQ, W i, ranks i, χ i]).prod
    pq B₀ c₀ (zQ xQ) = pq B₁ c₁ yQ ∧
    let w := fun (V : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule Y.X) (ρ : (Fin 1 →₀ ℤ) → ℕ) (i : (Fin 1 →₀ ℤ)) =>
      Eu[X, q, V i, ρ i, χ i]
    let prod := fun V ρ => (L.map (w V ρ)).prod

    let ψ := fun i => localizedEquivariantChernCap X (V₀ i) 1
    let Euler := fun i => if i ∈ free then (1 : EndCap[X]) else localizedEquivariantChernCap X (R i) (e i)
    let δ := fun i => if i ∈ free then (1 : EndCap[X]) else -ψ i.castSucc - (u' i : EndCap[X])
    let A := (List.ofFn Euler).prod
    let D := (List.ofFn δ).prod
    let a₀ := prod C₀ c₀
    let a₁ := prod C₁ c₁
    let g₀ := prod D₀ (ρ 0)
    let g₁ := prod D₁ (ρ (-1))
    a₀ * D * g₁ = g₀ * A * a₁ ∧ Commute D g₀ ∧ Commute a₀ (g₀ * A)) →
    bigJFixed_towerFunctional free k₀ j φ DQ uQ nil zQ testQ xQ = v image := by
  intro X Y q Q πQ inc₀ hi cell incl p y xQ yQ VQ UQ RQ e φ DQ uQ nil zQ hφ hD huQ hU hR
    V₀ U R u' hn hu hVQ Z T π hπ d hdF proper image lift f hf cg b σ uniq k hk H inst test tower
    L₀ A₀ hl ha push pb br ht hc ho hb all other corr v hm hval testQ htest data
  obtain ⟨d₀,hd₀,he⟩ := hπ
  have cell' := cg
  rw [eq_of_heq he] at cell'
  have eq := bigJFixed_trivial_push F hF G hg hd hd₀ f g cell' hf proper l ξ
  rw [trivialEquivariantChowLift_independent 1 F hF hd₀ hdF] at eq

  obtain ⟨V,hV,B,ρ,supp,h0,hr,hB,hx⟩ :=
    bigJFixed_moving_matching_support F hF E desc X π f hf y (corr (push y)) (hm _)
  obtain ⟨L,hL,hne,hsub,B₁,B₀,c₁,c₀,r₁,r₀,he,hw⟩ := data V hV B ρ supp h0 hr hB
  have hp := (hx Y.X g.left q cg).2 L hL hne hsub
  exact bigJFixed_cap_explicit F hF G hg hd free k₀ j Q₀ hQ hdQ inc properInc l ξ
    inc₀ hi cell VQ UQ RQ e φ DQ uQ nil zQ hφ hD huQ hU hR u' hn hu hVQ
    f hf σ uniq k hk test tower L₀ A₀ hl ha ht hc ho hb (corr (push y)) (v image)
    ((hval _).trans (congrArg (fun t => test (all (corr t))) eq.symm)) testQ htest
    _ _ hp L hne B₁ B₀ c₁ c₀ r₁ r₀ he hw

end HodgeAtoms
