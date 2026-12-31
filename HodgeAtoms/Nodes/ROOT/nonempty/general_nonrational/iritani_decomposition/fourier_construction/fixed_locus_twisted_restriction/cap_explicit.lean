module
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

/-- A fixed-side value represented by a solution of the transported
Euler equation suffices for the cap comparison, also after a change of torus. -/
theorem bigJFixed_cap_explicit
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (OnBase G))
    {desc' : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc')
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
    let y := localizedHomogeneousChowClass X l (trivialEquivariantChowLift 1 G hg hd l ξ)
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
    ∀ (f : X.action.action ⟶ Z.action.action)
      (hf : IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap T X.stack X.action Z.stack Z.action f)),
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
    ∀ (x : LocalizedEquivariantChow Z) (value : H),
    value = test (all x) →
    ∀ testQ : LocalizedEquivariantChow Q →+ H,
    (∀ x, testQ x = tower (other x)) →
    ∀ (g₀ g₁ : EndCap[X]),
    (∀ w, x = push w ↔ push (g₀ w) = push (g₁ y)) →
    ∀ L : List (Fin 1 →₀ ℤ), 0 ∉ L →
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    ∀ (B₁ B₀ : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase Q₀).X)
    (c₁ c₀ : (Fin 1 →₀ ℤ) → ℕ)
    (_ : ∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = c₁ i)
    (_ : ∀ i x, ∀ t : x.base, ((B₀ i).pullback x).rank t = c₀ i),
    let C₁ := fun i => stackFiniteLocallyFree_pullback inc.left (B₁ i)
    let C₀ := fun i => stackFiniteLocallyFree_pullback inc.left (B₀ i)
    let pq := fun (W : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase Q₀).X) (ranks : (Fin 1 →₀ ℤ) → ℕ) =>
      (L.map fun i => Eu[Q, πQ, W i, ranks i, χ i]).prod
    pq B₀ c₀ (zQ xQ) = pq B₁ c₁ yQ →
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
    (a₀ * D * g₁ = g₀ * A * a₁ ∧ Commute D g₀ ∧ Commute a₀ (g₀ * A)) →
    bigJFixed_towerFunctional free k₀ j φ DQ uQ nil zQ testQ xQ = value := by
  intro X Y q Q πQ inc₀ hi cell incl p y xQ yQ VQ UQ RQ e φ DQ uQ nil zQ hφ hD huQ hU hR
    V₀ U R u' hn hu hVQ Z T f hf b σ uniq k hk H inst test tower
    L₀ A₀ hl ha push pb br ht hc ho hb all other x value hval testQ htest g₀ g₁ hp L hne χ B₁ B₀ c₁ c₀ r₁ r₀ C₁ C₀ pq he w prod ψ₀ Euler δ A D₀ a₀ a₁ hw
  have hv := fun i => stackFiniteLocallyFree_pullback_rank p _ _ (hVQ i)
  obtain ⟨D,C,fac,tr,cp⟩ := bigJFixed_marked_lines X Z f hf σ free uniq k k₀ j hk
    Q inc₀ hi test tower L₀ V₀ A₀ hl hv ha ht hc ho hb
  obtain ⟨z,hz,hinc⟩ := bigJFixed_cap_euler_transport Q₀ hQ G hg hd hdQ inc₀ inc cell hi properInc l ξ
    L hne B₁ B₀ c₁ c₀ r₁ r₀ (zQ xQ) he
  have bij := bigJFixed_weight_product_unit G hg hd L hne
    (fun i => stackFiniteLocallyFree_pullback inc.left (B₀ i)) c₀
    (fun i => stackFiniteLocallyFree_pullback_rank inc.left _ _ (r₀ i))
  have step := bigJFixed_cap_product X _ _ _ _ push.toAddMonoidHom D x y z hp bij.1 hz
    free k₀ j V₀ U R e u' hv
    (fun i h => stackFiniteLocallyFree_pullback_rank p _ _ (hU i h))
    (fun i h => stackFiniteLocallyFree_pullback_rank p _ _ (hR i h)) hn hu hw C cp
  let ψ := fun i => localizedEquivariantChernCap X (V₀ i) 1
  let E₁ := fun i => if i ∈ free then (1 : EndCap[X]) else localizedEquivariantChernCap X (R i) (e i)
  apply (bigJFixed_towerFunctional_eq_iff free k₀ j φ DQ uQ nil zQ testQ xQ value).mpr
  have val : value = D (C x) := hval.trans (fac x)
  rw [val, step]
  refine Eq.trans (bigJFixed_matching_transport free k₀ j ψ E₁ u' φ DQ uQ incl.toAddMonoidHom
    testQ ?_ ?_ ?_ z (zQ xQ) hinc).symm ?_
  rotate_left 3
  · apply congrArg finsum
    funext t
    exact (htest _).trans (tr _).symm
  · intro i x
    rw [hφ]
    exact (localizedEquivariantChernCap_pushforward X Q inc₀ hi (VQ i) 1 x).symm
  · intro i h x
    unfold E₁
    rw [ite_eq_right h,hD i h]
    exact (localizedEquivariantChernCap_pushforward X Q inc₀ hi (RQ i) (e i) x).symm
  · intro i h x
    rw [hu i h,huQ i h]
    exact (localizedEquivariantChernCap_pushforward X Q inc₀ hi (UQ i) 1 x).symm

end HodgeAtoms
