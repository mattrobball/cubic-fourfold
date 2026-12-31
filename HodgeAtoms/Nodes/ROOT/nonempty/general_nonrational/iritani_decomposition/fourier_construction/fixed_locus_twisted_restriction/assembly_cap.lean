module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_tower.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.filtered_exchange
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_equation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_explicit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_ambient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_actual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_connected
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_coarse_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_mark_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_arm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_sign
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_pull
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.corrected_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.assembly_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_push
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_insertions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_present
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_evaluation
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open TauCeti.AlgebraicGeometry.Spaces AlgebraicTopology.Singular
open scoped TensorProduct Classical
namespace HodgeAtoms.BigJAssembly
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

local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Lloc" => Localization (equivariantChowDenominators.{0} 1)
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "real" => complexAlgebraicSpaceRealization
local notation "Laur" => LaurentPolynomial ℂ

local notation "PB(" a ")" => (ordinaryCohomologyPullback ℂ (complexAlgebraicSpaceRealization.map a).hom).toRingHom

local notation "Twist[" X ", " L ", " V ", " χ "]" =>
  (List.map (fun i => stackFiniteLocallyFree_tensor (V i)
    (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp (X).stack (X).action).left
      (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm (χ i)))) L).foldr
        stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)

open CategoryTheory.Pretriangulated

/-- `Two[K, E₁, E₀]`: the complex `K` lies in degrees `-1` and `0`, its terms are bundles, and `E₁`
and `E₀` realize the duals of its two terms. -/
local notation "Two[" K ", " E₁ ", " E₀ "]" =>
  ((K).IsStrictlyGE (-1) ∧ (K).IsStrictlyLE 0 ∧ FLF[(K).X (-1)] ∧ FLF[(K).X 0] ∧
    Nonempty (EtaleOf E₁ ≅ ((K).X (-1)).dual) ∧ Nonempty (EtaleOf E₀ ≅ ((K).X 0).dual))
/-- The existential stage data, in elimination form to avoid deeply nested case splits. -/

local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
local notation "wt" => fun i : Fin 1 →₀ ℤ => Finsupp.embDomain
  (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
def Stages
    (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ))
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
    (Q₀ : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hQ : IsSeparatedDMFiniteType (OnBase Q₀))
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) Q₀ Q₀
      (trivialCoherentAction (yonedaGrp.obj Tgrp) Q₀.val) (𝟙 _) dQ)
    (inc : StackOver.Hom (OnBase G) (OnBase Q₀))
    (m : ℕ) (free : Finset (Fin m)) (e : Fin m → ℕ) (kQ : ℤ)
    (zQ : rationalChowGroup (OnBase Q₀).X kQ →+
      LocalizedEquivariantChow (trivialEquivariantDMStack Q₀ hQ 1))
    (V₀ : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[trivialEquivariantDMStack G hg 1]).X)
    (U R : Fin m → StackFiniteLocallyFreeModule (Quo[trivialEquivariantDMStack G hg 1]).X) : Prop :=
  ∀ P : Prop, (
    let X := trivialEquivariantDMStack G hg 1
    let _Y := OnBase G
    let q := (trivialActionQuotientProjection Tgrp G desc' hd).left
    let Q := trivialEquivariantDMStack Q₀ hQ 1
    let πQ := (trivialActionQuotientProjection Tgrp Q₀ dQ hdQ).left
    ∀ (_gp : GeometricPoint (OnBase G).X)
    (B₁ Bzero : (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase Q₀).X) (c₁ c₀ : (Fin 1 →₀ ℤ) → ℕ)
    (_r₁ : ∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = c₁ i)
    (_r₀ : ∀ i x, ∀ t : x.base, ((Bzero i).pullback x).rank t = c₀ i)
    (supp₀ : List (Fin 1 →₀ ℤ)) (_hs₀ : 0 ∉ supp₀)
    (q₀ : ℕ) (u : Fin q₀ ↪ Fin m) (_hfree : free = (Finset.univ.map u)ᶜ)
    (W₁ W₀ : Fin 2 → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase G).X)
    (w₁ w₀ : Fin 2 → (Fin 1 →₀ ℤ) → ℕ)
    (N S : Fin q₀ → (Fin 1 →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase G).X)
    (n s : Fin q₀ → (Fin 1 →₀ ℤ) → ℕ)
    (_rW₁ : ∀ j i x, ∀ t : x.base, ((W₁ j i).pullback x).rank t = w₁ j i)
    (_rW₀ : ∀ j i x, ∀ t : x.base, ((W₀ j i).pullback x).rank t = w₀ j i)
    (_rN : ∀ j i x, ∀ t : x.base, ((N j i).pullback x).rank t = n j i)
    (_rS : ∀ j i x, ∀ t : x.base, ((S j i).pullback x).rank t = s j i)
    (_last₁ : W₁ 1 = fun i => stackFiniteLocallyFree_pullback inc.left (B₁ i))
    (_last₀ : W₀ 1 = fun i => stackFiniteLocallyFree_pullback inc.left (Bzero i))
    (_lw₁ : w₁ 1 = c₁) (_lw₀ : w₀ 1 = c₀)
    (K : Fin 2 → (Fin 1 →₀ ℤ) → CochainComplex (DifferentialStackModules (OnBase G).X) ℤ)
    (_hK : ∀ j, ∀ i ≠ 0, Two[K j i, W₁ j i, W₀ j i])
    (_tri : ∀ i ≠ 0, FilteredCut (OnBase G).X
      ((List.ofFn fun j => N j i).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _))
      (fun j => S j i)
      (K 0 i) (K 1 i))
    (_link : ∀ i : Fin 1 →₀ ℤ, i ≠ 0 → Nonempty ((dmStackDerivedPullback g.left hF.1 hg.1).obj
      ((mkSplitTorusWeightSummandsObjData 1 F hF.1 E desc).summand (Multiplicative.ofAdd i)) ≅
        DerivedCategory.Q.obj (K 0 (emb i))))
    (_ : ∀ i ∉ Set.range emb, IsZero (DerivedCategory.Q.obj (K 0 i))),
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    (∀ xQ : rationalChowGroup (OnBase Q₀).X kQ,
    let yQ := localizedHomogeneousChowClass Q kQ (trivialEquivariantChowLift 1 Q₀ hQ hdQ kQ xQ)
    (∀ L : List (Fin 1 →₀ ℤ), L.Nodup → 0 ∉ L → supp₀ ⊆ L →
      (L.map fun i => Eu[Q, πQ, Bzero i, c₀ i, χ i]).prod (zQ xQ) =
        (L.map fun i => Eu[Q, πQ, B₁ i, c₁ i, χ i]).prod yQ)) →
    (∀ L : List (Fin 1 →₀ ℤ), L.Nodup → 0 ∉ L → supp₀ ⊆ L → ∀ j, (L.map (n j)).sum = e (u j) ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (N j i)), χ].carrier ≅
        (R (u j)).carrier)) →
    (∀ L : List (Fin 1 →₀ ℤ), L.Nodup → 0 ∉ L → supp₀ ⊆ L → ∀ j, (L.map (s j)).sum = 1 ∧
      Nonempty (Twist[X, L, (fun i => stackFiniteLocallyFree_pullback q (S j i)), χ].carrier ≅
        (stackFiniteLocallyFree_dual
          (stackFiniteLocallyFree_tensor (V₀ (u j).castSucc) (U (u j)))).carrier)) →
    P) → P

variable {r : Request}
/-- The slice presentation and the common evaluation, marked line and moving data,
expressed in elimination form. -/
def CapInputs (a : Tower r) (B₀ Z₀ : StackOver SpecC)
    (hB : IsSeparatedDMFiniteType B₀) (incB : StackOver.Hom B₀ (OnBase a.X))
    (qB : StackOver.Hom B₀ Z₀) (l : ℤ) (val : rationalChowGroup Z₀.X l →ₗ[ℚ] Laur) : Prop :=
  ∀ P : Prop, (
    ∀ (F : FppfSliceStack SpecC) (ez : Z₀ = OnBase F),
    let qF : StackOver.Hom B₀ (OnBase F) := ez ▸ qB
    let v : rationalChowGroup (OnBase F).X l →ₗ[ℚ] Laur := ez ▸ val
    let Q₀ := a.X
    let hQ := a.hX
    let kQ := a.k
    let m := r.s
    let free := r.free
    let k₀ := r.k₀
    let j := r.j
    let φ := a.ψ
    let DQ := a.E
    let uQ := a.u
    let zQ := a.z
    let testQ := a.test
    ∀ (hF : IsSeparatedDMFiniteType (OnBase F)) (_con : ConnectedSpace (StackPoints (OnBase F).X))
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (OnBase G))
    (cov : StackOver.Hom (OnBase G) B₀) (_ : cov.left.IsFiberwiseEquiv)
    (_ : IsProperMorphismDMStacks hg hB cov)
    (desc' : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc')
    (g : StackOver.Hom (OnBase G) (OnBase F))
    (dQ : _) (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) Q₀ Q₀
      (trivialCoherentAction (yonedaGrp.obj Tgrp) Q₀.val) (𝟙 _) dQ)
    (inc : StackOver.Hom (OnBase G) (OnBase Q₀)) (_properInc : IsProperMorphismDMStacks hg hQ inc)

    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (cov.left.vcomp incB.left) inc.left)
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (cov.left.vcomp qF.left) g.left),
    let X := trivialEquivariantDMStack G hg 1
    let _Y := OnBase G
    let q := (trivialActionQuotientProjection Tgrp G desc' hd).left
    let Q := trivialEquivariantDMStack Q₀ hQ 1
    let πQ := (trivialActionQuotientProjection Tgrp Q₀ dQ hdQ).left
    ∀ (inc₀ : X.action.action ⟶ Q.action.action)
      (_hi : IsProperMorphismDMStacks X.isDM Q.isDM
        (coherentActionUnderlyingMap Tgrp X.stack X.action Q.stack Q.action inc₀)),
    ∀ (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc.left)
      ((equivariantQuotientMap X Q inc₀).vcomp πQ)),
    let p := equivariantQuotientMap X Q inc₀
    ∀ (VQ : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[Q]).X)
      (UQ RQ : Fin m → StackFiniteLocallyFreeModule (Quo[Q]).X) (e : Fin m → ℕ),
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
      ∀ (d : _) (hdF : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) d)
        (dπ : _) (hdπ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) dπ)
        (_proper : IsProperMorphismDMStacks hg hF g),
    let π := (trivialActionQuotientProjection Tgrp F dπ hdπ).left
      let lift := fun b => localizedHomogeneousChowClass Z l (trivialEquivariantChowLift 1 F hF hdF l b)
    ∀ (f : X.action.action ⟶ Z.action.action)
      (_hf : IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap T X.stack X.action Z.stack Z.action f)),
    ∀ (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
      ((equivariantQuotientMap X Z f).vcomp π)),
    ∀ (b : ℕ) (σ : Fin b → Fin m)
    (_uniq : ∀ i ∈ free, ∃! a, σ a = i)
    (k : Fin b → ℕ) (_hk : ∀ a, σ a ∈ free → k₀ (σ a) = k a)
    (test : LocalizedEquivariantChow Z →+ Laur)
    (tower : LocalizedEquivariantChow Q →+ Laur)
    (L₀ : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X)
    (A₀ : Fin b → StackFiniteLocallyFreeModule (Quo[Q]).X)
    (_hl : ∀ i x, ∀ t : x.base, ((L₀ i).pullback x).rank t = 1)
    (_ha : ∀ i x, ∀ t : x.base, ((A₀ i).pullback x).rank t = 1),
    let pb := fun i => stackFiniteLocallyFree_pullback (equivariantQuotientMap X Z f) (L₀ i)
    let br := fun i => stackFiniteLocallyFree_pullback (equivariantQuotientMap X Q inc₀) (A₀ i)
    (∀ i : Fin b, σ i ∈ free → Nonempty (((pb i.castSucc).carrier ≅ (V₀ (σ i).castSucc).carrier))) →
    Nonempty (((pb (Fin.last b)).carrier ≅ (V₀ (Fin.last m)).carrier)) →
    (∀ i : Fin b, σ i ∉ free → Nonempty (((pb i.castSucc).carrier ≅ (br i).carrier))) →
    let _all := (List.ofFn fun a => localizedEquivariantChernCap Z (L₀ a) 1 ^
      Fin.snoc (α := fun _ => ℕ) k j a).reverse.prod
    let other := (List.ofFn fun a => if σ a ∈ free then 1 else
      localizedEquivariantChernCap Q (A₀ a) 1 ^ k a).prod
    ∀ (corr : LocalizedEquivariantChow Z → LocalizedEquivariantChow Z),
    (∀ x, RestrictedMovingEulerCorrection 1 F hF E desc Z π x (corr x)) →
    (∀ x, testQ x = tower (other x)) →
    ∀
    (_pG : dmFiniteTypeProperStacks.IsProperStack ((OnBase G))) (pF : dmFiniteTypeProperStacks.IsProperStack ((OnBase F)))
    (pQ : dmFiniteTypeProperStacks.IsProperStack ((OnBase Q₀)))
    (A B C : Over (AlgSpace.ofScheme.obj SpecC)) (πG : StackOver.Hom ((OnBase G)) (StackOver.ofAlgSpace A))
    (_hcG : coarseModuliSpaceDMStack ((OnBase G)) hg.1 hg.2.1 hg.2.2 A.left πG.left)
    (πF : StackOver.Hom ((OnBase F)) (StackOver.ofAlgSpace B))
    (hcF : coarseModuliSpaceDMStack ((OnBase F)) hF.1 hF.2.1 hF.2.2 B.left πF.left)
    (coarseMap : A ⟶ B) (_hcoarseMap : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πG.left.vcomp (HodgeAtoms.Stack.ofPresheafHom coarseMap.left.hom)) (g.left.vcomp πF.left)))
    (πC : StackOver.Hom ((OnBase Q₀)) (StackOver.ofAlgSpace C))
    (hcQ : coarseModuliSpaceDMStack ((OnBase Q₀)) hQ.1 hQ.2.1 hQ.2.2 C.left πC.left)
    (coarseInc : A ⟶ C) (_hcoarseInc : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πG.left.vcomp (HodgeAtoms.Stack.ofPresheafHom coarseInc.left.hom)) (inc.left.vcomp πC.left)))
    (oldC : Lloc →+* Laur)
    (newC : Lloc →+* Laur) (τ : Tgrp ⟶ Tgrp) (_ : TauCeti.GroupScheme.IsIsogeny τ)
    (α α' : ULift.{0} (Fin 1) →₀ ℤ)
    (_ : τ ≫ chr α = chr α')
    (_ : oldC (algebraMap _ Lloc (equivariantChowCharacterGenerator (r := 1) α)) = LaurentPolynomial.T 1)
    (_ : newC (algebraMap _ Lloc (equivariantChowCharacterGenerator (r := 1) α')) = LaurentPolynomial.T 1)
    (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) (_ : emb 0 = 0)
    (_ : ∀ i, τ ≫ chr (wt i) = chr (wt (emb i)))
    (Lold : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X),
    let eu := fun E a => localizedEquivariantChowCap Z (characterWeightEulerFactor Z
      (stackFiniteLocallyFree_pullback π E) 1 a)
    (∀ i, ∃ B a a', τ ≫ chr a = chr a' ∧ localizedEquivariantChernCap Z (Lold i) 1 = eu B a ∧
      localizedEquivariantChernCap Z (L₀ i) 1 = eu B a') →
    let old := (List.ofFn fun a => localizedEquivariantChernCap Z (Lold a) 1 ^
      Fin.snoc (α := fun _ => ℕ) k j a).reverse.prod
    ∀
    (Y : Over SpecC) [MulAction ℂˣ (ComplexPoint Y)] [ContinuousSMul ℂˣ (ComplexPoint Y)],
    ∀ (pY : Fin (b+1) → StackOver.Hom (OnBase F) Rep(Y))
      (qY : Fin (b+1) → StackOver.Hom (OnBase Q₀) Rep(Y))
      (_eq : ∀ l V x, (pt(pY l,V).obj (pt(g,V).obj x)).down.as =
        (pt(qY l,V).obj (pt(inc,V).obj x)).down.as),
    let V := (real).obj B
    let W := (real).obj C
    letI : MulAction ℂˣ V := Action.instMulAction (Action.trivial (V := Type) ℂˣ V)
    letI : ContinuousSMul ℂˣ V := trivialTorusAction_continuousSMul V
    letI : MulAction ℂˣ W := Action.instMulAction (Action.trivial (V := Type) ℂˣ W)
    letI : ContinuousSMul ℂˣ W := trivialTorusAction_continuousSMul W
    let j := (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)).symm.toContinuousMap
    let evF := fun l => j.comp ((real).map (coarseModuliFactorOver hF πF hcF (pY l)).val).hom
    let evQ := fun l => j.comp ((real).map (coarseModuliFactorOver hQ πC hcQ (qY l)).val).hom
    ∀ (hp : ∀ l (t : ℂˣ) (x : V), evF l (t • x) = t • evF l x)
      (hq' : ∀ l (t : ℂˣ) (x : W), evQ l (t • x) = t • evQ l x)
      (β : Fin b → BorelCohomologyRing (ComplexPoint Y) ℂ) (z : BorelCohomologyRing (ComplexPoint Y) ℂ),
    let r := fun l y => (borelTrivialActionPolynomialEquiv V (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (evF l) (hp l) y)
    let s := fun l y => (borelTrivialActionPolynomialEquiv W (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (evQ l) (hq' l) y)
    let pFword := (List.ofFn fun l => r l.castSucc (β l)).prod * r (Fin.last b) z
    let pQw := (List.ofFn fun l => s l.castSucc (β l)).prod * s (Fin.last b) z
    (∀ x, v x = bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj B)
      (localizedTrivialActionBettiCycleClass 1 F hF pF πF hcF oldC (old (corr (lift x))) ) pFword) →
    (∀ x, test x = bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj B)
      (localizedTrivialActionBettiCycleClass 1 F hF pF πF hcF newC x) pFword) →
    (∀ x, tower x = bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj C)
      (localizedTrivialActionBettiCycleClass 1 Q₀ hQ pQ πC hcQ newC x) pQw) →
    Stages emb F hF E desc G hg hd g Q₀ hQ hdQ inc m free e kQ zQ V₀ U R →
    P) → P

theorem capOnSlice (a : Tower r) (B₀ Z₀ : StackOver SpecC)
    (hB : IsSeparatedDMFiniteType B₀) (hZ : IsSeparatedDMFiniteType Z₀)
    (incB : StackOver.Hom B₀ (OnBase a.X))
    (qB : StackOver.Hom B₀ Z₀) (l : ℤ) (val : rationalChowGroup Z₀.X l →ₗ[ℚ] Laur)
    (pi : IsProperMorphismDMStacks hB a.hX incB) (pq : IsProperMorphismDMStacks hB hZ qB)
    (geo : CapInputs a B₀ Z₀ hB incB qB l val) (hk : a.k = l) (ξ : rationalChowGroup B₀.X a.k) :
    a.value (chowProperPushforward ℂ a.k hB a.hX incB pi ξ) =
    val (chowProperPushforward ℂ l hB hZ qB pq (rationalChowReindex (X := B₀.X) hk ξ)) := by
  subst l
  apply geo
  intro F ez qF v Q₀ hQ kQ m free k₀ j φ DQ uQ zQ testQ hF con E desc G hg cov he pe dg hd g dQ hdQ inc properInc cj cq X Y₀ q Q πQ inc₀ hi cell p
    VQ UQ RQ e hφ hD huQ hU hR V₀ U R u' hn hu hVQ Z T d hdF dπ hdπ proper π lift f hf cg b σ uniq k hk₀ test tower
    L₀ A₀ hl ha pb br hc ho hb all other corr hm htest pG pF pQ A B C πG hcG πF hcF coarseMap hcoarseMap
    πC hcQ coarseInc hcoarseInc oldC coeff τ hτ α α₁ hα ha₀ ha₁ emb hemb hwt Lold eu hpair old Y actY cy pY qY eq V W
  let : MulAction ℂˣ V := Action.instMulAction (Action.trivial (V := Type) ℂˣ V)
  let : ContinuousSMul ℂˣ V := trivialTorusAction_continuousSMul V
  let : MulAction ℂˣ W := Action.instMulAction (Action.trivial (V := Type) ℂˣ W)
  let : ContinuousSMul ℂˣ W := trivialTorusAction_continuousSMul W
  intro j₀ evF evQ hp hq' β z r₀' s' pFword pQw hval tF tQ stages
  apply stages
  intro X₁ Y₁ q₁ Q₁ πQ₁ gp B₁ Bzero c₁ c₀ r₁ r₀ supp hs
    q₀ u hfree W₁ W₀ w₁ w₀ N S n₀ s rW₁ rW₀ rN rS last₁ last₀ lw₁ lw₀ K hK tri link hoff χ hz hN hS
  subst Z₀
  let := con
  obtain ⟨y,hy,hy'⟩ := bigJFixed_cover_push hg hB a.hX hF cov he incB qB inc g cj cq pe pi pq
    properInc proper rfl ξ
  rw [Tower.value_eq, ← hy, ← hy']

  obtain ⟨Vf,hVf,Bf,rf,sf,hf0,hrf,hBf,hamb⟩ :=
    bigJFixed_cap_ambient F hF pF πF hcF oldC coeff τ hτ α α₁ hα ha₀ ha₁ hdπ E desc corr hm
  let L := (sf.map emb ++ supp).dedup
  have hL : L.Nodup := List.nodup_dedup _
  have hsL : supp ⊆ L := fun i hi => List.mem_dedup.mpr (List.mem_append_right _ hi)
  have hfL : sf.map emb ⊆ L := fun i hi => List.mem_dedup.mpr (List.mem_append_left _ hi)
  have hnL : 0 ∉ L := by
    intro h
    rcases List.mem_append.mp (List.mem_dedup.mp h) with h|h
    · obtain ⟨i,hi,heq⟩ := List.mem_map.mp h
      exact hf0 ((emb.injective (heq.trans hemb.symm)) ▸ hi)
    · exact hs h
  obtain ⟨hrr,hx⟩ := hamb emb hemb hwt L hL hnL hfL
  let image := chowProperPushforward ℂ a.k hg hF g proper y
  obtain ⟨x',heq,hbetti⟩ := hx (fun i => localizedEquivariantChernCap Z (Lold i) 1)
    (fun i => localizedEquivariantChernCap Z (L₀ i) 1) (Fin.snoc (α := fun _ => ℕ) k r.j)
    hpair a.k image
  let Cb := fun j => Function.extend emb (Bf j) (fun _ => stackFiniteLocallyFree_zero _)
  let cr := fun j => Function.extend emb (rf j) (fun _ => 0)
  have heuler := bigJFixed_cap_equation F hF G hg hd hdπ f g cg hf proper a.k y L hnL
    (Cb (-1)) (Cb 0) (cr (-1)) (cr 0) (hrr (-1)) (hrr 0) x' heq
  refine bigJFixed_cap_explicit F hF G hg hd r.free r.k₀ r.j a.X a.hX hdQ inc properInc
    a.k y inc₀ hi cell VQ UQ RQ e a.ψ a.E a.u a.nil a.z hφ hD huQ hU hR u' hn hu hVQ
    f hf σ uniq k hk₀ test tower L₀ A₀ hl ha ?_ (fun i hi => (hc i hi).some) ho.some
    (fun i hi => (hb i hi).some) x' (val image) ?_ a.test htest _ _ heuler L hnL B₁ Bzero
    c₁ c₀ r₁ r₀ (hz _ L hL hnL hsL) ?_
  · intro x
    rw [tF,tQ]
    rw [bigJFixed_insertion_push F hF G hg hd hdπ f g cg hf proper pG pF πG hcG πF hcF
      coarseMap hcoarseMap coeff pFword x,
      bigJFixed_insertion_push a.X a.hX G hg hd hdQ inc₀ inc cell hi properInc pG pQ πG hcG πC hcQ
      coarseInc hcoarseInc coeff pQw x]
    apply congrArg
    exact bigJFixed_cap_coarse_word hg hF a.hX g inc πG hcG πF hcF πC hcQ coarseMap hcoarseMap
      coarseInc hcoarseInc Y pY qY eq hp hq' β z
  · rw [tF]
    refine (hval image).trans ?_
    dsimp only [lift]
    rw [trivialEquivariantChowLift_independent 1 F hF hdF hdπ]
    exact congrArg (fun x => bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj B) x pFword) hbetti
  have skip : ∀ j, u j ∉ free := by
    intro j
    rw [hfree, Finset.mem_compl, not_not]
    exact Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  have ne : ∀ i ∈ L, i ≠ 0 := fun i hi h => hnL (h ▸ hi)
  have shifted := bigJFixed_cap_shift F hF E desc G hg g emb hemb (K 0) link hoff Vf hVf Bf hBf
  have key := bigJFixed_filtered_exchange G hg hd gp L u W₁ W₀ w₁ w₀ N S n₀ s rW₁ rW₀ rN rS K
    (fun j i hi => hK j i (ne i hi)) (fun i hi => tri i (ne i hi))
    (fun i => stackFiniteLocallyFree_pullback g.left (Cb (-1) i))
    (fun i => stackFiniteLocallyFree_pullback g.left (Cb 0 i)) (cr (-1)) (cr 0)
    (fun i => stackFiniteLocallyFree_pullback_rank g.left _ _ (hrr (-1) i))
    (fun i => stackFiniteLocallyFree_pullback_rank g.left _ _ (hrr 0 i))
    (fun i hi => shifted i (ne i hi))
    V₀ U R e u' (fun i => stackFiniteLocallyFree_pullback_rank p _ _ (hVQ i))
    (fun j => stackFiniteLocallyFree_pullback_rank p _ _ (hU _ (skip j)))
    (fun j => stackFiniteLocallyFree_pullback_rank p _ _ (hR _ (skip j))) (fun j => hu _ (skip j))
    (hN L hL hnL hsL) (hS L hL hnL hsL)
  rw [last₁,last₀,lw₁,lw₀] at key
  rw [show r.free = _ from hfree]
  exact key

/-- Data on the tower and its markings after presenting the component.
The moving-stage comparison is the last input, for these specific bundles. -/
def CapGeometry (a : Tower r) (B₀ : StackOver SpecC) (hB : IsSeparatedDMFiniteType B₀)
    (incB : StackOver.Hom B₀ (OnBase a.X))
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)] (qF : StackOver.Hom B₀ (OnBase F))
    {B : Over (AlgSpace.ofScheme.obj SpecC)}
    (πF : StackOver.Hom ((OnBase F)) (StackOver.ofAlgSpace B))
    (hcF : coarseModuliSpaceDMStack ((OnBase F)) hF.1 hF.2.1 hF.2.2 B.left πF.left)
    (coeff : Lloc →+* Laur)
    (poly : Polynomial (OrdinaryCohomologyRing ((real).obj B) ℂ))
    (cap : EndCap[trivialEquivariantDMStack F hF 1])
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) a.X a.X
      (trivialCoherentAction (yonedaGrp.obj Tgrp) a.X.val) (𝟙 _) dQ) : Prop :=
    let Q₀ := a.X
    let hQ := a.hX
    let kQ := a.k
    let m := r.s
    let free := r.free
    let k₀ := r.k₀
    let j := r.j
    let φ := a.ψ
    let DQ := a.E
    let uQ := a.u
    let zQ := a.z
    let testQ := a.test
    ∀ (dπ : _) (hdπ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) dπ)
    (corr : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1) →
      LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1))
    (_hm : ∀ x, RestrictedMovingEulerCorrection 1 F hF E desc (trivialEquivariantDMStack F hF 1)
      (trivialActionQuotientProjection Tgrp F dπ hdπ).left x (corr x))
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (OnBase G))
    (cov : StackOver.Hom (OnBase G) B₀) (_ : cov.left.IsFiberwiseEquiv)
    (_ : IsProperMorphismDMStacks hg hB cov)
    (desc' : _) (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc')
    (g : StackOver.Hom (OnBase G) (OnBase F))
    (inc : StackOver.Hom (OnBase G) (OnBase Q₀)) (_properInc : IsProperMorphismDMStacks hg hQ inc)

    (_ : IsProperMorphismDMStacks hg hF g)
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (cov.left.vcomp incB.left) inc.left)
    (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (cov.left.vcomp qF.left) g.left),
    let X := trivialEquivariantDMStack G hg 1
    let _Y := OnBase G
    let q := (trivialActionQuotientProjection Tgrp G desc' hd).left
    let Q := trivialEquivariantDMStack Q₀ hQ 1
    let πQ := (trivialActionQuotientProjection Tgrp Q₀ dQ hdQ).left
    ∀ (inc₀ : X.action.action ⟶ Q.action.action)
      (_hi : IsProperMorphismDMStacks X.isDM Q.isDM
        (coherentActionUnderlyingMap Tgrp X.stack X.action Q.stack Q.action inc₀)),
    ∀ (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp inc.left)
      ((equivariantQuotientMap X Q inc₀).vcomp πQ)),
    let Z := trivialEquivariantDMStack F hF 1
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
    let π := (trivialActionQuotientProjection Tgrp F dπ hdπ).left
    ∀ (f : X.action.action ⟶ Z.action.action)
      (_hf : IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap T X.stack X.action Z.stack Z.action f)),
    ∀ (_ : @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
      ((equivariantQuotientMap X Z f).vcomp π)),
    ∀ P : Prop, (
    let p := equivariantQuotientMap X Q inc₀
    ∀ (VQ : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[Q]).X)
      (UQ RQ : Fin m → StackFiniteLocallyFreeModule (Quo[Q]).X) (e : Fin m → ℕ),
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
    ∀ (b : ℕ) (σ : Fin b → Fin m)
    (_uniq : ∀ i ∈ free, ∃! a, σ a = i)
    (k : Fin b → ℕ) (_hk : ∀ a, σ a ∈ free → k₀ (σ a) = k a)
    (L₀ : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X)
    (A₀ : Fin b → StackFiniteLocallyFreeModule (Quo[Q]).X)
    (_hl : ∀ i x, ∀ t : x.base, ((L₀ i).pullback x).rank t = 1)
    (_ha : ∀ i x, ∀ t : x.base, ((A₀ i).pullback x).rank t = 1),
    let pb := fun i => stackFiniteLocallyFree_pullback (equivariantQuotientMap X Z f) (L₀ i)
    let br := fun i => stackFiniteLocallyFree_pullback (equivariantQuotientMap X Q inc₀) (A₀ i)
    (∀ i : Fin b, σ i ∈ free → Nonempty (((pb i.castSucc).carrier ≅ (V₀ (σ i).castSucc).carrier))) →
    Nonempty (((pb (Fin.last b)).carrier ≅ (V₀ (Fin.last m)).carrier)) →
    (∀ i : Fin b, σ i ∉ free → Nonempty (((pb i.castSucc).carrier ≅ (br i).carrier))) →
    let _all := (List.ofFn fun a => localizedEquivariantChernCap Z (L₀ a) 1 ^
      Fin.snoc (α := fun _ => ℕ) k j a).reverse.prod
    let other := (List.ofFn fun a => if σ a ∈ free then 1 else
      localizedEquivariantChernCap Q (A₀ a) 1 ^ k a).prod
    ∀
    (newC : Lloc →+* Laur) (τ : Tgrp ⟶ Tgrp) (_ : TauCeti.GroupScheme.IsIsogeny τ)
    (α α' : ULift.{0} (Fin 1) →₀ ℤ)
    (_ : τ ≫ chr α = chr α')
    (_ : coeff (algebraMap _ Lloc (equivariantChowCharacterGenerator (r := 1) α)) = LaurentPolynomial.T 1)
    (_ : newC (algebraMap _ Lloc (equivariantChowCharacterGenerator (r := 1) α')) = LaurentPolynomial.T 1)
    (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) (_ : emb 0 = 0)
    (_ : ∀ i, τ ≫ chr (wt i) = chr (wt (emb i)))
    (Lold : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X),
    let eu := fun E a => localizedEquivariantChowCap Z (characterWeightEulerFactor Z
      (stackFiniteLocallyFree_pullback π E) 1 a)
    (∀ i, ∃ B a a', τ ≫ chr a = chr a' ∧ localizedEquivariantChernCap Z (Lold i) 1 = eu B a ∧
      localizedEquivariantChernCap Z (L₀ i) 1 = eu B a') →
    let old := (List.ofFn fun a => localizedEquivariantChernCap Z (Lold a) 1 ^
      Fin.snoc (α := fun _ => ℕ) k j a).reverse.prod
    cap = old →
    ∀ (_pG : dmFiniteTypeProperStacks.IsProperStack (OnBase G))
    (pQ : dmFiniteTypeProperStacks.IsProperStack ((OnBase Q₀)))
    (A C : Over (AlgSpace.ofScheme.obj SpecC)) (πG : StackOver.Hom ((OnBase G)) (StackOver.ofAlgSpace A))
    (_hcG : coarseModuliSpaceDMStack ((OnBase G)) hg.1 hg.2.1 hg.2.2 A.left πG.left)
    (πC : StackOver.Hom ((OnBase Q₀)) (StackOver.ofAlgSpace C))
    (hcQ : coarseModuliSpaceDMStack ((OnBase Q₀)) hQ.1 hQ.2.1 hQ.2.2 C.left πC.left)
    (Y : Over SpecC) [MulAction ℂˣ (ComplexPoint Y)] [ContinuousSMul ℂˣ (ComplexPoint Y)],
    ∀ (pY : Fin (b+1) → StackOver.Hom (OnBase F) Rep(Y))
      (qY : Fin (b+1) → StackOver.Hom (OnBase Q₀) Rep(Y))
      (_eq : ∀ l V x, (pt(pY l,V).obj (pt(g,V).obj x)).down.as =
        (pt(qY l,V).obj (pt(inc,V).obj x)).down.as),
    let V := (real).obj B
    let W := (real).obj C
    letI : MulAction ℂˣ V := Action.instMulAction (Action.trivial (V := Type) ℂˣ V)
    letI : ContinuousSMul ℂˣ V := trivialTorusAction_continuousSMul V
    letI : MulAction ℂˣ W := Action.instMulAction (Action.trivial (V := Type) ℂˣ W)
    letI : ContinuousSMul ℂˣ W := trivialTorusAction_continuousSMul W
    let j := (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)).symm.toContinuousMap
    let evF := fun l => j.comp ((real).map (coarseModuliFactorOver hF πF hcF (pY l)).val).hom
    let evQ := fun l => j.comp ((real).map (coarseModuliFactorOver hQ πC hcQ (qY l)).val).hom
    ∀ (hp : ∀ l (t : ℂˣ) (x : V), evF l (t • x) = t • evF l x)
      (hq' : ∀ l (t : ℂˣ) (x : W), evQ l (t • x) = t • evQ l x)
      (β : Fin b → BorelCohomologyRing (ComplexPoint Y) ℂ) (z : BorelCohomologyRing (ComplexPoint Y) ℂ),
    let r := fun l y => (borelTrivialActionPolynomialEquiv V (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (evF l) (hp l) y)
    let s := fun l y => (borelTrivialActionPolynomialEquiv W (fun _ _ => rfl)).symm
      (borelCohomologyRingPullback (R := ℂ) (evQ l) (hq' l) y)
    let pFword := (List.ofFn fun l => r l.castSucc (β l)).prod * r (Fin.last b) z
    let pQw := (List.ofFn fun l => s l.castSucc (β l)).prod * s (Fin.last b) z
    poly = pFword →
    (∀ x, testQ x = bigJFixed_componentScalar (complexAlgebraicSpaceRealization.obj C)
      (localizedTrivialActionBettiCycleClass 1 Q₀ hQ pQ πC hcQ newC (other x)) pQw) →
    Stages emb F hF E desc G hg hd g Q₀ hQ hdQ inc m free e kQ zQ V₀ U R →
    P) → P

private theorem capFromGeometry
    (a : Tower r) (B₀ : StackOver SpecC) (hB : IsSeparatedDMFiniteType B₀)
    (incB : StackOver.Hom B₀ (OnBase a.X)) (hinc : IsProperMorphismDMStacks hB a.hX incB)
    (F : FppfSliceStack SpecC) (hF : IsSeparatedDMFiniteType (OnBase F))
    [con : ConnectedSpace (StackPoints (OnBase F).X)] (qF : StackOver.Hom B₀ (OnBase F))
    (hq : IsProperMorphismDMStacks hB hF qF)
    (pF : dmFiniteTypeProperStacks.IsProperStack (OnBase F))
    {B : Over (AlgSpace.ofScheme.obj SpecC)}
    (πF : StackOver.Hom ((OnBase F)) (StackOver.ofAlgSpace B))
    (hcF : coarseModuliSpaceDMStack ((OnBase F)) hF.1 hF.2.1 hF.2.2 B.left πF.left)
    (coeff : Lloc →+* Laur)
    (poly : Polynomial (OrdinaryCohomologyRing ((real).obj B) ℂ))
    (cap : EndCap[trivialEquivariantDMStack F hF 1])
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin 1))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) a.X a.X
      (trivialCoherentAction (yonedaGrp.obj Tgrp) a.X.val) (𝟙 _) dQ)
    (geo : CapGeometry a B₀ hB incB F hF qF πF hcF coeff poly cap E desc hdQ)
    (l : ℤ) (v : rationalChowGroup (OnBase F).X l →ₗ[ℚ] Laur) :
    let Z := trivialEquivariantDMStack F hF 1
    let _T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
      ∀ (d : _) (hdF : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) d)
        (dπ : _) (hdπ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
          (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) dπ),
    let π := (trivialActionQuotientProjection Tgrp F dπ hdπ).left
    let lift := fun b => localizedHomogeneousChowClass Z l (trivialEquivariantChowLift 1 F hF hdF l b)
    ∀ (corr : LocalizedEquivariantChow Z → LocalizedEquivariantChow Z),
    (∀ x, RestrictedMovingEulerCorrection 1 F hF E desc Z π x (corr x)) →
    (∀ x, v x = bigJFixed_componentScalar ((real).obj B)
      (localizedTrivialActionBettiCycleClass 1 F hF pF πF hcF coeff (cap (corr (lift x)))) poly) →
    CapInputs a B₀ (OnBase F) hB incB qF l v := by
  intro Z T d hdF dπ hdπ π lift corr hm hv
  obtain ⟨G,hg,cov,he,pe,dg,hd,g,inc,pi,pg,⟨cj⟩,⟨cq⟩,inc₀,hi,⟨cell⟩,f,hf,⟨cg⟩⟩ :=
    bigJFixed_cap_presentation B₀ hB a.X a.hX F hF incB hinc qF hq hdQ hdπ
  apply geo dπ hdπ corr hm G hg cov he pe dg hd g inc pi pg cj cq inc₀ hi cell f hf cg
  intro p VQ UQ RQ e hφ hD huQ hU hR V₀ U R u' hn hu hVQ b σ uniq k hk L₀ A₀ hl ha pb br hc ho hb
    all other newC τ hτ α α₁ hα ha₀ ha₁ emb hemb hwt Lold eu hpair old hcap pG pQ A C πG hcG πC hcQ Y actY cy pY qY eq V W
  let : MulAction ℂˣ V := Action.instMulAction (Action.trivial (V := Type) ℂˣ V)
  let : ContinuousSMul ℂˣ V := trivialTorusAction_continuousSMul V
  let : MulAction ℂˣ W := Action.instMulAction (Action.trivial (V := Type) ℂˣ W)
  let : ContinuousSMul ℂˣ W := trivialTorusAction_continuousSMul W
  intro j evF evQ hp hq' β z pullF pullQ pFword pQw hpoly htest stages P useData
  let u := coarseModuliFactorOver hg πG hcG (show StackOver.Hom _ _ from
    @CategoryStruct.comp (Over (schemeStack SpecC)) inferInstance _ _ _ g πF)
  let w := coarseModuliFactorOver hg πG hcG (show StackOver.Hom _ _ from
    @CategoryStruct.comp (Over (schemeStack SpecC)) inferInstance _ _ _ inc πC)
  obtain ⟨L,hL⟩ := bigJFixed_component_linear V pFword
  obtain ⟨J,hJ⟩ := bigJFixed_component_linear W pQw
  let test := L.toAddMonoidHom.comp (localizedTrivialActionBettiCycleClass 1 F hF pF πF hcF newC)
  let tower := J.toAddMonoidHom.comp (localizedTrivialActionBettiCycleClass 1 a.X a.hX pQ πC hcQ newC)
  refine useData F rfl hF con E desc G hg cov he pe dg hd g dQ hdQ inc pi cj cq inc₀ hi cell VQ UQ RQ e
    hφ hD huQ hU hR u' hn hu hVQ d hdF dπ hdπ pg f hf cg b σ uniq k hk test tower L₀ A₀ hl ha
    hc ho hb corr hm ?_ pG pF pQ A B C πG hcG πF hcF u.val u.property πC hcQ w.val w.property
    coeff newC τ hτ α α₁ hα ha₀ ha₁ emb hemb hwt Lold hpair Y pY qY eq hp hq' β z ?_ (fun x => hL _) (fun x => hJ _) stages
  · intro x
    exact (htest x).trans (hJ _).symm
  · intro x
    rw [hv,hpoly,hcap]

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "G(" k "," r ")" => splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Specialize the cap comparison to the actual fixed evaluation. -/
theorem capInputs_of_component
    {F : FppfSliceStack (Spec (CommRingCat.of ℂ))} {hF : IsSeparatedDMFiniteType (OnBase F)}
    {X : FppfSliceStack (Spec (CommRingCat.of ℂ))}
    {hX : IsDeligneMumford (OnBase X).X}
    {hS : IsAlgebraicStack (schemeStack (Spec (CommRingCat.of ℂ)))}
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (T')) X.val}
    {actStrict : StrictSliceGroupAction (T') X.val}
    {act : DmStackGroupAction (G := (T').X) (OnBase X).X (OnBase X).toBase}
    {hTX : IsDeligneMumford (groupSchemeActionProduct (T').X (OnBase X)).X}
    {hTTX : IsDeligneMumford (tripDom (G := (T').X) (OnBase X).toBase)}
    {α : (trivialCoherentAction (yonedaGrp.obj (T')) F.val).action ⟶ A.action}
    {D : RelativeDmCotangentPresentation (OnBase X).toBase}
    {K : DerivedCategory (DifferentialStackModules (OnBase X).X)} {φ : K ⟶ D.cotangentObject hX hS}
    (L : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (T').X hX act K hTX
      (smallEtaleHasDerivedCategory _) hTTX (smallEtaleHasDerivedCategory _))
    {x : LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)}
    (_h : CoherentFixedComponentContribution 1 F hF X rfl hX hS A actStrict act hTX α D φ
      L.descentIso (trivialEquivariantDMStack F hF 1) x)
    (hproper : dmFiniteTypeProperStacks.IsProperStack (OnBase F))
    {M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of ℂ)))}
    (π : StackOver.Hom (OnBase F) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (OnBase F) hF.1 hF.2.1 hF.2.2 M.left π.left)
    (coeff : Localization (equivariantChowDenominators.{0} 1) →+* Laur)
    (p : Polynomial (OrdinaryCohomologyRing (complexAlgebraicSpaceRealization.obj M) ℂ))
    (cap : Module.End (Localization (equivariantChowDenominators.{0} 1))
      (LocalizedEquivariantChow (trivialEquivariantDMStack F hF 1)))
    {R : StackOver S} {c : ConnectedComponents (StackPoints R.X)}
    (inc : StackOver.Hom (OnBase F) R) (hi : IsStackConnectedComponentInclusion inc.left c)

    {fixed : Fixed R c} (full : ComponentEvaluation L _h hproper π hc coeff p cap inc hi fixed)
    (a : Tower r) (B₀ : StackOver S) (hB : IsSeparatedDMFiniteType B₀)
    (incB : StackOver.Hom B₀ (OnBase a.X)) (hinc : IsProperMorphismDMStacks hB a.hX incB)
    (qB : StackOver.Hom B₀ fixed.Z) (hq : IsProperMorphismDMStacks hB fixed.hZ qB)
    {dQ : _} (hdQ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) a.X a.X
      (trivialCoherentAction (yonedaGrp.obj Tgrp) a.X.val) (𝟙 _) dQ)
    (geo :
    letI : ConnectedSpace (StackPoints (OnBase F).X) := bigJFixed_cap_connected hi
    ∀ θ : Cell((groupSchemeActionProduct (T').X (OnBase X)).X, (OnBase X).X;
        (coherentActionMorphism A).left, act.smul),
      IsStrictCoherentActionComparison A actStrict act.smul θ →
      ∀ desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (G(ℂ,1)).X hF.1
        (trivialDmStackGroupAction (G(ℂ,1)) F)
        ((dmStackDerivedPullback (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α).left hX hF.1).obj K)
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1)
        (smallEtaleHasDerivedCategory _),
      IsChangeGroupDescent (G := G(ℂ,1)) (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).hom.hom.hom F X
        (coherentActionUnderlyingMap (T') F
          (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α) act
        (coherentFixingCell (T') F X A α) θ hX hF.1 hTX
        (groupSchemeActionProduct_isDeligneMumford (G(ℂ,1)) (OnBase F) hF.1) K
        L.descentIso desc.descentIso →
      ∀ qF : StackOver.Hom B₀ (OnBase F), HEq qB qF →
        CapGeometry a B₀ hB incB F hF qF π hc coeff p cap
          ((dmStackDerivedPullback (coherentActionUnderlyingMap (T') F
            (trivialCoherentAction (yonedaGrp.obj (T')) F.val) X A α).left hX hF.1).obj K)
          desc hdQ) :
    CapInputs a B₀ fixed.Z hB incB qB _ fixed.v := by
  let _con : ConnectedSpace (StackPoints (OnBase F).X) := bigJFixed_cap_connected hi
  cases full with
  | mk θ hθ desc hdesc hA cell C W P h₀ h₁ t₁ t₀ H d hd q corr v hqπ hm hv =>
    obtain ⟨dπ,hdπ,hπ⟩ := hqπ
    obtain rfl := eq_of_heq hπ
    exact capFromGeometry a B₀ hB incB hinc F hF qB hq hproper π hc coeff p cap _ desc hdQ
      (geo θ hθ desc hdesc qB HEq.rfl) _ v d hd dπ hdπ corr hm hv

end HodgeAtoms.BigJAssembly
