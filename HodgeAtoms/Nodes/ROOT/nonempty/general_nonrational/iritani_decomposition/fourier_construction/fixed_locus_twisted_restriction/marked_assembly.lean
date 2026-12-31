module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_push
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_test
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trivial_push
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_relation.descent
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_euler_cap_independent.commute_cap
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

variable {r : ℕ}
open HodgeAtoms
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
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

local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators r))
  (LocalizedEquivariantChow X)

/-- Split the glued insertion test using the three types of marked-line isomorphisms. -/
theorem bigJFixed_marked_lines (X Z : AffineEquivariantDMStack ℂ r)
    (f : X.action.action ⟶ Z.action.action)
    (hf : IsProperMorphismDMStacks X.isDM Z.isDM
      (coherentActionUnderlyingMap Tgrp X.stack X.action Z.stack Z.action f))
    {b m : ℕ} (σ : Fin b → Fin m) (free : Finset (Fin m))
    (uniq : ∀ i ∈ free, ∃! a, σ a = i)
    (k : Fin b → ℕ) (k₀ : Fin m → ℕ) (j : ℕ) (hk : ∀ a, σ a ∈ free → k₀ (σ a) = k a)
    (Q : AffineEquivariantDMStack ℂ r) (inc₀ : X.action.action ⟶ Q.action.action)
    (hinc₀ : IsProperMorphismDMStacks X.isDM Q.isDM
      (coherentActionUnderlyingMap Tgrp X.stack X.action Q.stack Q.action inc₀))
    {H : Type*} [AddCommMonoid H] (test : LocalizedEquivariantChow Z →+ H)
    (tower : LocalizedEquivariantChow Q →+ H)
    (L₀ : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X)
    (V₀ : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[X]).X)
    (A₀ : Fin b → StackFiniteLocallyFreeModule (Quo[Q]).X)
    (hl : ∀ i x, ∀ t : x.base, ((L₀ i).pullback x).rank t = 1)
    (hv : ∀ i x, ∀ t : x.base, ((V₀ i).pullback x).rank t = 1)
    (ha : ∀ i x, ∀ t : x.base, ((A₀ i).pullback x).rank t = 1) :
    let push := localizedEquivariantChowPushforward X Z f hf
    let incl := localizedEquivariantChowPushforward X Q inc₀ hinc₀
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
    let ψ := fun i => localizedEquivariantChernCap X (V₀ i) 1
    ∃ (T : LocalizedEquivariantChow Z →+ H) (C : LocalizedEquivariantChow Z →+ LocalizedEquivariantChow Z),
      (∀ x, test (all x) = T (C x)) ∧
      (∀ x, T (push x) = tower (other (incl x))) ∧
      ∀ x, C (push x) = push (((List.ofFn fun i => if i ∈ free then ψ i.castSucc ^ k₀ i else 1).prod *
        ψ (Fin.last m) ^ j) x) := by
  intro push incl pb br ht hc ho hb all other ψ
  refine bigJFixed_marked_test σ free uniq k k₀ j hk push incl test tower ht
    (fun i => localizedEquivariantChernCap Z (L₀ i) 1)
    (fun i j => commute_localizedEquivariantChernCap Z _ _ (hl i) (hl j) 1 1)
    ψ (fun i => localizedEquivariantChernCap X (br i) 1)
    (fun i => localizedEquivariantChernCap Q (A₀ i) 1) ?_ ?_ ?_ ?_
  · exact fun a h => bigJFixed_marked_projection X Z f hf _ _ (hl _) (hv _) (hc a h)
  · exact bigJFixed_marked_projection X Z f hf _ _ (hl _) (hv _) ho
  · exact fun a h => bigJFixed_marked_projection X Z f hf _ _ (hl _)
      (stackFiniteLocallyFree_pullback_rank (equivariantQuotientMap X Q inc₀) _ 1 (ha a)) (hb a h)
  · exact fun a _ => localizedEquivariantChernCap_pushforward X Q inc₀ hinc₀ (A₀ a) 1

/-- The weight presentation and normalization criterion for equality of a component
evaluation with a signed expansion on the matching tower. -/
def bigJFixed_normalization_test
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (OnBase G))
    {desc' : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc')
    (g : StackOver.Hom (OnBase G) (OnBase F))
    {m : ℕ} (free : Finset (Fin m)) (k₀ : Fin m → ℕ) (j : ℕ)
    (V₀ : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[trivialEquivariantDMStack G hg r]).X)
    (y : LocalizedEquivariantChow (trivialEquivariantDMStack G hg r)) {H : Type*} [AddCommMonoid H]
    (value : H) (Q : AffineEquivariantDMStack ℂ r)
    (inc : LocalizedEquivariantChow (trivialEquivariantDMStack G hg r) →+ LocalizedEquivariantChow Q)
    (ev : LocalizedEquivariantChow Q → H) : Prop :=
    let X := trivialEquivariantDMStack G hg r
    let Y := OnBase G
    let q := (trivialActionQuotientProjection Tgrp G desc' hd).left
    ∃ V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
        (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) F)
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
        (groupSchemeActionTriple_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
        E desc,
        (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) ∧
        ∃ (B : ℤ → (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
          (ρ : ℤ → (Fin r →₀ ℤ) → ℕ) (support : List (Fin r →₀ ℤ)),
          0 ∉ support ∧ (∀ l χ x, ∀ t : x.base, ((B l χ).pullback x).rank t = ρ l χ) ∧
          (∀ l χ, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
            (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B l χ)) ≅
            (moduleWeightSubsheaf r F hF.1 (V.complex.X l) (V.quasicoherent l) (V.lin l)
              (Multiplicative.ofAdd χ)).dual)) ∧
    let a := g.left
    ∀ L : List (Fin r →₀ ℤ), L.Nodup → 0 ∉ L → support ⊆ L →
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{0} (Fin r)) (-i)
    let D₁ := fun i => stackFiniteLocallyFree_pullback a (B (-1) i)
    let D₀ := fun i => stackFiniteLocallyFree_pullback a (B 0 i)
    ∀ (_ : GeometricPoint Y.X)
    (C₁ C₀ N S : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule Y.X)
    (c₁ c₀ n s : (Fin r →₀ ℤ) → ℕ)
    (_ : ∀ i x, ∀ t : x.base, ((C₁ i).pullback x).rank t = c₁ i)
    (_ : ∀ i x, ∀ t : x.base, ((C₀ i).pullback x).rank t = c₀ i)
    (_ : ∀ i x, ∀ t : x.base, ((N i).pullback x).rank t = n i)
    (_ : ∀ i x, ∀ t : x.base, ((S i).pullback x).rank t = s i)
    (_ : ∀ i ∈ L, ∃ (C D : CochainComplex (DifferentialStackModules Y.X) ℤ)
      (P Q : DifferentialStackModules Y.X) (A E : DerivedCategory (DifferentialStackModules Y.X))
      (_ : A ≅ DerivedCategory.Q.obj C) (_ : E ≅ DerivedCategory.Q.obj D),
      C.IsStrictlyGE (-1) ∧ C.IsStrictlyLE 0 ∧ D.IsStrictlyGE (-1) ∧ D.IsStrictlyLE 0 ∧
      FLF[P] ∧ FLF[Q] ∧ FLF[C.X (-1)] ∧ FLF[C.X 0] ∧ FLF[D.X (-1)] ∧ FLF[D.X 0] ∧
      Nonempty (EtaleOf (C₁ i) ≅ (C.X (-1)).dual) ∧ Nonempty (EtaleOf (C₀ i) ≅ (C.X 0).dual) ∧
      Nonempty (EtaleOf (D₁ i) ≅ (D.X (-1)).dual) ∧ Nonempty (EtaleOf (D₀ i) ≅ (D.X 0).dual) ∧
      Nonempty (EtaleOf (N i) ≅ P.dual) ∧ Nonempty (EtaleOf (S i) ≅ Q.dual) ∧
      ∃ (M : DerivedCategory (DifferentialStackModules Y.X))
      (a : (DerivedCategory.singleFunctor _ 0).obj P ⟶ A) (b : A ⟶ M)
      (δ : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj P)⟦(1 : ℤ)⟧)
      (c : (DerivedCategory.singleFunctor _ 0).obj Q ⟶ E) (f : E ⟶ M)
      (ε : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj Q)⟦(1 : ℤ)⟧),
      Triangle.mk a b δ ∈ distTriang _ ∧ Triangle.mk c f ε ∈ distTriang _),
    let w := fun (V : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule Y.X) (ρ : (Fin r →₀ ℤ) → ℕ) (i : (Fin r →₀ ℤ)) =>
      Eu[X, q, V i, ρ i, χ i]
    let p := fun V ρ => (L.map (w V ρ)).prod
    ∀ z : LocalizedEquivariantChow X, p C₀ c₀ z = p C₁ c₁ y →
    ∀ (U R : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X)
      (e : Fin m → ℕ) (u' : Fin m → (EndCap[X])ˣ),
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((U i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((R i).pullback x).rank t = e i) →
    let ψ := fun i => localizedEquivariantChernCap X (V₀ i) 1
    let E := fun i => if i ∈ free then (1 : EndCap[X]) else localizedEquivariantChernCap X (R i) (e i)
    (∀ i ∉ free, IsNilpotent (ψ i.castSucc)) →
    (∀ i ∉ free, (u' i : EndCap[X]) = localizedEquivariantChernCap X (U i) 1) →
    let flags := (List.finRange m).filter fun i => decide (i ∉ free)
    let smooth := fun i : Fin m =>
      stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor (V₀ i.castSucc) (U i))
    let bundle := fun (W : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule Y.X) =>
      (L.map fun i => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q (W i))
        (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin r))).symm (χ i)))).foldr
            stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)
    let sum := fun (W : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X) =>
      (flags.map W).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)
    (L.map n).sum = (flags.map e).sum → ((bundle N).carrier ≅ (sum R).carrier) →
    (L.map s).sum = flags.length → ((bundle S).carrier ≅ (sum smooth).carrier) →
    ∀ (φ : Fin (m+1) → EndCap[Q]) (D : Fin m → EndCap[Q])
      (uQ : Fin m → (EndCap[Q])ˣ) (zQ : LocalizedEquivariantChow Q),
    (∀ i x, inc (ψ i x) = φ i (inc x)) →
    (∀ i ∉ free, ∀ x, inc (E i x) = D i (inc x)) →
    (∀ i ∉ free, ∀ x, inc ((u' i : EndCap[X]) x) = (uQ i : EndCap[Q]) (inc x)) →
    inc z = zQ →
    ∀ piece : H,
    (piece = ∑ᶠ t : Fin m → ℕ, ev (((List.ofFn fun a =>
        φ a ^ (Fin.snoc (α := fun _ => ℕ) t j a)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k₀ i then (1 : EndCap[Q]) else 0)
          else (-1 : EndCap[Q]) ^ (t i + 1) * D i *
            (↑(uQ i ^ (-(t i : ℤ) - 1)) : EndCap[Q])).prod) zQ)) →
    piece = value

/-- Extract the common weight presentation and the comparison for every
normalization and compatible tower expansion. -/
theorem bigJFixed_normalization_test_elim
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (OnBase G))
    {desc' : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc')
    (g : StackOver.Hom (OnBase G) (OnBase F))
    {m : ℕ} (free : Finset (Fin m)) (k₀ : Fin m → ℕ) (j : ℕ)
    (V₀ : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[trivialEquivariantDMStack G hg r]).X)
    (y : LocalizedEquivariantChow (trivialEquivariantDMStack G hg r)) {H : Type*} [AddCommMonoid H]
    (value : H) (Q : AffineEquivariantDMStack ℂ r)
    (inc : LocalizedEquivariantChow (trivialEquivariantDMStack G hg r) →+ LocalizedEquivariantChow Q)
    (ev : LocalizedEquivariantChow Q → H)
    (h : bigJFixed_normalization_test F hF E desc G hg hd g free k₀ j V₀ y value Q inc ev) :
    let X := trivialEquivariantDMStack G hg r
    let Y := OnBase G
    let q := (trivialActionQuotientProjection Tgrp G desc' hd).left
    ∃ V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
        (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) F)
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
        (groupSchemeActionTriple_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
        E desc,
        (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) ∧
        ∃ (B : ℤ → (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
          (ρ : ℤ → (Fin r →₀ ℤ) → ℕ) (support : List (Fin r →₀ ℤ)),
          0 ∉ support ∧ (∀ l χ x, ∀ t : x.base, ((B l χ).pullback x).rank t = ρ l χ) ∧
          (∀ l χ, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
            (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B l χ)) ≅
            (moduleWeightSubsheaf r F hF.1 (V.complex.X l) (V.quasicoherent l) (V.lin l)
              (Multiplicative.ofAdd χ)).dual)) ∧
    let a := g.left
    ∀ L : List (Fin r →₀ ℤ), L.Nodup → 0 ∉ L → support ⊆ L →
    let χ := fun i => Finsupp.embDomain (Equiv.ulift.symm.toEmbedding : Fin r ↪ ULift.{0} (Fin r)) (-i)
    let D₁ := fun i => stackFiniteLocallyFree_pullback a (B (-1) i)
    let D₀ := fun i => stackFiniteLocallyFree_pullback a (B 0 i)
    ∀ (_ : GeometricPoint Y.X)
    (C₁ C₀ N S : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule Y.X)
    (c₁ c₀ n s : (Fin r →₀ ℤ) → ℕ)
    (_ : ∀ i x, ∀ t : x.base, ((C₁ i).pullback x).rank t = c₁ i)
    (_ : ∀ i x, ∀ t : x.base, ((C₀ i).pullback x).rank t = c₀ i)
    (_ : ∀ i x, ∀ t : x.base, ((N i).pullback x).rank t = n i)
    (_ : ∀ i x, ∀ t : x.base, ((S i).pullback x).rank t = s i)
    (_ : ∀ i ∈ L, ∃ (C D : CochainComplex (DifferentialStackModules Y.X) ℤ)
      (P Q : DifferentialStackModules Y.X) (A E : DerivedCategory (DifferentialStackModules Y.X))
      (_ : A ≅ DerivedCategory.Q.obj C) (_ : E ≅ DerivedCategory.Q.obj D),
      C.IsStrictlyGE (-1) ∧ C.IsStrictlyLE 0 ∧ D.IsStrictlyGE (-1) ∧ D.IsStrictlyLE 0 ∧
      FLF[P] ∧ FLF[Q] ∧ FLF[C.X (-1)] ∧ FLF[C.X 0] ∧ FLF[D.X (-1)] ∧ FLF[D.X 0] ∧
      Nonempty (EtaleOf (C₁ i) ≅ (C.X (-1)).dual) ∧ Nonempty (EtaleOf (C₀ i) ≅ (C.X 0).dual) ∧
      Nonempty (EtaleOf (D₁ i) ≅ (D.X (-1)).dual) ∧ Nonempty (EtaleOf (D₀ i) ≅ (D.X 0).dual) ∧
      Nonempty (EtaleOf (N i) ≅ P.dual) ∧ Nonempty (EtaleOf (S i) ≅ Q.dual) ∧
      ∃ (M : DerivedCategory (DifferentialStackModules Y.X))
      (a : (DerivedCategory.singleFunctor _ 0).obj P ⟶ A) (b : A ⟶ M)
      (δ : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj P)⟦(1 : ℤ)⟧)
      (c : (DerivedCategory.singleFunctor _ 0).obj Q ⟶ E) (f : E ⟶ M)
      (ε : M ⟶ ((DerivedCategory.singleFunctor _ 0).obj Q)⟦(1 : ℤ)⟧),
      Triangle.mk a b δ ∈ distTriang _ ∧ Triangle.mk c f ε ∈ distTriang _),
    let w := fun (V : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule Y.X) (ρ : (Fin r →₀ ℤ) → ℕ) (i : (Fin r →₀ ℤ)) =>
      Eu[X, q, V i, ρ i, χ i]
    let p := fun V ρ => (L.map (w V ρ)).prod
    ∀ z : LocalizedEquivariantChow X, p C₀ c₀ z = p C₁ c₁ y →
    ∀ (U R : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X)
      (e : Fin m → ℕ) (u' : Fin m → (EndCap[X])ˣ),
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((U i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((R i).pullback x).rank t = e i) →
    let ψ := fun i => localizedEquivariantChernCap X (V₀ i) 1
    let E := fun i => if i ∈ free then (1 : EndCap[X]) else localizedEquivariantChernCap X (R i) (e i)
    (∀ i ∉ free, IsNilpotent (ψ i.castSucc)) →
    (∀ i ∉ free, (u' i : EndCap[X]) = localizedEquivariantChernCap X (U i) 1) →
    let flags := (List.finRange m).filter fun i => decide (i ∉ free)
    let smooth := fun i : Fin m =>
      stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor (V₀ i.castSucc) (U i))
    let bundle := fun (W : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule Y.X) =>
      (L.map fun i => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q (W i))
        (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin r))).symm (χ i)))).foldr
            stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)
    let sum := fun (W : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X) =>
      (flags.map W).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)
    (L.map n).sum = (flags.map e).sum → ((bundle N).carrier ≅ (sum R).carrier) →
    (L.map s).sum = flags.length → ((bundle S).carrier ≅ (sum smooth).carrier) →
    ∀ (φ : Fin (m+1) → EndCap[Q]) (D : Fin m → EndCap[Q])
      (uQ : Fin m → (EndCap[Q])ˣ) (zQ : LocalizedEquivariantChow Q),
    (∀ i x, inc (ψ i x) = φ i (inc x)) →
    (∀ i ∉ free, ∀ x, inc (E i x) = D i (inc x)) →
    (∀ i ∉ free, ∀ x, inc ((u' i : EndCap[X]) x) = (uQ i : EndCap[Q]) (inc x)) →
    inc z = zQ →
    ∀ piece : H,
    (piece = ∑ᶠ t : Fin m → ℕ, ev (((List.ofFn fun a =>
        φ a ^ (Fin.snoc (α := fun _ => ℕ) t j a)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k₀ i then (1 : EndCap[Q]) else 0)
          else (-1 : EndCap[Q]) ^ (t i + 1) * D i *
            (↑(uQ i ^ (-(t i : ℤ) - 1)) : EndCap[Q])).prod) zQ)) →
    piece = value := h

/-- For an ordered component, compute the fixed functional of the pushed cycle
by the tower expansion once the normalizations and Euler equations are supplied. -/
theorem bigJFixed_marked_assembly
    (F : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of ℂ)) (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of ℂ)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (G : FppfSliceStack (Spec (CommRingCat.of ℂ))) (hg : IsSeparatedDMFiniteType (OnBase G))
    {desc' : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc') :
    let X := trivialEquivariantDMStack G hg r
    let Y := OnBase G
    let q := (trivialActionQuotientProjection Tgrp G desc' hd).left
    let Z := trivialEquivariantDMStack F hF r
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    ∀ (π : StackInGroupoids.Hom (stackActionQuotient T Z.stack Z.action).X (OnBase F).X)
      (_hπ : ∃ (d₀ : _) (hd₀ : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) d₀),
        HEq π (trivialActionQuotientProjection Tgrp F d₀ hd₀).left),
      ∀ {d : _} (hdF : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) F F
        (trivialCoherentAction (yonedaGrp.obj Tgrp) F.val) (𝟙 _) d)
        (g : StackOver.Hom Y (OnBase F)) (proper : IsProperMorphismDMStacks hg hF g)
        (l : ℤ) (ξ : rationalChowGroup Y.X l),
      let y := localizedHomogeneousChowClass X l (trivialEquivariantChowLift r G hg hd l ξ)
      let image := chowProperPushforward ℂ l hg hF g proper ξ
      let lift := fun b => localizedHomogeneousChowClass Z l (trivialEquivariantChowLift r F hF hdF l b)
    ∀ (f : X.action.action ⟶ Z.action.action)
      (hf : IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap T X.stack X.action Z.stack Z.action f)),
    @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp g.left)
      ((equivariantQuotientMap X Z f).vcomp π) →
    ∀ {b m : ℕ} (σ : Fin b → Fin m) (free : Finset (Fin m))
    (_uniq : ∀ i ∈ free, ∃! a, σ a = i)
    (k : Fin b → ℕ) (k₀ : Fin m → ℕ) (j : ℕ) (_hk : ∀ a, σ a ∈ free → k₀ (σ a) = k a)
    (Q : AffineEquivariantDMStack ℂ r) (inc₀ : X.action.action ⟶ Q.action.action)
    (hinc₀ : IsProperMorphismDMStacks X.isDM Q.isDM
      (coherentActionUnderlyingMap Tgrp X.stack X.action Q.stack Q.action inc₀))
    {H : Type*} [AddCommMonoid H] (test : LocalizedEquivariantChow Z →+ H)
    (tower : LocalizedEquivariantChow Q →+ H)
    (L₀ : Fin (b+1) → StackFiniteLocallyFreeModule (Quo[Z]).X)
    (V₀ : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[X]).X)
    (A₀ : Fin b → StackFiniteLocallyFreeModule (Quo[Q]).X)
    (_hl : ∀ i x, ∀ t : x.base, ((L₀ i).pullback x).rank t = 1)
    (_hv : ∀ i x, ∀ t : x.base, ((V₀ i).pullback x).rank t = 1)
    (_ha : ∀ i x, ∀ t : x.base, ((A₀ i).pullback x).rank t = 1),
    let push := localizedEquivariantChowPushforward X Z f hf
    let incl := localizedEquivariantChowPushforward X Q inc₀ hinc₀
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
    (∀ x, RestrictedMovingEulerCorrection r F hF E desc Z π x (corr x)) →
    (∀ x, v x = test (all (corr (lift x)))) →
    bigJFixed_normalization_test F hF E desc G hg hd g free k₀ j V₀ y (v image)
      Q incl.toAddMonoidHom (fun x => tower (other x)) := by
  intro X Y q Z T π hπ d hdF g proper l ξ y image lift f hf cell
    b m σ free uniq k k₀ j hk Q inc₀ hinc₀ H _ test tower L₀ V₀ A₀ hl hv ha push incl pb br
    ht hc ho hb all other corr v hm hval
  obtain ⟨D,C,fac,tr,cp⟩ := bigJFixed_marked_lines X Z f hf σ free uniq k k₀ j hk
    Q inc₀ hinc₀ test tower L₀ V₀ A₀ hl hv ha ht hc ho hb
  obtain ⟨d₀,hd₀,he⟩ := hπ
  have cell' := cell
  rw [eq_of_heq he] at cell'
  have eq := bigJFixed_trivial_push F hF G hg hd hd₀ f g cell' hf proper l ξ
  rw [trivialEquivariantChowLift_independent r F hF hd₀ hdF] at eq
  obtain ⟨V,hV,B,ρ,supp,h0,hr,hB,hx⟩ :=
    bigJFixed_matching_functional F hF E desc G hg hd π f hf hdF g proper l ξ eq D C corr v hm
      (fun x => (hval x).trans (fac _))
  refine ⟨V,hV,B,ρ,supp,h0,hr,hB,?_⟩
  intro a L hL hn hsub χ D₁ D₀ gp C₁ C₀ N S c₁ c₀ n s rC₁ rC₀ rN rS tri w p z hz
    U R e u' hU hR ψ E₁ nil hu flags smooth bundle sum hn' en hs' es
  have main := hx g.left cell L hL hn hsub gp C₁ C₀ N S c₁ c₀ n s rC₁ rC₀ rN rS tri z hz
    free k₀ j V₀ U R e u' hv hU hR nil hu hn' en hs' es cp
  intro φ DQ uQ zQ hp heQ huQ hzQ piece piece_eq
  have transport := bigJFixed_matching_transport free k₀ j ψ E₁ u' φ DQ uQ incl.toAddMonoidHom
    (fun x => tower (other x)) hp heQ huQ z zQ hzQ
  refine piece_eq.trans (transport.symm.trans ?_)
  refine Eq.trans ?_ main.symm
  apply congrArg finsum
  funext t
  exact (tr _).symm
end HodgeAtoms.Stack
