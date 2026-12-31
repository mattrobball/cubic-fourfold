module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_matching_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.weight_product_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.matching_geometric
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack



attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}
open HodgeAtoms
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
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


/-- Evaluate the restricted moving correction on an ordered trivial-action cover.
Choose the weights of the glued term first. Any common enlargement supporting
the piece, normal and smoothing terms then gives a corrected cycle on the cover
and its signed expansion against every test compatible with the marked caps. -/
theorem bigJFixed_matching_trivial
    (F : FppfSliceStack (Spec (CommRingCat.of k))) (hF : IsSeparatedDMFiniteType (OnBase F))
    [ConnectedSpace (StackPoints (OnBase F).X)]
    (E : DerivedCategory (DifferentialStackModules (OnBase F).X))
    (desc : EquivariantActionGroupoidDescent (Spec (CommRingCat.of k)) (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))).X
      hF.1 (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) F) E
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
      (smallEtaleHasDerivedCategory _))
    (G : FppfSliceStack (Spec (CommRingCat.of k))) (hg : IsSeparatedDMFiniteType (OnBase G))
    {desc' : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 Tgrp) G G
      (trivialCoherentAction (yonedaGrp.obj Tgrp) G.val) (𝟙 _) desc') :
    let X := trivialEquivariantDMStack G hg r
    let Y := OnBase G
    let q := (trivialActionQuotientProjection Tgrp G desc' hd).left
    let Z := trivialEquivariantDMStack F hF r
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    ∀ (π : StackInGroupoids.Hom (stackActionQuotient T Z.stack Z.action).X (OnBase F).X)
      (f : X.action.action ⟶ Z.action.action)
      (hf : IsProperMorphismDMStacks X.isDM Z.isDM
        (coherentActionUnderlyingMap T X.stack X.action Z.stack Z.action f)),
      let push := localizedEquivariantChowPushforward X Z f hf
      ∀ (y : LocalizedEquivariantChow X) (x : LocalizedEquivariantChow Z),
      RestrictedMovingEulerCorrection r F hF E desc Z π (push y) x →
      ∃ V : EquivariantVectorBundlePresentation (hDerivedProd := smallEtaleHasDerivedCategory _)
        (hDerivedTriple := smallEtaleHasDerivedCategory _) hF.1
        (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) F)
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
        (groupSchemeActionTriple_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{0} (Fin r))) (OnBase F) hF.1)
        E desc,
        (∀ l : ℤ, l ≠ -1 → l ≠ 0 → Limits.IsZero (V.complex.X l)) ∧
        ∃ (B : ℤ → (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule (OnBase F).X)
          (ρ : ℤ → (Fin r →₀ ℤ) → ℕ) (support : List (Fin r →₀ ℤ)),
          0 ∉ support ∧ (∀ l χ x, ∀ t : x.base, ((B l χ).pullback x).rank t = ρ l χ) ∧
          (∀ l χ, Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison
            (OnBase F).X).hom).obj (stackFiniteLocallyFree_toEtale (B l χ)) ≅
            (moduleWeightSubsheaf r F hF.1 (V.complex.X l) (V.quasicoherent l) (V.lin l)
              (Multiplicative.ofAdd χ)).dual)) ∧
    ∀ (a : StackInGroupoids.Hom Y.X (OnBase F).X),
    @Iso _ Pseudofunctor.StrongTrans.homCategory (q.vcomp a) ((equivariantQuotientMap X Z f).vcomp π) →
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
    ∀ {H : Type*} [AddCommMonoid H] (test : LocalizedEquivariantChow Z →+ H),
    ∃ z : LocalizedEquivariantChow X, p C₀ c₀ z = p C₁ c₁ y ∧
    ∀ {m : ℕ} (free : Finset (Fin m)) (k₀ : Fin m → ℕ) (j : ℕ)
      (V : Fin (m+1) → StackFiniteLocallyFreeModule (Quo[X]).X)
      (U R : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X)
      (e : Fin m → ℕ) (u' : Fin m → (EndCap[X])ˣ),
    (∀ i x, ∀ t : x.base, ((V i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((U i).pullback x).rank t = 1) →
    (∀ i ∉ free, ∀ x, ∀ t : x.base, ((R i).pullback x).rank t = e i) →
    let ψ := fun i => localizedEquivariantChernCap X (V i) 1
    let E := fun i => if i ∈ free then (1 : EndCap[X]) else localizedEquivariantChernCap X (R i) (e i)
    let F := (List.ofFn fun i => if i ∈ free then ψ i.castSucc ^ k₀ i else 1).prod
    (∀ i ∉ free, IsNilpotent (ψ i.castSucc)) →
    (∀ i ∉ free, (u' i : EndCap[X]) = localizedEquivariantChernCap X (U i) 1) →
    let flags := (List.finRange m).filter fun i => decide (i ∉ free)
    let smooth := fun i : Fin m =>
      stackFiniteLocallyFree_dual (stackFiniteLocallyFree_tensor (V i.castSucc) (U i))
    let bundle := fun (W : (Fin r →₀ ℤ) → StackFiniteLocallyFreeModule Y.X) =>
      (L.map fun i => stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback q (W i))
        (stackFiniteLocallyFree_pullback (stackActionQuotientForget Tgrp X.stack X.action).left
          (torusCharacterLine (splitTorusOverSpecIso k (ULift (Fin r))).symm (χ i)))).foldr
            stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)
    let sum := fun (W : Fin m → StackFiniteLocallyFreeModule (Quo[X]).X) =>
      (flags.map W).foldr stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_zero _)
    (L.map n).sum = (flags.map e).sum → ((bundle N).carrier ≅ (sum R).carrier) →
    (L.map s).sum = flags.length → ((bundle S).carrier ≅ (sum smooth).carrier) →
    ∀ cap : LocalizedEquivariantChow Z →+ LocalizedEquivariantChow Z, (∀ w, cap (push w) = push ((F * ψ (Fin.last m) ^ j) w)) →
    test (cap x) =
      ∑ᶠ t : Fin m → ℕ, test (push (((List.ofFn fun a =>
        ψ a ^ (Fin.snoc (α := fun _ => ℕ) t j a)).prod *
        (List.ofFn fun i => if i ∈ free then (if t i = k₀ i then (1 : EndCap[X]) else 0)
          else (-1 : EndCap[X]) ^ (t i + 1) * E i *
            (↑(u' i ^ (-(t i : ℤ) - 1)) : EndCap[X])).prod) z)) := by
  intro X Y q Z T π f hf push y x h
  obtain ⟨V, hv, B, ρ, supp, h0, hr, he, hx⟩ :=
    bigJFixed_moving_matching_support F hF E desc X π f hf y x h
  refine ⟨V, hv, B, ρ, supp, h0, hr, he, ?_⟩
  intro a iso L hL hn hsub χ D₁ D₀ gp C₁ C₀ N S c₁ c₀ n s rC₁ rC₀ rN rS ht w p H _ test
  obtain ⟨hD, hp⟩ := hx Y.X a q iso
  have bij : Function.Bijective ⇑(p C₀ c₀) :=
    bigJFixed_weight_product_unit G hg hd L hn C₀ c₀ rC₀
  obtain ⟨z, hz⟩ := bij.2 (p C₁ c₁ y)
  refine ⟨z, hz, ?_⟩
  exact bigJFixed_matching_geometric X hg.1 gp q L χ C₁ C₀ D₁ D₀ N S c₁ c₀
    (ρ (-1)) (ρ 0) n s rC₁ rC₀ (hD (-1)) (hD 0) rN rS ht
    push.toAddMonoidHom test x y z (hp L hL hn hsub) bij.1 hz

end HodgeAtoms.Stack
