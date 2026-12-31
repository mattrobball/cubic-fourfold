module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.match_relabel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relabel_euler
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.relabel_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normal_characters

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry.Spaces
open scoped TensorProduct Bicategory MonObj Pseudofunctor.StrongTrans BigOperators

namespace HodgeAtoms
open Stack TauCeti.AlgebraicGeometry
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Base(" F ")" => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "Laur" => LaurentPolynomial ℂ
local notation "T'" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

local notation "Λ" => Localization (equivariantChowDenominators.{0} 1)
local notation "Cap(" X ")" => Module.End Λ (LocalizedEquivariantChow X)

set_option backward.isDefEq.respectTransparency false

local notation "Wt" => ULift.{0} (Fin 1) →₀ ℤ
local notation "ch" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)

/-- On an independently parametrized fixed arm, transport all integer powers
of moving Euler factors and ordinary Chern insertions in their original order.
The resulting localized Betti classes agree before any polynomial test. -/
theorem bigJFixed_relabel_arm (G : FppfSliceStack S) (hG : IsSeparatedDMFiniteType (Base(G)))
    (hproper : dmFiniteTypeProperStacks.IsProperStack (Base(G)))
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom (Base(G)) (StackOver.ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (Base(G)) hG.1 hG.2.1 hG.2.2 M.left π.left)
    (c e : Λ →+* Laur) (ρ : T' ⟶ T') (hρ : TauCeti.GroupScheme.IsIsogeny ρ)
    (χ χ' : Wt) (hχ : ρ ≫ ch χ = ch χ')
    (hc₀ : c (algebraMap _ Λ (equivariantChowCharacterGenerator (r := 1) χ)) = LaurentPolynomial.T 1)
    (he₀ : e (algebraMap _ Λ (equivariantChowCharacterGenerator (r := 1) χ')) = LaurentPolynomial.T 1)
    {desc : _} (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T') G G
      (trivialCoherentAction (yonedaGrp.obj T') G.val) (𝟙 _) desc) :
    let X := trivialEquivariantDMStack G hG 1
    let lift := fun n (x : rationalChowGroup (Base(G)).X n) =>
      localizedHomogeneousChowClass X n (trivialEquivariantChowLift 1 G hG hd n x)
    let z := localizedTrivialActionBettiCycleClass 1 G hG hproper π hc
    let pull := stackFiniteLocallyFree_pullback (trivialActionQuotientProjection T' G desc hd).left
    ∃ U : Subring (Cap(X) × Cap(X)),
      (∀ (E : StackFiniteLocallyFreeModule (Base(G)).X) (k : ℕ),
        let t := localizedEquivariantChernCap X (pull E) k
        (t, t) ∈ U) ∧
      (∀ (E : StackFiniteLocallyFreeModule (Base(G)).X) (d : ℕ)
        (_ : ∀ x, ∀ t : x.base, (E.pullback x).rank t = d)
        (a b : Wt), a ≠ 0 → ρ ≫ ch a = ch b →
        ∃ x y : (Cap(X))ˣ,
          ↑x = localizedEquivariantChowCap X (characterWeightEulerFactor X (pull E) d a) ∧
          ↑y = localizedEquivariantChowCap X (characterWeightEulerFactor X (pull E) d b) ∧
          ∀ m : ℤ, (↑(x ^ m), ↑(y ^ m)) ∈ U) ∧
      ∀ l : List (Cap(X) × Cap(X)), (∀ a ∈ l, a ∈ U) →
        ∀ n v, z c ((l.map Prod.fst).prod (lift n v)) = z e ((l.map Prod.snd).prod (lift n v)) := by
  intro X lift z pull
  obtain ⟨U,hs,ho,hz⟩ := bigJFixed_match_relabel G hG hproper π hc c e hd
  refine ⟨U, ho, ?_, ?_⟩
  · intro E d hE a b ha hab
    have hb := bigJFixed_isogeny_nonzero ρ hρ ha hab
    have eq := bigJFixed_relabel_character ρ hρ c e χ χ' hχ hc₀ he₀ a b hab
    obtain ⟨x,y,hx,hy,hxy,hi⟩ := bigJFixed_relabel_euler G hG hd E d a b ha hb hE
      c e eq U hs (fun j _ => ho E j)
    refine ⟨x,y,hx,hy,fun m => ?_⟩
    have pw (r s : Cap(X)) (n : ℕ) : (r,s)^n = (r^n,s^n) :=
      Prod.ext (Prod.pow_fst _ _) (Prod.pow_snd _ _)
    cases m with
    | ofNat n =>
      simpa only [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, pw]
        using U.pow_mem hxy n
    | negSucc n =>
      simpa only [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, pw]
        using U.pow_mem hi (n+1)
  · intro l hl
    refine hz ((l.map Prod.fst).prod, (l.map Prod.snd).prod) ?_
    induction l with
    | nil => exact U.one_mem
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact U.mul_mem (hl a List.mem_cons_self)
        (ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)))

end HodgeAtoms
