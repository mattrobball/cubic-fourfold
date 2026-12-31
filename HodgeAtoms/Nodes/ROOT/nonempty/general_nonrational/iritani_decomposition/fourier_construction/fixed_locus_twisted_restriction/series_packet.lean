module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_absent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_character
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_split
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_weights
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_split.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_torus.api
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


local notation "wt" => TauCeti.SplitTorus.characterGroup (Fin 1)
local notation "T₁" S:max => (splitTorusOver S (ULift.{0} (Fin 1)))
open scoped ZeroObject

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))

/-- At every character of the acting torus the three weights of a piece on a test stack: the
absolute and relative weights are pulled back from the fixed stack at the character over it, or
vanish when it is missing, and the domain weight completes them. -/
theorem bigJFixed_series_packet {M : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (F : FppfSliceStack SpecC) (hF : IsDeligneMumford (OnBase F).X)
    (i₀ : (OnBase F).X.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    {Q : StackOver SpecC} (hQ : IsDeligneMumford Q.X) (w : StackOver.Hom Q (OnBase F))
    (x : Q.X.toSchPseudofunctor ⟶ M.toSchPseudofunctor)
    (c₁ : (w.left ≫ i₀ : Q.X.toSchPseudofunctor ⟶ M.toSchPseudofunctor) ≅ x)
    (z : Over.mk (𝟙 SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X)
    (hz : ∀ χ : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial SpecC χ) =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ χ 0))
    (τ : Torus ⟶ Torus) (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ))
    {N V K : D[M]} :
    let liftWt := fun i : Fin 1 →₀ ℤ => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    (∀ i, τ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (liftWt i) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (liftWt (emb i))) →
    let t := z ≫ (((Iso₀).hom.hom.hom ≫ τ.hom.hom) ≫ (Iso₀).inv.hom.hom)
    let I := dmStackDerivedPullback i₀ hM hF
    let R := dmStackDerivedPullback x hM hQ
    let J := dmStackDerivedPullback w.left hF hQ
    let g₁ := w.left.vcomp ((OnBase F).toBase.vcomp (schemeStackMap t.left))
    let Res := fun A : D[(OnBase F).X] =>
      EquivariantActionGroupoidDescent SpecC (T₁ SpecC).X hF (trivialDmStackGroupAction (T₁ SpecC) F)
        A (groupSchemeActionProduct_isDeligneMumford (T₁ SpecC) (OnBase F) hF) (smallEtaleHasDerivedCategory _)
        (groupSchemeActionTriple_isDeligneMumford (T₁ SpecC) (OnBase F) hF) (smallEtaleHasDerivedCategory _)
    ∀ (e₁ : Res (I.obj N)) (e₂ : Res (I.obj V)) (e₃ : Res (I.obj K))
      (W₁ : SplitTorusWeightSummandsObjData 1 F hF (I.obj N) e₁)
      (W₂ : SplitTorusWeightSummandsObjData 1 F hF (I.obj V) e₂)
      (u : R.obj N ⟶ R.obj N) (d : R.obj V ⟶ R.obj V) (k : R.obj K ⟶ R.obj K)
      {S T G Z : D[Q.X]} (y : T ⟶ T) (a : R.obj N ⟶ R.obj V) (c : S ⟶ (R.obj N)⟦(1 : ℤ)⟧)
      (j : S ≅ T) (Θ : R.obj V ≅ Z) (ψ : Z ⟶ G) (m : G ⟶ T),
    bigJFixed_series_split u d k y a c j Θ ψ m →
    bigJFixed_series_torus hM hQ F hF i₀ x w.left c₁ g₁ e₁ u →
    bigJFixed_series_torus hM hQ F hF i₀ x w.left c₁ g₁ e₂ d →
    bigJFixed_series_torus hM hQ F hF i₀ x w.left c₁ g₁ e₃ k →
    ∀ i : Fin 1 →₀ ℤ,
      let σ := dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) i
      ∃ (A₀ R₀ X : D[Q.X]) (P₁ : Retract A₀ (R.obj N)) (P₂ : Retract R₀ (R.obj V)) (P₄ : Retract X T),
        bigJFixed_spectral_retract (u - derivedUnitAction (Z := Q.X) σ (R.obj N)) P₁ ∧
        bigJFixed_series_summand P₁ P₂ P₄ a c j Θ ψ m
          (d - derivedUnitAction (Z := Q.X) σ (R.obj V)) (y - derivedUnitAction (Z := Q.X) σ T) ∧
        (∀ l, emb l = i → Nonempty (J.obj (W₁.summand (Multiplicative.ofAdd l)) ≅ A₀)) ∧
        (i ∉ Set.range emb → IsZero A₀) ∧
        (∀ l, emb l = i → Nonempty (J.obj (W₂.summand (Multiplicative.ofAdd l)) ≅ R₀)) ∧
        (i ∉ Set.range emb → IsZero R₀) := by
  intro liftWt he t I R J g₁ Res e₁ e₂ e₃ W₁ W₂ u d k S T G Z y a c j Θ ψ m hs h₁ h₂ h₃ i σ
  let cmp := dmEtaleDerivedTriangleComparison i₀ w.left x c₁ hF hM hQ
  obtain ⟨A₀,P₁,q₁,hit₁,miss₁⟩ := bigJFixed_series_weights F hF
    W₁ hQ w (cmp.app N) u z hz τ emb he
    (fun χ => (bigJFixed_series_torus_iff ..).mp h₁ χ W₁) i
  obtain ⟨R₀,P₂,q₂,hit₂,miss₂⟩ := bigJFixed_series_weights F hF
    W₂ hQ w (cmp.app V) d z hz τ emb he
    (fun χ => (bigJFixed_series_torus_iff ..).mp h₂ χ W₂) i
  obtain ⟨K₀,P₃,q₃,-,-⟩ := bigJFixed_series_weights F hF
    (mkSplitTorusWeightSummandsObjData 1 F hF (I.obj K) e₃) hQ w (cmp.app K) k z hz τ emb he
    (fun χ => (bigJFixed_series_torus_iff ..).mp h₃ χ _) i
  obtain ⟨X,P₄,hX⟩ := (bigJFixed_series_split_iff ..).mp hs σ P₁ P₂ P₃ q₁ q₂ q₃
  exact ⟨A₀,R₀,X,P₁,P₂,P₄,q₁,hX,hit₁,miss₁,hit₂,miss₂⟩

end HodgeAtoms.Stack
