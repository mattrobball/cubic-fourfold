module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_nontrivial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_separates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_hit

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj
open MonoidalCategory Opposite

namespace HodgeAtoms.Stack

set_option quotPrecheck false

local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "SpecC" => Spec (CommRingCat.of ℂ)
local notation "Iso₀" => splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))
local notation "chr" => TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
  (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))
local notation "cochr" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
  (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
    (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom)



attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Reindex the absolute comparison at every nontrivial weight through the
prescribed injection, using spectrality at the common parameter. -/
theorem bigJFixed_nocut_reindex
    {Q F : StackOver SpecC} (hQ : IsDeligneMumford Q.X) (w : StackOver.Hom Q F)
    (z : Over.mk (𝟙 SpecC) ⟶ (splitTorusOver SpecC (ULift.{0} (Fin 1))).X)
    (hz : ∀ v : Fin 1 → ℤ, (Scheme.Γ.map z.left.op) (splitTorusMonomial SpecC v) =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ((2 : ℂ) ^ v 0))
    (τ : Torus ⟶ Torus) (hτ : TauCeti.GroupScheme.IsIsogeny τ)
    (emb : (Fin 1 →₀ ℤ) ↪ (Fin 1 →₀ ℤ)) (he : emb 0 = 0)
    (B : D[Q.X]) (d : B ⟶ B) (A X : (Fin 1 →₀ ℤ) → D[Q.X]) :
    let wt := fun i : Fin 1 →₀ ℤ => Finsupp.embDomain
      (Equiv.ulift.symm.toEmbedding : Fin 1 ↪ ULift.{0} (Fin 1)) (-i)
    (∀ i, τ ≫ TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (wt i) =
      TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ) (wt (emb i))) →
    let t := ((z ≫ (Iso₀).hom.hom.hom) ≫ τ.hom.hom) ≫ (Iso₀).inv.hom.hom
    (∀ j : Fin 1 →₀ ℤ,
      let σ := dmMonomialEndo (w.left.vcomp (F.toBase.vcomp (schemeStackMap t.left))) (fun i => j i)
      (∀ V : D[Q.X], IsIso (𝟙 V - derivedUnitAction (Z := Q.X) σ V)) →
      ∀ {U : D[Q.X]} (P : Retract U B),
        bigJFixed_spectral_retract (d - derivedUnitAction (Z := Q.X) σ B) P →
        Nonempty (X j ≅ complexDual U)) →
    (∀ v : Fin 1 →₀ ℤ, v ≠ 0 →
      ∃ (U : D[Q.X]) (P : Retract U B),
        bigJFixed_spectral_retract (d - derivedUnitAction (Z := Q.X)
          (dmMonomialEndo (Q.toBase.vcomp (schemeStackMap z.left)) (fun i => v i)) B) P ∧
        Nonempty (complexDual U ≅ A v)) →
    ∀ j, j ≠ 0 → Nonempty (X j ≅ A (emb j)) := by
  intro wt hw t test spec j hj
  have hχ : Multiplicative.ofAdd j ≠ (1 : TauCeti.SplitTorus.characterGroup (Fin 1)) :=
    fun e => hj (congrArg Multiplicative.toAdd e)
  have ht := (bigJFixed_point_separates z hz).2 τ hτ _ hχ
  have sep := bigJFixed_point_nontrivial hQ w t (fun i => j i) ht
  obtain ⟨U,P,hP,⟨i⟩⟩ := spec (emb j) (fun e => hj (emb.injective (e.trans he.symm)))
  rw [← bigJFixed_isogeny_scalar z τ emb hw w j] at hP
  obtain ⟨l⟩ := test j sep P hP
  exact ⟨l ≪≫ i⟩

end HodgeAtoms.Stack
