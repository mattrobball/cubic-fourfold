module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
public import HodgeAtoms.Nodes.«def».concept.bihomogeneous_hilbert_polynomial
public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

universe u

namespace HodgeAtoms

/-- Isomorphic sheaves have the same bihomogeneous Hilbert polynomial. -/
theorem hasBihomogeneousHilbertPolynomial_of_iso (K : Type u) [Field K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [IsGrothendieckProjective (X ↘ Spec (.of K))]
    {F G : X.Modules} (e : F ≅ G)
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf X) (P : MvPolynomial (Fin 2) ℚ)
    (h : HasBihomogeneousHilbertPolynomial K X F L₁ L₂ P) :
    HasBihomogeneousHilbertPolynomial K X G L₁ L₂ P := by
  have euler : ∀ {A B : X.Modules} (t : A ≅ B) (n : ℕ),
      Scheme.Modules.eulerCharBelow K X A n = Scheme.Modules.eulerCharBelow K X B n := by
    intro A B t n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Scheme.Modules.eulerCharBelow_succ, Scheme.Modules.eulerCharBelow_succ, ih,
        (Scheme.Modules.cohomologyBaseLinearEquivOfIso K t n).finrank_eq]
  obtain ⟨hc, N, hN⟩ := h
  have hG : SheafOfModules.IsCoherent G := by
    have : SheafOfModules.IsCoherent F := hc
    exact SheafOfModules.IsCoherent.of_iso (M := F) (N := G) e
  refine ⟨hG, N, fun m₁ m₂ h₁ h₂ => ?_⟩
  obtain ⟨n, hfin, hvan, heval⟩ := hN m₁ m₂ h₁ h₂
  let t : bihomogeneousTwist X F L₁ L₂ m₁ m₂ ≅ bihomogeneousTwist X G L₁ L₂ m₁ m₂ :=
    TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf
      (TauCeti.SheafOfModules.tensorProductCongrLeft X.sheaf e)
  refine ⟨n, fun i => ?_, fun i hi => ?_, ?_⟩
  · have := hfin i
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso K t i).finiteDimensional
  · have := hvan i hi
    exact (Scheme.Modules.cohomologyBaseLinearEquivOfIso K t i).symm.injective.subsingleton
  · rw [heval, euler t n]

open MonoidalCategory in
/-- Pushing the structure sheaf forward along an isomorphism of schemes gives the structure
sheaf. -/
noncomputable def pushforwardUnitIsoOfIso {A B : Scheme.{u}} (f : A ≅ B) :
    (Scheme.Modules.pushforward f.hom).obj (𝟙_ A.Modules) ≅ 𝟙_ B.Modules :=
  (Scheme.Modules.pushforwardCongr (IsIso.Iso.inv_inv f).symm ≪≫
    f.inv.pullbackIsoPushforwardInv.symm).app (𝟙_ A.Modules) ≪≫
    Scheme.Modules.pullbackObjUnitIso f.inv

/-- The fibre Hilbert condition passes between two closed subschemes of the same geometric fibre
`W_K` that are isomorphic over `W_K`. -/
theorem hilbertFiber_transport {S W : Scheme.{u}} (w : W ⟶ S)
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W) (poly : MvPolynomial (Fin 2) ℚ)
    (K : Type u) [Field K] {σ σ' : Spec (.of K) ⟶ S} (hσ : σ = σ')
    {Z Z' : Scheme.{u}} (e : Z ⟶ pullback w σ) (e' : Z' ⟶ pullback w σ') (i : Z' ≅ Z)
    (h₁ : i.hom ≫ e ≫ pullback.fst w σ = e' ≫ pullback.fst w σ')
    (h₂ : i.hom ≫ e ≫ pullback.snd w σ = e' ≫ pullback.snd w σ')
    (h : ∃ (h : IsGrothendieckProjective (pullback.snd w σ)),
      @HasBihomogeneousHilbertPolynomial K _ (pullback w σ) ⟨pullback.snd w σ⟩ h
        ((Scheme.Modules.pushforward e).obj (SheafOfModules.unit Z.ringCatSheaf))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst w σ)).obj L₁)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst w σ)).obj L₂) poly) :
    ∃ (h : IsGrothendieckProjective (pullback.snd w σ')),
      @HasBihomogeneousHilbertPolynomial K _ (pullback w σ') ⟨pullback.snd w σ'⟩ h
        ((Scheme.Modules.pushforward e').obj (SheafOfModules.unit Z'.ringCatSheaf))
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst w σ')).obj L₁)
        ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (pullback.fst w σ')).obj L₂) poly := by
  subst hσ
  have he : e' = i.hom ≫ e := by
    apply pullback.hom_ext
    · simpa using h₁.symm
    · simpa using h₂.symm
  subst he
  obtain ⟨hp, hH⟩ := h
  refine ⟨hp, ?_⟩
  let : (pullback w σ).Over (Spec (.of K)) := ⟨pullback.snd w σ⟩
  have : IsGrothendieckProjective (pullback w σ ↘ Spec (.of K)) := hp
  exact hasBihomogeneousHilbertPolynomial_of_iso K _
    (((Scheme.Modules.pushforward e).mapIso (pushforwardUnitIsoOfIso i).symm) ≪≫
      (Scheme.Modules.pushforwardComp i.hom e).app _) _ _ _ hH

end HodgeAtoms

