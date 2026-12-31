module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.universal_pair
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.sum_basis
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.polynomial_terminal

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- At two isomorphic polynomial points the coordinate combinations of each summand
agree separately on every affine restriction of the pointed base. -/
theorem coneSpecialization_coordinatePair {X : StackInGroupoids.{0}} {hX : IsDeligneMumford X}
    {d : ℕ} (Q U : StackFiniteLocallyFreeModule X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X hX d (stackFiniteLocallyFree_biprod Q U)) :
    let L := stackFiniteLocallyFree_biprod Q U
    let p := stackFiniteLocallyFree_biprod_fst Q U
    let q := stackFiniteLocallyFree_biprod_snd Q U
    let ev := fun {ι κ R : Type} [Fintype ι] [Fintype κ] [CommRing R]
        (z : X.toSchPseudofunctor.CoGrothendieck)
        (b : ι → Q.carrier.val.obj (op z)) (c : κ → U.carrier.val.obj (op z))
        (v : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (ι ⊕ κ) R)))) V.total)
        (a : (map V.proj).obj (schemePointObject v) ⟶ z) =>
      ∀ {x : X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base]
        (γ : x ⟶ (map V.proj).obj (schemePointObject v)),
        let r := fun i => γ.base.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i))
        let w := L.carrier.val.map γ.op (V.universal.1 (op (schemePointObject v)))
        p.val.app (op x) w =
          -(∑ i, r (.inl i) • (show Q.carrier.val.obj (op x) from Q.carrier.val.map (γ ≫ a).op (b i))) ∧
        q.val.app (op x) w =
          -(∑ i, r (.inr i) • (show U.carrier.val.obj (op x) from U.carrier.val.map (γ ≫ a).op (c i)))
    ∀ {σ δ τ ε R S : Type} [Fintype σ] [Fintype δ] [Fintype τ] [Fintype ε] [CommRing R] [CommRing S]
      {z z' : X.toSchPseudofunctor.CoGrothendieck}
      (b : σ → Q.carrier.val.obj (op z)) (c : δ → U.carrier.val.obj (op z))
      (b' : τ → Q.carrier.val.obj (op z')) (c' : ε → U.carrier.val.obj (op z'))
      (v : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (σ ⊕ δ) R)))) V.total)
      (w : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (τ ⊕ ε) S)))) V.total)
      (a : (map V.proj).obj (schemePointObject v) ⟶ z)
      (a' : (map V.proj).obj (schemePointObject w) ⟶ z'),
      ev z b c v a → ev z' b' c' w a' →
    ∀ {T : Scheme.{0}} (u : T ⟶ Spec (.of (MvPolynomial (σ ⊕ δ) R)))
      (u' : T ⟶ Spec (.of (MvPolynomial (τ ⊕ ε) S))),
      Nonempty ((v.app ⟨op T⟩).toFunctor.obj ⟨⟨u⟩⟩ ≅ (w.app ⟨op T⟩).toFunctor.obj ⟨⟨u'⟩⟩) →
    ∃ (o : X.toSchPseudofunctor.obj ⟨op T⟩)
      (f : (⟨T, o⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ z)
      (g : (⟨T, o⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ z'),
      f.base = u ≫ a.base ∧ g.base = u' ≫ a'.base ∧
      ∀ {x : X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base] (r : x ⟶ ⟨T, o⟩),
        let A := fun i => (r.base ≫ u).appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i))
        let B := fun i => (r.base ≫ u').appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i))
        (∑ i, A (.inl i) • (show Q.carrier.val.obj (op x) from Q.carrier.val.map (r ≫ f).op (b i))) =
        (∑ i, B (.inl i) • (show Q.carrier.val.obj (op x) from Q.carrier.val.map (r ≫ g).op (b' i))) ∧
        (∑ i, A (.inr i) • (show U.carrier.val.obj (op x) from U.carrier.val.map (r ≫ f).op (c i))) =
        (∑ i, B (.inr i) • (show U.carrier.val.obj (op x) from U.carrier.val.map (r ≫ g).op (c' i))) := by
  intro L p q ev σ δ τ ε R S _ _ _ _ _ _ z z' b c b' c' v w a a' hv hw T u u' e
  obtain ⟨o, f, g, hf, hg, h⟩ := coneSpecialization_universalPair V v w u u' e
  refine ⟨o, f ≫ a, g ≫ a', congrArg (· ≫ a.base) hf, congrArg (· ≫ a'.base) hg, ?_⟩
  intro x hx r A B
  obtain ⟨l, m⟩ := hv (r ≫ f)
  obtain ⟨l', m'⟩ := hw (r ≫ g)
  have he : L.carrier.val.map (r ≫ f).op (V.universal.1 (op (schemePointObject v))) =
      L.carrier.val.map (r ≫ g).op (V.universal.1 (op (schemePointObject w))) := h r
  rw [he] at l m
  have h₁ := neg_injective (l.symm.trans l')
  have h₂ := neg_injective (m.symm.trans m')
  have ef : (r ≫ f).base = r.base ≫ u := congrArg (r.base ≫ ·) hf
  have eg : (r ≫ g).base = r.base ≫ u' := congrArg (r.base ≫ ·) hg
  rw [ef, eg, Category.assoc, Category.assoc] at h₁ h₂
  exact ⟨h₁, h₂⟩

end HodgeAtoms.Stack
