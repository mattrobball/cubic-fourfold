module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.common_embedding
public import HodgeAtoms.Nodes.def.chow.virtual_localization.rank_locus.restriction.chart_exists
public import HodgeAtoms.Nodes.def.chow.two_cartesian_stack_square.terminal_arrow_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.pair_base.api
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.structure_presheaf_is_sheaf

public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.nested_embedding
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.projected_law
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.coordinate_pair
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_constants

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open Pseudofunctor.CoGrothendieck (map)
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Simultaneously compare the constant and both linear coordinate families of two
marked polynomial charts on a common nested embedding. -/
theorem coneSpecialization_pairedRefinement {X S Z : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    (w : StackInGroupoids.Hom Z X) (hw : IsClosedImmersion w)
    (W₁ W₂ : RelativeConeEmbeddingChart p) [IsAffine W₁.P]
    {z₁ z₂ : Z.toSchPseudofunctor.CoGrothendieck} [IsAffine z₁.base] [IsAffine z₂.base]
    (a₁ : (map w).obj z₁ ⟶ W₁.point) (a₂ : (map w).obj z₂ ⟶ W₂.point)
    (h₁ : Nonempty (IsTerminal (CostructuredArrow.mk a₁)))
    (h₂ : Nonempty (IsTerminal (CostructuredArrow.mk a₂)))
    (Q U : StackFiniteLocallyFreeModule Z) {hZ : IsDeligneMumford Z} {d : ℕ}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection Z hZ d (stackFiniteLocallyFree_biprod Q U))
    {K : Type} [Field K] :
    let L := stackFiniteLocallyFree_biprod Q U
    let pQ := stackFiniteLocallyFree_biprod_fst Q U
    let q := stackFiniteLocallyFree_biprod_snd Q U
    let ev := fun {ι κ R : Type} [Fintype ι] [Fintype κ] [CommRing R]
        (z : Z.toSchPseudofunctor.CoGrothendieck)
        (b : ι → Q.carrier.val.obj (op z)) (c : κ → U.carrier.val.obj (op z))
        (v : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (ι ⊕ κ) R)))) V.total)
        (a : (map V.proj).obj (schemePointObject v) ⟶ z) =>
      ∀ {x : Z.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base]
        (γ : x ⟶ (map V.proj).obj (schemePointObject v)),
        let r := fun i => γ.base.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i))
        let w := L.carrier.val.map γ.op (V.universal.1 (op (schemePointObject v)))
        pQ.val.app (op x) w =
          -(∑ i, r (.inl i) • (show Q.carrier.val.obj (op x) from Q.carrier.val.map (γ ≫ a).op (b i))) ∧
        q.val.app (op x) w =
          -(∑ i, r (.inr i) • (show U.carrier.val.obj (op x) from U.carrier.val.map (γ ≫ a).op (c i)))
    ∀ {σ δ τ ε : Type} [Fintype σ] [Fintype δ] [Fintype τ] [Fintype ε]
      (J₁ : Ideal Γ(W₁.P, ⊤)) (e₁ : (Γ(W₁.P, ⊤) ⧸ J₁) ≃+* Γ(z₁.base, ⊤))
      (_ : ∀ x, e₁ (Ideal.Quotient.mk J₁ x) = (a₁.base ≫ W₁.i).appTop x)
      (b₁ : σ → Q.carrier.val.obj (op z₁)) (c₁ : δ → U.carrier.val.obj (op z₁))
      (v₁ : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (σ ⊕ δ) (Γ(W₁.P, ⊤) ⧸ J₁))))) V.total)
      (t₁ : (map V.proj).obj (schemePointObject v₁) ⟶ z₁)
      (_ : t₁.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
        (Spec.map (CommRingCat.ofHom e₁.symm.toRingHom) ≫ z₁.base.isoSpec.inv))
      (_ : ev z₁ b₁ c₁ v₁ t₁)
      (x₁ : Spec (.of K) ⟶ Spec (.of (MvPolynomial (σ ⊕ δ) (Γ(W₁.P, ⊤) ⧸ J₁))))
      (J₂ : Ideal Γ(W₂.P, ⊤)) (e₂ : (Γ(W₂.P, ⊤) ⧸ J₂) ≃+* Γ(z₂.base, ⊤))
      (_ : ∀ x, e₂ (Ideal.Quotient.mk J₂ x) = (a₂.base ≫ W₂.i).appTop x)
      (b₂ : τ → Q.carrier.val.obj (op z₂)) (c₂ : ε → U.carrier.val.obj (op z₂))
      (v₂ : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (τ ⊕ ε) (Γ(W₂.P, ⊤) ⧸ J₂))))) V.total)
      (t₂ : (map V.proj).obj (schemePointObject v₂) ⟶ z₂)
      (_ : t₂.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
        (Spec.map (CommRingCat.ofHom e₂.symm.toRingHom) ≫ z₂.base.isoSpec.inv))
      (_ : ev z₂ b₂ c₂ v₂ t₂)
      (x₂ : Spec (.of K) ⟶ Spec (.of (MvPolynomial (τ ⊕ ε) (Γ(W₂.P, ⊤) ⧸ J₂)))),
      Nonempty ((v₁.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨x₁⟩⟩ ≅
        (v₂.app ⟨op (Spec (.of K))⟩).toFunctor.obj ⟨⟨x₂⟩⟩) →
    let e₀ := λ_ p ≪≫ (ρ_ p).symm
    ∃ (W' : RelativeConeEmbeddingChart p)
      (f₁ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor) e₀ W₁ W')
      (f₂ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor) e₀ W₂ W'),
      IsAffine W'.P ∧ Etale f₁.r ∧ Etale f₁.h ∧ Etale f₂.h ∧ IsPullback W'.i f₁.h f₁.r W₁.i ∧
      ∃ (z : Z.toSchPseudofunctor.CoGrothendieck) (a : (map w).obj z ⟶ W'.point)
        (l₁ : z ⟶ z₁) (l₂ : z ⟶ z₂),
        AlgebraicGeometry.IsClosedImmersion a.base ∧ Nonempty (IsTerminal (CostructuredArrow.mk a)) ∧
        a ≫ f₁.pointMap = (map w).map l₁ ≫ a₁ ∧ a ≫ f₂.pointMap = (map w).map l₂ ≫ a₂ ∧
        IsPullback l₁.base a.base a₁.base f₁.h ∧ IsPullback l₂.base a.base a₂.base f₂.h ∧
        ∃ (K' : Type) (_ : Field K') (v : Z.toSchPseudofunctor.obj ⟨op (Spec (.of K'))⟩)
          (r : Spec (.of K') ⟶ Spec (.of K))
          (n : (⟨Spec (.of K'), v⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ z),
          let o : Z.toSchPseudofunctor.CoGrothendieck := ⟨Spec (.of K'), v⟩
          let A₁ := fun i => (r ≫ x₁).appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i))
          let A₂ := fun i => (r ≫ x₂).appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i))
          (∀ x, (Spec.preimage (r ≫ x₁)).hom (MvPolynomial.C (Ideal.Quotient.mk J₁ x)) =
            (Scheme.ΓSpecIso (.of K')).hom ((n.base ≫ a.base ≫ W'.i).appTop (f₁.r.appTop x))) ∧
          (∀ x, (Spec.preimage (r ≫ x₂)).hom (MvPolynomial.C (Ideal.Quotient.mk J₂ x)) =
            (Scheme.ΓSpecIso (.of K')).hom ((n.base ≫ a.base ≫ W'.i).appTop (f₂.r.appTop x))) ∧
          (∑ i, A₁ (.inl i) • (show Q.carrier.val.obj (op o) from Q.carrier.val.map (n ≫ l₁).op (b₁ i))) =
          (∑ i, A₂ (.inl i) • (show Q.carrier.val.obj (op o) from Q.carrier.val.map (n ≫ l₂).op (b₂ i))) ∧
          (∑ i, A₁ (.inr i) • (show U.carrier.val.obj (op o) from U.carrier.val.map (n ≫ l₁).op (c₁ i))) =
          (∑ i, A₂ (.inr i) • (show U.carrier.val.obj (op o) from U.carrier.val.map (n ≫ l₂).op (c₂ i))) := by
  intro L pQ qU ev σ δ τ ε _ _ _ _ J₁ e₁ he₁ b₁ c₁ v₁ t₁ ht₁ hv₁ x₁ J₂ e₂ he₂ b₂ c₂ v₂ t₂ ht₂ hv₂ x₂ iso
  obtain ⟨o, g, f, hg, hf, eq⟩ :=
    coneSpecialization_coordinatePair Q U V b₁ c₁ b₂ c₂ v₁ v₂ t₁ t₂ hv₁ hv₂ x₁ x₂ iso
  obtain ⟨W', f₁, f₂, aff, er, eh₁, eh₂, pb, z, a, l₁, l₂, ca, ha, h₁', h₂', pb₁, pb₂,
    K', fld, v, r, n, hrg, hrf⟩ := coneSpecialization_nestedEmbedding w hw W₁ W₂ a₁ a₂ h₁ h₂ o g f
  refine ⟨W', f₁, f₂, aff, er, eh₁, eh₂, pb, z, a, l₁, l₂, ca, ha, h₁', h₂', pb₁, pb₂,
    K', fld, v, r.base, n, ?_, ?_, ?_⟩
  · have base : r.base ≫ g.base = n.base ≫ l₁.base := congrArg (fun m => m.base) hrg
    have he : (n.base ≫ a.base ≫ W'.i) ≫ f₁.r = (r.base ≫ x₁) ≫
        Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
        (Spec.map (CommRingCat.ofHom e₁.symm.toRingHom) ≫ z₁.base.isoSpec.inv) ≫ (a₁.base ≫ W₁.i) := by
      rw [hg, ht₁] at base
      rw [Category.assoc, Category.assoc, f₁.comm, ← Category.assoc a.base, ← pb₁.w,
        ← Category.assoc n.base, ← Category.assoc n.base, ← base]
      simp only [Category.assoc]
    intro x
    exact coneSpecialization_chartConstants _ J₁ e₁ he₁ _ _ he x
  · have base : r.base ≫ f.base = n.base ≫ l₂.base := congrArg (fun m => m.base) hrf
    have he : (n.base ≫ a.base ≫ W'.i) ≫ f₂.r = (r.base ≫ x₂) ≫
        Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
        (Spec.map (CommRingCat.ofHom e₂.symm.toRingHom) ≫ z₂.base.isoSpec.inv) ≫ (a₂.base ≫ W₂.i) := by
      rw [hf, ht₂] at base
      rw [Category.assoc, Category.assoc, f₂.comm, ← Category.assoc a.base, ← pb₂.w,
        ← Category.assoc n.base, ← Category.assoc n.base, ← base]
      simp only [Category.assoc]
    intro x
    exact coneSpecialization_chartConstants _ J₂ e₂ he₂ _ _ he x
  · have e := eq r
    rw [hrg, hrf] at e
    exact e

end HodgeAtoms.Stack
