module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.star

public import HodgeAtoms.Nodes.«def».qrr_flow.grr.clutch_count
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.clutch_cover
import HodgeAtoms.Nodes.«def».qrr_flow.grr.glued_exception
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.contracted_pair
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.forget_curve.contraction
public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- A pushout descends through epimorphisms when every map descending on the left also descends on the pushout. -/
theorem qrrPushoutDesc {S A B G X Y : Scheme.{0}}
    {s : S ⟶ A} {t : S ⟶ B} {a : A ⟶ G} {b : B ⟶ G}
    (P : IsPushout s t a b) (ρ : A ⟶ X) (σ : G ⟶ Y) [Epi ρ] [Epi σ]
    (j : X ⟶ Y) (hj : ρ ≫ j = a ≫ σ)
    (hd : ∀ (Z : Scheme.{0}) (f : G ⟶ Z) (u : X ⟶ Z), a ≫ f = ρ ≫ u →
      ∃! g : Y ⟶ Z, σ ≫ g = f) : IsPushout (s ≫ ρ) t j (b ≫ σ) := by
  have ex (Z : Scheme.{0}) (l : X ⟶ Z) (r : B ⟶ Z) (w : (s ≫ ρ) ≫ l = t ≫ r) :
      ∃! g : Y ⟶ Z, j ≫ g = l ∧ (b ≫ σ) ≫ g = r := by
    rw [Category.assoc] at w
    let f := P.desc (ρ ≫ l) r w
    have hl : a ≫ f = ρ ≫ l := P.inl_desc _ _ _
    have hr : b ≫ f = r := P.inr_desc _ _ _
    obtain ⟨g,hg,_⟩ := hd Z f l hl
    refine ⟨g,⟨(cancel_epi ρ).mp ?_,?_⟩,?_⟩
    · rw [← Category.assoc,hj,Category.assoc,hg,hl]
    · rw [Category.assoc,hg,hr]
    rintro y ⟨hy,hy'⟩
    apply (cancel_epi σ).mp
    rw [hg]
    apply P.hom_ext
    · rw [← Category.assoc,← hj,Category.assoc,hy,hl]
    · rw [← Category.assoc,hy',hr]
  have h : (s ≫ ρ) ≫ j = t ≫ b ≫ σ := by rw [Category.assoc,hj,← Category.assoc,P.w,Category.assoc]
  refine ⟨⟨h⟩,⟨PushoutCocone.IsColimit.mk _
    (fun c => (ex c.pt c.inl c.inr c.condition).choose)
    (fun c => (ex c.pt c.inl c.inr c.condition).choose_spec.1.1)
    (fun c => (ex c.pt c.inl c.inr c.condition).choose_spec.1.2)
    (fun c g h₁ h₂ => (ex c.pt c.inl c.inr c.condition).choose_spec.2 g ⟨h₁,h₂⟩)⟩⟩

/-- Contracting the component through the extra marking commutes with gluing along its other marking. -/
theorem qrrContractPushout {V S : Scheme.{0}} {q : V ⟶ S}  {n₁ n₂ k : ℕ}
    (i₁ : Fin (n₁+1)) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin (k+1))
    (A : PrestableMap q (n₁+1)) (B : PrestableMap q n₂)
    (hA : Stack.GenusZero A.curve.toBase) (hB : Stack.GenusZero B.curve.toBase)
    (G : PrestableMap q (k+1)) (hg : Stack.GenusZero G.curve.toBase)
    (a : A.curve.total ⟶ G.curve.total) (b : B.curve.total ⟶ G.curve.total)
    [IsClosedImmersion a] [IsClosedImmersion b]
    (P : IsPushout (A.curve.marking i₁) (B.curve.marking i₂) a b)
    (ma : a ≫ G.map = A.map) (mb : b ≫ G.map = B.map)
    (la : ∀ t : {t // t ≠ i₁}, A.curve.marking t.1 ≫ a = G.curve.marking (e (.inl t)))
    (lb : ∀ t : {t // t ≠ i₂}, B.curve.marking t.1 ≫ b = G.curve.marking (e (.inr t)))
    (hx : A.curve.marking 0 ≫ a = G.curve.marking 0) (hne : 0 ≠ i₁)
    (X : PrestableMap q n₁) (Y : PrestableMap q k)
    (hX : Stack.GenusZero X.curve.toBase) (hY : Stack.GenusZero Y.curve.toBase)
    (ρ : A.curve.total ⟶ X.curve.total) (σ : G.curve.total ⟶ Y.curve.total)
    {hr : ρ ≫ X.curve.toBase = A.curve.toBase} {hs : σ ≫ Y.curve.toBase = G.curve.toBase}
    (hf : IsForgottenMarkFiberContraction A X 0 ρ hr)
    (hg' : IsForgottenMarkFiberContraction G Y 0 σ hs)
    (he : A.curve.marking 0 ≫ ρ = A.curve.marking i₁ ≫ ρ) :
    ∃ j : X.curve.total ⟶ Y.curve.total, ρ ≫ j = a ≫ σ ∧
      IsPushout (A.curve.marking i₁ ≫ ρ) (B.curve.marking i₂) j (b ≫ σ) := by
  have : Epi ρ := mixedForgetEpi hf hA hX
  have : Epi σ := mixedForgetEpi hg' hg hY
  obtain ⟨⟨j,hj,_⟩,hd⟩ := qrrContractedPair hf hne he hg' hA hX hg hY a
    (qrrGluedException i₁ i₂ e A B hA hB G hg a b P ma mb la lb 0 0 hx)
  exact ⟨j,hj,qrrPushoutDesc P ρ σ j hj hd⟩

end HodgeAtoms
