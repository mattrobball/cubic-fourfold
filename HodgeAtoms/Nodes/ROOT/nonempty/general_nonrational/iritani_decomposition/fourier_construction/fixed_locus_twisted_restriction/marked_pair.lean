module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.overlap_vector

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
local notation "sp(" l ")" => Spec.map (CommRingCat.ofHom l)
/-- A marking vector on the common pointed refinement restricts to both chart vectors. -/
theorem bigJFixed_marked_pair {n : ℕ} (i : Fin n)
    (hG : IsGroupoidValued (markedCurveStack.{0} n))
    (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
    (L : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩)
    (h : IsPrestableMarkedCotangentRepresentation i hG hS L) :
    let obj {R : CommRingCat.{0}} (x : Family n (Spec R)) :
        (markedCurveStack n).CoGrothendieck := ⟨Spec R, x⟩
    let sections {R : CommRingCat.{0}} (x : Family n (Spec R)) : ModuleCat.{0} R :=
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (L.carrier.val.obj (op (obj x)))
    letI {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
      Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
    letI {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    let v := (bigJFixed_marked_vector i hG hS L h).choose
    ∀ {R R₁ R₂ B B₁ B₂ : CommRingCat.{0}} [Algebra R B]
      (x : Family n (Spec R)) (y : Family n (Spec R₁)) (z : Family n (Spec R₂))
      (f : Spec R ⟶ Spec R₁) (g : Spec R ⟶ Spec R₂) [Etale f]
      (t : obj x ⟶ obj y) (u : obj x ⟶ obj z) (_ht : t.base = f) (_hu : u.base = g)
      (l : B₁ →+* B) (m : B₂ →+* B) [Etale sp(l)]
      (σ : B →ₐ[R] R) (s : B₁ →+* R₁) (r : B₂ →+* R₂)
      (_hs : sp(σ.toRingHom) ≫ sp(l) = f ≫ sp(s))
      (_hr : sp(σ.toRingHom) ≫ sp(m) = g ≫ sp(r))
      {Z Z₁ Z₂ : Schemeᵒᵖ ⥤ Type} (G : yoneda.obj (Spec B) ⟶ Z)
      (p : Z ⟶ yoneda.obj (Spec R)) (_hp : G ≫ p = yoneda.map (Spec.algebraMap R B))
      (P : Z ⟶ Z₁) (Q : Z ⟶ Z₂) (q : Z₁ ⟶ yoneda.obj (Spec R₁))
      (_hP : IsPullback P p q (yoneda.map f))
      (j : (familyOf x).space.left.obj ⟶ Z)
      (j₁ : (familyOf y).space.left.obj ⟶ Z₁) (j₂ : (familyOf z).space.left.obj ⟶ Z₂)
      (_hj : j ≫ p = (familyOf x).space.hom.hom)
      (_hc : j ≫ P = HodgeAtoms.markedCurveTotalMap t ≫ j₁)
      (_hd : j ≫ Q = HodgeAtoms.markedCurveTotalMap u ≫ j₂)
      {D₂ : Scheme.{0}} (k : Spec B₂ ⟶ D₂) [Etale k]
      (A : yoneda.obj (Spec B₁) ⟶ Z₁) (F : yoneda.obj D₂ ≅ Z₂)
      (_hl : yoneda.map sp(l) ≫ A = G ≫ P) (_hm : yoneda.map (sp(m) ≫ k) ≫ F.hom = G ≫ Q)
      (a : B₁ →+* TrivSqZeroExt R₁ (sections y)) (b : B₂ →+* TrivSqZeroExt R₂ (sections z))
      (_ha : ∀ w, (a w).fst = s w) (_hb : ∀ w, (b w).fst = r w)
      (_h₁ : A.app _ sp(a) = j₁.app _ (v R₁ y).val)
      (_h₂ : (yoneda.map k ≫ F.hom).app _ sp(b) = j₂.app _ (v R₂ z).val),
    ∃ ρ : B →+* TrivSqZeroExt R (sections x), (∀ w, (ρ w).fst = σ w) ∧
      (∀ w, (ρ (l w)).snd = L.carrier.val.map t.op (a w).snd) ∧
      (∀ w, (ρ (m w)).snd = L.carrier.val.map u.op (b w).snd) := by
  intro obj sections
  let {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  intro v R R₁ R₂ B B₁ B₂ _ x y z f g _ t u ht hu l m _ σ s r hs hr
    Z Z₁ Z₂ G p hp P Q q hP j j₁ j₂ hj hc hd D₂ k _ A F hl hm a b ha hb h₁ h₂
  obtain ⟨a',ha',ea,qa⟩ := bigJFixed_marked_transport i hG hS L h f x y t ht l σ.toRingHom s hs j₁ j P hc A a ha h₁
  obtain ⟨b',hb',eb,qb⟩ := bigJFixed_marked_transport i hG hS L h g x z u hu m σ.toRingHom r hr j₂ j Q hd (yoneda.map k ≫ F.hom) b hb h₂
  have hv : p.app _ (j.app _ (v R x).val) = sp(TrivSqZeroExt.inlHom R (sections x)) := by
    change (j ≫ p).app _ _ = _
    rw [hj]
    exact (v R x).property.1
  obtain ⟨ρ,hρ,e₁,e₂⟩ := bigJFixed_overlap_vector l m k f σ a' b' ha' hb'
    G p hp P Q q hP A F hl hm _ hv qa qb
  exact ⟨ρ,hρ,fun w => by rw [e₁,ea],fun w => by rw [e₂,eb]⟩
end HodgeAtoms.Stack
