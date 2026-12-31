module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.symbol_injective
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_pushout
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.symbol_pushout

public section
open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms.Stack

/-- Base change of the normal cone along a chart with the expected number
of equations, followed by any flat extension, including a polynomial ring. -/
theorem regularSpecialization_symbolFlatPushout
    {K : Type} [Field K] {A R : Type} [CommRing A] [CommRing R]
    (I₀ : Ideal A) (I : Ideal R) (a : A →+* R)
    {X P : Scheme.{0}} [IsIntegral X] [IsIntegral P] [IsAffine X] [IsAffine P]
    (ι : X ⟶ P) [IsClosedImmersion ι] (p : P ⟶ Spec (CommRingCat.of K)) [Smooth p]
    {m c : ℕ} (x : X) (hx : TauCeti.topologicalKrullDimAt X x = ↑(m : ℕ∞))
    (hy : TauCeti.topologicalKrullDimAt P (ι x) = ↑((m + c : ℕ) : ℕ∞))
    (g₀ : A →+* Γ(P, ⊤)) (b₀ : Γ(P, ⊤) →+* R)
    (fb : b₀.Flat) (ea : a = b₀.comp g₀)
    (eι : ι.ker.ideal ⟨⊤, isAffineOpen_top P⟩ = I₀.map g₀)
    (z : Fin c → A) (hz : ∀ i, z i ∈ I₀) (gen : I₀ ≤ Ideal.span (Set.range z))
    (he : I = I₀.map a) (h : I₀ ≤ I.comap a) :
    IsPushout (CommRingCat.ofHom (algebraMap A I₀.AssociatedGraded) :
      CommRingCat.of A ⟶ CommRingCat.of I₀.AssociatedGraded) (CommRingCat.ofHom a)
      (CommRingCat.ofHom (Ideal.AssociatedGraded.map a h))
      (CommRingCat.ofHom (algebraMap R I.AssociatedGraded) :
        CommRingCat.of R ⟶ CommRingCat.of I.AssociatedGraded) := by
  subst a
  let J := ι.ker.ideal ⟨⊤, isAffineOpen_top P⟩
  have hg : I₀ ≤ J.comap g₀ := Ideal.map_le_iff_le_comap.mp eι.ge
  have hgen : J ≤ Ideal.span (Set.range (g₀ ∘ z)) := by
    rw [show J = _ from eι, Set.range_comp, ← Ideal.map_span]
    exact Ideal.map_mono gen
  have inj := regularSpecialization_symbolInjective_of_smooth ι p x hx hy (g₀ ∘ z)
    (fun i => Ideal.mem_comap.mp (hg (hz i))) hgen
  have first := regularSpecialization_symbolPushout I₀ J g₀ eι hg z hz gen inj
  have eb : I = J.map b₀ := by rw [show J = _ from eι, Ideal.map_map, he]
  have hb : J ≤ I.comap b₀ := Ideal.map_le_iff_le_comap.mp eb.ge
  have second := regularSpecialization_gradedPushout J I b₀ fb eb hb
  rw [← Ideal.AssociatedGraded.map_comp b₀ g₀ hb hg h]
  exact first.paste_vert second

end HodgeAtoms.Stack
