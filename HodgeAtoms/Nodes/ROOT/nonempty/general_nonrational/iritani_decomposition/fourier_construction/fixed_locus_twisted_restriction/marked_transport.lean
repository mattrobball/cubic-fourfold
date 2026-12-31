module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_vector
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.overlap_branch

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false
local notation "sp(" l ")" => Spec.map (CommRingCat.ofHom l)
/-- Transport a universal marking vector to a common pointed chart. -/
theorem bigJFixed_marked_transport {n : ℕ} (i : Fin n)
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
    ∀ {R A : CommRingCat.{0}} (f : Spec A ⟶ Spec R) (x : Family n (Spec A)) (y : Family n (Spec R))
      (t : obj x ⟶ obj y) (_ht : t.base = f)
      {B D : CommRingCat.{0}} (l : B →+* D) (σ : D →+* A) (s : B →+* R)
      (_hs : sp(σ) ≫ sp(l) = f ≫ sp(s))
      {Z Z' : Schemeᵒᵖ ⥤ Type}
      (j : (familyOf y).space.left.obj ⟶ Z)
      (k : (familyOf x).space.left.obj ⟶ Z') (q : Z' ⟶ Z)
      (_hcomm : k ≫ q = HodgeAtoms.markedCurveTotalMap t ≫ j)
      (P : yoneda.obj (Spec B) ⟶ Z) (ρ : B →+* TrivSqZeroExt R (sections y))
      (_hr : ∀ z, (ρ z).fst = s z)
      (_hρ : P.app _ sp(ρ) = j.app _ (v R y).val),
    ∃ τ : B →+* TrivSqZeroExt A (sections x), (∀ z, (τ z).fst = σ (l z)) ∧
      (∀ z, (τ z).snd = L.carrier.val.map t.op (ρ z).snd) ∧
      P.app _ sp(τ) = q.app _ (k.app _ (v A x).val) := by
  intro obj sections
  let {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let {R : CommRingCat.{0}} (N : ModuleCat.{0} R) : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  intro v R A f x y t ht B D l σ s hs Z Z' j k q hc P ρ hr hρ
  obtain ⟨φ,rfl⟩ := Spec.map_surjective f
  rw [← Spec.map_comp,← Spec.map_comp] at hs
  obtain ⟨τ,hτ,h₁,h₂⟩ := (bigJFixed_marked_vector i hG hS L h).choose_spec.2
    φ x y t ht j k q hc P ρ hρ
  refine ⟨τ,fun z => ?_,h₁,h₂⟩
  rw [hτ,hr]
  exact (DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hs)) z).symm
end HodgeAtoms.Stack
