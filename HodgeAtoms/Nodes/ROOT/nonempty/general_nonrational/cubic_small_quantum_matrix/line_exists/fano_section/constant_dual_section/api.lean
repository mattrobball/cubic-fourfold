module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.constant_dual_section
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.constant_dual_section

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed Opposite

namespace HodgeAtoms

universe u

noncomputable section

/-- The constant dual section of a functional `ℓ` is the curry at `1` of a morphism
`a` from the pulled-back trivial sheaf to the unit sheaf, and `a`, transported along the
pullback-pushforward adjunction and the tilde adjunction, sends each `v` to `φ (ℓ v)`,
where `φ` is the ring map `k → Γ(X, ⊤)` induced by `q`. -/
theorem constantDualSection_exists_curry_apply {X : Scheme.{u}} {k : Type u} [CommRing k]
    (q : X ⟶ Spec (CommRingCat.of k)) (V : Type u) [AddCommGroup V] [Module k V]
    (ℓ : Module.Dual k V) :
    ∃ a : (Scheme.Modules.pullback q).obj
        (tilde (ModuleCat.of (CommRingCat.of k) V)) ⟶ 𝟙_ X.Modules,
      (curry ((ρ_ ((Scheme.Modules.pullback q).obj
          (tilde (ModuleCat.of (CommRingCat.of k) V)))).hom ≫ a)).val.app (op ⊤)
          (1 : Γ(X, ⊤)) = constantDualSection q V ℓ ∧
        ∀ v : V,
          ((((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _).trans
            (Scheme.Hom.tildeHomPushforwardEquiv q
              (ModuleCat.of (CommRingCat.of k) V))) a) v =
            (((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ q.appTop).hom) (ℓ v) := by
  let φ := ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ q.appTop).hom
  let triv : X.Modules := (Scheme.Modules.pullback q).obj
    (tilde (ModuleCat.of (CommRingCat.of k) V))
  let e : (triv ⟶ 𝟙_ X.Modules) ≃ (V →ₛₗ[φ] Γ(X, ⊤)) :=
    ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv _ _).trans
      (Scheme.Hom.tildeHomPushforwardEquiv q (ModuleCat.of (CommRingCat.of k) V))
  let a : triv ⟶ 𝟙_ X.Modules := e.symm (φ.toSemilinearMap.comp ℓ)
  refine ⟨a, ?_, ?_⟩
  · rw [constantDualSection.eq_def]
    rfl
  · intro v
    have ha : e a = φ.toSemilinearMap.comp ℓ := e.apply_symm_apply _
    change e a v = φ (ℓ v)
    rw [ha]
    simp

end

end HodgeAtoms
