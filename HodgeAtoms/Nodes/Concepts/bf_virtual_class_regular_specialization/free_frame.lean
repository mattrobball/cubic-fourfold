module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Free

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- On a neighbourhood of any point, the dual presentation of the marking bundle
gives a finite free module on every test, also after identifying the coefficient ring. -/
theorem regularSpecialization_freeFrame {X : StackInGroupoids.{0}}
    (M : StackFiniteLocallyFreeModule X) (x : X.toSchPseudofunctor.CoGrothendieck) (z : x.base) :
    ∃ U : x.base.Opens, z ∈ U ∧
      ∀ (y : X.toSchPseudofunctor.CoGrothendieck) (φ : y ⟶ x), Set.range φ.base ⊆ U →
        ∀ (B : Type) [AddCommGroup B] [Module Γ(y.base, ⊤) B] [Module.Finite Γ(y.base, ⊤) B]
          [Module.Projective Γ(y.base, ⊤) B]
          (_ : M.carrier.val.obj (op y) ≃ₗ[Γ(y.base, ⊤)] Module.Dual Γ(y.base, ⊤) B),
          Module.Free Γ(y.base, ⊤) B ∧ ∀ (R : Type) [CommRing R] (k : R ≃+* Γ(y.base, ⊤)),
            let _ := Module.compHom B k.toRingHom
            ∃ n : ℕ, Nonempty (Module.Basis (Fin n) R B) := by
  obtain ⟨U,hz,σ,hσ,hfin⟩ := (M.pullback x).exists_generatingSections z
  refine ⟨U,hz,?_⟩
  intro y φ hy B _ _ _ _ j
  let f := φ.base
  have ht : f ⁻¹ᵁ U = ⊤ := eq_top_iff.mpr fun t _ => hy ⟨t,rfl⟩
  let L := (Scheme.Modules.pullback f).obj (M.pullback x).obj
  have gen : ∃ τ : (L.over ⊤).GeneratingSections, IsIso τ.π ∧ Finite τ.I := by
    rw [← ht]
    let τ := σ.mapIso (Scheme.Modules.pullbackOver f U) (Scheme.Modules.pullbackOverUnitIso f U)
      (Scheme.Modules.pullbackOverObjIso f U (M.pullback x).obj)
    refine ⟨τ,SheafOfModules.GeneratingSections.isIso_mapIso_π _ _ _ _,?_⟩
    unfold τ
    rw [SheafOfModules.GeneratingSections.mapIso_I]
    exact hfin
  obtain ⟨τ,hτ,hfin'⟩ := gen
  let _ := Fintype.ofFinite τ.I
  have hb := TauCeti.SheafOfModules.bijective_linearCombination_of_isIso
    (R := y.base.sheaf.over ⊤) (M := L.over ⊤) τ.s (hs := hτ) (op (Over.mk (𝟙 ⊤)))
  let w : τ.I → Γ(L, ⊤) := fun i => (τ.s i).eval (op (Over.mk (𝟙 ⊤)))
  have hw : Function.Bijective (Fintype.linearCombination Γ(y.base, ⊤) w) := hb
  have free : Module.Free Γ(y.base, ⊤) Γ(L, ⊤) :=
    Module.Free.of_equiv (LinearEquiv.ofBijective _ hw)
  let e := (PresheafOfModules.evaluation _ (op (Over.mk φ))).mapIso (M.pullbackIso x)
  let l : Γ(L, ⊤) ≃ₗ[Γ(y.base, ⊤)] M.carrier.val.obj (op y) :=
    LinearEquiv.ofBijective e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv)
  have hd : Module.Free Γ(y.base, ⊤) (Module.Dual Γ(y.base, ⊤) B) :=
    Module.Free.of_equiv (l.trans j)
  have hf : Module.Free Γ(y.base, ⊤) B := Module.Free.of_equiv (Module.evalEquiv Γ(y.base, ⊤) B).symm
  refine ⟨hf,?_⟩
  intro R _ k modR
  rcases subsingleton_or_nontrivial Γ(y.base, ⊤) with h | h
  · have : Subsingleton B := by
      refine ⟨fun a b => ?_⟩
      have zero (v : B) : v = 0 := calc
        v = (1 : Γ(y.base, ⊤)) • v := (one_smul _ _).symm
        _ = (0 : Γ(y.base, ⊤)) • v := by rw [Subsingleton.elim (1 : Γ(y.base, ⊤)) 0]
        _ = 0 := zero_smul _ _
      exact (zero a).trans (zero b).symm
    exact ⟨0,⟨Module.Basis.empty B⟩⟩
  refine ⟨_,⟨(Module.finBasis Γ(y.base, ⊤) B).mapCoeffs k.symm ?_⟩⟩
  intro c b
  change k (k.symm c) • b = c • b
  rw [k.apply_symm_apply]

end HodgeAtoms.Stack
