module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- The canonical family of invertible Serre twisting sheaves on the complex projective line.
Its degree-`d` member has the existing homogeneous local-fraction sheaf as its underlying module.
The usual tensor and pullback comparisons are Prop obligations, not extra family data. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.projective_line_chern_euler_degree.serretwist"]
def projectiveLineSerreTwist (d : ℤ) :
    TauCeti.AlgebraicGeometry.InvertibleSheaf
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ)) := by
  let k := d
  have hk : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible
      (Proj (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ))
      (Proj.twistingSheaf
        (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) k) := by
    set_option backward.isDefEq.respectTransparency false in
      set_option backward.isDefEq.respectTransparency.types false in
      -- for `f` of degree one, the section `f ^ k` of `𝒪(k)` over `D₊(f)` (the fraction
      -- `f ^ a / f ^ b` with `a - b = k`) freely generates `𝒪(k)` over every open `W ⊆ D₊(f)`
      have gen : ∀ {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
          (𝒜 : ℕ → σ) [GradedRing 𝒜] {f : A} (_hf : f ∈ 𝒜 1) (k : ℤ),
          ∃ s : Γ(Proj.twistingSheaf 𝒜 k, Proj.basicOpen 𝒜 f),
            ∀ (W : (Proj 𝒜).Opens) (hW : W ≤ Proj.basicOpen 𝒜 f),
              Function.Bijective (fun e : Γ(Proj 𝒜, W) =>
                e • (Proj.twistingSheaf 𝒜 k).presheaf.map (homOfLE hW).op s) := by
        intro A σ _ _ _ 𝒜 _ f hf k
        classical
        set a : ℕ := k.toNat with ha_def
        set b : ℕ := (-k).toNat with hb_def
        have hab : (a : ℤ) = b + k := by omega
        have hpow : ∀ r : ℕ, f ^ r ∈ 𝒜 r := fun r => by
          simpa [smul_eq_mul] using SetLike.pow_mem_graded r hf
        have hfb : ∀ y : ProjectiveSpectrum 𝒜, f ∉ y.asHomogeneousIdeal →
            f ^ b ∈ y.asHomogeneousIdeal.toIdeal.primeCompl :=
          fun y hy h => hy (y.isPrime.mem_of_pow_mem _ h)
        have hfa : ∀ y : ProjectiveSpectrum 𝒜, f ∉ y.asHomogeneousIdeal →
            f ^ a ∈ y.asHomogeneousIdeal.toIdeal.primeCompl :=
          fun y hy h => hy (y.isPrime.mem_of_pow_mem _ h)
        let g : ∀ y : ProjectiveSpectrum 𝒜, f ∉ y.asHomogeneousIdeal →
            Localization y.asHomogeneousIdeal.toIdeal.primeCompl :=
          fun y hy => Localization.mk (f ^ a) ⟨f ^ b, hfb y hy⟩
        have hunit : ∀ y hy, IsUnit (g y hy) := by
          intro y hy
          refine isUnit_iff_exists_inv.mpr ⟨Localization.mk (f ^ b) ⟨f ^ a, hfa y hy⟩, ?_⟩
          rw [Localization.mk_mul, mul_comm (f ^ a) (f ^ b)]
          exact Localization.mk_self (⟨f ^ b * f ^ a, _⟩ :
            y.asHomogeneousIdeal.toIdeal.primeCompl)
        let s : Γ(Proj.twistingSheaf 𝒜 k, Proj.basicOpen 𝒜 f) :=
          ⟨fun x => g x.1 x.2, fun x => ⟨Proj.basicOpen 𝒜 f, x.2, 𝟙 _, b, a, hab, ⟨f ^ a, hpow a⟩, ⟨f ^ b, hpow b⟩,
            fun y => hfb y.1 y.2, fun y => rfl⟩⟩
        have hs : ∀ x, s.1 x = g x.1 x.2 := fun x => rfl
        refine ⟨s, fun W hW => ⟨fun e e' h => ?_, fun t => ?_⟩⟩
        · have h' := fun x => congrArg (fun s => s.1 x) h
          apply Subtype.ext
          funext x
          apply HomogeneousLocalization.val_injective
          have := h' x
          change (e.1 x).val * s.1 ⟨x.1, hW x.2⟩ = (e'.1 x).val * s.1 ⟨x.1, hW x.2⟩ at this
          rw [hs] at this
          exact (hunit x.1 (hW x.2)).mul_left_injective this
        · have hq : ∀ (y : ProjectiveSpectrum 𝒜) (i : ℕ) (c d : A) (hc : c ∈ 𝒜 (i + a))
              (hd : d ∈ 𝒜 i) (hdy : d ∉ y.asHomogeneousIdeal) (hfy : f ∉ y.asHomogeneousIdeal)
              (c₀ : A) (hc₀ : c = c₀ * f ^ b),
              (HomogeneousLocalization.mk ⟨i + a, ⟨c, hc⟩,
                  ⟨d * f ^ a, SetLike.mul_mem_graded hd (hpow a)⟩,
                  fun h => (y.isPrime.mem_or_mem h).elim hdy (hfa y hfy)⟩ :
                HomogeneousLocalization.AtPrime 𝒜 y.asHomogeneousIdeal.toIdeal).val *
                  g y hfy = Localization.mk c₀ ⟨d, hdy⟩ := by
            intro y i c d hc hd hdy hfy c₀ hc₀
            rw [HomogeneousLocalization.val_mk, Localization.mk_mul, Localization.mk_eq_mk_iff,
              Localization.r_iff_exists]
            exact ⟨1, by simp only [Submonoid.coe_one, Submonoid.coe_mul, one_mul, hc₀]; ring⟩
          have hdeg : ∀ (i j : ℕ) (hij : (j : ℤ) = i + k) (c : A) (hc : c ∈ 𝒜 j),
              c * f ^ b ∈ 𝒜 (i + a) := by
            intro i j hij c hc
            have e : j + b = i + a := by omega
            rw [← e]
            exact SetLike.mul_mem_graded hc (hpow b)
          have key : ∀ x : W, ∃ c : HomogeneousLocalization.AtPrime 𝒜 x.1.asHomogeneousIdeal.toIdeal,
              c.val * g x.1 (hW x.2) = t.1 x := by
            intro x
            obtain ⟨V, hxV, iV, i, j, hij, ⟨c, hc⟩, ⟨d, hd⟩, h, w⟩ := t.2 x
            exact ⟨_, (hq x.1 i (c * f ^ b) d (hdeg i j hij c hc) hd (h ⟨x.1, hxV⟩) (hW x.2) c
              rfl).trans (w ⟨x.1, hxV⟩).symm⟩
          choose c hc using key
          refine ⟨⟨c, fun x => ?_⟩, ?_⟩
          · obtain ⟨V, hxV, iV, i, j, hij, ⟨c', hc'⟩, ⟨d, hd⟩, h, w⟩ := t.2 x
            refine ⟨V, hxV, iV, i + a, ⟨c' * f ^ b, hdeg i j hij c' hc'⟩,
              ⟨d * f ^ a, SetLike.mul_mem_graded hd (hpow a)⟩,
              fun y h' => (y.1.isPrime.mem_or_mem h').elim (h y)
                (hfa y.1 (hW (iV y).2)), fun y => ?_⟩
            apply HomogeneousLocalization.val_injective
            apply (hunit y.1 (hW (iV y).2)).mul_left_injective
            exact (hc (iV y)).trans ((w y).trans
              (hq y.1 i _ d (hdeg i j hij c' hc') hd (h y) (hW (iV y).2) c' rfl).symm)
          · apply Subtype.ext
            funext x
            change (c x).val * s.1 ⟨x.1, hW x.2⟩ = t.1 x
            rw [hs]
            exact hc x
      -- a section `s ∈ F(U)` freely generating `F` over every open `W ⊆ U` trivializes `F|_U`
      have triv : ∀ {X : Scheme.{0}} (F : X.Modules) (U : X.Opens) (s : Γ(F, U))
          (_hs : ∀ (W : X.Opens) (hW : W ≤ U),
            Function.Bijective (fun e : Γ(X, W) => e • F.presheaf.map (homOfLE hW).op s)),
          Nonempty (SheafOfModules.unit (U : Scheme).ringCatSheaf ≅ F.restrict U.ι) := by
        intro X F U s hs
        let σ : (F.restrict U.ι).val.sections := PresheafOfModules.sectionsMk
          (fun V => (show Γ(F, U.ι ''ᵁ V.unop) from
            F.presheaf.map (homOfLE (U.ι_image_le V.unop)).op s)) (by
            intro V V' i
            change F.presheaf.map _ (F.presheaf.map _ s) = _
            rw [← CategoryTheory.comp_apply, ← F.presheaf.map_comp]
            rfl)
        let ψ : (show (U : Scheme).Modules from SheafOfModules.unit (U : Scheme).ringCatSheaf) ⟶
            F.restrict U.ι := (SheafOfModules.unitHomEquiv _).symm σ
        have hψ : ∀ (V : (U : Scheme).Opens) (e : Γ((U : Scheme), V)),
            ψ.app V e = (show Γ(F.restrict U.ι, V) from
              (U.ι.appIso V).inv e • F.presheaf.map (homOfLE (U.ι_image_le V)).op s) := by
          intro V e
          have h1 : ψ.app V (1 : Γ((U : Scheme), V)) =
              F.presheaf.map (homOfLE (U.ι_image_le V)).op s := by
            have := SheafOfModules.unitHomEquiv_apply_coe (F.restrict U.ι) ψ (Opposite.op V)
            rw [Equiv.apply_symm_apply] at this
            exact this.symm
          have h2 : ψ.app V e = e • ψ.app V (1 : Γ((U : Scheme), V)) := by
            rw [← Scheme.Modules.Hom.app_smul]
            congr 1
            exact (mul_one e).symm
          rw [h2, h1]
          rfl
        have hiso : IsIso ψ := by
          rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
          intro V
          apply (ConcreteCategory.isIso_iff_bijective _).mpr
          have hfun : ⇑(ψ.app V) = (fun e : Γ(X, U.ι ''ᵁ V) =>
              e • F.presheaf.map (homOfLE (U.ι_image_le V)).op s) ∘ (U.ι.appIso V).inv :=
            funext (hψ V)
          rw [hfun]
          exact (hs _ (U.ι_image_le V)).comp
            ((ConcreteCategory.isIso_iff_bijective _).mp inferInstance)
        exact ⟨@asIso _ _ _ _ ψ hiso⟩
      let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ
      have hx : ∀ j : Fin 2, MvPolynomial.X j ∈ 𝒜 1 := fun j =>
        (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
      have hadj : Algebra.adjoin (𝒜 0) (Set.range (MvPolynomial.X (R := ℂ) (σ := Fin 2))) = ⊤ := by
        rw [eq_top_iff]
        intro p hp
        clear hp
        induction p using MvPolynomial.induction_on with
        | C a =>
          exact Subalgebra.algebraMap_mem _ (⟨MvPolynomial.C a,
            (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
              (MvPolynomial.isHomogeneous_C (Fin 2) a)⟩ : 𝒜 0)
        | add p q hp hq => exact Subalgebra.add_mem _ hp hq
        | mul_X p n hp => exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨n, rfl⟩)
      have hcov := Proj.iSup_basicOpen_eq_top' 𝒜 (MvPolynomial.X (R := ℂ) (σ := Fin 2))
        (fun j => ⟨1, hx j⟩) hadj
      refine TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover.mpr
        ⟨Fin 2, fun j => Proj.basicOpen 𝒜 (MvPolynomial.X j), hcov, fun j => ?_⟩
      obtain ⟨s, hs⟩ := gen 𝒜 (hx j) k
      exact triv _ _ s hs
  exact ⟨Proj.twistingSheaf
      (MvPolynomial.homogeneousSubmodule (Fin 2) ℂ) d, hk⟩

end HodgeAtoms

end
