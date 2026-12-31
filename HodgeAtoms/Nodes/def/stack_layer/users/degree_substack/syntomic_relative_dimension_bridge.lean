module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Syntomic.FiberDimension
public import StacksFrontier.RingTheory.Syntomic.RelativeGlobalCompleteIntersection
public import TauCeti.RingTheory.Syntomic.StandardSyntomic

/-! # Tau Ceti and Stacks syntomicity of relative dimension agree -/

public section

open CategoryTheory AlgebraicGeometry Opposite Limits

namespace HodgeAtoms.Stack

universe u

/-- Tau Ceti syntomicity of relative dimension `n` agrees with the Stacks notion:
syntomicity plus fibre local dimension `n` at every point. Both are tested on the same
finite presentations. -/
@[blueprint "def.stack_layer.users.degree_substack.syntomic_relative_dimension_bridge"]
theorem syntomic_relative_dimension_bridge {X S : Scheme.{u}} (f : X ⟶ S) (n : ℕ) :
    TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension n f ↔
      Stacks.AlgebraicGeometry.SyntomicOfRelativeDimension n f := by
  -- A presentation whose nontrivial fibres all have dimension `m` and with
  -- `Nat.card ι = m + Nat.card σ` is a relative global complete intersection.
  have presentation_isRGCi : ∀ {R T : Type u} [CommRing R] [CommRing T] [Algebra R T]
      {ι σ : Type} [Finite ι] [Finite σ] (P : Algebra.Presentation R T ι σ) {m : ℕ}
      (hcard : Nat.card ι = m + Nat.card σ)
      (hfib : ∀ (p : Ideal R) [p.IsPrime] [Nontrivial (p.Fiber T)],
        ringKrullDim (p.Fiber T) = (m : WithBot ℕ∞)),
      (Stacks.Algebra.Presentation.IsRelativeGlobalCompleteIntersection P) := by
    intro R T _ _ _ ι σ _ _ P m hcard hfib
    refine ⟨fun p _ hp => ?_⟩
    haveI := hp
    rw [hfib p, hcard]
    push_cast
    rfl
  -- The fibre dimension of an affine morphism with a relative global complete
  -- intersection presentation is `Nat.card ι - Nat.card σ` at every point.
  have affine_fiberDim : ∀ {X' S' : Scheme.{u}} [IsAffine X'] [IsAffine S'] (g : X' ⟶ S')
      [Algebra Γ(S', ⊤) Γ(X', ⊤)]
      (hAlg : algebraMap Γ(S', ⊤) Γ(X', ⊤) = g.appTop.hom)
      {ι σ : Type} [Finite ι] [Finite σ]
      (P : Algebra.Presentation Γ(S', ⊤) Γ(X', ⊤) ι σ)
      [(Stacks.Algebra.Presentation.IsRelativeGlobalCompleteIntersection P)] (z : X'),
      Stacks.topologicalKrullDimAt (g.fiber (g z)) (g.asFiber z) =
        ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) := by
    intro X' S' _ _ g _ hAlg ι σ _ _ P _ z
    let specg : Spec (.of Γ(X', ⊤)) ⟶ Spec (.of Γ(S', ⊤)) :=
      Spec.map (CommRingCat.ofHom (algebraMap Γ(S', ⊤) Γ(X', ⊤)))
    let j : Spec (.of Γ(X', ⊤)) ⟶ X' := X'.isoSpec.inv
    let i : Spec (.of Γ(S', ⊤)) ⟶ S' := S'.isoSpec.inv
    haveI : IsOpenImmersion j := inferInstance
    haveI : IsOpenImmersion i := inferInstance
    let q : Spec (.of Γ(X', ⊤)) := X'.isoSpec.hom z
    have hq : j q = z := by simp [q, j]
    have hmap : g.appTop = CommRingCat.ofHom (algebraMap Γ(S', ⊤) Γ(X', ⊤)) :=
      congrArg CommRingCat.ofHom hAlg.symm
    have hcomp : j ≫ g = specg ≫ i := by
      simpa [j, i, specg, ← hmap] using (Scheme.isoSpec_inv_naturality g).symm
    have hdim := Stacks.AlgebraicGeometry.fiberDimensionAt_eq_card_sub_card P q
    calc
      Stacks.topologicalKrullDimAt (g.fiber (g z)) (g.asFiber z) =
          Stacks.topologicalKrullDimAt (specg.fiber (specg q)) (specg.asFiber q) := by
        rw [← hq]
        exact (Stacks.AlgebraicGeometry.fiberDimensionAt_eq_of_open_square j g specg i hcomp q).symm
      _ = ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) := by
        simpa [specg] using hdim
  constructor
  · -- Forward: TauCeti chart presentations give Stacks syntomicity and fibre dimension.
    intro hTau
    have hchart := (TauCeti.AlgebraicGeometry.syntomicOfRelativeDimension_iff n f).mp hTau
    refine ⟨fun x => ?_, fun x => ?_⟩
    · obtain ⟨U, V, hx, e, hstd⟩ := hchart x
      letI : Algebra Γ(S, U.val) Γ(X, V.val) := (f.appLE U.val V.val e).hom.toAlgebra
      have hAlg := (TauCeti.isStandardSyntomicOfRelativeDimension_iff n
        (f.appLE U.val V.val e).hom).mp hstd
      obtain ⟨ι, σ, hι, hσ, P, hcard⟩ := hAlg.exists_presentation
      haveI := hι
      haveI := hσ
      have hPinst : (Stacks.Algebra.Presentation.IsRelativeGlobalCompleteIntersection P) :=
        presentation_isRGCi P hcard fun p _ _ => hAlg.ringKrullDim_fiber p
      haveI := hPinst
      haveI : Stacks.Algebra.IsRelativeGlobalCompleteIntersection Γ(S, U.val) Γ(X, V.val) := by
        refine ⟨Nat.card ι, Nat.card σ,
          P.reindex (Finite.equivFin ι).symm (Finite.equivFin σ).symm, ⟨fun p _ hp => ?_⟩⟩
        haveI := hp
        have hEq := hPinst.ringKrullDim_fiber_add_card_eq_card p hp
        simpa using hEq
      have hsynAlg : Stacks.Algebra.Syntomic Γ(S, U.val) Γ(X, V.val) :=
        Stacks.Algebra.Syntomic.of_isRelativeGlobalCompleteIntersection _ _
      exact ⟨V, hx, U, e, hsynAlg⟩
    · obtain ⟨U, V, hx, e, hstd⟩ := hchart x
      have htop := (TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso n).arrow_mk_iso_iff
        (arrowResLEAppIso f U.val V.val e)
      have h' := htop.mpr hstd
      let g := f.resLE U.val V.val e
      haveI : IsAffine U.val.toScheme := U.property
      haveI : IsAffine V.val.toScheme := V.property
      letI : Algebra Γ(U.val.toScheme, ⊤) Γ(V.val.toScheme, ⊤) := g.appTop.hom.toAlgebra
      have hAlg := (TauCeti.isStandardSyntomicOfRelativeDimension_iff n g.appTop.hom).mp h'
      obtain ⟨ι, σ, hι, hσ, P, hcard⟩ := hAlg.exists_presentation
      haveI := hι
      haveI := hσ
      haveI : (Stacks.Algebra.Presentation.IsRelativeGlobalCompleteIntersection P) :=
        presentation_isRGCi P hcard fun p _ _ => hAlg.ringKrullDim_fiber p
      have hAlgMap : algebraMap Γ(U.val.toScheme, ⊤) Γ(V.val.toScheme, ⊤) = g.appTop.hom :=
        RingHom.algebraMap_toAlgebra _
      have hdim_g := affine_fiberDim g hAlgMap P ⟨x, hx⟩
      have hsub : Nat.card ι - Nat.card σ = n := by omega
      rw [hsub] at hdim_g
      have hsq := Stacks.AlgebraicGeometry.fiberDimensionAt_eq_of_open_square V.val.ι f g U.val.ι
        (f.resLE_comp_ι e).symm ⟨x, hx⟩
      exact hsq.symm.trans hdim_g
  · -- Reverse: Stacks charts give presentations; the fibre dimension at `x` forces
    -- `Nat.card ι = n + Nat.card σ`, hence TauCeti standard syntomicity of dimension `n`.
    intro hStacks
    obtain ⟨hsyn, hdimAll⟩ := hStacks
    rw [TauCeti.AlgebraicGeometry.syntomicOfRelativeDimension_iff]
    intro x
    obtain ⟨_, ⟨V0set, hV0aff, rfl⟩, hxV0, -⟩ :=
      S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
    let V0 : S.affineOpens := ⟨V0set, hV0aff⟩
    obtain ⟨W, hxW, hWV, hstdStacks⟩ :=
      ((Stacks.AlgebraicGeometry.syntomicAt_tfae f x V0 hxV0).out 1 2).mp (hsyn x)
    let g := f.resLE V0.val W.val hWV
    haveI : IsAffine V0.val.toScheme := V0.property
    haveI : IsAffine W.val.toScheme := W.property
    letI : Algebra Γ(V0.val.toScheme, ⊤) Γ(W.val.toScheme, ⊤) := g.appTop.hom.toAlgebra
    have hRGC : Stacks.Algebra.IsRelativeGlobalCompleteIntersection Γ(V0.val.toScheme, ⊤)
        Γ(W.val.toScheme, ⊤) := hstdStacks
    haveI := hRGC
    obtain ⟨n', c', P, hP⟩ := hRGC.out
    have hPinst : (Stacks.Algebra.Presentation.IsRelativeGlobalCompleteIntersection P) := hP
    haveI := hPinst
    have hAlgMap : algebraMap Γ(V0.val.toScheme, ⊤) Γ(W.val.toScheme, ⊤) = g.appTop.hom :=
      RingHom.algebraMap_toAlgebra _
    have hdim_g := affine_fiberDim g hAlgMap P ⟨x, hxW⟩
    have hdim_g' : Stacks.topologicalKrullDimAt (g.fiber (g ⟨x, hxW⟩)) (g.asFiber ⟨x, hxW⟩) =
        ((n' - c' : ℕ) : WithBot ℕ∞) := by
      simpa using hdim_g
    have hsq := Stacks.AlgebraicGeometry.fiberDimensionAt_eq_of_open_square W.val.ι f g V0.val.ι
      (f.resLE_comp_ι hWV).symm ⟨x, hxW⟩
    have hEqCast : ((n' - c' : ℕ) : WithBot ℕ∞) = (n : WithBot ℕ∞) :=
      hdim_g'.symm.trans (hsq.trans (hdimAll x))
    have hsub : n' - c' = n := by exact_mod_cast hEqCast
    have hc_le : c' ≤ n' := by
      by_cases hn : n = 0
      · subst hn
        let specg : Spec (.of Γ(W.val.toScheme, ⊤)) ⟶ Spec (.of Γ(V0.val.toScheme, ⊤)) :=
          Spec.map (CommRingCat.ofHom (algebraMap Γ(V0.val.toScheme, ⊤) Γ(W.val.toScheme, ⊤)))
        let q : Spec (.of Γ(W.val.toScheme, ⊤)) :=
          W.val.toScheme.isoSpec.hom ⟨x, hxW⟩
        let pp : PrimeSpectrum Γ(V0.val.toScheme, ⊤) := specg q
        have hy : Nonempty (PrimeSpectrum (pp.asIdeal.Fiber Γ(W.val.toScheme, ⊤))) :=
          ⟨(Spec.fiberToSpecResidueFieldIso _ _ pp).hom.left.homeomorph (specg.asFiber q)⟩
        haveI : Nontrivial (pp.asIdeal.Fiber Γ(W.val.toScheme, ⊤)) :=
          PrimeSpectrum.nonempty_iff_nontrivial.mp hy
        have hEq := hPinst.ringKrullDim_fiber_add_card_eq_card pp.asIdeal inferInstance
        simp only [Nat.card_fin] at hEq
        exact (Stacks.WithBot.le_and_eq_tsub_of_add_natCast_eq hEq).1
      · omega
    have hcard : Nat.card (Fin n') = n + Nat.card (Fin c') := by
      simp only [Nat.card_fin]
      omega
    have hsynAlg := Stacks.Algebra.Syntomic.of_isRelativeGlobalCompleteIntersection
      Γ(V0.val.toScheme, ⊤) Γ(W.val.toScheme, ⊤)
    haveI : Module.Flat Γ(V0.val.toScheme, ⊤) Γ(W.val.toScheme, ⊤) := hsynAlg.flat
    have hAlgTau : TauCeti.Algebra.IsStandardSyntomicOfRelativeDimension n
        Γ(V0.val.toScheme, ⊤) Γ(W.val.toScheme, ⊤) :=
      P.isStandardSyntomicOfRelativeDimension hcard fun p _ _ => by
        haveI : p.IsPrime := inferInstance
        haveI : Nontrivial (p.Fiber Γ(W.val.toScheme, ⊤)) := inferInstance
        have hEq := hPinst.ringKrullDim_fiber_add_card_eq_card p inferInstance
        simp only [Nat.card_fin] at hEq
        obtain ⟨_, hd⟩ := Stacks.WithBot.le_and_eq_tsub_of_add_natCast_eq hEq
        rw [hd, hsub]
    have hRing := (TauCeti.isStandardSyntomicOfRelativeDimension_iff n g.appTop.hom).mpr hAlgTau
    have htop := (TauCeti.isStandardSyntomicOfRelativeDimension_respectsIso n).arrow_mk_iso_iff
      (arrowResLEAppIso f V0.val W.val hWV)
    exact ⟨V0, W, hxW, hWV, htop.mp hRing⟩

end HodgeAtoms.Stack
