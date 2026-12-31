module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Precoverage
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Diagonal
import TauCeti.AlgebraicGeometry.Sites.Fppf.Covering
import TauCeti.CategoryTheory.Limits.Shapes.BinaryProducts
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_equiv_rel_quotient.quotient_representable_diagonal.relative_representability.fppf_descent

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

/-- The diagonal of an fppf sheaf whose pullbacks along a flat, locally of finite presentation,
jointly surjective covering family are algebraic spaces is representable. Step of
`isAlgebraicSpace_of_fppf_pullbacks` (Stacks, Tag 04SK). -/
@[blueprint "marked_curve_family_fppf_recognition.alg_space_fppf_descent_diagonal"]
theorem representableDiagonal_of_fppfCover_algebraicSpacePullbacks {T : Scheme.{u}} {ι : Type v}
    {V : ι → Scheme.{u}} (φ : ∀ i, V i ⟶ T)
    (hflat : ∀ i, Flat (φ i)) (hlfp : ∀ i, LocallyOfFinitePresentation (φ i))
    (hsurj : ∀ t : T, ∃ i, t ∈ Set.range (φ i))
    (X : SchemePresheaf.{u}) (hX : Presheaf.IsSheaf Scheme.fppfTopology X)
    (π : X ⟶ yoneda.obj T)
    (h : ∀ i, IsAlgebraicSpace (pullback π (yoneda.map (φ i)))) :
    RepresentableDiagonal X := by
  classical
  rw [representableDiagonal_iff]
  intro S g
  obtain ⟨σ, hσ⟩ : ∃ σ : S ⟶ T, yoneda.map σ = g ≫ π :=
    ⟨yoneda.preimage (g ≫ π), yoneda.map_preimage _⟩
  apply etaleEquivRel_quotient_fppfLocalRepresentationDescends g hX
  intro T' t
  obtain ⟨τ, hτ⟩ : ∃ τ : T' ⟶ T, yoneda.map τ = t ≫ π :=
    ⟨yoneda.preimage (t ≫ π), yoneda.map_preimage _⟩
  have hcoverSieve : Sieve.ofArrows (fun i => pullback τ (φ i))
      (fun i => pullback.fst τ (φ i)) ∈ Scheme.fppfTopology T' := by
    have hmem : Presieve.ofArrows (fun i => pullback τ (φ i))
        (fun i => pullback.fst τ (φ i)) ∈ Scheme.fppfPrecoverage T' := by
      change Presieve.ofArrows (fun i => pullback τ (φ i))
          (fun i => pullback.fst τ (φ i)) ∈
        Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) T'
      rw [Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨fun t' => ?_, fun i => ⟨?_, ?_⟩⟩
      · obtain ⟨i, y, hy⟩ := hsurj (τ t')
        obtain ⟨x', hx'1, hx'2⟩ := Scheme.exists_preimage_of_isPullback
          (IsPullback.of_hasPullback τ (φ i)) t' y hy.symm
        exact ⟨i, x', hx'1⟩
      · have := hflat i
        infer_instance
      · have := hlfp i
        infer_instance
    exact Scheme.fppfPrecoverage.generate_mem_toGrothendieck hmem
  refine ⟨Sieve.ofArrows (fun i => pullback τ (φ i)) (fun i => pullback.fst τ (φ i)),
    hcoverSieve, ?_⟩
  intro T'' p'' hp''
  obtain ⟨i, lift0, hlift0⟩ := (Sieve.mem_ofArrows_iff (Y := fun i => pullback τ (φ i))
    (f := fun i => pullback.fst τ (φ i)) p'').1 hp''
  set s : T'' ⟶ V i := lift0 ≫ pullback.snd τ (φ i) with hsdef
  have hs : p'' ≫ τ = s ≫ φ i := by
    rw [hsdef, hlift0, Category.assoc, Limits.pullback.condition, ← Category.assoc]
  set tV : yoneda.obj T'' ⟶ pullback π (yoneda.map (φ i)) :=
    pullback.lift (yoneda.map p'' ≫ t) (yoneda.map s) (by
      rw [Category.assoc, ← hτ, ← Functor.map_comp, ← Functor.map_comp, hs]) with htVdef
  have htVf : tV ≫ pullback.fst π (yoneda.map (φ i)) = yoneda.map p'' ≫ t :=
    pullback.lift_fst _ _ _
  have htVs : tV ≫ pullback.snd π (yoneda.map (φ i)) = yoneda.map s :=
    pullback.lift_snd _ _ _
  set Si := pullback σ (φ i) with hSidef
  set gV : yoneda.obj Si ⟶ pullback π (yoneda.map (φ i)) :=
    pullback.lift (yoneda.map (pullback.fst σ (φ i)) ≫ g)
      (yoneda.map (pullback.snd σ (φ i))) (by
        rw [Category.assoc, ← hσ, ← Functor.map_comp, ← Functor.map_comp,
          Limits.pullback.condition]) with hgVdef
  have hgVf : gV ≫ pullback.fst π (yoneda.map (φ i)) =
      yoneda.map (pullback.fst σ (φ i)) ≫ g := pullback.lift_fst _ _ _
  have hgVs : gV ≫ pullback.snd π (yoneda.map (φ i)) =
      yoneda.map (pullback.snd σ (φ i)) := pullback.lift_snd _ _ _
  set hr := (h i).representableDiagonal.relativelyRepresentable gV with hrdef
  set Z := hr.pullback tV with hZdef
  set b : Z ⟶ T'' := hr.snd tV with hbdef
  set a' : Z ⟶ Si := hr.fst' tV with ha'def
  set a : Z ⟶ S := a' ≫ pullback.fst σ (φ i) with hadef
  have hsqA : IsPullback (yoneda.map a') (yoneda.map b) gV tV := hr.isPullback' tV
  have hsqSi := (IsPullback.of_hasPullback σ (φ i)).map yoneda
  -- The square for `g` along `p'' ≫ t` is a pullback.
  have hsqGoal : IsPullback (yoneda.map a) (yoneda.map b) g (yoneda.map p'' ≫ t) := by
    have hw : yoneda.map a ≫ g = yoneda.map b ≫ (yoneda.map p'' ≫ t) := by
      have h1 : yoneda.map a' ≫ gV = yoneda.map b ≫ tV := hsqA.w
      have h2 := congrArg (· ≫ pullback.fst π (yoneda.map (φ i))) h1
      simp only [Category.assoc, hgVf, htVf] at h2
      rw [hadef, Functor.map_comp, Category.assoc]
      exact h2
    let mapSiOf : ∀ (s : PullbackCone g (yoneda.map p'' ≫ t)), s.pt ⟶ yoneda.obj Si :=
      fun s => hsqSi.lift s.fst (s.snd ≫ tV ≫ pullback.snd π (yoneda.map (φ i))) (by
        have hscond : s.fst ≫ g = s.snd ≫ (yoneda.map p'' ≫ t) := s.condition
        have e1 : s.fst ≫ yoneda.map σ = s.snd ≫ (yoneda.map p'' ≫ t) ≫ π := by
          rw [hσ, ← Category.assoc s.fst g π, hscond, Category.assoc]
        have e2 : (s.snd ≫ tV ≫ pullback.snd π (yoneda.map (φ i))) ≫ yoneda.map (φ i) =
            s.snd ≫ (yoneda.map p'' ≫ t) ≫ π := by
          calc (s.snd ≫ tV ≫ pullback.snd π (yoneda.map (φ i))) ≫ yoneda.map (φ i)
              = s.snd ≫ (tV ≫ pullback.snd π (yoneda.map (φ i))) ≫ yoneda.map (φ i) := by
                rw [Category.assoc]
            _ = s.snd ≫ yoneda.map p'' ≫ t ≫ π := by
                rw [htVs, ← Functor.map_comp, ← hs, Functor.map_comp, hτ]
            _ = s.snd ≫ (yoneda.map p'' ≫ t) ≫ π := by
                rw [Category.assoc]
        rw [e1, e2])
    have mapSiOf_fst : ∀ (s : PullbackCone g (yoneda.map p'' ≫ t)),
        mapSiOf s ≫ yoneda.map (pullback.fst σ (φ i)) = s.fst :=
      fun s => hsqSi.lift_fst _ _ _
    have mapSiOf_snd : ∀ (s : PullbackCone g (yoneda.map p'' ≫ t)),
        mapSiOf s ≫ yoneda.map (pullback.snd σ (φ i)) =
          s.snd ≫ tV ≫ pullback.snd π (yoneda.map (φ i)) :=
      fun s => hsqSi.lift_snd _ _ _
    have hcompOf : ∀ (s : PullbackCone g (yoneda.map p'' ≫ t)),
        mapSiOf s ≫ gV = s.snd ≫ tV := by
      intro s
      have hscond : s.fst ≫ g = s.snd ≫ (yoneda.map p'' ≫ t) := s.condition
      apply pullback.hom_ext
      · calc mapSiOf s ≫ gV ≫ pullback.fst π (yoneda.map (φ i))
            = (mapSiOf s ≫ yoneda.map (pullback.fst σ (φ i))) ≫ g := by
              rw [Category.assoc, hgVf]
          _ = s.fst ≫ g := by rw [mapSiOf_fst s]
          _ = s.snd ≫ (yoneda.map p'' ≫ t) := hscond
          _ = s.snd ≫ tV ≫ pullback.fst π (yoneda.map (φ i)) := by rw [htVf]
      · simp only [Category.assoc, hgVs, htVs, mapSiOf_snd s]
    let liftOf : ∀ (s : PullbackCone g (yoneda.map p'' ≫ t)), s.pt ⟶ yoneda.obj Z :=
      fun s => hsqA.lift (mapSiOf s) s.snd (hcompOf s)
    have liftOf_fst' : ∀ (s : PullbackCone g (yoneda.map p'' ≫ t)),
        liftOf s ≫ yoneda.map a' = mapSiOf s :=
      fun s => hsqA.lift_fst _ _ _
    have liftOf_snd : ∀ (s : PullbackCone g (yoneda.map p'' ≫ t)),
        liftOf s ≫ yoneda.map b = s.snd :=
      fun s => hsqA.lift_snd _ _ _
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw liftOf ?_ ?_ ?_)
    · intro s
      rw [hadef, Functor.map_comp, ← Category.assoc, liftOf_fst' s, mapSiOf_fst s]
    · intro s
      exact liftOf_snd s
    · intro s m hm1 hm2
      apply hsqA.hom_ext
      · rw [liftOf_fst' s]
        apply hsqSi.hom_ext
        · rw [Category.assoc m (yoneda.map a') _, ← Functor.map_comp, ← hadef, hm1, mapSiOf_fst s]
        · have hwA := hsqA.w
          have h2 := congrArg (· ≫ pullback.snd π (yoneda.map (φ i))) hwA
          simp only [Category.assoc, hgVs, htVs] at h2
          rw [Category.assoc m (yoneda.map a') _, h2, ← Category.assoc m (yoneda.map b) _, hm2,
            mapSiOf_snd s, htVs]
      · rw [liftOf_snd s, hm2]
  -- The morphism `(b, a)` is a monomorphism.
  have hmono : Mono (prod.lift b a) := by
    refine ⟨fun {Y} u₁ u₂ hu => ?_⟩
    apply yoneda.map_injective
    apply hsqGoal.hom_ext
    · have h1 := congrArg (· ≫ prod.snd) hu
      simp only [Category.assoc, prod.lift_snd] at h1
      simpa [← Functor.map_comp] using congrArg yoneda.map h1
    · have h2 := congrArg (· ≫ prod.fst) hu
      simp only [Category.assoc, prod.lift_fst] at h2
      simpa [← Functor.map_comp] using congrArg yoneda.map h2
  -- Local finite type of `(b, a')`, via the diagonal of the pullback algebraic space.
  have hdiagProp : MorphismProperty.presheaf
      (@LocallyOfFiniteType ⊓ @LocallyQuasiFinite ⊓ @IsSeparated ⊓
        MorphismProperty.monomorphisms Scheme.{u}) (diag (pullback π (yoneda.map (φ i)))) :=
    (h i).diagonal_locallyQuasiFinite
  have hdiagRep : yoneda.relativelyRepresentable (diag (pullback π (yoneda.map (φ i)))) :=
    representableDiagonal_iff_diag.1 (h i).representableDiagonal
  set pair : yoneda.obj (T'' ⨯ Si) ⟶
      (pullback π (yoneda.map (φ i))) ⨯ (pullback π (yoneda.map (φ i))) :=
    (PreservesLimitPair.iso yoneda T'' Si).hom ≫
      prod.lift (prod.snd ≫ gV) (prod.fst ≫ tV) with hpairdef
  have hpair_fst : pair ≫ prod.fst = yoneda.map prod.snd ≫ gV := by
    simp [hpairdef, PreservesLimitPair.iso_hom, prodComparison_snd]
  have hpair_snd : pair ≫ prod.snd = yoneda.map prod.fst ≫ tV := by
    simp [hpairdef, PreservesLimitPair.iso_hom, prodComparison_fst]
  have hsqdiag : IsPullback (yoneda.map b ≫ tV) (yoneda.map (prod.lift b a'))
      (diag (pullback π (yoneda.map (φ i)))) pair := by
    have hw : (yoneda.map b ≫ tV) ≫ diag (pullback π (yoneda.map (φ i))) =
        yoneda.map (prod.lift b a') ≫ pair := by
      apply prod.hom_ext
      · simp only [Category.assoc, diag, prod.lift_fst, Category.comp_id, hpair_fst]
        rw [← Category.assoc (yoneda.map (prod.lift b a')) (yoneda.map prod.snd) gV,
          ← Functor.map_comp, prod.lift_snd]
        exact hsqA.w.symm
      · simp only [Category.assoc, diag, prod.lift_snd, Category.comp_id, hpair_snd]
        rw [← Category.assoc (yoneda.map (prod.lift b a')) (yoneda.map prod.fst) tV,
          ← Functor.map_comp, prod.lift_fst]
    have hc1' : ∀ (s : PullbackCone (diag (pullback π (yoneda.map (φ i)))) pair),
        s.snd ≫ yoneda.map prod.fst ≫ tV = s.fst := by
      intro s
      have h2 := congrArg (· ≫ prod.snd) s.condition
      simp only [Category.assoc, hpair_snd, diag, prod.lift_snd, Category.comp_id] at h2
      exact h2.symm
    have hc2' : ∀ (s : PullbackCone (diag (pullback π (yoneda.map (φ i)))) pair),
        s.snd ≫ yoneda.map prod.snd ≫ gV = s.fst := by
      intro s
      have h2 := congrArg (· ≫ prod.fst) s.condition
      simp only [Category.assoc, hpair_fst, diag, prod.lift_fst, Category.comp_id] at h2
      exact h2.symm
    let liftOf : ∀ (s : PullbackCone (diag (pullback π (yoneda.map (φ i)))) pair),
        s.pt ⟶ yoneda.obj Z :=
      fun s => hsqA.lift (s.snd ≫ yoneda.map prod.snd) (s.snd ≫ yoneda.map prod.fst) (by
        rw [Category.assoc, Category.assoc]
        exact (hc2' s).trans (hc1' s).symm)
    have liftOf_fst' : ∀ (s : PullbackCone (diag (pullback π (yoneda.map (φ i)))) pair),
        liftOf s ≫ yoneda.map a' = s.snd ≫ yoneda.map prod.snd :=
      fun s => hsqA.lift_fst _ _ _
    have liftOf_snd : ∀ (s : PullbackCone (diag (pullback π (yoneda.map (φ i)))) pair),
        liftOf s ≫ yoneda.map b = s.snd ≫ yoneda.map prod.fst :=
      fun s => hsqA.lift_snd _ _ _
    have liftOf_fst : ∀ (s : PullbackCone (diag (pullback π (yoneda.map (φ i)))) pair),
        liftOf s ≫ (yoneda.map b ≫ tV) = s.fst := by
      intro s
      rw [← Category.assoc (liftOf s) (yoneda.map b) tV, liftOf_snd s]
      exact hc1' s
    have liftOf_snd' : ∀ (s : PullbackCone (diag (pullback π (yoneda.map (φ i)))) pair),
        liftOf s ≫ yoneda.map (prod.lift b a') = s.snd := by
      intro s
      apply (cancel_mono (PreservesLimitPair.iso yoneda T'' Si).hom).mp
      apply prod.hom_ext
      · simp only [Category.assoc, PreservesLimitPair.iso_hom, prodComparison_fst,
          ← Functor.map_comp, prod.lift_fst, liftOf_snd s]
      · simp only [Category.assoc, PreservesLimitPair.iso_hom, prodComparison_snd,
          ← Functor.map_comp, prod.lift_snd, liftOf_fst' s]
    refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw liftOf ?_ ?_ ?_)
    · intro s
      exact liftOf_fst s
    · intro s
      exact liftOf_snd' s
    · intro s m hm1 hm2
      apply hsqA.hom_ext
      · rw [liftOf_fst' s]
        have h2 := congrArg (· ≫ yoneda.map prod.snd) hm2
        simp only [Category.assoc, ← Functor.map_comp, prod.lift_snd] at h2
        rw [h2]
      · rw [liftOf_snd s]
        have h2 := congrArg (· ≫ yoneda.map prod.fst) hm2
        simp only [Category.assoc, ← Functor.map_comp, prod.lift_fst] at h2
        rw [h2]
  have hsqD := hdiagRep.isPullback pair
  have hlft_snd : LocallyOfFiniteType (hdiagRep.snd pair) :=
    (hdiagProp.property_snd pair).1.1.1
  -- Transport along the isomorphism of representing schemes.
  set e : yoneda.obj Z ≅ yoneda.obj (hdiagRep.pullback pair) :=
    hsqdiag.isoPullback ≪≫ hsqD.isoPullback.symm with hedef
  have hψ : (Yoneda.fullyFaithful.preimageIso e).hom ≫ hdiagRep.snd pair =
      prod.lift b a' := by
    apply yoneda.map_injective
    have h1 : yoneda.map (Yoneda.fullyFaithful.preimageIso e).hom = e.hom := by
      rw [Yoneda.fullyFaithful.preimageIso_hom]
      exact Yoneda.fullyFaithful.map_preimage e.hom
    rw [Functor.map_comp, h1]
    simp [hedef, hsqdiag.isoPullback_hom_snd, hsqD.isoPullback_inv_snd]
  have hlft_m1 : LocallyOfFiniteType (prod.lift b a') := by
    rw [← hψ]
    haveI : IsIso (Yoneda.fullyFaithful.preimageIso e).hom :=
      ⟨⟨(Yoneda.fullyFaithful.preimageIso e).inv, Iso.hom_inv_id _, Iso.inv_hom_id _⟩⟩
    have := hlft_snd
    infer_instance
  have hlft_fstSi : LocallyOfFiniteType (pullback.fst σ (φ i)) := by
    have := hlfp i
    infer_instance
  have hlft_m2 : LocallyOfFiniteType (prod.map (𝟙 T'') (pullback.fst σ (φ i))) :=
    MorphismProperty.of_isPullback (IsPullback.of_prod_snd_with_id T'' _) hlft_fstSi
  have hfactor : prod.lift b a' ≫ prod.map (𝟙 T'') (pullback.fst σ (φ i)) = prod.lift b a := by
    apply prod.hom_ext
    · simp [prod.lift_fst, prod.map_fst, hadef]
    · simp [prod.lift_snd, prod.map_snd, hadef]
  have hlft : LocallyOfFiniteType (prod.lift b a) := by
    rw [← hfactor]
    have := hlft_m1
    have := hlft_m2
    infer_instance
  refine ⟨Z, a, b, ?_, ?_, ?_, hsqGoal⟩
  · have := hmono
    have := hlft
    infer_instance
  · have := hmono
    have := hlft
    infer_instance
  · exact hlft

end HodgeAtoms.Stack
