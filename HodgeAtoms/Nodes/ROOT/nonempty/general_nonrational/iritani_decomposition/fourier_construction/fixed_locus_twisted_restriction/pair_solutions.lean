module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_theory

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.pair_base.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_square_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_spectrum
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_equation.api
public section
namespace HodgeAtoms
open Opposite AlgebraicGeometry CategoryTheory Limits HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
open DerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false


/-- For a product of affine charts the cone equation in a concatenated frame and split differential is solvable exactly when both factor equations are solvable. -/
theorem bigJFixed_pair_solutions {K : Type} [Field K]
    {X Y P A B D : StackOver (Spec (CommRingCat.of K))}
    {l n t : ℤ} {r s r₀ s₀ t₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (hA : SmoothAlgebraicStackOfDimension A l) (hB : SmoothAlgebraicStackOfDimension B n)
    (hD : SmoothAlgebraicStackOfDimension D t)
    (i : StackOver.Hom X A) (j : StackOver.Hom Y B) (k : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    (F : RelativePerfectObstructionTheory j.left hY.1 hB.1)
    (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (e : (x.left ≫ i.left : P.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅ k.left ≫ u.left)
    (f : (y.left ≫ j.left : P.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ k.left ≫ v.left)
    (M : StackFiniteLocallyFreeModule X.X) (N : StackFiniteLocallyFreeModule Y.X)
      (H : BigJFixedConeTest hX hA i E r r₀ M) (I : BigJFixedConeTest hY hB j F s s₀ N)
      (J : BigJFixedConeTest hP hD k G (r+s) t₀ (stackFiniteLocallyFree_biprod
        (stackFiniteLocallyFree_pullback x.left M) (stackFiniteLocallyFree_pullback y.left N)))
    (a : BigJFixedFrame H) (b : BigJFixedFrame I) (W : RelativeConeEmbeddingChart k.left)
      (L' : EmbeddingChartMorphism (g := x.left) (i := u.left) e a.c W)
      (R' : EmbeddingChartMorphism (g := y.left) (i := v.left) f b.c W)
    (c : a.c.P ⟶ Spec (CommRingCat.of K)) (d : b.c.P ⟶ Spec (CommRingCat.of K))
    (hw : IsAffine W.P)
    (hs : IsPullback L'.h R'.h (a.c.i ≫ c) (b.c.i ≫ d))
    (ht : IsPullback L'.r R'.r c d)
    (lift :
    ∀ (z : P.X.toSchPseudofunctor.CoGrothendieck)
      (σ : (Pseudofunctor.CoGrothendieck.map x.left).obj z ⟶ a.c.point)
      (τ : (Pseudofunctor.CoGrothendieck.map y.left).obj z ⟶ b.c.point),
    ∃ θ : z ⟶ W.point, (Pseudofunctor.CoGrothendieck.map x.left).map θ ≫ L'.pointMap = σ ∧
      (Pseudofunctor.CoGrothendieck.map y.left).map θ ≫ R'.pointMap = τ) :
    let M' := stackFiniteLocallyFree_pullback x.left M
    let N' := stackFiniteLocallyFree_pullback y.left N
    (∀ (z : P.X.toSchPseudofunctor.CoGrothendieck)
        (m : (stackFiniteLocallyFree_biprod M' N').carrier.val.obj (op z)),
      (∃ d, J.δ.val.app (op z) d = m) ↔
        (∃ d, H.δ.val.app (op ((Pseudofunctor.CoGrothendieck.map x.left).obj z)) d =
          (stackFiniteLocallyFree_biprod_fst M' N').val.app (op z) m) ∧
        (∃ d, I.δ.val.app (op ((Pseudofunctor.CoGrothendieck.map y.left).obj z)) d =
          (stackFiniteLocallyFree_biprod_snd M' N').val.app (op z) m)) →
    ∀ (s' : Fin (a.n + b.n) →
        (stackFiniteLocallyFree_biprod M' N').carrier.val.obj (op W.point)), ((∀ t, (stackFiniteLocallyFree_biprod_fst M' N').val.app (op W.point) (s' t) =
          Fin.append (fun i => M.carrier.val.map L'.pointMap.op (a.s i)) (fun _ : Fin b.n => 0) t) ∧
        (∀ t, (stackFiniteLocallyFree_biprod_snd M' N').val.app (op W.point) (s' t) =
          Fin.append (fun _ : Fin a.n => 0) (fun i => N.carrier.val.map R'.pointMap.op (b.s i)) t)) →
    ∀ (z : P.X.toSchPseudofunctor.CoGrothendieck)
        (m : (stackFiniteLocallyFree_biprod M' N').carrier.val.obj (op z)),
      (∃ θ : z ⟶ W.point, ConePointEquationAt W
        (Fin.append (fun t => L'.conormalSection (a.w t)) (fun t => R'.conormalSection (b.w t))) J.δ s' θ m) ↔
            a.Solves ((Pseudofunctor.CoGrothendieck.map x.left).obj z)
              ((stackFiniteLocallyFree_biprod_fst M' N').val.app (op z) m) ∧
            b.Solves ((Pseudofunctor.CoGrothendieck.map y.left).obj z)
              ((stackFiniteLocallyFree_biprod_snd M' N').val.app (op z) m) := by
  intro M' N' hdiff s' hs' z m
  have : IsClosedImmersion a.c.i := a.c.isClosedImmersion
  have : IsClosedImmersion b.c.i := b.c.isClosedImmersion
  have : IsClosedImmersion W.i := W.isClosedImmersion
  have : IsAffine a.c.P := a.affine
  have : IsAffine b.c.P := b.affine
  have : IsAffine W.P := hw
  have htr : ∀ {U P S : Scheme.{0}} (i : U ⟶ P) [IsClosedImmersion i] (f g : S ⟶ U) (hfg : f = g)
      (ν₁ : Over.mk f ⟶ Over.mk i.normalConeToBase) (w : ↥(i.conormal.obj.val.obj (op ⊤))),
      normalConeSectionValue i (Over.mk g) (hfg ▸ ν₁) w = normalConeSectionValue i (Over.mk f) ν₁ w := by
    intro U P S i inst f g hfg ν₁ w
    subst hfg
    rfl
  constructor
  · rintro ⟨θ, hθ⟩
    rw [conePointEquationAt_iff] at hθ
    obtain ⟨ν, aJ, haJ⟩ := hθ
    have hσbaseL : a.c.pointBase ((Pseudofunctor.CoGrothendieck.map x.left).map θ ≫ L'.pointMap) =
        θ.base ≫ L'.h := by
      show ((Pseudofunctor.CoGrothendieck.map x.left).map θ ≫ L'.pointMap).base = θ.base ≫ L'.h
      rw [show ((Pseudofunctor.CoGrothendieck.map x.left).map θ ≫ L'.pointMap).base =
          ((Pseudofunctor.CoGrothendieck.map x.left).map θ).base ≫ L'.pointMap.base from rfl,
        show ((Pseudofunctor.CoGrothendieck.map x.left).map θ).base = θ.base from rfl,
        L'.pointMap_base]
    have hσbaseR : b.c.pointBase ((Pseudofunctor.CoGrothendieck.map y.left).map θ ≫ R'.pointMap) =
        θ.base ≫ R'.h := by
      show ((Pseudofunctor.CoGrothendieck.map y.left).map θ ≫ R'.pointMap).base = θ.base ≫ R'.h
      rw [show ((Pseudofunctor.CoGrothendieck.map y.left).map θ ≫ R'.pointMap).base =
          ((Pseudofunctor.CoGrothendieck.map y.left).map θ).base ≫ R'.pointMap.base from rfl,
        show ((Pseudofunctor.CoGrothendieck.map y.left).map θ).base = θ.base from rfl,
        R'.pointMap_base]
    obtain ⟨νa, hνa⟩ := bigJFixed_cone_square_projection a.c.i W.i (isAffineOpen_top _)
      (isAffineOpen_top _) L'.r L'.h L'.comm (Over.mk θ.base) ν
    obtain ⟨νb, hνb⟩ := bigJFixed_cone_square_projection b.c.i W.i (isAffineOpen_top _)
      (isAffineOpen_top _) R'.r R'.h R'.comm (Over.mk θ.base) ν
    set νa0 : Over.mk (θ.base ≫ L'.h) ⟶ Over.mk a.c.i.normalConeToBase :=
      (νa : Over.mk (θ.base ≫ L'.h) ⟶ Over.mk a.c.i.normalConeToBase) with hνa0
    set νb0 : Over.mk (θ.base ≫ R'.h) ⟶ Over.mk b.c.i.normalConeToBase :=
      (νb : Over.mk (θ.base ≫ R'.h) ⟶ Over.mk b.c.i.normalConeToBase) with hνb0
    have hevalL : ∀ i : Fin a.n,
        normalConeSectionValue a.c.i
          (Over.mk (a.c.pointBase ((Pseudofunctor.CoGrothendieck.map x.left).map θ ≫ L'.pointMap)))
          (hσbaseL.symm ▸ νa0) (a.w i) =
        normalConeSectionValue W.i (Over.mk (W.pointBase θ)) ν (L'.conormalSection (a.w i)) := by
      intro i
      rw [htr a.c.i _ _ hσbaseL.symm νa0 (a.w i), L'.conormalSection_def]
      exact hνa (a.w i)
    have hevalR : ∀ j : Fin b.n,
        normalConeSectionValue b.c.i
          (Over.mk (b.c.pointBase ((Pseudofunctor.CoGrothendieck.map y.left).map θ ≫ R'.pointMap)))
          (hσbaseR.symm ▸ νb0) (b.w j) =
        normalConeSectionValue W.i (Over.mk (W.pointBase θ)) ν (R'.conormalSection (b.w j)) := by
      intro j
      rw [htr b.c.i _ _ hσbaseR.symm νb0 (b.w j), R'.conormalSection_def]
      exact hνb (b.w j)
    have hpullL : ∀ y : M.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map x.left).obj W.point)),
        M'.carrier.val.map θ.op y =
          M.carrier.val.map ((Pseudofunctor.CoGrothendieck.map x.left).map θ).op y := fun y => rfl
    have hpullR : ∀ t : N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map y.left).obj W.point)),
        N'.carrier.val.map θ.op t =
          N.carrier.val.map ((Pseudofunctor.CoGrothendieck.map y.left).map θ).op t := fun t => rfl
    have htermL1 : ∀ i : Fin a.n,
        (stackFiniteLocallyFree_biprod_fst M' N').val.app (op z)
          ((stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback x.left M)
            (stackFiniteLocallyFree_pullback y.left N)).carrier.val.map θ.op (s' (Fin.castAdd b.n i))) =
        M.carrier.val.map
          (((Pseudofunctor.CoGrothendieck.map x.left).map θ ≫ L'.pointMap).op) (a.s i) := by
      intro i
      have h := PresheafOfModules.naturality_apply (stackFiniteLocallyFree_biprod_fst M' N').val θ.op
        (s' (Fin.castAdd b.n i))
      rw [hs'.1 (Fin.castAdd b.n i), Fin.append_left, hpullL,
        ← PresheafOfModules.map_comp_apply] at h
      exact h
    have htermL0 : ∀ j : Fin b.n,
        (stackFiniteLocallyFree_biprod_fst M' N').val.app (op z)
          ((stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback x.left M)
            (stackFiniteLocallyFree_pullback y.left N)).carrier.val.map θ.op (s' (Fin.natAdd a.n j))) = 0 := by
      intro j
      have h := PresheafOfModules.naturality_apply (stackFiniteLocallyFree_biprod_fst M' N').val θ.op
        (s' (Fin.natAdd a.n j))
      rw [hs'.1 (Fin.natAdd a.n j), Fin.append_right, map_zero] at h
      exact h
    have htermR0 : ∀ i : Fin a.n,
        (stackFiniteLocallyFree_biprod_snd M' N').val.app (op z)
          ((stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback x.left M)
            (stackFiniteLocallyFree_pullback y.left N)).carrier.val.map θ.op (s' (Fin.castAdd b.n i))) = 0 := by
      intro i
      have h := PresheafOfModules.naturality_apply (stackFiniteLocallyFree_biprod_snd M' N').val θ.op
        (s' (Fin.castAdd b.n i))
      rw [hs'.2 (Fin.castAdd b.n i), Fin.append_left, map_zero] at h
      exact h
    have htermR1 : ∀ j : Fin b.n,
        (stackFiniteLocallyFree_biprod_snd M' N').val.app (op z)
          ((stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback x.left M)
            (stackFiniteLocallyFree_pullback y.left N)).carrier.val.map θ.op (s' (Fin.natAdd a.n j))) =
        N.carrier.val.map
          (((Pseudofunctor.CoGrothendieck.map y.left).map θ ≫ R'.pointMap).op) (b.s j) := by
      intro j
      have h := PresheafOfModules.naturality_apply (stackFiniteLocallyFree_biprod_snd M' N').val θ.op
        (s' (Fin.natAdd a.n j))
      rw [hs'.2 (Fin.natAdd a.n j), Fin.append_right, hpullR,
        ← PresheafOfModules.map_comp_apply] at h
      exact h
    obtain ⟨⟨dH, hdH⟩, ⟨dI, hdI⟩⟩ := (hdiff z (J.δ.val.app (op z) aJ)).mp ⟨aJ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [BigJFixedFrame.Solves_iff]
      refine ⟨(Pseudofunctor.CoGrothendieck.map x.left).map θ ≫ L'.pointMap, ?_⟩
      rw [conePointEquationAt_iff]
      refine ⟨hσbaseL.symm ▸ νa0, dH, ?_⟩
      refine Eq.trans hdH (Eq.trans
        (congrArg ((stackFiniteLocallyFree_biprod_fst M' N').val.app (op z)) haJ) ?_)
      simp only [map_sub, map_neg, map_add, map_sum, map_smul, Fin.sum_univ_add, Fin.append_left,
        Fin.append_right, htermL1, htermL0, ← hevalL, smul_zero, Finset.sum_const_zero, add_zero,
        zero_add] <;> exact rfl
    · rw [BigJFixedFrame.Solves_iff]
      refine ⟨(Pseudofunctor.CoGrothendieck.map y.left).map θ ≫ R'.pointMap, ?_⟩
      rw [conePointEquationAt_iff]
      refine ⟨hσbaseR.symm ▸ νb0, dI, ?_⟩
      refine Eq.trans hdI (Eq.trans
        (congrArg ((stackFiniteLocallyFree_biprod_snd M' N').val.app (op z)) haJ) ?_)
      simp only [map_sub, map_neg, map_add, map_sum, map_smul, Fin.sum_univ_add, Fin.append_left,
        Fin.append_right, htermR0, htermR1, ← hevalR, smul_zero, Finset.sum_const_zero, add_zero,
        zero_add] <;> exact rfl
  · rintro ⟨ha, hb⟩
    rw [BigJFixedFrame.Solves_iff] at ha hb
    obtain ⟨σ, hσ'⟩ := ha
    obtain ⟨τ, hτ'⟩ := hb
    rw [conePointEquationAt_iff] at hσ' hτ'
    obtain ⟨νa, dH, hH⟩ := hσ'
    obtain ⟨νb, dI, hI⟩ := hτ'
    obtain ⟨θ, hσ, hτ⟩ := lift z σ τ
    subst hσ
    subst hτ
    have hσbaseL : a.c.pointBase ((Pseudofunctor.CoGrothendieck.map x.left).map θ ≫ L'.pointMap) =
        θ.base ≫ L'.h := by
      show ((Pseudofunctor.CoGrothendieck.map x.left).map θ ≫ L'.pointMap).base = θ.base ≫ L'.h
      rw [show ((Pseudofunctor.CoGrothendieck.map x.left).map θ ≫ L'.pointMap).base =
          ((Pseudofunctor.CoGrothendieck.map x.left).map θ).base ≫ L'.pointMap.base from rfl,
        show ((Pseudofunctor.CoGrothendieck.map x.left).map θ).base = θ.base from rfl,
        L'.pointMap_base]
    have hσbaseR : b.c.pointBase ((Pseudofunctor.CoGrothendieck.map y.left).map θ ≫ R'.pointMap) =
        θ.base ≫ R'.h := by
      show ((Pseudofunctor.CoGrothendieck.map y.left).map θ ≫ R'.pointMap).base = θ.base ≫ R'.h
      rw [show ((Pseudofunctor.CoGrothendieck.map y.left).map θ ≫ R'.pointMap).base =
          ((Pseudofunctor.CoGrothendieck.map y.left).map θ).base ≫ R'.pointMap.base from rfl,
        show ((Pseudofunctor.CoGrothendieck.map y.left).map θ).base = θ.base from rfl,
        R'.pointMap_base]
    set νa0 : Over.mk (θ.base ≫ L'.h) ⟶ Over.mk a.c.i.normalConeToBase :=
      (hσbaseL ▸ νa : Over.mk (θ.base ≫ L'.h) ⟶ Over.mk a.c.i.normalConeToBase) with hνa0
    set νb0 : Over.mk (θ.base ≫ R'.h) ⟶ Over.mk b.c.i.normalConeToBase :=
      (hσbaseR ▸ νb : Over.mk (θ.base ≫ R'.h) ⟶ Over.mk b.c.i.normalConeToBase) with hνb0
    obtain ⟨ν, hνL, hνR⟩ := bigJFixed_cone_spectrum
      (MulEquiv.isField (Field.toIsField K)
        ((Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.toMulEquiv))
      a.c.i b.c.i W.i (isAffineOpen_top _) (isAffineOpen_top _) (isAffineOpen_top _)
      L'.r R'.r c d L'.h R'.h L'.comm R'.comm ht hs (Over.mk θ.base) νa0 νb0
    have hevalL : ∀ i : Fin a.n,
        normalConeSectionValue a.c.i
          (Over.mk (a.c.pointBase ((Pseudofunctor.CoGrothendieck.map x.left).map θ ≫ L'.pointMap)))
          νa (a.w i) =
        normalConeSectionValue W.i (Over.mk (W.pointBase θ)) ν (L'.conormalSection (a.w i)) := by
      intro i
      rw [← htr a.c.i _ _ hσbaseL νa (a.w i), L'.conormalSection_def]
      exact hνL (a.w i)
    have hevalR : ∀ j : Fin b.n,
        normalConeSectionValue b.c.i
          (Over.mk (b.c.pointBase ((Pseudofunctor.CoGrothendieck.map y.left).map θ ≫ R'.pointMap)))
          νb (b.w j) =
        normalConeSectionValue W.i (Over.mk (W.pointBase θ)) ν (R'.conormalSection (b.w j)) := by
      intro j
      rw [← htr b.c.i _ _ hσbaseR νb (b.w j), R'.conormalSection_def]
      exact hνR (b.w j)
    have hpullL : ∀ y : M.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map x.left).obj W.point)),
        M'.carrier.val.map θ.op y =
          M.carrier.val.map ((Pseudofunctor.CoGrothendieck.map x.left).map θ).op y := fun y => rfl
    have hpullR : ∀ t : N.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map y.left).obj W.point)),
        N'.carrier.val.map θ.op t =
          N.carrier.val.map ((Pseudofunctor.CoGrothendieck.map y.left).map θ).op t := fun t => rfl
    have htermL1 : ∀ i : Fin a.n,
        (stackFiniteLocallyFree_biprod_fst M' N').val.app (op z)
          ((stackFiniteLocallyFree_biprod M' N').carrier.val.map θ.op (s' (Fin.castAdd b.n i))) =
        M.carrier.val.map
          (((Pseudofunctor.CoGrothendieck.map x.left).map θ ≫ L'.pointMap).op) (a.s i) := by
      intro i
      rw [PresheafOfModules.naturality_apply, hs'.1 (Fin.castAdd b.n i), Fin.append_left, hpullL,
        ← PresheafOfModules.map_comp_apply, CategoryTheory.op_comp]
    have htermL0 : ∀ j : Fin b.n,
        (stackFiniteLocallyFree_biprod_fst M' N').val.app (op z)
          ((stackFiniteLocallyFree_biprod M' N').carrier.val.map θ.op (s' (Fin.natAdd a.n j))) = 0 := by
      intro j
      rw [PresheafOfModules.naturality_apply, hs'.1 (Fin.natAdd a.n j), Fin.append_right, map_zero]
    have htermR0 : ∀ i : Fin a.n,
        (stackFiniteLocallyFree_biprod_snd M' N').val.app (op z)
          ((stackFiniteLocallyFree_biprod M' N').carrier.val.map θ.op (s' (Fin.castAdd b.n i))) = 0 := by
      intro i
      rw [PresheafOfModules.naturality_apply, hs'.2 (Fin.castAdd b.n i), Fin.append_left, map_zero]
    have htermR1 : ∀ j : Fin b.n,
        (stackFiniteLocallyFree_biprod_snd M' N').val.app (op z)
          ((stackFiniteLocallyFree_biprod M' N').carrier.val.map θ.op (s' (Fin.natAdd a.n j))) =
        N.carrier.val.map
          (((Pseudofunctor.CoGrothendieck.map y.left).map θ ≫ R'.pointMap).op) (b.s j) := by
      intro j
      rw [PresheafOfModules.naturality_apply, hs'.2 (Fin.natAdd a.n j), Fin.append_right, hpullR,
        ← PresheafOfModules.map_comp_apply, CategoryTheory.op_comp]
    obtain ⟨aJ, haJ⟩ := (hdiff z (-(∑ k : Fin (a.n + b.n),
      (show (TauCeti.SheafOfModules.ringCatSheaf
          (StackBigFlatSite.structureSheaf P.X.toSchPseudofunctor P.X.isGroupoid)).obj.obj (op z)
        from normalConeSectionValue W.i (Over.mk (W.pointBase θ)) ν
          (Fin.append (fun t => L'.conormalSection (a.w t)) (fun t => R'.conormalSection (b.w t)) k)) •
      (show (stackFiniteLocallyFree_biprod M' N').carrier.val.obj (op z)
        from (stackFiniteLocallyFree_biprod M' N').carrier.val.map θ.op (s' k))) - m)).mpr
      ⟨⟨dH, by refine Eq.trans hH ?_; simp only [map_sub, map_neg, map_add, map_sum, map_smul, Fin.sum_univ_add,
          Fin.append_left, Fin.append_right, htermL1, htermL0, ← hevalL, smul_zero,
          Finset.sum_const_zero, add_zero, zero_add] <;> exact rfl⟩,
       ⟨dI, by refine Eq.trans hI ?_; simp only [map_sub, map_neg, map_add, map_sum, map_smul, Fin.sum_univ_add,
          Fin.append_left, Fin.append_right, htermR0, htermR1, ← hevalR, smul_zero,
          Finset.sum_const_zero, add_zero, zero_add] <;> exact rfl⟩⟩
    refine ⟨θ, ?_⟩
    rw [conePointEquationAt_iff]
    exact ⟨ν, aJ, haJ⟩

end HodgeAtoms
