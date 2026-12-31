module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import TauCeti.Algebra.MonoidAlgebra.Localization
import TauCeti.Analysis.Complex.Circle.Basic

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

/-- A point of the complex points of a scheme with split rank-one torus action that
is not fixed by all units is moved by some unit of norm one: the algebraic stabilizer
is Zariski closed in the torus, so the unit circle, being Zariski dense, cannot lie
in it without the point being fixed. -/
theorem exists_unit_norm_smul_ne_of_not_fixed_point
    (Y : Over (Spec (CommRingCat.of ℂ))) [Smooth Y.hom] [IsProper Y.hom]
    (a : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y) :
    letI := a
    letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
        (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
      CategoryTheory.Hom.mulAction _
    letI : MulAction ℂˣ (ComplexPoint Y) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    ∀ y : ComplexPoint Y, y ∉ MulAction.fixedPoints ℂˣ (ComplexPoint Y) →
      ∃ s : ℂˣ, ‖(s : ℂ)‖ = 1 ∧ s • y ≠ y := by
  classical
  intro y hy
  letI := a
  letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
      (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y) :=
    CategoryTheory.Hom.mulAction _
  letI : MulAction ℂˣ (ComplexPoint Y) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  by_contra hcon0
  push Not at hcon0
  set G : Over (Spec (CommRingCat.of ℂ)) :=
    (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X with hGdef
  set α : G ⟶ Y := TauCeti.orbitMap G y with hαdef
  set β : G ⟶ Y := SemiCartesianMonoidalCategory.toUnit G ≫ y with hβdef
  have hβpt : ∀ t : ℂˣ, (ClosedPointAction.pointsEquiv.symm t) ≫ β = y := by
    intro t
    have h1 : (ClosedPointAction.pointsEquiv.symm t) ≫ β =
        ((ClosedPointAction.pointsEquiv.symm t) ≫
          SemiCartesianMonoidalCategory.toUnit G) ≫ y := by
      rw [hβdef, Category.assoc]
    have h2 : (ClosedPointAction.pointsEquiv.symm t) ≫
        SemiCartesianMonoidalCategory.toUnit G =
        SemiCartesianMonoidalCategory.toUnit (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) :=
      SemiCartesianMonoidalCategory.toUnit_unique _ _
    have h3 : SemiCartesianMonoidalCategory.toUnit
        (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ≫ y = y := by
      rw [SemiCartesianMonoidalCategory.toUnit_unit, Category.id_comp]
    rw [h1, h2, h3]
  have hαpt : ∀ t : ℂˣ, (ClosedPointAction.pointsEquiv.symm t) ≫ α =
      ClosedPointAction.pointsEquiv.symm t • y := by
    intro t
    rw [hαdef, TauCeti.comp_orbitMap, SemiCartesianMonoidalCategory.toUnit_unit,
      Category.id_comp]
  have hfix : ∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 →
      ClosedPointAction.pointsEquiv.symm t • y = y := fun t ht => hcon0 t ht
  have hterm : ∀ f : G ⟶ Y, f ≫ SemiCartesianMonoidalCategory.toUnit Y =
      SemiCartesianMonoidalCategory.toUnit G :=
    fun f => SemiCartesianMonoidalCategory.toUnit_unique _ _
  set pairL : G.left ⟶ Limits.pullback Y.hom Y.hom :=
    Limits.pullback.lift α.left β.left (α.w.trans β.w.symm) with hpairLdef
  set E : Scheme := Limits.pullback pairL (Limits.pullback.diagonal Y.hom) with hEdef
  set π : E ⟶ G.left := Limits.pullback.fst _ _ with hπdef
  set σ : E ⟶ Y.left := Limits.pullback.snd _ _ with hσdef
  have hπα : π ≫ α.left = σ := by
    have h : π ≫ pairL = σ ≫ Limits.pullback.diagonal Y.hom :=
      Limits.pullback.condition
    calc π ≫ α.left = π ≫ (pairL ≫ Limits.pullback.fst _ _) := by
          rw [hpairLdef, Limits.pullback.lift_fst]
      _ = (π ≫ pairL) ≫ Limits.pullback.fst _ _ := (Category.assoc _ _ _).symm
      _ = (σ ≫ Limits.pullback.diagonal Y.hom) ≫ Limits.pullback.fst _ _ := by rw [h]
      _ = σ := by
        rw [Category.assoc, Limits.pullback.diagonal_fst, Category.comp_id]
  have hπβ : π ≫ β.left = σ := by
    have h : π ≫ pairL = σ ≫ Limits.pullback.diagonal Y.hom :=
      Limits.pullback.condition
    calc π ≫ β.left = π ≫ (pairL ≫ Limits.pullback.snd _ _) := by
          rw [hpairLdef, Limits.pullback.lift_snd]
      _ = (π ≫ pairL) ≫ Limits.pullback.snd _ _ := (Category.assoc _ _ _).symm
      _ = (σ ≫ Limits.pullback.diagonal Y.hom) ≫ Limits.pullback.snd _ _ := by rw [h]
      _ = σ := by
        rw [Category.assoc, Limits.pullback.diagonal_snd, Category.comp_id]
  have hπleftclosed : IsClosedImmersion π := inferInstance
  set A := MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ)) with hAdef
  set e : G ≅ (Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ)) :=
    (Grp.forget _).mapIso (eqToIso (TauCeti.DiagonalizableGroup.groupScheme_def ℂ
      (TauCeti.SplitTorus.characterGroup (Fin 1)))) ≪≫
    (Grp.forget _).mapIso (eqToIso (TauCeti.hopfSpec_obj_eq_asOver ℂ
      (TauCeti.DiagonalizableGroup.coordinateRing ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1))).obj)) with hedef
  set π' : E ⟶ ((Spec (CommRingCat.of A)).asOver (Spec (CommRingCat.of ℂ))).left :=
    π ≫ e.hom.left with hπ'def
  have hπ'closed : IsClosedImmersion π' := by
    haveI := hπleftclosed
    haveI : IsIso e.hom.left := inferInstance
    rw [hπ'def]
    exact AlgebraicGeometry.IsClosedImmersion.comp π e.hom.left
  set C' : Set (PrimeSpectrum A) := Set.range ⇑π' with hC'def
  have hC'closed : IsClosed C' :=
    (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding π').isClosedMap.isClosed_range
  set ev : ℂˣ → (A →ₐ[ℂ] ℂ) := fun s =>
    (ClosedPointAction.firstStage (ClosedPointAction.pointsEquiv.symm s)).ofConv with hevdef
  have hfirst : ∀ s : ℂˣ, ClosedPointAction.firstStage (ClosedPointAction.pointsEquiv.symm s) =
      TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv
        (TauCeti.SplitTorus.characterGroup (Fin 1))
        (ClosedPointAction.baseIso.hom ≫ ClosedPointAction.pointsEquiv.symm s) :=
    fun s => rfl
  have hehom : e.hom.left =
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1))) := by
    rw [hedef]
    simp only [Iso.trans_hom, Over.comp_left, Functor.mapIso_hom]
    show ((Grp.forget _).map (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_def ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1))))).left ≫
      ((Grp.forget _).map (eqToHom (TauCeti.hopfSpec_obj_eq_asOver ℂ
        (TauCeti.DiagonalizableGroup.coordinateRing ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))).obj))).left = _
    simp only [Grp.forget_map, TauCeti.DiagonalizableGroup.eqToHom_hom_hom_left,
      ← eqToHom_trans]
    congr 1
  have hpt : ∀ s : ℂˣ, ((ClosedPointAction.pointsEquiv.symm s :
        (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ⟶ G) ≫ e.hom).left =
      Spec.map (CommRingCat.ofHom (ev s).toRingHom) := by
    intro s
    have h2 := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
      (R := ℂ) (A := ℂ) (TauCeti.SplitTorus.characterGroup (Fin 1))
      (ClosedPointAction.baseIso.hom ≫ ClosedPointAction.pointsEquiv.symm s)
    rw [← hfirst s] at h2
    have h3 : (AlgebraicGeometry.Spec.mapMulEquiv
        (ClosedPointAction.firstStage (ClosedPointAction.pointsEquiv.symm s))).left =
        Spec.map (CommRingCat.ofHom (ev s).toRingHom) := rfl
    have h2' : (ClosedPointAction.pointsEquiv.symm s).left ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))) =
        Spec.map (CommRingCat.ofHom (ev s).toRingHom) := by
      rw [← h3]
      exact h2
    rw [← hehom] at h2'
    exact h2'
  have hpt0 : (IsLocalRing.closedPoint ℂ : PrimeSpectrum ℂ).asIdeal = ⊥ := by
    show IsLocalRing.maximalIdeal ℂ = ⊥
    rcases IsSimpleOrder.eq_bot_or_eq_top (IsLocalRing.maximalIdeal ℂ) with h | h
    · exact h
    · haveI : (IsLocalRing.maximalIdeal ℂ).IsMaximal := inferInstance
      exact absurd h (Ideal.IsMaximal.ne_top inferInstance)
  have hmem : ∀ s : ℂˣ, ‖(s : ℂ)‖ = 1 →
      PrimeSpectrum.comap (ev s).toRingHom (IsLocalRing.closedPoint ℂ) ∈ C' := by
    intro s hs
    have hαβ : (ClosedPointAction.pointsEquiv.symm s) ≫ α =
        (ClosedPointAction.pointsEquiv.symm s) ≫ β := by
      rw [hαpt s, hβpt s]
      exact hfix s hs
    have hprod : (ClosedPointAction.pointsEquiv.symm s).left ≫ pairL =
        y.left ≫ Limits.pullback.diagonal Y.hom := by
      apply Limits.pullback.hom_ext
      · rw [hpairLdef, Category.assoc, Limits.pullback.lift_fst, Category.assoc,
          Limits.pullback.diagonal_fst, Category.comp_id]
        have h1 := congrArg Over.Hom.left hαβ
        rw [Over.comp_left, Over.comp_left] at h1
        have h2 := congrArg Over.Hom.left (hβpt s)
        rw [Over.comp_left] at h2
        rw [h1]
        exact h2
      · rw [hpairLdef, Category.assoc, Limits.pullback.lift_snd, Category.assoc,
          Limits.pullback.diagonal_snd, Category.comp_id]
        have h2 := congrArg Over.Hom.left (hβpt s)
        rw [Over.comp_left] at h2
        exact h2
    set l : Spec (CommRingCat.of ℂ) ⟶ E :=
      Limits.pullback.lift (ClosedPointAction.pointsEquiv.symm s).left y.left hprod with hldef
    have hlπ : l ≫ π = (ClosedPointAction.pointsEquiv.symm s).left :=
      Limits.pullback.lift_fst _ _ _
    have hlπ' : l ≫ π' =
        ((ClosedPointAction.pointsEquiv.symm s :
          (𝟙_ (Over (Spec (CommRingCat.of ℂ)))) ⟶ G) ≫ e.hom).left := by
      rw [hπ'def, ← Category.assoc, hlπ, Over.comp_left]
    refine ⟨l (IsLocalRing.closedPoint ℂ), ?_⟩
    show ((l ≫ π') (IsLocalRing.closedPoint ℂ)) =
      PrimeSpectrum.comap (ev s).toRingHom (IsLocalRing.closedPoint ℂ)
    rw [hlπ', hpt s]
    rfl
  by_cases hCuniv : C' = Set.univ
  · have hGleft : G.left = Spec (CommRingCat.of A) :=
      congrArg Over.left
        ((congrArg CategoryTheory.Grp.X
          (TauCeti.DiagonalizableGroup.groupScheme_def ℂ
            (TauCeti.SplitTorus.characterGroup (Fin 1)))).trans
          (congrArg CategoryTheory.Grp.X (TauCeti.hopfSpec_obj_eq_asOver ℂ
            (TauCeti.DiagonalizableGroup.coordinateRing ℂ
              (TauCeti.SplitTorus.characterGroup (Fin 1))).obj)))
    haveI : IsReduced G.left := by
      rw [hGleft]
      infer_instance
    haveI : LocallyOfFiniteType (α.left ≫ Y.hom) := by
      rw [α.w]
      exact TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme ℂ _
    have hαβleft : α.left = β.left := by
      apply ext_of_apply_eq Y.hom (S := Set.univ) isOpen_univ.isLocallyClosed dense_univ _ _
      · intro x _ hxclosed
        have hmemx : e.hom.left x ∈ C' := by
          rw [hCuniv]
          exact Set.mem_univ _
        obtain ⟨w, hw⟩ := hmemx
        have hinj : Function.Injective ⇑e.hom.left := by
          apply Function.HasLeftInverse.injective
          refine ⟨⇑e.inv.left, fun x => ?_⟩
          have h := congrArg Over.Hom.left (Iso.hom_inv_id e)
          exact congrArg (fun f : G.left ⟶ G.left => f x) h
        have hπw : π w = x := by
          apply hinj
          show π' w = e.hom.left x
          exact hw
        calc α.left x = α.left (π w) := by rw [hπw]
          _ = σ w := congrArg (fun f : E ⟶ Y.left => f w) hπα
          _ = β.left (π w) := (congrArg (fun f : E ⟶ Y.left => f w) hπβ).symm
          _ = β.left x := by rw [hπw]
      · rw [α.w, β.w]
    have hαβ : α = β := Over.OverMorphism.ext hαβleft
    have hfixall : ∀ t : ℂˣ, t • y = y := by
      intro t
      have h1 : (ClosedPointAction.pointsEquiv.symm t) ≫ α =
          (ClosedPointAction.pointsEquiv.symm t) ≫ β := by rw [hαβ]
      rw [hαpt t, hβpt t] at h1
      exact h1
    exact hy (MulAction.mem_fixedPoints.mpr hfixall)
  · have hvan : PrimeSpectrum.vanishingIdeal C' ≠ ⊥ := by
      intro hv
      apply hCuniv
      have h1 : PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal C' : Set A) = C' := by
        rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, hC'closed.closure_eq]
      rw [hv] at h1
      rw [← h1]
      apply Set.eq_univ_of_forall
      intro x
      rw [PrimeSpectrum.mem_zeroLocus]
      intro a ha
      rw [SetLike.mem_coe, Ideal.mem_bot] at ha
      rw [ha]
      exact Ideal.zero_mem _
    obtain ⟨p, hpC, hp0⟩ : ∃ p ∈ PrimeSpectrum.vanishingIdeal C', p ≠ 0 := by
      by_contra h
      push Not at h
      apply hvan
      apply le_antisymm
      · intro x hx
        rw [h x hx]
        exact Ideal.zero_mem _
      · exact bot_le
    set B := AddMonoidAlgebra ℂ ℤ with hBdef
    set eA := ClosedPointAction.coordinateEquiv (R := ℂ) with heAdef
    set q : B := eA p with hqdef
    have hq0 : q ≠ 0 := by
      intro h
      apply hp0
      have h2 := congrArg eA.symm h
      simpa [hqdef] using h2
    set nf : ℕ →+ ℤ := ⟨⟨(fun n : ℕ => (n : ℤ)), Nat.cast_zero⟩,
      fun a b => Nat.cast_add a b⟩ with hιfdef
    set iotaMap : Polynomial ℂ →+* B := AddMonoidAlgebra.mapDomainRingHom ℂ nf with hιdef
    have hιX : ∀ n : ℕ, iotaMap (Polynomial.X ^ n) =
        AddMonoidAlgebra.single (n : ℤ) (1 : ℂ) := by
      intro n
      rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_pow, hιdef,
        AddMonoidAlgebra.mapDomainRingHom_apply,
        show (Polynomial.monomial (1 * n) (1 ^ n) : Polynomial ℂ) =
          AddMonoidAlgebra.single (1 * n) (1 ^ n) from rfl,
        AddMonoidAlgebra.mapDomain_single]
      simp [hιfdef]
    have hclear : ∀ b : B, ∃ (N : ℕ) (P : Polynomial ℂ),
        AddMonoidAlgebra.single (N : ℤ) (1 : ℂ) * b = iotaMap P := by
      intro b
      induction b using AddMonoidAlgebra.induction_linear with
      | zero => exact ⟨0, 0, by simp⟩
      | add b₁ b₂ ih₁ ih₂ =>
        obtain ⟨N₁, P₁, h₁⟩ := ih₁
        obtain ⟨N₂, P₂, h₂⟩ := ih₂
        refine ⟨N₁ + N₂, Polynomial.X ^ N₂ * P₁ + Polynomial.X ^ N₁ * P₂, ?_⟩
        have hss : AddMonoidAlgebra.single (((N₁ + N₂ : ℕ)) : ℤ) (1 : ℂ) =
            AddMonoidAlgebra.single (N₂ : ℤ) 1 * AddMonoidAlgebra.single (N₁ : ℤ) 1 := by
          rw [AddMonoidAlgebra.single_mul_single]
          congr 2
          · push_cast
            ring
          · simp
        calc AddMonoidAlgebra.single (((N₁ + N₂ : ℕ)) : ℤ) (1 : ℂ) * (b₁ + b₂)
            = AddMonoidAlgebra.single (N₂ : ℤ) 1 * (AddMonoidAlgebra.single (N₁ : ℤ) 1 * b₁) +
              AddMonoidAlgebra.single (N₁ : ℤ) 1 * (AddMonoidAlgebra.single (N₂ : ℤ) 1 * b₂) := by
              rw [hss]
              ring
          _ = iotaMap (Polynomial.X ^ N₂ * P₁ + Polynomial.X ^ N₁ * P₂) := by
              rw [map_add, map_mul, map_mul, hιX, hιX, ← h₁, ← h₂]
      | single k c =>
        refine ⟨k.natAbs, AddMonoidAlgebra.single (((k.natAbs : ℤ) + k).toNat) c, ?_⟩
        have hnn : (0 : ℤ) ≤ (k.natAbs : ℤ) + k := by omega
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        show AddMonoidAlgebra.single ((k.natAbs : ℤ) + k) c =
          AddMonoidAlgebra.mapDomain nf
            (AddMonoidAlgebra.single (((k.natAbs : ℤ) + k).toNat) c)
        rw [AddMonoidAlgebra.mapDomain_single]
        congr 2
        show (k.natAbs : ℤ) + k = (((k.natAbs : ℤ) + k).toNat : ℤ)
        rw [Int.toNat_of_nonneg hnn]
    obtain ⟨N, P, hPclear⟩ := hclear q
    have hPne : P ≠ 0 := by
      intro hP0
      apply hq0
      have h1 : AddMonoidAlgebra.single (-(N : ℤ)) (1 : ℂ) *
          (AddMonoidAlgebra.single (N : ℤ) (1 : ℂ) * q) = q := by
        rw [← mul_assoc, AddMonoidAlgebra.single_mul_single]
        simp [← AddMonoidAlgebra.one_def]
      rw [hPclear, hP0, map_zero, mul_zero] at h1
      exact h1.symm
    have hpev : ∀ s : ℂˣ, ‖(s : ℂ)‖ = 1 → ev s p = 0 := by
      intro s hs
      have hmem_p : p ∈ (PrimeSpectrum.comap (ev s).toRingHom
          (IsLocalRing.closedPoint ℂ)).asIdeal :=
        (PrimeSpectrum.mem_vanishingIdeal C' p).mp hpC _ (hmem s hs)
      rw [PrimeSpectrum.comap_asIdeal, hpt0, Ideal.mem_comap, Ideal.mem_bot] at hmem_p
      exact hmem_p
    have hevm : ∀ u : ℂˣ, ev u (MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (1 : ℤ))) (1 : ℂ)) = (u : ℂ) := by
      intro u
      have h := ClosedPointAction.monomial_pullback u (Finsupp.single (0 : Fin 1) (1 : ℤ))
      simpa [hevdef] using h
    have hsymm1 : eA.symm (AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ)) =
        MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (1 : ℤ)))
          (1 : ℂ) := by
      rw [AlgEquiv.symm_apply_eq]
      simp [heAdef, ClosedPointAction.coordinate_monomial]
    have hroot : ∀ z : ℂ, ‖z‖ = 1 → P.eval z = 0 := by
      intro z hz
      let s : ℂˣ := Units.mk0 z (by
        intro hz0
        rw [hz0] at hz
        simp at hz)
      have hs : ‖(s : ℂ)‖ = 1 := hz
      have hphi : (ev s).toRingHom.comp
            (eA.symm.toRingEquiv.toRingHom.comp iotaMap) =
          Polynomial.evalRingHom (s : ℂ) := by
        apply Polynomial.ringHom_ext
        · intro c
          have hC0 : iotaMap (Polynomial.C c) = AddMonoidAlgebra.single 0 c := by
            rw [show Polynomial.C c = Polynomial.monomial 0 c from rfl, hιdef,
              AddMonoidAlgebra.mapDomainRingHom_apply,
              show (Polynomial.monomial 0 c : Polynomial ℂ) =
                AddMonoidAlgebra.single 0 c from rfl,
              AddMonoidAlgebra.mapDomain_single]
            simp [hιfdef]
          have hsymm0 : eA.symm (AddMonoidAlgebra.single (0 : ℤ) c) =
              MonoidAlgebra.single (Multiplicative.ofAdd (0 : Fin 1 →₀ ℤ)) c := by
            rw [AlgEquiv.symm_apply_eq, heAdef, ClosedPointAction.coordinate_monomial]
            simp
          have hev0 : ev s (MonoidAlgebra.single
              (Multiplicative.ofAdd (0 : Fin 1 →₀ ℤ)) c) = c := by
            have h2 : ev s (MonoidAlgebra.single
                (Multiplicative.ofAdd (0 : Fin 1 →₀ ℤ)) (1 : ℂ)) = 1 := by
              simpa [hevdef] using
                ClosedPointAction.monomial_pullback s (0 : Fin 1 →₀ ℤ)
            have h1 : MonoidAlgebra.single (Multiplicative.ofAdd (0 : Fin 1 →₀ ℤ)) c =
                c • MonoidAlgebra.single (Multiplicative.ofAdd (0 : Fin 1 →₀ ℤ)) (1 : ℂ) := by
              simp [MonoidAlgebra.smul_single, smul_eq_mul]
            rw [h1, AlgHom.map_smul_of_tower, h2]
            simp
          show ev s (eA.symm (iotaMap (Polynomial.C c))) =
            Polynomial.evalRingHom (s : ℂ) (Polynomial.C c)
          rw [hC0, hsymm0, hev0]
          simp
        · have hX1 : iotaMap Polynomial.X =
              AddMonoidAlgebra.single (1 : ℤ) (1 : ℂ) := by
            have h1 := hιX 1
            simpa using h1
          show ev s (eA.symm (iotaMap Polynomial.X)) =
            Polynomial.evalRingHom (s : ℂ) Polynomial.X
          rw [hX1, hsymm1, hevm s]
          simp
      have hsymmq : eA.symm q = p := by simp [hqdef]
      have hP0 : Polynomial.evalRingHom (s : ℂ) P = 0 := by
        rw [← hphi]
        show ev s (eA.symm (iotaMap P)) = 0
        rw [← hPclear, map_mul, map_mul, hsymmq, hpev s hs, mul_zero]
      exact hP0
    have hInf : Set.Infinite {x : ℂ | P.IsRoot x} := by
      have hrange : (Set.range fun z : Circle => (z : ℂ)).Infinite :=
        Set.infinite_range_of_injective (fun a b h => Subtype.ext h)
      refine hrange.mono ?_
      rintro _ ⟨z, rfl⟩
      exact hroot (z : ℂ) (Circle.norm_coe z)
    exact hPne (Polynomial.eq_zero_of_infinite_isRoot P hInf)

end HodgeAtoms
