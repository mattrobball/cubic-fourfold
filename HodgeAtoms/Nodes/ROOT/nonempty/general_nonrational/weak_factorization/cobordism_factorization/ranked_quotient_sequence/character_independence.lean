module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite

namespace HodgeAtoms

/-- Over an infinite field, the values `λ ↦ λ ^ w` of distinct integers `w` on the units are
linearly independent, also with coefficients in a vector space. -/
theorem eq_zero_of_forall_sum_units_zpow_smul_eq_zero {K V : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] (t : Finset ℤ) (v : ℤ → V)
    (h : ∀ u : Kˣ, ∑ w ∈ t, ((u ^ w : Kˣ) : K) • v w = 0) :
    ∀ w ∈ t, v w = 0 := by
  classical
  let χ : ℤ → (Kˣ →* K) := fun w => (Units.coeHom K).comp (zpowGroupHom w)
  have hχ : Function.Injective χ := by
    intro a b hab
    by_contra hne
    have hn : (a - b).natAbs ≠ 0 := by omega
    have hroot : ∀ u : Kˣ, (u : K) ^ (a - b).natAbs = 1 := by
      intro u
      have h1 : u ^ a = u ^ b := Units.ext (DFunLike.congr_fun hab u)
      have h2 : u ^ (a - b) = 1 := by rw [zpow_sub, h1, mul_inv_cancel]
      have h3 : u ^ ((a - b).natAbs : ℤ) = 1 := by
        rcases Int.natAbs_eq (a - b) with he | he
        · rw [← he]; exact h2
        · rw [show ((a - b).natAbs : ℤ) = -(a - b) by omega, zpow_neg, h2, inv_one]
      rw [zpow_natCast] at h3
      rw [← Units.val_pow_eq_pow_val, h3, Units.val_one]
    have hfin : {y : K | y ^ (a - b).natAbs = 1}.Finite := by
      refine ((Polynomial.nthRoots (a - b).natAbs (1 : K)).toFinset.finite_toSet).subset ?_
      intro y hy
      simp only [Finset.mem_coe, Multiset.mem_toFinset]
      exact (Polynomial.mem_nthRoots (Nat.pos_of_ne_zero hn)).2 hy
    have hall : (Set.univ : Set K) ⊆ insert 0 {y : K | y ^ (a - b).natAbs = 1} := by
      intro y _
      by_cases hy : y = 0
      · exact Or.inl hy
      · exact Or.inr (hroot (Units.mk0 y hy))
    exact Set.infinite_univ ((hfin.insert 0).subset hall)
  have hli : LinearIndependent K (fun w : ℤ => (χ w : Kˣ → K)) :=
    (linearIndependent_monoidHom Kˣ K).comp χ hχ
  intro w hw
  refine (Module.forall_dual_apply_eq_zero_iff K (v w)).1 fun f => ?_
  refine linearIndependent_iff'.1 hli t (fun w => f (v w)) ?_ w hw
  funext u
  have hu := congrArg f (h u)
  rw [map_sum, map_zero] at hu
  rw [Finset.sum_apply, Pi.zero_apply, ← hu]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Pi.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

/-- Every unit of the base field gives a point of the rank-one split torus over the field, at
which the character of weight `w` takes the value `u ^ w`. -/
theorem exists_torusPoint_character {K : Type} [Field K] {X : Scheme.{0}}
    (x : X ⟶ Spec (.of K)) (u : Kˣ) :
    ∃ g : Over.mk x ⟶ (splitTorusOver (Spec (.of K)) (Fin 1)).X,
      ∀ (U : X.Opens) (w : ℤ),
        rankOneTorusCharacterOnOpen (g.left ≫ ((Over.mapPullbackAdj
          (specULiftZIsTerminal.from (Spec (.of K)))).counit.app
            (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left) U w =
          x.appLE ⊤ U le_top ((Scheme.ΓSpecIso (.of K)).inv ((u ^ w : Kˣ) : K)) := by
  let H := MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (Fin 1 →₀ ℤ))
  let c : K →+* Γ(X, ⊤) := (x.appTop.hom).comp (Scheme.ΓSpecIso (.of K)).inv.hom
  let m : Multiplicative (Fin 1 →₀ ℤ) →* K := (Units.coeHom K).comp
    ((zpowersHom Kˣ u).comp (AddMonoidHom.toMultiplicative (Finsupp.applyAddHom 0)))
  let φ : H →+* Γ(X, ⊤) := MonoidAlgebra.liftNCRingHom
    (c.comp ((Int.castRingHom K).comp ULift.ringEquiv.toRingHom))
    ((c.toMonoidHom).comp m) (fun _ _ => mul_comm _ _)
  let hG : (Grp.X (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1))).left =
      Spec (CommRingCat.of H) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
      (TauCeti.SplitTorus.characterGroup (Fin 1))
  let g₀ : X ⟶ (Grp.X (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1))).left :=
    X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ) ≫ eqToHom hG.symm
  let adj := Over.mapPullbackAdj (specULiftZIsTerminal.from (Spec (.of K)))
  let g : Over.mk x ⟶ (splitTorusOver (Spec (.of K)) (Fin 1)).X :=
    adj.homEquiv (Over.mk x) (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X
      (Over.homMk g₀ (specULiftZIsTerminal.hom_ext _ _))
  have hg : g.left ≫ (adj.counit.app
      (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left = g₀ := by
    have h := (adj.homEquiv (Over.mk x)
      (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).symm_apply_apply
      (Over.homMk g₀ (specULiftZIsTerminal.hom_ext _ _))
    rw [Adjunction.homEquiv_counit] at h
    exact congrArg CommaMorphism.left h
  refine ⟨g, fun U w => ?_⟩
  rw [hg]
  have htop : rankOneTorusCharacterOnOpen g₀ ⊤ w = c ((u ^ w : Kˣ) : K) := by
    have h1 : rankOneTorusCharacterOnOpen (eqToHom hG.symm) ⊤ w =
        (Scheme.ΓSpecIso (.of H)).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 w)) 1) := by
      have hcast : ∀ {A B : Scheme.{0}} (e : A = B) (z : Γ(B, ⊤)),
          (eqToHom e.symm).appTop (e.symm ▸ z) = z := by
        intro A B e z
        subst e
        simp
      dsimp only [rankOneTorusCharacterOnOpen]
      refine (congrArg _ (hcast hG _)).trans ?_
      exact congrArg (fun f => f ((Scheme.ΓSpecIso (.of H)).inv
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 w)) 1)))
        ((Spec (.of H)).presheaf.map_id (op ⊤))
    have h2 : rankOneTorusCharacterOnOpen g₀ ⊤ w =
        (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)).appTop
          (rankOneTorusCharacterOnOpen (eqToHom hG.symm) ⊤ w) := by
      have h := rankOneTorusCharacterOnOpen_comp
        (X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)) (eqToHom hG.symm) ⊤ w
      rw [Category.assoc] at h
      refine h.trans ?_
      exact congrArg (fun f => f ((X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ)).appTop
        (rankOneTorusCharacterOnOpen (eqToHom hG.symm) ⊤ w))) (X.presheaf.map_id (op ⊤))
    have h3 : (Spec.map (CommRingCat.ofHom φ)).appTop ((Scheme.ΓSpecIso (.of H)).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 w)) 1)) =
        (Scheme.ΓSpecIso Γ(X, ⊤)).inv
          (φ (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 w)) 1)) := by
      exact (congrArg (fun f => f.hom
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 w)) 1))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom φ))).symm
    have h4 : φ (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 w)) 1) =
        c ((u ^ w : Kˣ) : K) := by
      refine (MonoidAlgebra.liftNC_single _ _ _ _).trans ?_
      simp [m]
    rw [h2, h1]
    change X.toSpecΓ.appTop ((Spec.map (CommRingCat.ofHom φ)).appTop _) = _
    rw [h3, h4, Scheme.toSpecΓ_appTop]
    exact (Scheme.ΓSpecIso Γ(X, ⊤)).commRingCatIsoToRingEquiv.apply_symm_apply _
  have h := rankOneTorusCharacterOnOpen_comp (𝟙 X) g₀ U w
  rw [Category.id_comp] at h
  refine h.trans ?_
  rw [htop]
  rfl

/-- On the product of the rank-one split torus with `X`, pullbacks of sections along the
projection, multiplied by distinct characters of the torus, have vanishing sum only when all
of them vanish. -/
theorem eq_zero_of_sum_torusCharacter_smul_pullbackSections_eq_zero
    {K : Type} [Field K] [Infinite K] {X : Scheme.{0}} (x : X ⟶ Spec (.of K))
    (F : X.Modules) (U : X.Opens) (t : Finset ℤ) (σ : ℤ → Γ(F, U))
    (h : let G := (splitTorusOver (Spec (.of K)) (Fin 1)).X
      let P : Scheme.{0} := (G ⊗ Over.mk x).left
      let q : P ⟶ X := (Over.forget _).map (snd G (Over.mk x))
      let π : P ⟶ G.left := (Over.forget _).map (fst G (Over.mk x))
      let prZ := ((Over.mapPullbackAdj (specULiftZIsTerminal.from (Spec (.of K)))).counit.app
        (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left
      ∑ w ∈ t, rankOneTorusCharacterOnOpen (π ≫ prZ) (q ⁻¹ᵁ U) w •
        q.pullbackSections F U (σ w) = 0) :
    ∀ w ∈ t, σ w = 0 := by
  let c : K →+* Γ(X, U) := (x.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  let : Module Γ(X, U) Γ(F, U) := (F.val.obj (op U)).isModule
  let : Module K Γ(F, U) := Module.compHom (R := Γ(X, U)) Γ(F, U) c
  refine eq_zero_of_forall_sum_units_zpow_smul_eq_zero (K := K) (V := Γ(F, U)) t σ fun u => ?_
  change ∑ w ∈ t, c ((u ^ w : Kˣ) : K) • σ w = 0
  obtain ⟨g, hg⟩ := exists_torusPoint_character x u
  let G := (splitTorusOver (Spec (.of K)) (Fin 1)).X
  let P : Scheme.{0} := (G ⊗ Over.mk x).left
  let q : P ⟶ X := (Over.forget _).map (snd G (Over.mk x))
  let π : P ⟶ G.left := (Over.forget _).map (fst G (Over.mk x))
  let prZ := ((Over.mapPullbackAdj (specULiftZIsTerminal.from (Spec (.of K)))).counit.app
    (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left
  let s : X ⟶ P := (lift g (𝟙 (Over.mk x))).left
  have hsq : s ≫ q = 𝟙 X := congrArg CommaMorphism.left (lift_snd g (𝟙 (Over.mk x)))
  have hsπ : s ≫ π = g.left := congrArg CommaMorphism.left (lift_fst g (𝟙 (Over.mk x)))
  have hs : U ≤ s ⁻¹ᵁ (q ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, hsq]
    exact le_rfl
  have hchar (w : ℤ) : s.appLE (q ⁻¹ᵁ U) U hs
      (rankOneTorusCharacterOnOpen (π ≫ prZ) (q ⁻¹ᵁ U) w) = c ((u ^ w : Kˣ) : K) := by
    have h1 := rankOneTorusCharacterOnOpen_comp s (π ≫ prZ) U w
    have e : s ≫ π ≫ prZ = g.left ≫ prZ :=
      (Category.assoc s π prZ).symm.trans (congrArg (· ≫ prZ) hsπ)
    replace h1 := (congrArg (fun f => rankOneTorusCharacterOnOpen f U w) e).symm.trans h1
    have h2 : s.appLE (q ⁻¹ᵁ U) U hs
        (rankOneTorusCharacterOnOpen (π ≫ prZ) (q ⁻¹ᵁ U) w) =
        X.presheaf.map U.leTop.op (s.appTop (rankOneTorusCharacterOnOpen (π ≫ prZ) ⊤ w)) := by
      have h3 := rankOneTorusCharacterOnOpen_comp (𝟙 P) (π ≫ prZ) (q ⁻¹ᵁ U) w
      rw [Category.id_comp] at h3
      rw [h3]
      change (P.presheaf.map (q ⁻¹ᵁ U).leTop.op ≫ s.appLE (q ⁻¹ᵁ U) U hs) _ = _
      rw [Scheme.Hom.map_appLE]
      rfl
    exact h2.trans (h1.symm.trans (hg U w))
  let Θ : (Scheme.Modules.pullback s).obj ((Scheme.Modules.pullback q).obj F) ⟶ F :=
    (Scheme.Modules.pullbackComp s q).hom.app F ≫
      (Scheme.Modules.pullbackCongr hsq).hom.app F ≫ (Scheme.Modules.pullbackId X).hom.app F
  have hΘ (w : ℤ) : Θ.app U (s.pullbackSectionsLE _ (q ⁻¹ᵁ U) U hs
      (q.pullbackSections F U (σ w))) = σ w := by
    have h1 := Scheme.Hom.pullbackSectionsLE_comp q F U s (q ⁻¹ᵁ U) le_rfl hs (σ w)
    rw [Scheme.Hom.pullbackSectionsLE_self] at h1
    rw [← h1]
    have h2 : ((Scheme.Modules.pullbackComp s q).hom.app F).app U
        (((Scheme.Modules.pullbackComp s q).inv.app F).app U
          ((s ≫ q).pullbackSectionsLE F U U
            (hs.trans (s.preimage_mono le_rfl)) (σ w))) =
        (s ≫ q).pullbackSectionsLE F U U (hs.trans (s.preimage_mono le_rfl)) (σ w) :=
      congrArg (fun f => f.app U ((s ≫ q).pullbackSectionsLE F U U
        (hs.trans (s.preimage_mono le_rfl)) (σ w)))
        ((Scheme.Modules.pullbackComp s q).inv_hom_id_app F)
    change ((Scheme.Modules.pullbackId X).hom.app F).app U
      (((Scheme.Modules.pullbackCongr hsq).hom.app F).app U
        (((Scheme.Modules.pullbackComp s q).hom.app F).app U _)) = _
    refine (congrArg (fun y => ((Scheme.Modules.pullbackId X).hom.app F).app U
      (((Scheme.Modules.pullbackCongr hsq).hom.app F).app U y)) h2).trans ?_
    refine (congrArg (((Scheme.Modules.pullbackId X).hom.app F).app U)
      (Scheme.Hom.pullbackSectionsLE_congr (s ≫ q) F U U _ hsq (σ w))).trans ?_
    refine (congrArg (((Scheme.Modules.pullbackId X).hom.app F).app U)
      (Scheme.Hom.pullbackSectionsLE_self (𝟙 X) F U (σ w))).trans ?_
    exact Scheme.Hom.pullbackSections_id F U (σ w)
  have key := congrArg (fun y => Θ.app U (s.pullbackSectionsLE _ (q ⁻¹ᵁ U) U hs y)) h
  simp only [map_sum, map_zero] at key
  rw [← key]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Eq.symm ?_
  refine (congrArg (Θ.app U) ((s.pullbackSectionsLE _ (q ⁻¹ᵁ U) U hs).map_smulₛₗ
    (rankOneTorusCharacterOnOpen (π ≫ prZ) (q ⁻¹ᵁ U) w) (q.pullbackSections F U (σ w)))).trans ?_
  refine (Θ.app_smul _ _).trans ?_
  rw [hchar w, hΘ w]

end HodgeAtoms
