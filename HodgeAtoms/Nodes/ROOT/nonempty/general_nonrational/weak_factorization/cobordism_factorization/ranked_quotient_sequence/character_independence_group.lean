module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_independence
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso.api

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Limits

namespace HodgeAtoms

/-- The identification of the base changed split torus with the split torus over the ring carries
the torus characters to the characters of the integral torus. -/
@[blueprint "HodgeAtoms.rankOneTorusCharacterOnOpen_splitTorusOverSpecIso"]
theorem rankOneTorusCharacterOnOpen_splitTorusOverSpecIso {R : Type} [CommRing R] {P : Scheme.{0}}
    (h : P ⟶ (splitTorusOver (Spec (.of R)) (Fin 1)).X.left) (U : P.Opens) (w : ℤ) :
    rankOneTorusCharacterOnOpen
        (h ≫ (splitTorusOverSpecIso R (Fin 1)).hom.hom.hom.left) U w =
      rankOneTorusCharacterOnOpen (h ≫ ((Over.mapPullbackAdj
        (specULiftZIsTerminal.from (Spec (.of R)))).counit.app
          (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left) U w := by
  set e := splitTorusOverSpecIso R (Fin 1)
  set g := e.hom.hom.hom.left with hg
  let prZ : (splitTorusOver (Spec (.of R)) (Fin 1)).X.left ⟶
      (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X.left :=
    ((Over.mapPullbackAdj (specULiftZIsTerminal.from (Spec (.of R)))).counit.app
      (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (Fin 1)).X).left
  change rankOneTorusCharacterOnOpen (h ≫ g) U w = rankOneTorusCharacterOnOpen (h ≫ prZ) U w
  refine (rankOneTorusCharacterOnOpen_comp h g U w).trans
    (Eq.trans ?_ (rankOneTorusCharacterOnOpen_comp h prZ U w).symm)
  refine congrArg (fun z => P.presheaf.map U.leTop.op (h.appTop z)) ?_
  have hinv : g ≫ e.inv.hom.hom.left = 𝟙 _ :=
    congrArg (fun f => f.hom.hom.left) e.hom_inv_id
  have htr {S T : Scheme.{0}} (hS : S = T) (x : Γ(T, ⊤)) :
      (hS.symm ▸ x : Γ(S, ⊤)) = (eqToHom hS).appTop x := by
    subst hS
    simp
  have hC := TauCeti.DiagonalizableGroup.groupScheme_X_left R
    (TauCeti.SplitTorus.characterGroup (Fin 1))
  have hZ := TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
    (TauCeti.SplitTorus.characterGroup (Fin 1))
  let ψ := MonoidAlgebra.mapRingHom (Multiplicative (Fin 1 →₀ ℤ))
    ((Int.castRingHom R).comp (ULift.ringEquiv : ULift.{0} ℤ ≃+* ℤ).toRingHom)
  have hfst : prZ ≫ eqToHom hZ = g ≫ eqToHom hC ≫ Spec.map (CommRingCat.ofHom ψ) := by
    have h1 := splitTorusOverSpecIso_inv_fst_eqToHom R (Fin 1)
    have h2 := congrArg (fun f => g ≫ f) h1
    simp only [← Category.assoc] at h2
    rw [hinv] at h2
    simp only [Category.assoc] at h2
    rw [Category.id_comp] at h2
    exact h2
  let χZ : MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (Fin 1 →₀ ℤ)) :=
    MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 w)) 1
  let χR : MonoidAlgebra R (Multiplicative (Fin 1 →₀ ℤ)) :=
    MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 w)) 1
  have hval : ψ χZ = χR := by
    simp [ψ, χZ, χR]
  have h4 : (Spec.map (CommRingCat.ofHom ψ)).appTop ((Scheme.ΓSpecIso (.of _)).inv χZ) =
      (Scheme.ΓSpecIso (.of _)).inv χR :=
    (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ψ))
      χZ).symm.trans (congrArg (fun z => (Scheme.ΓSpecIso (.of (MonoidAlgebra R
        (Multiplicative (Fin 1 →₀ ℤ))))).inv z) hval)
  unfold rankOneTorusCharacterOnOpen
  dsimp only
  rw [htr hC, htr hZ]
  have h3 := ConcreteCategory.congr_hom (congrArg Scheme.Hom.appTop hfst)
    ((Scheme.ΓSpecIso (.of _)).inv χZ)
  simp only [Scheme.Hom.comp_appTop, ConcreteCategory.comp_apply] at h3
  have h5 := h3.trans (congrArg (fun z => g.appTop ((eqToHom hC).appTop z)) h4)
  exact congrArg _ h5.symm

private theorem app_pullbackSectionsLE_pullbackSections {P P' X : Scheme.{0}} (q' : P' ⟶ X)
    (k : P ⟶ P') (q : P ⟶ X) (hq : k ≫ q' = q) (F : X.Modules) (U : X.Opens)
    (hV : q ⁻¹ᵁ U ≤ k ⁻¹ᵁ (q' ⁻¹ᵁ U)) (s : Γ(F, U)) :
    ((Scheme.Modules.pullbackComp k q').hom.app F ≫
        (Scheme.Modules.pullbackCongr hq).hom.app F).app (q ⁻¹ᵁ U)
      (k.pullbackSectionsLE _ (q' ⁻¹ᵁ U) (q ⁻¹ᵁ U) hV (q'.pullbackSections F U s)) =
      q.pullbackSections F U s := by
  subst hq
  have h1 : ((Scheme.Modules.pullbackComp k q').inv.app F).app ((k ≫ q') ⁻¹ᵁ U)
      ((k ≫ q').pullbackSections F U s) =
      k.pullbackSectionsLE _ (q' ⁻¹ᵁ U) ((k ≫ q') ⁻¹ᵁ U) hV (q'.pullbackSections F U s) :=
    (Scheme.Hom.pullbackSections_comp q' F U k s).trans
      (Scheme.Hom.pullbackSectionsLE_self k _ _ _).symm
  rw [← h1]
  have h2 : (Scheme.Modules.pullbackComp k q').inv.app F ≫
      (Scheme.Modules.pullbackComp k q').hom.app F ≫
        (Scheme.Modules.pullbackCongr (rfl : k ≫ q' = k ≫ q')).hom.app F = 𝟙 _ := by
    rw [Iso.inv_hom_id_app_assoc]
    simp [Scheme.Modules.pullbackCongr]
  exact congrArg (fun f => f.app ((k ≫ q') ⁻¹ᵁ U) ((k ≫ q').pullbackSections F U s)) h2

/-- Sections pulled back from the base and multiplied by distinct torus characters are linearly
independent on the product of the rank-one split torus with the base. -/
@[blueprint "HodgeAtoms.eq_zero_of_sum_rankOneCharacter_smul_pullbackSections_eq_zero"]
theorem eq_zero_of_sum_rankOneCharacter_smul_pullbackSections_eq_zero
    {K : Type} [Field K] [Infinite K] {X : Scheme.{0}} (x : X ⟶ Spec (.of K))
    (F : X.Modules) (U : X.Opens) (t : Finset ℤ) (σ : ℤ → Γ(F, U))
    (h : let G := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
      let P : Scheme.{0} := (G ⊗ Over.mk x).left
      let q : P ⟶ X := (Over.forget _).map (snd G (Over.mk x))
      let g : P ⟶ G.left := (Over.forget _).map (fst G (Over.mk x))
      ∑ w ∈ t, rankOneTorusCharacterOnOpen g (q ⁻¹ᵁ U) w •
        q.pullbackSections F U (σ w) = 0) :
    ∀ w ∈ t, σ w = 0 := by
  refine eq_zero_of_sum_torusCharacter_smul_pullbackSections_eq_zero x F U t σ ?_
  intro T P q π prZ
  let G := Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
  let P' : Scheme.{0} := (G ⊗ Over.mk x).left
  let q' : P' ⟶ X := (Over.forget _).map (snd G (Over.mk x))
  let g : P' ⟶ G.left := (Over.forget _).map (fst G (Over.mk x))
  let e : T ⟶ G := (splitTorusOverSpecIso K (Fin 1)).hom.hom.hom
  let k : P ⟶ P' := (e ▷ Over.mk x).left
  have hq : k ≫ q' = q := congrArg CommaMorphism.left (whiskerRight_snd e (Over.mk x))
  have hg : k ≫ g = π ≫ e.left := congrArg CommaMorphism.left (whiskerRight_fst e (Over.mk x))
  have hV : q ⁻¹ᵁ U ≤ k ⁻¹ᵁ (q' ⁻¹ᵁ U) := by
    rw [← Scheme.Hom.comp_preimage, hq]
  have hchar (w : ℤ) : k.appLE (q' ⁻¹ᵁ U) (q ⁻¹ᵁ U) hV
      (rankOneTorusCharacterOnOpen g (q' ⁻¹ᵁ U) w) =
      rankOneTorusCharacterOnOpen (π ≫ prZ) (q ⁻¹ᵁ U) w := by
    rw [← rankOneTorusCharacterOnOpen_splitTorusOverSpecIso π (q ⁻¹ᵁ U) w]
    change _ = rankOneTorusCharacterOnOpen (π ≫ e.left) (q ⁻¹ᵁ U) w
    rw [← hg, rankOneTorusCharacterOnOpen_comp k g]
    have h3 := rankOneTorusCharacterOnOpen_comp (𝟙 P') g (q' ⁻¹ᵁ U) w
    rw [Category.id_comp] at h3
    rw [h3]
    change (P'.presheaf.map (q' ⁻¹ᵁ U).leTop.op ≫ k.appLE (q' ⁻¹ᵁ U) (q ⁻¹ᵁ U) hV) _ = _
    rw [Scheme.Hom.map_appLE]
    rfl
  let Θ : (Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback q').obj F) ⟶
      (Scheme.Modules.pullback q).obj F :=
    (Scheme.Modules.pullbackComp k q').hom.app F ≫ (Scheme.Modules.pullbackCongr hq).hom.app F
  have hΘ (w : ℤ) : Θ.app (q ⁻¹ᵁ U) (k.pullbackSectionsLE _ (q' ⁻¹ᵁ U) (q ⁻¹ᵁ U) hV
      (q'.pullbackSections F U (σ w))) = q.pullbackSections F U (σ w) :=
    app_pullbackSectionsLE_pullbackSections q' k q hq F U hV (σ w)
  have key := congrArg (fun y => Θ.app (q ⁻¹ᵁ U)
    (k.pullbackSectionsLE _ (q' ⁻¹ᵁ U) (q ⁻¹ᵁ U) hV y)) h
  simp only [map_sum, map_zero] at key
  rw [← key]
  refine Finset.sum_congr rfl fun w _ => ?_
  refine Eq.symm ?_
  refine (congrArg (Θ.app (q ⁻¹ᵁ U)) ((k.pullbackSectionsLE _ (q' ⁻¹ᵁ U) (q ⁻¹ᵁ U) hV).map_smulₛₗ
    (rankOneTorusCharacterOnOpen g (q' ⁻¹ᵁ U) w) (q'.pullbackSections F U (σ w)))).trans ?_
  refine (Θ.app_smul _ _).trans ?_
  rw [hchar w, hΘ w]

end HodgeAtoms
