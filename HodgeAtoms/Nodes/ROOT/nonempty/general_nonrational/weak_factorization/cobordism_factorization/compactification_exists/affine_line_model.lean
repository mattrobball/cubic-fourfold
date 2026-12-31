module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.AlgebraicGeometry.AffineSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limit_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
public import Hironaka.Resolution.Algebraic.Kol07.Thm36.Lemma39

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial ℂ))) 𝐒

/-- The four affine-line facts used by the two-ended blow-up, for any scheme `V` over `ℂ` with all
local rings integrally closed: with `τ` the coordinate of the affine line, the zero section pulls
`τ` back to `0`, the zero chart `j false` pulls it back to the weight-one character, the infinity
chart `j true` pulls it back to the inverse character, and the ranges of the zero chart and the
zero section cover the affine line. -/
@[blueprint "HodgeAtoms.affineLine_model"]
theorem affineLine_model {V : Scheme} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v]
    [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x)) [ModObj 𝐆 (Over.mk v)] :
    let OL := OrbitLimits.construction v normal
    let jA : Bool → (𝐆 ⟶ 𝐀) := OL.val.1
    let zA : 𝟙_ (Over 𝐒) ⟶ 𝐀 := OL.val.2.1
    let τA : Γ(𝐀.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv Polynomial.X
    zA.left.appTop τA = 0 ∧
    (jA false).left.appTop τA = rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 ∧
    (jA true).left.appTop τA * rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 = 1 ∧
    Set.range (jA false).left ∪ Set.range zA.left = Set.univ := by
  dsimp only
  let OLx := OrbitLimits.construction v normal
  let jA : Bool → (𝐆 ⟶ 𝐀) := OLx.val.1
  let zA : 𝟙_ (Over 𝐒) ⟶ 𝐀 := OLx.val.2.1
  let τA : Γ(𝐀.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv Polynomial.X
  change zA.left.appTop τA = 0 ∧
    (jA false).left.appTop τA = rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 ∧
    (jA true).left.appTop τA * rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 = 1 ∧
    Set.range (jA false).left ∪ Set.range zA.left = Set.univ
  have hG : 𝐆 = Scheme.asOver (Spec (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))) 𝐒 :=
    (congrArg Grp.X (TauCeti.DiagonalizableGroup.groupScheme_def ℂ
      (TauCeti.SplitTorus.characterGroup (Fin 1)))).trans
      (congrArg Grp.X (TauCeti.hopfSpec_obj_eq_asOver ℂ
        (ObjectProperty.FullSubcategory.obj (TauCeti.DiagonalizableGroup.coordinateRing ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))))))
  have hT' : 𝐆.left = Spec (CommRingCat.of (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1)))) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))
  let cA : Bool → (Polynomial ℂ →ₐ[ℂ] MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))) := fun e =>
    (ClosedPointAction.coordinateEquiv (R := ℂ)).symm.toAlgHom.comp
      ((if e then LaurentPolynomial.invert.toAlgHom else AlgHom.id ℂ _).comp
        Polynomial.toLaurentAlg)
  let mnS : Scheme := Spec (CommRingCat.of (MonoidAlgebra ℂ (TauCeti.SplitTorus.characterGroup (Fin 1))))
  let gM : Bool → (mnS ⟶ 𝐀.left) := fun e => Spec.map (CommRingCat.ofHom (cA e).toRingHom)
  have hT'' : 𝐆.left = mnS := hT'
  have hjA_eq : ∀ e, jA e = eqToHom hG ≫ (Spec.map (CommRingCat.ofHom (cA e).toRingHom)).asOver 𝐒 :=
    fun e => congrFun (congrArg Prod.fst OLx.property.1) e
  have eqToHom_left_eq : ∀ {A B : Over 𝐒} (h : A = B), (eqToHom h).left = eqToHom (congrArg Comma.left h) := by
    intro A B h
    subst h
    rfl
  have hjlA : ∀ e, (jA e).left = eqToHom hT' ≫ gM e := by
    intro e
    rw [hjA_eq e, Over.comp_left, eqToHom_left_eq]
    rfl
  have hcAX : ∀ e, cA e Polynomial.X =
      MonoidAlgebra.single (Multiplicative.ofAdd
        (Finsupp.single (0 : Fin 1) (if e then (-1 : ℤ) else 1))) 1 :=
    fun e => OLx.property.2.2.2.1 e
  have hspecA : ∀ e, (Spec.map (CommRingCat.ofHom (cA e).toRingHom)).appTop τA =
      (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv (cA e Polynomial.X) :=
    fun e => Hironaka.Resolution.appTop_Spec_map_ΓSpecIso_inv (CommRingCat.ofHom (cA e).toRingHom) Polynomial.X
  have hcastmul : ∀ {M_spec : Scheme} (h : M_spec = 𝐆.left) (a b : Γ(M_spec, ⊤)),
      (h ▸ a) * (h ▸ b) = h ▸ (a * b) := by
    intro M_spec h a b
    rw [← HodgeAtoms.schemeAppTopEqToHomApply h.symm a, ← HodgeAtoms.schemeAppTopEqToHomApply h.symm b,
      ← HodgeAtoms.schemeAppTopEqToHomApply h.symm (a * b), map_mul]
  have hcastone : ∀ {M_spec : Scheme} (h : M_spec = 𝐆.left), (h ▸ (1 : Γ(M_spec, ⊤))) = 1 := by
    intro M_spec h
    rw [← HodgeAtoms.schemeAppTopEqToHomApply h.symm (1 : Γ(M_spec, ⊤)), map_one]
  have happA : ∀ e, (jA e).left.appTop τA =
      hT'.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
        (cA e Polynomial.X) := by
    intro e
    have h := congrArg (fun g : 𝐆.left ⟶ 𝐀.left => g.appTop τA) (hjlA e)
    rw [h, HodgeAtoms.schemeAppTopCompApply, HodgeAtoms.schemeAppTopEqToHomApply]
    congr 1
    exact hspecA e
  have hχT : rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 =
      hT'.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
        (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (1 : ℤ))) 1) := by
    unfold rankOneTorusCharacterOnOpen
    simp only [Scheme.Hom.id_appTop, CategoryTheory.hom_id]
    rw [show ((⊤ : (𝐆.left).Opens).leTop.op) = 𝟙 (Opposite.op (⊤ : (𝐆.left).Opens)) from rfl]
    simp
  have hzA_eq : zA = ClosedPointAction.baseIso.inv ≫
      (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom)).asOver 𝐒 :=
    congrArg (fun d => d.2.1) OLx.property.1
  have hzA : zA.left.appTop τA = 0 := by
    rw [hzA_eq, Over.comp_left, HodgeAtoms.schemeAppTopCompApply]
    change (ClosedPointAction.baseIso.inv.left).appTop
      ((Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom)).appTop τA) = 0
    have h2 : (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom)).appTop τA = 0 := by
      have h := Hironaka.Resolution.appTop_Spec_map_ΓSpecIso_inv
        (CommRingCat.ofHom (Polynomial.aeval (0 : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom) Polynomial.X
      dsimp only [τA]
      rw [h]
      simp
    rw [h2]
    exact map_zero _
  have hjfA : (jA false).left.appTop τA = rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 := by
    rw [happA false, hχT, hcAX false]
    norm_num
  have hjtA : (jA true).left.appTop τA * rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 = 1 := by
    rw [happA true, hχT, hcAX true]
    rw [show (if true then (-1 : ℤ) else 1) = -1 from rfl]
    have hs : MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ) *
        MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (1 : ℤ))) (1 : ℂ) = 1 := by
      rw [MonoidAlgebra.single_mul_single]
      have hm : (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ)) : Multiplicative (Fin 1 →₀ ℤ)) *
          Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (1 : ℤ)) = 1 := by
        rw [← ofAdd_add, ← Finsupp.single_add]
        norm_num
      rw [hm, one_mul]
      exact MonoidAlgebra.one_def.symm
    have hval : (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ)) *
        (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (1 : ℤ))) (1 : ℂ)) = 1 := by
      rw [← map_mul]
      exact (congrArg (fun z => ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ
        (Multiplicative (Fin 1 →₀ ℤ))))).inv) z) hs).trans (map_one _)
    have hcast_congr : ∀ {A B : Scheme} (h : A = B) {x y : Γ(A, ⊤)},
        x = y → (h ▸ x) = (h ▸ y) := by
      intro A B h x y hx
      rw [hx]
    show (hT'.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ))) *
        (hT'.symm ▸ (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (1 : ℤ))) (1 : ℂ))) = 1
    rw [hcastmul hT'.symm]
    exact (hcast_congr hT'.symm hval).trans (hcastone hT'.symm)
  have hcovA : Set.range (jA false).left ∪ Set.range zA.left = Set.univ := by
    apply Set.eq_univ_of_forall
    intro p
    rw [Set.mem_union]
    have hrange_j : Set.range (jA false).left =
        Set.range (Spec.map (CommRingCat.ofHom (cA false).toRingHom)) := by
      rw [hjlA false]
      have hcomp : ∀ {A B C : Scheme} (h : A = B) (g : B ⟶ C), Set.range (eqToHom h ≫ g) = Set.range g := by
        intro A B C h g
        subst h
        simp
      exact hcomp hT' _
    have hrange_z : Set.range zA.left =
        { (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom))
            (IsLocalRing.closedPoint ℂ) } := by
      rw [hzA_eq, Over.comp_left]
      change Set.range (ClosedPointAction.baseIso.inv.left ≫
          Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom)) =
          { (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom))
              (IsLocalRing.closedPoint ℂ) }
      have hcomp : Set.range (ClosedPointAction.baseIso.inv.left ≫
          Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom)) =
          Set.range (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom)) := by
        apply Set.Subset.antisymm
        · rintro _ ⟨x, rfl⟩
          exact ⟨ClosedPointAction.baseIso.inv.left x, rfl⟩
        · rintro _ ⟨x, rfl⟩
          obtain ⟨x', hx'⟩ := ClosedPointAction.baseIso.inv.left.surjective x
          refine ⟨x', ?_⟩
          exact (Scheme.Hom.comp_apply (ClosedPointAction.baseIso.inv.left)
            (Spec.map (CommRingCat.ofHom (Polynomial.aeval (0 : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom)) x').trans
            (congrArg (Spec.map (CommRingCat.ofHom
              (Polynomial.aeval (0 : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ).toRingHom)) hx')
      rw [hcomp]
      ext q
      constructor
      · rintro ⟨x, rfl⟩
        rw [Subsingleton.elim x (IsLocalRing.closedPoint ℂ)]
        exact Set.mem_singleton _
      · rintro rfl
        exact ⟨IsLocalRing.closedPoint ℂ, rfl⟩
    rw [hrange_j, hrange_z]
    have h := OrbitLimits.chart_range_or_zero (K := ℂ) false p
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr h
  exact ⟨hzA, hjfA, hjtA, hcovA⟩

end HodgeAtoms

end
