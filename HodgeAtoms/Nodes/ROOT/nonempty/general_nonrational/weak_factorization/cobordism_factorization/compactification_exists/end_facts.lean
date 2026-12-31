module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.quasiElementary
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.quasi_elementary

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial K))) 𝐒

/-- The image of an equivariant morphism is stable under translation by units. -/
theorem smul_mem_range_of_isModHom {V : Scheme} (v : V ⟶ 𝐒) [LocallyOfFiniteType v]
    [ModObj 𝐆 (Over.mk v)] {L : Over 𝐒} [ModObj 𝐆 L] (k : L ⟶ Over.mk v) [IsModHom 𝐆 k] :
    letI := action v
    ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ Set.range k.left ↔
      (u • x).val ∈ Set.range k.left := by
  let := action v
  have h1 : ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ Set.range k.left →
      (u • x).val ∈ Set.range k.left := by
    rintro u x ⟨t, ht⟩
    refine ⟨(TauCeti.translation L (pointsEquiv.symm u)).hom.left t, ?_⟩
    have h2 : (TauCeti.translation L (pointsEquiv.symm u)).hom ≫ k =
        k ≫ (translation v u).hom := by
      rw [translation_eq]
      exact TauCeti.translation_hom_comp _ _
    rw [translation_apply, ← ht]
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      ((congrArg (fun f : L ⟶ Over.mk v => f.left t) h2).trans (Scheme.Hom.comp_apply _ _ _))
  refine fun u x => ⟨h1 u x, fun h => ?_⟩
  have h2 := h1 u⁻¹ _ h
  rwa [inv_smul_smul] at h2

/-- An equivariant open immersion identifies its source with its image, with the restricted
action. -/
theorem exists_openAction_iso {V : Scheme} (v : V ⟶ 𝐒) [LocallyOfFiniteType v]
    [ModObj 𝐆 (Over.mk v)] {P : Over 𝐒} [ModObj 𝐆 P] (m : P ⟶ Over.mk v) [IsModHom 𝐆 m]
    [IsOpenImmersion m.left] (U : V.Opens) (hU : (U : Set V) = Set.range m.left)
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U) :
    ∃ n : Over.mk (U.ι ≫ v) ⟶ P, IsIso n.left ∧ n ≫ m = Over.homMk U.ι rfl ∧
      (letI := openAction v U stable;
        γ[𝐆, Over.mk (U.ι ≫ v)] ≫ n = (𝐆 ◁ n) ≫ γ[𝐆, P]) := by
  let actU := openAction v U stable
  let iU : Over.mk (U.ι ≫ v) ⟶ Over.mk v := Over.homMk U.ι rfl
  have hiU : IsModHom 𝐆 iU := openAction_equivariant v U stable
  let nl : U.toScheme ⟶ P.left := IsOpenImmersion.lift m.left U.ι (by
    rw [Scheme.Opens.range_ι, hU])
  have hnl : nl ≫ m.left = U.ι := IsOpenImmersion.lift_fac _ _ _
  let nr : P.left ⟶ U.toScheme := IsOpenImmersion.lift U.ι m.left (by
    rw [Scheme.Opens.range_ι, hU])
  have hnr : nr ≫ U.ι = m.left := IsOpenImmersion.lift_fac _ _ _
  have h12 : nl ≫ nr = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, hnr, hnl, Category.id_comp]
  have h21 : nr ≫ nl = 𝟙 _ := by
    rw [← cancel_mono m.left, Category.assoc, hnl, Category.id_comp]
    exact hnr
  let n : Over.mk (U.ι ≫ v) ⟶ P := Over.homMk nl (by
    change nl ≫ P.hom = U.ι ≫ v
    rw [← hnl, Category.assoc]
    exact congrArg (nl ≫ ·) (Over.w m).symm)
  have hnm : n ≫ m = iU := by ext1; exact hnl
  have hmm : Mono m := Over.mono_of_mono_left m
  have hm1 : γ[𝐆, P] ≫ m = (𝐆 ◁ m) ≫ γ[𝐆, Over.mk v] := IsModHom.smul_hom
  have hm2 : γ[𝐆, Over.mk (U.ι ≫ v)] ≫ iU = (𝐆 ◁ iU) ≫ γ[𝐆, Over.mk v] := IsModHom.smul_hom
  refine ⟨n, ⟨nr, h12, h21⟩, hnm, ?_⟩
  rw [← cancel_mono m, Category.assoc, hnm, hm2, Category.assoc, hm1, ← Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, hnm]

/-- The image of an equivariant open immersion of a scheme with an affine invariant morphism to a
separated scheme is quasi-elementary. -/
theorem quasiElementary_range {V : Scheme} (v : V ⟶ 𝐒) [IsSeparated v] [LocallyOfFiniteType v]
    [ModObj 𝐆 (Over.mk v)] {L : Over 𝐒} [ModObj 𝐆 L] (k : L ⟶ Over.mk v) [IsModHom 𝐆 k]
    [IsOpenImmersion k.left] {Q : Over 𝐒} [IsSeparated Q.hom] (p : L ⟶ Q) [IsAffineHom p.left]
    (hp : γ[𝐆, L] ≫ p = snd 𝐆 L ≫ p) (D : V.Opens) [IsIntegral D.toScheme]
    [QuasiCompact (D.ι ≫ v)] (hD : (D : Set V) = Set.range k.left)
    (normalD : ∀ x : D.toScheme, IsIntegrallyClosed (D.toScheme.presheaf.stalk x))
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ D → (u • x).val ∈ D) :
    letI := openAction v D stable
    quasiElementary (D.ι ≫ v) normalD := by
  let actD := openAction v D stable
  obtain ⟨n, hn, -, hnγ⟩ := exists_openAction_iso v k D hD stable
  have haff : IsAffineHom (n ≫ p).left := by
    rw [Over.comp_left]
    infer_instance
  refine quasiElementary_of_isAffineHom (D.ι ≫ v) normalD Q (n ≫ p) ?_
  rw [← Category.assoc, hnγ, Category.assoc, hp, whiskerLeft_snd_assoc]

/-- If the action on `L` extends to a contraction of `L` onto a section `s` along the coordinate at
the end `e`, then the points of the image of an equivariant open immersion `k` of `L` have their
limit at `e` in the image of the section. -/
@[blueprint "end_limit_of_contraction"]
theorem exists_limit_of_contraction {V : Scheme} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v]
    [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x)) [ModObj 𝐆 (Over.mk v)]
    {L X : Over 𝐒} [ModObj 𝐆 L] (k : L ⟶ Over.mk v) [IsModHom 𝐆 k] [IsOpenImmersion k.left]
    (p : L ⟶ X) (s : X ⟶ L) (c : 𝐀 ⊗ L ⟶ L) (e : Bool)
    (hc : (OrbitLimits.construction v normal).val.1 e ▷ L ≫ c = γ[𝐆, L])
    (h0 : ((λ_ L).inv ≫ (OrbitLimits.construction v normal).val.2.1 ▷ L) ≫ c = p ≫ s)
    (x : closedPoints V) (hx : x.val ∈ Set.range k.left) :
    ∃ y : closedPoints V, (OrbitLimits.construction v normal).val.2.2.2.2.2.1 e x y ∧
      y.val ∈ Set.range (s ≫ k).left := by
  let ξ : 𝟙_ (Over 𝐒) ⟶ Over.mk v := (closedPointEquiv v).symm x
  have hξx : ξ.left (IsLocalRing.closedPoint K) = x.val := by
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
  have hrange : Set.range ξ.left ⊆ Set.range k.left := by
    rintro _ ⟨t, rfl⟩
    have ht : t = IsLocalRing.closedPoint K := Subsingleton.elim (α := PrimeSpectrum K) _ _
    rw [ht, hξx]
    exact hx
  let ζl : (𝟙_ (Over 𝐒)).left ⟶ L.left := IsOpenImmersion.lift k.left ξ.left hrange
  have hζl : ζl ≫ k.left = ξ.left := IsOpenImmersion.lift_fac _ _ _
  let ζ : 𝟙_ (Over 𝐒) ⟶ L := Over.homMk ζl (by
    rw [← Over.w k, ← Category.assoc, hζl]
    exact Over.w ξ)
  have hζ : ζ ≫ k = ξ := by ext1; exact hζl
  have hk : γ[𝐆, L] ≫ k = (𝐆 ◁ k) ≫ γ[𝐆, Over.mk v] := IsModHom.smul_hom
  set j := (OrbitLimits.construction v normal).val.1 e with hjdef
  set z0 := (OrbitLimits.construction v normal).val.2.1 with hz0def
  let f : 𝐀 ⟶ Over.mk v := lift (𝟙 𝐀) (toUnit 𝐀 ≫ ζ) ≫ c ≫ k
  have H1 : j ≫ f = orbit v x := by
    have h1 : j ≫ f = lift (𝟙 𝐆) (toUnit 𝐆 ≫ ζ) ≫ (j ▷ L) ≫ c ≫ k := by
      change j ≫ lift (𝟙 𝐀) (toUnit 𝐀 ≫ ζ) ≫ c ≫ k = _
      rw [← Category.assoc, comp_lift, lift_whiskerRight_assoc, Category.comp_id,
        Category.id_comp, ← Category.assoc j (toUnit 𝐀), comp_toUnit]
    have h2 : orbit v x = lift (𝟙 𝐆) (toUnit 𝐆 ≫ ξ) ≫ γ[𝐆, Over.mk v] := by
      rw [orbit_def, ← Category.id_comp (TauCeti.orbitMap 𝐆 _), TauCeti.comp_orbitMap,
        Hom.smul_def]
    rw [h1, h2, ← Category.assoc (j ▷ L), hc, hk, lift_whiskerLeft_assoc, Category.assoc, hζ]
  have H2 : z0 ≫ f = ζ ≫ p ≫ s ≫ k := by
    change z0 ≫ lift (𝟙 𝐀) (toUnit 𝐀 ≫ ζ) ≫ c ≫ k = _
    have h1 : z0 ≫ lift (𝟙 𝐀) (toUnit 𝐀 ≫ ζ) = ζ ≫ (λ_ L).inv ≫ z0 ▷ L := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp
      · simp
    rw [← Category.assoc, h1, Category.assoc, ← Category.assoc _ c, h0, Category.assoc]
  refine ⟨closedPointEquiv v (ζ ≫ p ≫ s ≫ k), ?_, ?_⟩
  · clear_value f
    clear hc h0
    revert H1 H2
    rw [hjdef, hz0def]
    clear hjdef hz0def j z0
    obtain ⟨dv, hdv, -⟩ := OrbitLimits.construction v normal
    subst hdv
    intro H1 H2
    exact ⟨⟨f, H1⟩, congrArg (closedPointEquiv v) H2⟩
  · refine ⟨(ζ ≫ p).left (IsLocalRing.closedPoint K), ?_⟩
    rw [closedPointEquiv_val]
    have h1 : ζ ≫ p ≫ s ≫ k = (ζ ≫ p) ≫ s ≫ k := (Category.assoc _ _ _).symm
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congrArg (fun g : 𝟙_ (Over 𝐒) ⟶ Over.mk v => g.left (IsLocalRing.closedPoint K)) h1.symm)

end HodgeAtoms
