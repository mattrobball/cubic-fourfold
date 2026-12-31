module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.separated
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.sectionwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.invariant_functions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.orbit_space_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.quotient_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.stable_image_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.unit_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.blowup_quotient.translation
import TauCeti.AlgebraicGeometry.Morphisms.Epi

/-!
# The overlap of two geometric quotients

Let the rank-one split torus act on a variety `V` and let `U₁` and `U₂` be stable opens with
geometric quotients. The images of `U₁ ⊓ U₂` in the two quotients are isomorphic, compatibly with
the quotient morphisms. The image of an affine stable open is affine.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁

/-- A function is fixed by a family of endomorphisms if its pullbacks to opens mapped into
themselves agree with it. -/
private def Fixed {Z : Scheme} {I : Type} (τ : I → (Z ⟶ Z)) {O : Z.Opens} (s : Γ(Z, O)) : Prop :=
  ∀ (u : I) (hO : O ≤ τ u ⁻¹ᵁ O), (τ u).appLE O O hO s = s

/-- The pullback of a function along an invariant morphism is fixed. -/
private theorem fixed_appLE {Z Y : Scheme} {I : Type} (τ : I → (Z ⟶ Z)) (r : Z ⟶ Y)
    (hr : ∀ u, τ u ≫ r = r) {W : Y.Opens} {O : Z.Opens} (hO : O ≤ r ⁻¹ᵁ W) (s : Γ(Y, W)) :
    Fixed τ (r.appLE W O hO s) := by
  intro u hle
  rw [← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]
  exact ConcreteCategory.congr_hom (appLE_congr_hom (hr u) _ _) s

variable {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K))
  [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)]

/-- The translations of a stable open are the restrictions of the translations. -/
theorem translation_openAction_ι [LocallyOfFiniteType v] [IsReduced V] (U : V.Opens)
    (stable : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U) (u : Kˣ) :
    let := openAction v U stable
    (translation (U.ι ≫ v) u).hom.left ≫ U.ι = U.ι ≫ (translation v u).hom.left := by
  let := openAction v U stable
  have hmod := openAction_equivariant v U stable
  have h1 : (translation (U.ι ≫ v) u).hom ≫ (Over.homMk U.ι rfl : Over.mk (U.ι ≫ v) ⟶ Over.mk v) =
      Over.homMk U.ι rfl ≫ (translation v u).hom := by
    rw [translation_eq, translation_eq]
    exact TauCeti.translation_hom_comp _ _
  exact congrArg Over.Hom.left h1

variable [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
  (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))

/-- The restriction of a geometric quotient `pi : U ⟶ Q` to the image `O` of a stable open `W`, as a
morphism from `Z = U ⊓ W`: it is a quotient map, injective on functions, invariant, its functions
are the fixed functions, and stable opens contain its fibres with each of their points. -/
private theorem restricted_quotient (U W Z : V.Opens) (hZU : Z ≤ U)
    (hZ : ∀ x ∈ U, x ∈ W → x ∈ Z)
    (stable : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    (stableW : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ W → (u • x).val ∈ W)
    {Q : Scheme} (q : Q ⟶ Spec (CommRingCat.of K)) (pi : Over.mk (U.ι ≫ v) ⟶ Over.mk q)
    (geometric : (quotients v normal).2.2.1 U stable q pi)
    (O : Q.Opens) (hO : (O : Set Q) = pi.left '' {x : U.toScheme | x.val ∈ W})
    (r : Z.toScheme ⟶ O.toScheme) (hr : r ≫ O.ι = V.homOfLE hZU ≫ pi.left)
    (τ : Kˣ → (Z.toScheme ⟶ Z.toScheme))
    (hτ : ∀ u, τ u ≫ Z.ι = Z.ι ≫ (translation v u).hom.left) :
    Topology.IsQuotientMap r ∧ (∀ E, Function.Injective (r.app E)) ∧ (∀ u, τ u ≫ r = r) ∧
      (∀ E (s : Γ(Z, r ⁻¹ᵁ E)), Fixed τ s → ∃ t, r.app E t = s) ∧
      ∀ W' : V.Opens, (let := action v
        ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ W' → (u • x).val ∈ W') →
        ∀ x y, r x = r y → Z.ι x ∈ W' → Z.ι y ∈ W' := by
  let actU := openAction v U stable
  have hgeo := (quotients_geometric_iff v normal U stable q pi).1 geometric
  obtain ⟨-, -, -, -, inv, hq, -, hiso⟩ := hgeo
  have hsec := invariantFunctions_sectionwise 𝐆 (Over.mk (U.ι ≫ v)) (Over.mk q) pi
    (congrArg Over.Hom.left inv) hiso
  have hw : V.homOfLE hZU ≫ U.ι = Z.ι := V.homOfLE_ι hZU
  have hval : ∀ z, U.ι (V.homOfLE hZU z) = Z.ι z := fun z =>
    congrArg (fun k : Z.toScheme ⟶ V => k z) hw
  have hj : ∀ x, pi.left x ∈ Set.range O.ι → x ∈ Set.range (V.homOfLE hZU) := by
    intro x hx
    rw [Scheme.Opens.range_ι, hO] at hx
    have h1 : x ∈ pi.left ⁻¹' (pi.left '' {x : U.toScheme | x.val ∈ W}) := hx
    rw [geometricQuotient_preimage_image_eq v normal U stable q pi geometric W stableW] at h1
    exact ⟨⟨x.val, hZ x.val x.2 h1⟩, U.ι.isOpenEmbedding.injective (hval ⟨x.val, hZ x.val x.2 h1⟩)⟩
  have hinj := fun E => (hsec E).1
  have hτU := translation_openAction_ι v U stable
  have hτj : ∀ u, τ u ≫ V.homOfLE hZU =
      V.homOfLE hZU ≫ (translation (U.ι ≫ v) u).hom.left := by
    intro u
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, hw, hτ, hτU, ← Category.assoc, hw]
  have hτp : ∀ u, (translation (U.ι ≫ v) u).hom.left ≫ pi.left = pi.left := fun u =>
    congrArg Over.Hom.left (translation_comp_of_invariant (U.ι ≫ v) pi inv u)
  refine ⟨isQuotientMap_of_square r O.ι (V.homOfLE hZU) pi.left hr hj hq,
    app_injective_of_square r O.ι (V.homOfLE hZU) pi.left hr hj hinj, fun u => ?_,
    fun E s hs => ?_, fun W' stable' x y hxy hx => ?_⟩
  · rw [← cancel_mono O.ι, Category.assoc, hr, ← Category.assoc, hτj, Category.assoc, hτp]
  · have hbij := appLE_bijective_of_square r O.ι (V.homOfLE hZU) pi.left hr hj E
    obtain ⟨s', rfl⟩ := hbij.2 s
    refine exists_app_eq_of_square r O.ι (V.homOfLE hZU) pi.left hr E s' ?_
    have hle : ∀ u, pi.left ⁻¹ᵁ O.ι ''ᵁ E ≤
        (translation (U.ι ≫ v) u).hom.left ⁻¹ᵁ pi.left ⁻¹ᵁ O.ι ''ᵁ E := fun u x hx => by
      have h1 : pi.left ((translation (U.ι ≫ v) u).hom.left x) = pi.left x :=
        congrArg (fun k : U.toScheme ⟶ Q => k x) (hτp u)
      change pi.left ((translation (U.ι ≫ v) u).hom.left x) ∈ O.ι ''ᵁ E
      rw [h1]
      exact hx
    have hagree := sectionsAgree_of_translation (U.ι ≫ v) s' hle fun u => hbij.1 (?_)
    · refine (hsec (O.ι ''ᵁ E)).2 s' ?_
      rw [Scheme.Hom.app_eq_appLE]
      exact (sectionsAgree_iff _ _ s').1 hagree _ _ _
    have hleE : r ⁻¹ᵁ E ≤ τ u ⁻¹ᵁ r ⁻¹ᵁ E := fun z hz => by
      have h1 : O.ι (r (τ u z)) = O.ι (r z) := by
        have h2 : (τ u ≫ r) ≫ O.ι = r ≫ O.ι := by
          rw [Category.assoc, hr, ← Category.assoc, hτj, Category.assoc, hτp]
        exact congrArg (fun k : Z.toScheme ⟶ Q => k z) h2
      change r (τ u z) ∈ E
      rw [O.ι.isOpenEmbedding.injective h1]
      exact hz
    refine Eq.trans ?_ (hs u hleE)
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
    exact ConcreteCategory.congr_hom (appLE_congr_hom (hτj u).symm _ _) s'
  · have h1 : pi.left (V.homOfLE hZU x) = pi.left (V.homOfLE hZU y) := by
      have h2 : ∀ z, O.ι (r z) = pi.left (V.homOfLE hZU z) := fun z =>
        congrArg (fun k : Z.toScheme ⟶ Q => k z) hr
      rw [← h2, ← h2, hxy]
    have h3 : V.homOfLE hZU y ∈ pi.left ⁻¹' (pi.left '' {x : U.toScheme | x.val ∈ W'}) :=
      ⟨V.homOfLE hZU x, by rw [← hval] at hx; exact hx, h1⟩
    rw [geometricQuotient_preimage_image_eq v normal U stable q pi geometric W' stable'] at h3
    rw [← hval]
    exact h3

/-- Let the rank-one split torus act on a normal variety `V` and let `U₁` and `U₂` be stable opens
with geometric quotients `Q₁` and `Q₂`. The images of `U₁ ⊓ U₂` in `Q₁` and `Q₂` are isomorphic
over the base, compatibly with the quotient morphisms. -/
theorem exists_overlap_iso (U₁ U₂ : V.Opens)
    (stable₁ : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U₁ → (u • x).val ∈ U₁)
    (stable₂ : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U₂ → (u • x).val ∈ U₂)
    {Q₁ Q₂ : Scheme} (q₁ : Q₁ ⟶ Spec (CommRingCat.of K)) (q₂ : Q₂ ⟶ Spec (CommRingCat.of K))
    (pi₁ : Over.mk (U₁.ι ≫ v) ⟶ Over.mk q₁) (pi₂ : Over.mk (U₂.ι ≫ v) ⟶ Over.mk q₂)
    (geometric₁ : (quotients v normal).2.2.1 U₁ stable₁ q₁ pi₁)
    (geometric₂ : (quotients v normal).2.2.1 U₂ stable₂ q₂ pi₂)
    (O₁ : Q₁.Opens) (hO₁ : (O₁ : Set Q₁) = pi₁.left '' {x : U₁.toScheme | x.val ∈ U₂})
    (O₂ : Q₂.Opens) (hO₂ : (O₂ : Set Q₂) = pi₂.left '' {x : U₂.toScheme | x.val ∈ U₁})
    (r₁ : (U₁ ⊓ U₂).toScheme ⟶ O₁.toScheme) (hr₁ : r₁ ≫ O₁.ι = V.homOfLE inf_le_left ≫ pi₁.left)
    (r₂ : (U₁ ⊓ U₂).toScheme ⟶ O₂.toScheme)
    (hr₂ : r₂ ≫ O₂.ι = V.homOfLE inf_le_right ≫ pi₂.left) :
    ∃ θ : Over.mk (O₁.ι ≫ q₁) ≅ Over.mk (O₂.ι ≫ q₂), r₁ ≫ θ.hom.left = r₂ := by
  have stableZ : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U₁ ⊓ U₂ → (u • x).val ∈ U₁ ⊓ U₂ :=
    fun u x hx => ⟨stable₁ u x hx.1, stable₂ u x hx.2⟩
  let actZ := openAction v (U₁ ⊓ U₂) stableZ
  let τ : Kˣ → ((U₁ ⊓ U₂).toScheme ⟶ (U₁ ⊓ U₂).toScheme) := fun u =>
    (translation ((U₁ ⊓ U₂).ι ≫ v) u).hom.left
  have hτ : ∀ u, τ u ≫ (U₁ ⊓ U₂).ι = (U₁ ⊓ U₂).ι ≫ (translation v u).hom.left :=
    translation_openAction_ι v (U₁ ⊓ U₂) stableZ
  obtain ⟨hq₁, hinj₁, hinv₁, hfix₁, hfib₁⟩ := restricted_quotient v normal U₁ U₂ (U₁ ⊓ U₂)
    inf_le_left (fun x h₁ h₂ => ⟨h₁, h₂⟩) stable₁ stable₂ q₁ pi₁ geometric₁ O₁ hO₁ r₁ hr₁ τ hτ
  obtain ⟨hq₂, hinj₂, hinv₂, hfix₂, hfib₂⟩ := restricted_quotient v normal U₂ U₁ (U₁ ⊓ U₂)
    inf_le_right (fun x h₂ h₁ => ⟨h₁, h₂⟩) stable₂ stable₁ q₂ pi₂ geometric₂ O₂ hO₂ r₂ hr₂ τ hτ
  -- the preimages of opens under an invariant morphism are stable
  have hst : ∀ {T : Scheme} (r : (U₁ ⊓ U₂).toScheme ⟶ T), (∀ u, τ u ≫ r = r) → ∀ E : T.Opens,
      let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ (U₁ ⊓ U₂).ι ''ᵁ r ⁻¹ᵁ E →
        (u • x).val ∈ (U₁ ⊓ U₂).ι ''ᵁ r ⁻¹ᵁ E := by
    intro T r hr E _ u x
    rintro ⟨z, hz, hzx⟩
    refine ⟨τ u z, ?_, ?_⟩
    · change r (τ u z) ∈ E
      rw [show r (τ u z) = r z from congrArg (fun k : (U₁ ⊓ U₂).toScheme ⟶ T => k z) (hr u)]
      exact hz
    · rw [translation_apply, ← hzx]
      exact congrArg (fun k : (U₁ ⊓ U₂).toScheme ⟶ V => k z) (hτ u)
  have hsep : ∀ {T T' : Scheme} (r : (U₁ ⊓ U₂).toScheme ⟶ T) (r' : (U₁ ⊓ U₂).toScheme ⟶ T'),
      (∀ u, τ u ≫ r' = r') →
      (∀ W' : V.Opens, (let := action v
        ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ W' → (u • x).val ∈ W') →
        ∀ x y, r x = r y → (U₁ ⊓ U₂).ι x ∈ W' → (U₁ ⊓ U₂).ι y ∈ W') →
      ∀ x y, r x = r y → r' x = r' y := by
    intro T T' r r' hr' hfib
    have h1 : ∀ x y, r x = r y → ∀ E : T'.Opens, r' x ∈ E → r' y ∈ E := by
      intro x y hxy E hx
      obtain ⟨z, hz, hzy⟩ := hfib ((U₁ ⊓ U₂).ι ''ᵁ r' ⁻¹ᵁ E) (hst r' hr' E) x y hxy ⟨x, hx, rfl⟩
      rw [(U₁ ⊓ U₂).ι.isOpenEmbedding.injective hzy] at hz
      exact hz
    intro x y hxy
    refine (inseparable_iff_forall_isOpen.mpr fun E hE => ?_).eq
    exact ⟨h1 x y hxy ⟨E, hE⟩, h1 y x hxy.symm ⟨E, hE⟩⟩
  obtain ⟨e, he⟩ := exists_iso_of_isQuotientMap r₁ r₂ hq₁ hq₂ hinj₁ hinj₂
    (fun W E hE s => hfix₁ E _ (fixed_appLE τ r₂ hinv₂ hE s))
    (fun W E hE s => hfix₂ E _ (fixed_appLE τ r₁ hinv₁ hE s))
    (fun x y => ⟨hsep r₁ r₂ hinv₂ hfib₁ x y, hsep r₂ r₁ hinv₁ hfib₂ x y⟩)
  have hover : e.hom ≫ O₂.ι ≫ q₂ = O₁.ι ≫ q₁ := by
    have hs₁ : Surjective r₁ := ⟨hq₁.surjective⟩
    have he₁ : Epi r₁ := Scheme.Hom.epi_of_surjective_of_app_injective r₁ hinj₁
    have h1 : pi₁.left ≫ q₁ = U₁.ι ≫ v := Over.w pi₁
    have h2 : pi₂.left ≫ q₂ = U₂.ι ≫ v := Over.w pi₂
    rw [← cancel_epi r₁, ← Category.assoc, he, ← Category.assoc, hr₂, Category.assoc, h2,
      ← Category.assoc r₁, hr₁, Category.assoc, h1, ← Category.assoc, ← Category.assoc,
      V.homOfLE_ι, V.homOfLE_ι]
  exact ⟨Over.isoMk e hover, he⟩

omit [IsAlgClosed K] in
/-- The multiplicative group acts through the rank-one split torus. An invariant morphism is
invariant for this action. -/
private theorem scalarRestriction_comp_of_invariant {G H : Over (Spec (CommRingCat.of K))}
    [GrpObj G] [GrpObj H] (φ : H ⟶ G) [IsMonHom φ] {X Y : Over (Spec (CommRingCat.of K))}
    [ModObj G X] (p : X ⟶ Y) (hp : γ[G, X] ≫ p = snd G X ≫ p) :
    (Mod.scalarRestriction φ X).smul ≫ p = snd H X ≫ p := by
  change (φ ▷ X ≫ γ[G, X]) ≫ p = _
  rw [Category.assoc, hp, whiskerRight_snd_assoc]

omit [IsAlgClosed K] in
/-- A function whose pullbacks along the action and the second projection agree is fixed by
translations. -/
private theorem translation_appTop_of_invariant {G X : Over (Spec (CommRingCat.of K))} [GrpObj G]
    [ModObj G X] (t : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ G) (a : Γ(X.left, ⊤))
    (ha : (γ[G, X]).left.appTop a = (snd G X).left.appTop a) :
    (TauCeti.translation X t).hom.left.appTop a = a := by
  let l : X ⟶ G ⊗ X := lift (toUnit X ≫ t) (𝟙 X)
  have h1 : (TauCeti.translation X t).hom = l ≫ γ[G, X] := by
    rw [← Category.id_comp (TauCeti.translation X t).hom, TauCeti.comp_translation_hom,
      Hom.smul_def]
  have h2 : l ≫ snd G X = 𝟙 X := lift_snd _ _
  have h3 : (l ≫ γ[G, X]).left.appTop a = (l ≫ snd G X).left.appTop a := by
    rw [Over.comp_left, Over.comp_left, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ha]
  rw [h1, h3, h2, Over.id_left, Scheme.Hom.id_appTop]
  rfl

omit [IsIntegral V] [IsSeparated v] [QuasiCompact v] in
/-- The inclusion of a stable open into a larger stable open is equivariant. -/
private theorem openAction_homOfLE (U W : V.Opens) (hWU : W ≤ U)
    (stable : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    (stableW : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ W → (u • x).val ∈ W)
    (k : Over.mk (W.ι ≫ v) ⟶ Over.mk (U.ι ≫ v)) (hk : k.left = V.homOfLE hWU) :
    (openAction v W stableW).smul ≫ k = (𝐆 ◁ k) ≫ (openAction v U stable).smul := by
  let iU : Over.mk (U.ι ≫ v) ⟶ Over.mk v := Over.homMk U.ι rfl
  let iW : Over.mk (W.ι ≫ v) ⟶ Over.mk v := Over.homMk W.ι rfl
  have hkU : k ≫ iU = iW := by
    apply Over.OverMorphism.ext
    change k.left ≫ U.ι = W.ι
    rw [hk, V.homOfLE_ι]
  have hmono : Mono iU := Over.mono_of_mono_left iU
  have h1 : (openAction v U stable).smul ≫ iU = (𝐆 ◁ iU) ≫ γ[𝐆, Over.mk v] :=
    openActionMap_fac v U stable
  have h2 : (openAction v W stableW).smul ≫ iW = (𝐆 ◁ iW) ≫ γ[𝐆, Over.mk v] :=
    openActionMap_fac v W stableW
  rw [← cancel_mono iU, Category.assoc, Category.assoc, h1, hkU, h2, ← hkU,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- Let the rank-one split torus act on a normal variety `V` and let `U` be a stable open with a
geometric quotient `pi : U ⟶ Q`. The image in `Q` of an affine stable open `W` contained in `U` is
an affine open whose preimage is `W`. -/
theorem exists_isAffineOpen_stable_image [CharZero K] (U W : V.Opens) (hWU : W ≤ U)
    (stable : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    (stableW : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ W → (u • x).val ∈ W) (hW : IsAffineOpen W)
    {Q : Scheme} (q : Q ⟶ Spec (CommRingCat.of K)) (pi : Over.mk (U.ι ≫ v) ⟶ Over.mk q)
    (geometric : (quotients v normal).2.2.1 U stable q pi) :
    ∃ D : Q.Opens, IsAffineOpen D ∧ pi.left ⁻¹ᵁ D = U.ι ⁻¹ᵁ W := by
  have hgeo := (quotients_geometric_iff v normal U stable q pi).1 geometric
  have hqf : LocallyOfFiniteType q := hgeo.2.2.1
  have hinvU := hgeo.2.2.2.2.choose
  let D : Q.Opens := ⟨pi.left '' {x : U.toScheme | x.val ∈ W},
    geometricQuotient_stable_image_isOpen v normal U stable q pi geometric W stableW⟩
  have hpre : pi.left ⁻¹ᵁ D = U.ι ⁻¹ᵁ W := TopologicalSpace.Opens.ext
    (geometricQuotient_preimage_image_eq v normal U stable q pi geometric W stableW)
  refine ⟨D, ?_, hpre⟩
  have hrange : Set.range (V.homOfLE hWU ≫ pi.left) ⊆ Set.range D.ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    exact ⟨V.homOfLE hWU z, (congrArg (· ∈ W) (V.homOfLE_apply hWU z)).mpr z.2, rfl⟩
  let r : W.toScheme ⟶ D.toScheme := IsOpenImmersion.lift D.ι (V.homOfLE hWU ≫ pi.left) hrange
  have hr : r ≫ D.ι = V.homOfLE hWU ≫ pi.left := IsOpenImmersion.lift_fac _ _ _
  let actU := openAction v U stable
  let actW := openAction v W stableW
  obtain ⟨hquot, hinj, -, hfix, -⟩ := restricted_quotient v normal U W W hWU (fun _ _ h => h)
    stable stableW q pi geometric D rfl r hr (fun u => (translation (W.ι ≫ v) u).hom.left)
    (translation_openAction_ι v W stableW)
  let k : Over.mk (W.ι ≫ v) ⟶ Over.mk (U.ι ≫ v) := Over.homMk (V.homOfLE hWU) (by
    change V.homOfLE hWU ≫ U.ι ≫ v = W.ι ≫ v
    rw [← Category.assoc, V.homOfLE_ι])
  let jD : Over.mk (D.ι ≫ q) ⟶ Over.mk q := Over.homMk D.ι rfl
  let π : Over.mk (W.ι ≫ v) ⟶ Over.mk (D.ι ≫ q) := Over.homMk r (by
    change r ≫ D.ι ≫ q = W.ι ≫ v
    have h1 : pi.left ≫ q = U.ι ≫ v := Over.w pi
    rw [← Category.assoc, hr, Category.assoc, h1, ← Category.assoc, V.homOfLE_ι])
  have hπD : π ≫ jD = k ≫ pi := Over.OverMorphism.ext hr
  have hmono : Mono jD := Over.mono_of_mono_left jD
  have hinvW : γ[𝐆, Over.mk (W.ι ≫ v)] ≫ π = snd 𝐆 (Over.mk (W.ι ≫ v)) ≫ π := by
    rw [← cancel_mono jD, Category.assoc, Category.assoc, hπD, ← Category.assoc,
      openAction_homOfLE v U W hWU stable stableW k rfl, Category.assoc, hinvU, ← Category.assoc,
      whiskerLeft_snd, Category.assoc]
  let act𝔾 := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (W.ι ≫ v))
  have haff : IsAffine (Over.mk (W.ι ≫ v)).left := hW
  have hlft : LocallyOfFiniteType (Over.mk (W.ι ≫ v)).hom :=
    inferInstanceAs (LocallyOfFiniteType (W.ι ≫ v))
  have hlftD : LocallyOfFiniteType (Over.mk (D.ι ≫ q)).hom :=
    inferInstanceAs (LocallyOfFiniteType (D.ι ≫ q))
  refine isAffine_of_orbitSpace K (Over.mk (W.ι ≫ v)) (Over.mk (D.ι ≫ q)) π
    (scalarRestriction_comp_of_invariant _ π hinvW) hquot.surjective (hinj ⊤) fun a ha => ?_
  refine hfix ⊤ a fun u hO => ?_
  obtain ⟨t, ht, -⟩ := exists_groupPoint_of_unit K u
  have h1 := translation_appTop_of_invariant t a ha
  rw [translation_gmToSplit K (W.ι ≫ v) t u ((ht K).trans (Units.ext rfl))] at h1
  exact (ConcreteCategory.congr_hom (Scheme.Hom.appLE_eq_app _) a).trans h1

/-- Let the rank-one split torus act on a normal variety `V` and let `U` be a stable open with a
geometric quotient `pi : U ⟶ Q`. If `U` is covered by affine stable opens, then `pi` is affine. -/
theorem isAffineHom_of_stable_cover [CharZero K] (U : V.Opens)
    (stable : let := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    {Q : Scheme} (q : Q ⟶ Spec (CommRingCat.of K)) (pi : Over.mk (U.ι ≫ v) ⟶ Over.mk q)
    (geometric : (quotients v normal).2.2.1 U stable q pi)
    (cover : ∀ x ∈ U, ∃ W : V.Opens, x ∈ W ∧ W ≤ U ∧ IsAffineOpen W ∧
      (let := action v
        ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ W → (u • x).val ∈ W)) :
    IsAffineHom pi.left := by
  have hq : Topology.IsQuotientMap pi.left :=
    ((quotients_geometric_iff v normal U stable q pi).1 geometric).2.2.2.2.choose_spec.1
  refine isAffineHom_of_forall_exists_isAffineOpen _ fun y => ?_
  obtain ⟨x, rfl⟩ := hq.surjective y
  obtain ⟨W, hxW, hWU, hW, stableW⟩ := cover x.val x.2
  obtain ⟨D, hD, hpre⟩ :=
    exists_isAffineOpen_stable_image v normal U W hWU stable stableW hW q pi geometric
  have hx : x ∈ pi.left ⁻¹ᵁ D := by
    rw [hpre]
    exact hxW
  refine ⟨D, hx, hD, ?_⟩
  rw [hpre]
  exact hW.preimage_of_isOpenImmersion U.ι (by rwa [Scheme.Opens.opensRange_ι])

end HodgeAtoms
