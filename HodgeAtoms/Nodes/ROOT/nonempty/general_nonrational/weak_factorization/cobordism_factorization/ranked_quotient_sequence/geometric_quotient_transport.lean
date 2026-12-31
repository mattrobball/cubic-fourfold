module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.overlap_isomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

section

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

omit [IsAlgClosed K] in
/-- A morphism compatible with the torus actions commutes with translations. -/
theorem translation_hom_comp_of_isModHom {V V' : Scheme.{0}} (v : V ⟶ 𝐒) (v' : V' ⟶ 𝐒)
    [ModObj 𝐆 (Over.mk v)] [ModObj 𝐆 (Over.mk v')] (m : Over.mk v' ⟶ Over.mk v)
    (hm : γ[𝐆, Over.mk v'] ≫ m = (𝐆 ◁ m) ≫ γ[𝐆, Over.mk v]) (u : Kˣ) :
    (translation v' u).hom ≫ m = m ≫ (translation v u).hom := by
  have key : ∀ {W : Scheme.{0}} (w : W ⟶ 𝐒) [ModObj 𝐆 (Over.mk w)],
      (translation w u).hom =
        lift (toUnit (Over.mk w) ≫ pointsEquiv.symm u) (𝟙 (Over.mk w)) ≫ γ[𝐆, Over.mk w] := by
    intro W w _
    rw [← Category.id_comp (translation w u).hom, translation, TauCeti.comp_translation_hom,
      Hom.smul_def]
  rw [key v', key v, Category.assoc, hm, lift_whiskerLeft_assoc, comp_lift_assoc,
    Category.id_comp, Category.comp_id, ← Category.assoc m, comp_toUnit]

/-- A geometric quotient of a stable open is one of every stable open of a variety with torus
action which is equivariantly isomorphic to it. -/
theorem geometricQuotient_of_equivariantIso
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] (U : V.Opens)
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    {V' : Scheme.{0}} (v' : V' ⟶ 𝐒)
    [IsIntegral V'] [IsSeparated v'] [LocallyOfFiniteType v'] [QuasiCompact v']
    (normal' : ∀ x : V', IsIntegrallyClosed (V'.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v')] (U' : V'.Opens)
    (stable' : letI := action v'
      ∀ (u : Kˣ) (x : closedPoints V'), x.val ∈ U' → (u • x).val ∈ U')
    (α : Over.mk (U'.ι ≫ v') ≅ Over.mk (U.ι ≫ v))
    (hα : (openAction v' U' stable').smul ≫ α.hom = (𝐆 ◁ α.hom) ≫ (openAction v U stable).smul)
    {Q : Scheme.{0}} (q : Q ⟶ 𝐒) (pi : Over.mk (U.ι ≫ v) ⟶ Over.mk q)
    (h : (quotients v normal).2.2.1 U stable q pi) :
    (quotients v' normal').2.2.1 U' stable' q (α.hom ≫ pi) := by
  let := openAction v U stable
  let := openAction v' U' stable'
  have : IsModHom 𝐆 α.hom := ⟨hα⟩
  rw [quotients_geometric_iff] at h ⊢
  obtain ⟨hQ1, hQ2, hQ3, hQ4, inv, htop, horb, hiso⟩ := h
  have : IsIso α.hom.left := inferInstanceAs (IsIso ((Over.forget 𝐒).map α.hom))
  have inv' : γ[𝐆, Over.mk (U'.ι ≫ v')] ≫ α.hom ≫ pi =
      snd 𝐆 (Over.mk (U'.ι ≫ v')) ≫ α.hom ≫ pi := by
    rw [← Category.assoc, show γ[𝐆, Over.mk (U'.ι ≫ v')] ≫ α.hom =
      (𝐆 ◁ α.hom) ≫ γ[𝐆, Over.mk (U.ι ≫ v)] from hα, Category.assoc, inv,
      whiskerLeft_snd_assoc]
  refine ⟨hQ1, hQ2, hQ3, hQ4, inv', ?_, ?_, ?_⟩
  · rw [Over.comp_left]
    exact htop.comp α.hom.left.homeomorph.isQuotientMap
  · let := action (U.ι ≫ v)
    let := action (U'.ι ≫ v')
    intro y
    obtain ⟨x, hx, horbit⟩ := horb y
    have hinvα : α.inv.left ≫ α.hom.left = 𝟙 _ := by
      rw [← Over.comp_left, α.inv_hom_id, Over.id_left]
    have hinvα' : α.hom.left ≫ α.inv.left = 𝟙 _ := by
      rw [← Over.comp_left, α.hom_inv_id, Over.id_left]
    have hαinv : ∀ z, α.hom.left (α.inv.left z) = z := fun z =>
      congrArg (fun k : U.toScheme ⟶ U.toScheme => k z) hinvα
    have hinvα2 : ∀ z, α.inv.left (α.hom.left z) = z := fun z =>
      congrArg (fun k : U'.toScheme ⟶ U'.toScheme => k z) hinvα'
    have hcl : ∀ {z : U'.toScheme}, z ∈ closedPoints U'.toScheme →
        α.hom.left z ∈ closedPoints U.toScheme := by
      intro z hz
      change IsClosed {α.hom.left z}
      rw [← Set.image_singleton]
      exact α.hom.left.homeomorph.isClosed_image.2 hz
    have hcl' : ∀ {z : U.toScheme}, z ∈ closedPoints U.toScheme →
        α.inv.left z ∈ closedPoints U'.toScheme := by
      intro z hz
      have : IsIso α.inv.left := inferInstanceAs (IsIso ((Over.forget 𝐒).map α.inv))
      change IsClosed {α.inv.left z}
      rw [← Set.image_singleton]
      exact α.inv.left.homeomorph.isClosed_image.2 hz
    let A : closedPoints U'.toScheme → closedPoints U.toScheme := fun z =>
      ⟨α.hom.left z.val, hcl z.property⟩
    have hA : ∀ (u : Kˣ) (z : closedPoints U'.toScheme), A (u • z) = u • A z := by
      intro u z
      apply Subtype.ext
      change α.hom.left (u • z).val = (u • A z).val
      rw [translation_apply (U'.ι ≫ v'), translation_apply (U.ι ≫ v)]
      exact congrArg (fun k : U'.toScheme ⟶ U.toScheme => k z.val)
        (congrArg Over.Hom.left
          (translation_hom_comp_of_isModHom (U.ι ≫ v) (U'.ι ≫ v') α.hom hα u))
    have hAinj : Function.Injective A := by
      intro z z' h
      apply Subtype.ext
      have := congrArg (fun w : closedPoints U.toScheme => α.inv.left w.val) h
      simpa [A, hinvα2] using this
    let x' : closedPoints U'.toScheme := ⟨α.inv.left x.val, hcl' x.property⟩
    have hAx : A x' = x := Subtype.ext (hαinv x.val)
    refine ⟨x', ?_, ?_⟩
    · change pi.left (α.hom.left (α.inv.left x.val)) = y.val
      rw [hαinv]
      exact hx
    · ext z
      have h1 : (α.hom ≫ pi).left z.val = y.val ↔ A z ∈ MulAction.orbit Kˣ x := by
        rw [← horbit]
        exact Iff.rfl
      refine h1.trans ?_
      constructor
      · rintro ⟨u, hu⟩
        refine ⟨u, hAinj ?_⟩
        change A (u • x') = A z
        rw [hA, hAx]
        exact hu
      · rintro ⟨u, rfl⟩
        refine ⟨u, ?_⟩
        change u • x = A (u • x')
        rw [hA, hAx]
  · have : IsModHom 𝐆 α.symm.hom := by
      refine ⟨?_⟩
      change γ[𝐆, Over.mk (U.ι ≫ v)] ≫ α.inv =
        (𝐆 ◁ α.inv) ≫ γ[𝐆, Over.mk (U'.ι ≫ v')]
      rw [← cancel_mono α.hom, Category.assoc, Category.assoc, α.inv_hom_id, Category.comp_id,
        show γ[𝐆, Over.mk (U'.ι ≫ v')] ≫ α.hom = (𝐆 ◁ α.hom) ≫ γ[𝐆, Over.mk (U.ι ≫ v)] from hα,
        ← Category.assoc, ← whiskerLeft_comp, α.inv_hom_id, whiskerLeft_id]
      exact (Category.id_comp _).symm
    obtain ⟨inv'', himp⟩ := invariantFunctions_isIso_of_equivariantIso (G := 𝐆)
      (w := U'.ι ≫ v') (w' := U.ι ≫ v) (q := q) α.symm pi inv
    exact himp hiso

/-- Two geometric quotients of the same stable open are isomorphic over it. -/
theorem exists_iso_of_geometricQuotients
    {V : Scheme.{0}} (v : V ⟶ 𝐒)
    [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] (U : V.Opens)
    (stable : letI := action v
      ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U)
    {Q₁ Q₂ : Scheme.{0}} (q₁ : Q₁ ⟶ 𝐒) (q₂ : Q₂ ⟶ 𝐒)
    (pi₁ : Over.mk (U.ι ≫ v) ⟶ Over.mk q₁) (pi₂ : Over.mk (U.ι ≫ v) ⟶ Over.mk q₂)
    (h₁ : (quotients v normal).2.2.1 U stable q₁ pi₁)
    (h₂ : (quotients v normal).2.2.1 U stable q₂ pi₂) :
    ∃ e : Q₁ ≅ Q₂, pi₁.left ≫ e.hom = pi₂.left ∧ e.hom ≫ q₂ = q₁ := by
  have hsurj : ∀ {Q : Scheme.{0}} (q : Q ⟶ 𝐒) (pi : Over.mk (U.ι ≫ v) ⟶ Over.mk q),
      (quotients v normal).2.2.1 U stable q pi →
      pi.left '' {x : U.toScheme | x.val ∈ U} = Set.univ := by
    intro Q q pi h
    rw [quotients_geometric_iff] at h
    obtain ⟨-, -, -, -, -, htop, -, -⟩ := h
    have : {x : U.toScheme | x.val ∈ U} = Set.univ := Set.eq_univ_of_forall fun x => x.2
    rw [this, Set.image_univ]
    exact htop.surjective.range_eq
  let O₁ : Q₁.Opens := ⊤
  let O₂ : Q₂.Opens := ⊤
  have hO₁ : (O₁ : Set Q₁) = pi₁.left '' {x : U.toScheme | x.val ∈ U} := (hsurj q₁ pi₁ h₁).symm
  have hO₂ : (O₂ : Set Q₂) = pi₂.left '' {x : U.toScheme | x.val ∈ U} := (hsurj q₂ pi₂ h₂).symm
  have hrange : ∀ {Q : Scheme.{0}} (k : (U ⊓ U).toScheme ⟶ Q),
      Set.range k ⊆ Set.range (⊤ : Q.Opens).ι := by
    intro Q k z _
    rw [Scheme.Opens.range_ι]
    trivial
  let r₁ := IsOpenImmersion.lift O₁.ι (V.homOfLE (inf_le_left : U ⊓ U ≤ U) ≫ pi₁.left) (hrange _)
  let r₂ := IsOpenImmersion.lift O₂.ι (V.homOfLE (inf_le_right : U ⊓ U ≤ U) ≫ pi₂.left) (hrange _)
  have hr₁ : r₁ ≫ O₁.ι = V.homOfLE inf_le_left ≫ pi₁.left := IsOpenImmersion.lift_fac _ _ _
  have hr₂ : r₂ ≫ O₂.ι = V.homOfLE inf_le_right ≫ pi₂.left := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨θ, hθ⟩ := exists_overlap_iso v normal U U stable stable q₁ q₂ pi₁ pi₂ h₁ h₂
    O₁ hO₁ O₂ hO₂ r₁ hr₁ r₂ hr₂
  let e : Q₁ ≅ Q₂ := Q₁.topIso.symm ≪≫ (Over.forget 𝐒).mapIso θ ≪≫ Q₂.topIso
  have hUU : U ≤ U ⊓ U := le_inf le_rfl le_rfl
  have hcancel : V.homOfLE hUU ≫ V.homOfLE (inf_le_left : U ⊓ U ≤ U) = 𝟙 _ := by
    rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl]
  have hcancel' : V.homOfLE hUU ≫ V.homOfLE (inf_le_right : U ⊓ U ≤ U) = 𝟙 _ := by
    rw [Scheme.homOfLE_homOfLE, Scheme.homOfLE_rfl]
  have htop : ∀ (Q : Scheme.{0}), Q.topIso.hom = (⊤ : Q.Opens).ι := fun Q => Q.topIso_hom
  have hr₁' : r₁ ≫ Q₁.topIso.hom = V.homOfLE inf_le_left ≫ pi₁.left := by rw [htop]; exact hr₁
  have hr₂' : r₂ ≫ Q₂.topIso.hom = V.homOfLE inf_le_right ≫ pi₂.left := by rw [htop]; exact hr₂
  have h12 : (V.homOfLE (inf_le_left : U ⊓ U ≤ U) ≫ pi₁.left) ≫ e.hom =
      V.homOfLE (inf_le_right : U ⊓ U ≤ U) ≫ pi₂.left := by
    rw [← hr₁', ← hr₂', ← hθ]
    simp only [e, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Over.forget_map,
      Category.assoc, Iso.hom_inv_id_assoc]
  refine ⟨e, ?_, ?_⟩
  · have := congrArg (V.homOfLE hUU ≫ ·) h12
    simpa only [Category.assoc, reassoc_of% hcancel, reassoc_of% hcancel'] using this
  · have hw : θ.hom.left ≫ O₂.ι ≫ q₂ = O₁.ι ≫ q₁ := Over.w θ.hom
    change (Q₁.topIso.inv ≫ θ.hom.left ≫ Q₂.topIso.hom) ≫ q₂ = q₁
    rw [Category.assoc, Category.assoc, htop Q₂, hw, show O₁.ι = Q₁.topIso.hom from (htop Q₁).symm,
      Iso.inv_hom_id_assoc]

end

end HodgeAtoms
