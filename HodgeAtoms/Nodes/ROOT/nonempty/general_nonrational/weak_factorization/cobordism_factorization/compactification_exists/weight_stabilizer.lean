module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.translation_weight
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

/-- A unit fixing a closed point of an invariant open that carries an invertible function of weight
one is `1`. -/
theorem eq_one_of_smul_eq_of_weight_one {V : Scheme} (v : V ⟶ 𝐒) [LocallyOfFiniteType v]
    [ModObj 𝐆 (Over.mk v)] (A : V.Opens) (h : Γ(V, A)) (hbas : A ≤ V.basicOpen h)
    (hle : (snd 𝐆 (Over.mk v)).left ⁻¹ᵁ A ≤ (γ[𝐆, Over.mk v]).left ⁻¹ᵁ A)
    (hh : (γ[𝐆, Over.mk v]).left.appLE A ((snd 𝐆 (Over.mk v)).left ⁻¹ᵁ A) hle h =
      (fst 𝐆 (Over.mk v)).left.appLE ⊤ ((snd 𝐆 (Over.mk v)).left ⁻¹ᵁ A) le_top
          (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
        (snd 𝐆 (Over.mk v)).left.appLE A ((snd 𝐆 (Over.mk v)).left ⁻¹ᵁ A) le_rfl h) (u : Kˣ)
    (hinv : A ≤ (translation v u).hom.left ⁻¹ᵁ A) (x : closedPoints V) (hx : x.val ∈ A)
    (hu : letI := action v; u • x = x) : u = 1 := by
  let ξ : 𝟙_ (Over 𝐒) ⟶ Over.mk v := (closedPointEquiv v).symm x
  have hξx : closedPointEquiv v ξ = x := Equiv.apply_symm_apply _ _
  have hfix : ξ ≫ (translation v u).hom = ξ := by
    have h1 : ξ ≫ (translation v u).hom = pointsEquiv.symm u • ξ := by
      rw [translation_eq, TauCeti.comp_translation_hom, toUnit_unit, Category.id_comp]
    apply (closedPointEquiv v).injective
    rw [h1, hξx]
    exact hu
  have e : ⊤ ≤ ξ.left ⁻¹ᵁ A := by
    intro p _
    have hp : p = (IsLocalRing.closedPoint K) := Subsingleton.elim (α := PrimeSpectrum K) _ _
    subst hp
    change ξ.left (IsLocalRing.closedPoint K) ∈ A
    rw [← closedPointEquiv_val, hξx]
    exact hx
  have hcongr : ∀ (g : 𝐒 ⟶ V), g = ξ.left → ∀ e' : ⊤ ≤ g ⁻¹ᵁ A, g.appLE A ⊤ e' = ξ.left.appLE A ⊤ e := by
    rintro g rfl e'
    rfl
  have h2 := translation_appLE_of_weight_one v A h hle hh u hinv
  have h3 := congrArg (ξ.left.appLE A ⊤ e) h2
  have h4 : ξ.left.appLE A ⊤ e ((translation v u).hom.left.appLE A A hinv h) =
      ξ.left.appLE A ⊤ e h := by
    have hcomp : ξ.left ≫ (translation v u).hom.left = ξ.left := by
      rw [← Over.comp_left, hfix]
    have e2 : ⊤ ≤ (ξ.left ≫ (translation v u).hom.left) ⁻¹ᵁ A := by rw [hcomp]; exact e
    have h5 : (translation v u).hom.left.appLE A A hinv ≫ ξ.left.appLE A ⊤ e =
        (ξ.left ≫ (translation v u).hom.left).appLE A ⊤ e2 :=
      Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
    rw [hcongr _ hcomp] at h5
    exact ConcreteCategory.congr_hom h5 h
  have h6 : ξ.left.appLE A ⊤ e (V.presheaf.map (homOfLE le_top).op (v.appTop (read (u : K)))) =
      (Scheme.ΓSpecIso (CommRingCat.of K)).inv (u : K) := by
    have hid : ξ.left ≫ v = 𝟙 𝐒 := Over.w ξ
    have h7 : v.appTop ≫ V.presheaf.map (homOfLE (le_top : A ≤ ⊤)).op ≫ ξ.left.appLE A ⊤ e =
        𝟙 _ := by
      rw [Scheme.Hom.map_appLE]
      have h8 : v.appTop ≫ ξ.left.appLE ⊤ ⊤ le_top = (ξ.left ≫ v).appTop :=
        (congrArg (v.appTop ≫ ·) (Scheme.Hom.app_eq_appLE ξ.left).symm).trans
          (Scheme.Hom.comp_appTop _ _).symm
      rw [h8, hid, Scheme.Hom.id_appTop]
    exact ConcreteCategory.congr_hom h7 _
  rw [h4, map_mul, h6] at h3
  have hunit' : IsUnit h := by
    have h10 := Scheme.isUnit_res_of_le_basicOpen V h hbas
    have h11 : V.presheaf.map (homOfLE (hbas.trans (V.basicOpen_le h))).op h = h :=
      ConcreteCategory.congr_hom (V.presheaf.map_id _) h
    rwa [h11] at h10
  have hunit : IsUnit (ξ.left.appLE A ⊤ e h) := hunit'.map (ξ.left.appLE A ⊤ e).hom
  have h9 : (Scheme.ΓSpecIso (CommRingCat.of K)).inv (u : K) = 1 :=
    hunit.mul_right_cancel (h3.symm.trans (one_mul _).symm)
  have hinj : Function.Injective (Scheme.ΓSpecIso (CommRingCat.of K)).inv :=
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of K)).inv).1
  exact Units.ext (hinj (h9.trans (map_one _).symm))

/-- Let an equivariant open piece `W` of `V` map invariantly to `Y`, with invertible functions of
weight one over an open cover of `Y`. A unit whose translation fixes the image of a closed point of
`W` is `1`. -/
theorem eq_one_of_translation_fixes_of_weight_one_cover {V W : Scheme} (v : V ⟶ 𝐒) (w : W ⟶ 𝐒)
    [LocallyOfFiniteType w] [ModObj 𝐆 (Over.mk v)] [ModObj 𝐆 (Over.mk w)]
    (n : Over.mk w ⟶ Over.mk v) [IsModHom 𝐆 n] [IsOpenImmersion n.left] {Y : Over 𝐒}
    (p : Over.mk w ⟶ Y) (hp : γ[𝐆, Over.mk w] ≫ p = snd 𝐆 (Over.mk w) ≫ p)
    (H : ∀ y : Y.left, ∃ (A : Y.left.Opens) (h : Γ(W, p.left ⁻¹ᵁ A))
      (hle : (snd 𝐆 (Over.mk w)).left ⁻¹ᵁ (p.left ⁻¹ᵁ A) ≤
        (γ[𝐆, Over.mk w]).left ⁻¹ᵁ (p.left ⁻¹ᵁ A)), y ∈ A ∧ p.left ⁻¹ᵁ A ≤ W.basicOpen h ∧
      (γ[𝐆, Over.mk w]).left.appLE (p.left ⁻¹ᵁ A)
          ((snd 𝐆 (Over.mk w)).left ⁻¹ᵁ (p.left ⁻¹ᵁ A)) hle h =
        (fst 𝐆 (Over.mk w)).left.appLE ⊤ ((snd 𝐆 (Over.mk w)).left ⁻¹ᵁ (p.left ⁻¹ᵁ A)) le_top
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk w)).left.appLE (p.left ⁻¹ᵁ A)
            ((snd 𝐆 (Over.mk w)).left ⁻¹ᵁ (p.left ⁻¹ᵁ A)) le_rfl h)
    (a : closedPoints W) (u : Kˣ)
    (hfix : (translation v u).hom.left (n.left a.val) = n.left a.val) : u = 1 := by
  obtain ⟨A, h, hle, ha, hbas, hh⟩ := H (p.left a.val)
  have hn : (translation w u).hom ≫ n = n ≫ (translation v u).hom := by
    rw [translation_eq, translation_eq]
    exact TauCeti.translation_hom_comp _ _
  have hpt : (translation w u).hom.left a.val = a.val := by
    apply n.left.isOpenEmbedding.injective
    exact (congrArg (fun m : Over.mk w ⟶ Over.mk v => m.left a.val) hn).trans hfix
  have hpT : (translation w u).hom ≫ p = p := by
    have h1 := TauCeti.comp_translation_hom (𝟙 (Over.mk w))
      (pointsEquiv.symm u : 𝟙_ (Over 𝐒) ⟶ 𝐆)
    rw [Category.id_comp] at h1
    rw [translation_eq, h1]
    change (lift (toUnit _ ≫ pointsEquiv.symm u) (𝟙 _) ≫ γ[𝐆, Over.mk w]) ≫ p = p
    rw [Category.assoc, hp, lift_snd_assoc, Category.id_comp]
  have hinv : p.left ⁻¹ᵁ A ≤ (translation w u).hom.left ⁻¹ᵁ (p.left ⁻¹ᵁ A) := by
    intro t ht
    have h2 : p.left ((translation w u).hom.left t) = p.left t :=
      congrArg (fun m : Over.mk w ⟶ Y => m.left t) hpT
    change p.left ((translation w u).hom.left t) ∈ A
    rw [h2]
    exact ht
  refine eq_one_of_smul_eq_of_weight_one w (p.left ⁻¹ᵁ A) h hbas hle hh u hinv a ha ?_
  apply Subtype.ext
  exact (translation_apply w u a).trans hpt

end HodgeAtoms

end
