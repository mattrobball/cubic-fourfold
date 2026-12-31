module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of K))

/-- The value of the weight-one character of the rank-one torus at the point of a unit `u` is
`u`. -/
theorem pointsEquiv_symm_character (u : Kˣ) :
    (pointsEquiv.symm u : 𝟙_ (Over 𝐒) ⟶ 𝐆).left.appTop
      (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) = read (u : K) := by
  have eqToHom_appTop : ∀ {X Y : Scheme.{0}} (e : X = Y) (s : Γ(Y, ⊤)),
      (eqToHom e).appTop s = e.symm ▸ s := by
    intro X Y e s
    subst e
    simp
  let M := TauCeti.SplitTorus.characterGroup (Fin 1)
  have hG : 𝐆.left = Spec (CommRingCat.of (MonoidAlgebra K M)) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left K _
  let χ : MonoidAlgebra K M := MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 1)) 1
  have hχtop : rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 = (eqToHom hG).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv χ) := by
    have htopid : ∀ {V : Scheme.{0}} (x : Γ(V, ⊤)),
        V.presheaf.map ((⊤ : V.Opens).leTop.op) x = x := by
      intro V x
      rw [show ((⊤ : V.Opens).leTop.op) = 𝟙 (Opposite.op (⊤ : V.Opens)) from rfl]
      simp
    unfold rankOneTorusCharacterOnOpen
    simp only [Scheme.Hom.id_appTop, CategoryTheory.ConcreteCategory.id_apply]
    rw [htopid, eqToHom_appTop]
    rfl
  let p : (Spec (CommRingCat.of K)).asOver 𝐒 ⟶ 𝐆 := (baseIso (R := K)).hom ≫ pointsEquiv.symm u
  have h0 : (baseIso (R := K)).hom.left = 𝟙 𝐒 := by
    have h := Over.w (baseIso (R := K)).hom
    refine (Category.comp_id _).symm.trans (h.trans ?_)
    exact Spec.map_id _
  have hp : p.left = (pointsEquiv.symm u : 𝟙_ (Over 𝐒) ⟶ 𝐆).left :=
    (congrArg (· ≫ (pointsEquiv.symm u : 𝟙_ (Over 𝐒) ⟶ 𝐆).left) h0).trans (Category.id_comp _)
  have h1 := TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv_apply_left_comp
    (R := K) (A := K) M p
  have h2 := TauCeti.SplitTorus.schemePointsMulEquiv_apply_coe (R := K) (A := K) p 0
  rw [schemePointsMulEquiv_baseIso_pointsEquiv_symm] at h2
  rw [← hp, hχtop]
  have h3 := congrArg (fun f : 𝐒 ⟶ _ => f.appTop
    ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv χ)) h1
  have h4 : p.left.appTop ((eqToHom hG).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv χ)) =
      (p.left ≫ eqToHom hG).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv χ) := by
    rw [Scheme.Hom.comp_appTop]
    rfl
  refine h4.trans (h3.trans ?_)
  refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
    ((TauCeti.DiagonalizableGroup.groupSchemePointsMulEquiv (R := K) (A := K) M p).ofConv :
      MonoidAlgebra K M →+* K))) χ).symm.trans ?_
  exact congrArg (fun a : K => read a) h2.symm

/-- If the action multiplies a function `h` on an open `A` by the weight-one character, then the
translation by a unit `u` multiplies `h` by `u`. -/
@[blueprint "translation_of_weight_one"]
theorem translation_appLE_of_weight_one {V : Scheme} (v : V ⟶ 𝐒) [ModObj 𝐆 (Over.mk v)]
    (A : V.Opens) (h : Γ(V, A))
    (hle : (snd 𝐆 (Over.mk v)).left ⁻¹ᵁ A ≤ (γ[𝐆, Over.mk v]).left ⁻¹ᵁ A)
    (hh : (γ[𝐆, Over.mk v]).left.appLE A ((snd 𝐆 (Over.mk v)).left ⁻¹ᵁ A) hle h =
      (fst 𝐆 (Over.mk v)).left.appLE ⊤ ((snd 𝐆 (Over.mk v)).left ⁻¹ᵁ A) le_top
          (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
        (snd 𝐆 (Over.mk v)).left.appLE A ((snd 𝐆 (Over.mk v)).left ⁻¹ᵁ A) le_rfl h) (u : Kˣ)
    (hu : A ≤ (translation v u).hom.left ⁻¹ᵁ A) :
    (translation v u).hom.left.appLE A A hu h =
      V.presheaf.map (homOfLE le_top).op (v.appTop (read (u : K))) * h := by
  have appLE_id_apply : ∀ {V : Scheme} (A : V.Opens) (e : A ≤ (𝟙 V : V ⟶ V) ⁻¹ᵁ A)
      (h : Γ(V, A)), (𝟙 V : V ⟶ V).appLE A A e h = h := by
    intro V A e h
    have h1 : (𝟙 V : V ⟶ V).appLE A A e = 𝟙 _ := by
      simp only [Scheme.Hom.appLE, Scheme.Hom.id_app]
      exact (Category.id_comp _).trans (V.presheaf.map_id _)
    exact ConcreteCategory.congr_hom h1 h
  have appLE_top_comp_apply : ∀ {X Y Z : Scheme} (a : X ⟶ Y) (b : Y ⟶ Z) (A : X.Opens)
      (s : Γ(Z, ⊤)), (a ≫ b).appLE ⊤ A le_top s =
        X.presheaf.map (homOfLE le_top).op (a.appTop (b.appTop s)) := by
    intro X Y Z a b A s
    have h1 : (a ≫ b).appLE ⊤ A le_top =
        (b.appTop ≫ a.appTop) ≫ X.presheaf.map (homOfLE le_top).op := by
      simp only [Scheme.Hom.appLE, ← Scheme.Hom.comp_appTop]
      rfl
    exact ConcreteCategory.congr_hom h1 s
  let g : 𝟙_ (Over 𝐒) ⟶ 𝐆 := pointsEquiv.symm u
  let l : Over.mk v ⟶ 𝐆 ⊗ Over.mk v := lift (toUnit _ ≫ g) (𝟙 _)
  have ht : (translation v u).hom = l ≫ γ[𝐆, Over.mk v] := by
    rw [translation_eq, ← Category.id_comp (TauCeti.translation (Over.mk v) _).hom,
      TauCeti.comp_translation_hom, Hom.smul_def]
  have hs : l ≫ snd 𝐆 (Over.mk v) = 𝟙 _ := lift_snd _ _
  have hf : l ≫ fst 𝐆 (Over.mk v) = toUnit _ ≫ g := lift_fst _ _
  have hl : A ≤ l.left ⁻¹ᵁ ((snd 𝐆 (Over.mk v)).left ⁻¹ᵁ A) := by
    have h1 : l.left ≫ (snd 𝐆 (Over.mk v)).left = 𝟙 V := congrArg Over.Hom.left hs
    intro x hx
    have h2 : (snd 𝐆 (Over.mk v)).left (l.left x) = x :=
      (Scheme.Hom.comp_apply _ _ _).symm.trans (congrArg (fun f : V ⟶ V => f x) h1)
    exact (congrArg (· ∈ A) h2).mpr hx
  have h1 := congrArg (l.left.appLE _ A hl) hh
  rw [map_mul] at h1
  have cmp : ∀ {X Y Z : Scheme} (a : X ⟶ Y) (b : Y ⟶ Z) (c : X ⟶ Z) (O : Z.Opens) (O' : Y.Opens)
      (O'' : X.Opens) (e : O' ≤ b ⁻¹ᵁ O) (e' : O'' ≤ a ⁻¹ᵁ O') (e'' : O'' ≤ c ⁻¹ᵁ O) (s : Γ(Z, O)),
      a ≫ b = c → a.appLE O' O'' e' (b.appLE O O' e s) = c.appLE O O'' e'' s := by
    intro X Y Z a b c O O' O'' e e' e'' s hc
    subst hc
    exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ e e') s
  have e1 := cmp l.left (γ[𝐆, Over.mk v]).left (translation v u).hom.left A _ A hle hl hu h
    (congrArg Over.Hom.left ht).symm
  have e2 := cmp l.left (snd 𝐆 (Over.mk v)).left (𝟙 V) A _ A le_rfl hl le_rfl h
    (congrArg Over.Hom.left hs)
  have e3 := cmp l.left (fst 𝐆 (Over.mk v)).left (v ≫ g.left) ⊤ _ A le_top hl le_top
    (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) (by
      have h2 := congrArg Over.Hom.left hf
      exact h2)
  rw [e1, e2, e3] at h1
  rw [h1]
  have h3 := (appLE_top_comp_apply v g.left A (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)).trans
    (congrArg (fun a => V.presheaf.map (homOfLE le_top).op (v.appTop a))
      (pointsEquiv_symm_character u))
  exact congrArg₂ (· * ·) h3 (appLE_id_apply A le_rfl h)

end HodgeAtoms
