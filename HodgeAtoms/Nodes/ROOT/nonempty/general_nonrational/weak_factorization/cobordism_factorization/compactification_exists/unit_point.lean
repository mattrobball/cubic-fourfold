module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data.api
import Mathlib.Algebra.MonoidAlgebra.Lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.character_twist
import Mathlib.CategoryTheory.MorphismProperty.Limits
import TauCeti.AlgebraicGeometry.RelativeSpec.BaseChange

public section

open CategoryTheory Opposite Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open scoped MonObj TensorProduct

namespace HodgeAtoms

universe u

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "M" => Multiplicative (Fin 1 →₀ ℤ)

/-- Invertible functions on a scheme over `Spec K` are points of the rank-one
split torus over `Spec K`, multiplicatively and naturally; the point attached
to a unit `w` pulls the weight-one character back to `w`; every point arises;
and the torus is affine over `Spec K`. This is the public form of the
unit-point lemma used for the punctured line-bundle chart. -/
theorem exists_unitPoint :
    IsAffineHom 𝐆.hom ∧
    ∃ Φ : ∀ T : Over 𝐒, Γ(T.left, ⊤)ˣ →* (T ⟶ 𝐆),
      (∀ (T T' : Over 𝐒) (p : T ⟶ T') (w : Γ(T'.left, ⊤)ˣ),
        p ≫ Φ T' w = Φ T (Units.map p.left.appTop.hom.toMonoidHom w)) ∧
      (∀ (T : Over 𝐒) (w : Γ(T.left, ⊤)ˣ),
        (Φ T w).left.appTop
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
          = (w : Γ(T.left, ⊤))) ∧
      ∀ T, Function.Surjective (Φ T) := by
  classical
  have hG : 𝐆.left = Spec (CommRingCat.of (MonoidAlgebra K M)) :=
    TauCeti.DiagonalizableGroup.groupScheme_X_left K _
  have hGhom : 𝐆.hom = eqToHom hG
      ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))) := by
    have hdef := TauCeti.DiagonalizableGroup.groupScheme_def K
      (TauCeti.SplitTorus.characterGroup (Fin 1))
    have hx : 𝐆.left = ((AlgebraicGeometry.hopfSpec (CommRingCat.of K)).obj
        (Opposite.op (TauCeti.DiagonalizableGroup.coordinateRing K
          (TauCeti.SplitTorus.characterGroup (Fin 1))).obj)).X.left :=
      congrArg (fun G : Grp (Over 𝐒) => G.X.left) hdef
    have hX : 𝐆.hom = eqToHom hx ≫ ((AlgebraicGeometry.hopfSpec
        (CommRingCat.of K)).obj (Opposite.op
        (TauCeti.DiagonalizableGroup.coordinateRing K
          (TauCeti.SplitTorus.characterGroup (Fin 1))).obj)).X.hom
        ≫ eqToHom (Eq.refl 𝐒).symm := by
      rw [conj_eqToHom_iff_heq _ _ hx (Eq.refl 𝐒)]
      exact Eq.ndrec (motive := fun (G : Grp (Over 𝐒)) =>
          HEq G.X.hom (((AlgebraicGeometry.hopfSpec (CommRingCat.of K)).obj
            (Opposite.op (TauCeti.DiagonalizableGroup.coordinateRing K
              (TauCeti.SplitTorus.characterGroup (Fin 1))).obj)).X.hom))
        (HEq.refl _) hdef.symm
    have heqsm : eqToHom (Eq.refl 𝐒).symm = 𝟙 𝐒 := eqToHom_refl _ _
    rw [hX, TauCeti.hopfSpec_obj_X_hom, ← Category.assoc, ← Category.assoc,
      eqToHom_trans]
    simp only [heqsm, Category.comp_id]
  -- Transport of sections along `eqToHom`.
  have eqToHom_appTop : ∀ {X Y : Scheme.{0}} (e : X = Y) (s : Γ(Y, ⊤)),
      (eqToHom e).appTop s = e.symm ▸ s := by
    intro X Y e s
    subst e
    simp
  have hχtop : rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1
      = (eqToHom hG).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 1)) 1)) := by
    have htopid : ∀ {V : Scheme.{0}} (x : Γ(V, ⊤)),
        V.presheaf.map ((⊤ : V.Opens).leTop.op) x = x := by
      intro V x
      rw [show ((⊤ : V.Opens).leTop.op) = 𝟙 (Opposite.op (⊤ : V.Opens)) from rfl]
      simp
    unfold rankOneTorusCharacterOnOpen
    simp only [Scheme.Hom.id_appTop, CategoryTheory.hom_id,
      CategoryTheory.ConcreteCategory.id_apply]
    rw [htopid, eqToHom_appTop]
  -- The generator of `M` raised to the `0`-coordinate is the identity.
  have hgen : ∀ m : M,
      (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) 1)) ^ (m.toAdd 0) = m := by
    intro m
    apply Multiplicative.toAdd.injective
    rw [toAdd_zpow]
    show (m.toAdd 0) • (Finsupp.single (0 : Fin 1) (1 : ℤ)) = m.toAdd
    apply Finsupp.ext
    intro i
    by_cases hi : i = 0
    · subst hi
      simp
    · have hi0 : i = 0 := Subsingleton.elim i 0
      exact absurd hi0 hi

  -- The character attached to a unit.
  set ψ : ∀ (T : Over 𝐒), Γ(T.left, ⊤)ˣ → (M →* Γ(T.left, ⊤)ˣ) := fun T w =>
    { toFun := fun m => w ^ (m.toAdd 0)
      map_one' := by simp
      map_mul' := fun m n => by
        show w ^ ((m * n).toAdd 0) = w ^ (m.toAdd 0) * w ^ (n.toAdd 0)
        rw [toAdd_mul, Finsupp.add_apply, zpow_add] } with hψdef
  set f0 : ∀ T : Over 𝐒, K →+* Γ(T.left, ⊤) := fun T =>
    T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom with hf0def
  set evRing : ∀ (T : Over 𝐒), Γ(T.left, ⊤)ˣ →
      (MonoidAlgebra K M →+* Γ(T.left, ⊤)) :=
    fun T w => MonoidAlgebra.liftNCRingHom (f0 T)
      ((Units.coeHom Γ(T.left, ⊤)).comp (ψ T w)) (fun _ _ => Commute.all _ _) with hevdef
  have hev_single : ∀ (T : Over 𝐒) (w : Γ(T.left, ⊤)ˣ) (m : M) (x : K),
      evRing T w (MonoidAlgebra.single m x)
        = f0 T x * ((ψ T w m : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤)) := by
    intro T w m x
    show MonoidAlgebra.liftNCRingHom (f0 T)
        ((Units.coeHom Γ(T.left, ⊤)).comp (ψ T w)) (fun _ _ => Commute.all _ _)
        (MonoidAlgebra.single m x) = _
    rw [MonoidAlgebra.liftNCRingHom_single]
    rfl
  have hev_single_one : ∀ (T : Over 𝐒) (w : Γ(T.left, ⊤)ˣ) (x : K),
      evRing T w (MonoidAlgebra.single 1 x) = f0 T x := by
    intro T w x
    rw [hev_single]
    simp [map_one (ψ T w)]
  have hev_algebraMap : ∀ (T : Over 𝐒) (w : Γ(T.left, ⊤)ˣ),
      (evRing T w).comp (algebraMap K (MonoidAlgebra K M)) = f0 T := by
    intro T w
    apply RingHom.ext
    intro x
    show evRing T w (algebraMap K (MonoidAlgebra K M) x) = f0 T x
    have h1 : algebraMap K (MonoidAlgebra K M) x = MonoidAlgebra.single 1 x := by
      simp
    rw [h1, hev_single_one]
  have hΓSpecIso_hom_inj : ∀ {R : CommRingCat.{0}} {s t : Γ(Spec R, ⊤)},
      (Scheme.ΓSpecIso R).hom s = (Scheme.ΓSpecIso R).hom t → s = t := by
    intro R s t h
    have key : ∀ u : Γ(Spec R, ⊤),
        (Scheme.ΓSpecIso R).inv.hom ((Scheme.ΓSpecIso R).hom u) = u := by
      intro u
      simp only [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.hom_inv_id,
        CommRingCat.hom_id, RingHom.id_apply]
    have h2 := congrArg (⇑(Scheme.ΓSpecIso R).inv.hom) h
    rwa [key s, key t] at h2
  have hspec_ext : ∀ {T : Scheme.{0}} {R : CommRingCat.{0}} {f g : T ⟶ Spec R},
      f.appTop.hom = g.appTop.hom → f = g := by
    intro T R f g h
    have key : ∀ φ : T ⟶ Spec R,
        φ = T.toSpecΓ ≫ Spec.map (CommRingCat.ofHom φ.appTop.hom)
          ≫ (Spec R).isoSpec.inv := by
      intro φ
      show φ = T.toSpecΓ ≫ Spec.map φ.appTop ≫ (Spec R).isoSpec.inv
      rw [← Category.assoc, ← Scheme.toSpecΓ_naturality]
      show φ = φ ≫ (Spec R).isoSpec.hom ≫ (Spec R).isoSpec.inv
      rw [Iso.hom_inv_id, Category.comp_id]
    rw [key f, key g, h]
  have hspec_inv : ∀ (R : CommRingCat.{0}),
      Spec.map (CommRingCat.ofHom (Scheme.ΓSpecIso R).inv.hom)
        = (Spec R).isoSpec.inv := by
    intro R
    apply hspec_ext
    have h1 : (Spec R).isoSpec.inv.appTop
        ≫ (Scheme.ΓSpecIso Γ(Spec R, ⊤)).hom = 𝟙 _ := by
      simp
    have h2 : (Spec.map (CommRingCat.ofHom (Scheme.ΓSpecIso R).inv.hom)).appTop
        ≫ (Scheme.ΓSpecIso Γ(Spec R, ⊤)).hom = 𝟙 _ := by
      rw [Scheme.ΓSpecIso_naturality]
      exact Iso.hom_inv_id _
    have h3 : (Spec.map (CommRingCat.ofHom (Scheme.ΓSpecIso R).inv.hom)).appTop
        = (Spec R).isoSpec.inv.appTop := by
      apply (CategoryTheory.cancel_mono (Scheme.ΓSpecIso Γ(Spec R, ⊤)).hom).mp
      rw [h2, h1]
      rfl
    exact congrArg CommRingCat.Hom.hom h3
  set pointL : ∀ (T : Over 𝐒), Γ(T.left, ⊤)ˣ → (T.left ⟶ 𝐆.left) := fun T w =>
    T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (evRing T w))
      ≫ eqToHom hG.symm with hpointLdef
  have hpoint_over : ∀ (T : Over 𝐒) (w : Γ(T.left, ⊤)ˣ),
      pointL T w ≫ 𝐆.hom = T.hom := by
    intro T w
    calc pointL T w ≫ 𝐆.hom
        = T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (evRing T w))
          ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))) := by
          calc (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (evRing T w))
                ≫ eqToHom hG.symm) ≫ 𝐆.hom
              = T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (evRing T w))
                ≫ (eqToHom hG.symm ≫ eqToHom hG)
                ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))) := by
                rw [hGhom]; simp only [Category.assoc]
            _ = T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (evRing T w))
                ≫ Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))) := by
                rw [eqToHom_trans]
                simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
      _ = T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (f0 T)) := by
          rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hev_algebraMap]
      _ = T.hom := by
          show T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
            (T.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom))
            = T.hom
          rw [CommRingCat.ofHom_comp, Spec.map_comp, hspec_inv, ← Category.assoc]
          show (T.left.toSpecΓ ≫ Spec.map T.hom.appTop) ≫ 𝐒.isoSpec.inv = T.hom
          rw [← Scheme.toSpecΓ_naturality]
          show T.hom ≫ 𝐒.isoSpec.hom ≫ 𝐒.isoSpec.inv = T.hom
          rw [Iso.hom_inv_id, Category.comp_id]
  set Φpoint : ∀ (T : Over 𝐒), Γ(T.left, ⊤)ˣ → (T ⟶ 𝐆) := fun T w =>
    Over.homMk (pointL T w) (hpoint_over T w) with hΦdef
  have hΦL : ∀ (T : Over 𝐒) (w : Γ(T.left, ⊤)ˣ),
      (Φpoint T w).left ≫ eqToHom hG
        = T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (evRing T w)) := by
    intro T w
    show (pointL T w ≫ eqToHom hG) = _
    show (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (evRing T w))
      ≫ eqToHom hG.symm) ≫ eqToHom hG = _
    rw [Category.assoc, Category.assoc, eqToHom_trans]
    simp only [eqToHom_refl, Category.comp_id]
  have hΦLapp : ∀ (T : Over 𝐒) (w : Γ(T.left, ⊤)ˣ) (s : MonoidAlgebra K M),
      ((Φpoint T w).left ≫ eqToHom hG).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom s)
        = evRing T w s := by
    intro T w s
    rw [hΦL]
    show (T.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (evRing T w))).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom s)
        = evRing T w s
    rw [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply, Scheme.toSpecΓ_appTop,
      ← CategoryTheory.comp_apply]
    simp only [Scheme.ΓSpecIso_naturality, CategoryTheory.comp_apply,
      CommRingCat.ofHom_apply]
    simp only [← CategoryTheory.comp_apply, Iso.inv_hom_id,
      CategoryTheory.ConcreteCategory.id_apply]
    rfl
  set evOfPoint : ∀ (T : Over 𝐒), (T ⟶ 𝐆) →
      (MonoidAlgebra K M →+* Γ(T.left, ⊤)) :=
    fun T p => ((p.left ≫ eqToHom hG).appTop.hom).comp
      (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom with hevOfdef
  have evOfPoint_Φpoint : ∀ (T : Over 𝐒) (w : Γ(T.left, ⊤)ˣ),
      evOfPoint T (Φpoint T w) = evRing T w := by
    intro T w
    apply RingHom.ext
    intro s
    show ((Φpoint T w).left ≫ eqToHom hG).appTop.hom
        ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom s)
        = evRing T w s
    exact hΦLapp T w s
  have evOfPoint_single_one : ∀ (T : Over 𝐒) (p : T ⟶ 𝐆) (x : K),
      evOfPoint T p (MonoidAlgebra.single 1 x) = f0 T x := by
    intro T p x
    have hconstH : (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
          (MonoidAlgebra.single 1 x)
        = (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom x) := by
      apply hΓSpecIso_hom_inj
      show (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).hom
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
            (MonoidAlgebra.single 1 x))
        = (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).hom
          ((Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom x))
      rw [← CategoryTheory.comp_apply, Iso.inv_hom_id]
      simp only [CategoryTheory.ConcreteCategory.id_apply]
      rw [← CategoryTheory.comp_apply,
        Scheme.ΓSpecIso_naturality
          (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))]
      simp [CategoryTheory.comp_apply]
    calc evOfPoint T p (MonoidAlgebra.single 1 x)
        = p.left.appTop ((eqToHom hG).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single 1 x))) := rfl
      _ = p.left.appTop (𝐆.hom.appTop
            ((Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom x)) := by
          congr 1
          rw [hconstH, ← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop,
            ← hGhom]
      _ = f0 T x := by
          rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop, p.w]
          simp [hf0def]
  have hring_ext : ∀ (T : Over 𝐒) {φ₁ φ₂ : MonoidAlgebra K M →+* Γ(T.left, ⊤)},
      (∀ x, φ₁ (MonoidAlgebra.single 1 x) = f0 T x) →
      (∀ x, φ₂ (MonoidAlgebra.single 1 x) = f0 T x) →
      (∀ (m : M) (x : K), φ₁ (MonoidAlgebra.single m x)
        = φ₂ (MonoidAlgebra.single m x)) →
      φ₁ = φ₂ := by
    intro T φ₁ φ₂ h1 h2 hsing
    letI : Algebra K Γ(T.left, ⊤) := (f0 T).toAlgebra
    have halg : ∀ (φ : MonoidAlgebra K M →+* Γ(T.left, ⊤)),
        (∀ x, φ (MonoidAlgebra.single 1 x) = f0 T x) →
        ∀ x, φ (algebraMap K (MonoidAlgebra K M) x)
          = algebraMap K Γ(T.left, ⊤) x := by
      intro φ hφ x
      show φ (MonoidAlgebra.single 1 x) = f0 T x
      exact hφ x
    have halg' : ∀ (φ : MonoidAlgebra K M →+* Γ(T.left, ⊤)),
        (∀ x, φ (MonoidAlgebra.single 1 x) = f0 T x) →
        ∀ (c : K) (x : MonoidAlgebra K M), φ (c • x) = c • φ x := by
      intro φ hφ c x
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, halg φ hφ c]
    have hAlg : AlgHom.mk' φ₁ (halg' φ₁ h1)
        = AlgHom.mk' φ₂ (halg' φ₂ h2) := by
      apply MonoidAlgebra.algHom_ext
      · intro m
        show φ₁ (MonoidAlgebra.single m 1) = φ₂ (MonoidAlgebra.single m 1)
        exact hsing m 1
      · apply AlgHom.ext
        intro x
        show φ₁ (MonoidAlgebra.single 1 x) = φ₂ (MonoidAlgebra.single 1 x)
        exact hsing 1 x
    exact congrArg AlgHom.toRingHom hAlg
  have point_ext : ∀ (T : Over 𝐒) {p q : T ⟶ 𝐆},
      evOfPoint T p = evOfPoint T q → p = q := by
    intro T p q h
    apply Over.OverMorphism.ext
    apply (CategoryTheory.cancel_mono (eqToHom hG)).mp
    apply hspec_ext
    have hcomp : ∀ r : T ⟶ 𝐆, (r.left ≫ eqToHom hG).appTop.hom
        = (evOfPoint T r).comp (Scheme.ΓSpecIso _).hom.hom := by
      intro r
      apply RingHom.ext
      intro s
      show (r.left ≫ eqToHom hG).appTop.hom s
        = (r.left ≫ eqToHom hG).appTop.hom
          ((Scheme.ΓSpecIso _).inv.hom ((Scheme.ΓSpecIso _).hom.hom s))
      congr 1
      simp
    rw [hcomp p, hcomp q, h]
  have hμχ : ∀ m : M, (μ[𝐆]).left.appTop ((eqToHom hG).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
          (MonoidAlgebra.single m 1)))
      = (fst 𝐆 𝐆).left.appTop ((eqToHom hG).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
            (MonoidAlgebra.single m 1)))
        * (snd 𝐆 𝐆).left.appTop ((eqToHom hG).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
            (MonoidAlgebra.single m 1))) := by
    intro m
    set χm : Γ(𝐆.left, ⊤) := (eqToHom hG).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
        (MonoidAlgebra.single m 1)) with hχmdef
    set X : Over 𝐒 := ((AlgebraicGeometry.hopfSpec (CommRingCat.of K)).obj
      (Opposite.op (TauCeti.DiagonalizableGroup.coordinateRing K
        (TauCeti.SplitTorus.characterGroup (Fin 1))).obj)).X with hXdef
    have hdef := TauCeti.DiagonalizableGroup.groupScheme_def K
      (TauCeti.SplitTorus.characterGroup (Fin 1))
    have hx : 𝐆.left = X.left :=
      congrArg (fun G : Grp (Over 𝐒) => G.X.left) hdef
    have h₁ : (𝐆 ⊗ 𝐆).left = (X ⊗ X).left :=
      congrArg (fun G : Grp (Over 𝐒) => (G.X ⊗ G.X).left) hdef
    have tensorEq := TauCeti.hopfSpec_obj_tensor_X_left K
      (TauCeti.DiagonalizableGroup.coordinateRing K
        (TauCeti.SplitTorus.characterGroup (Fin 1))).obj
    have hXL := TauCeti.hopfSpec_obj_X_left K
      (TauCeti.DiagonalizableGroup.coordinateRing K
        (TauCeti.SplitTorus.characterGroup (Fin 1))).obj
    have hX : (μ[𝐆]).left = eqToHom h₁ ≫ (μ[X]).left ≫ eqToHom hx.symm := by
      rw [conj_eqToHom_iff_heq _ _ h₁ hx]
      exact Eq.ndrec (motive := fun (G : Grp (Over 𝐒)) =>
        HEq (μ[G.X]).left (μ[X]).left) (HEq.refl _) hdef.symm
    have hfstG : (fst 𝐆 𝐆).left = eqToHom h₁ ≫ (fst X X).left
        ≫ eqToHom hx.symm := by
      rw [conj_eqToHom_iff_heq _ _ h₁ hx]
      exact Eq.ndrec (motive := fun (G : Grp (Over 𝐒)) =>
        HEq (fst G.X G.X).left (fst X X).left) (HEq.refl _) hdef.symm
    have hsndG : (snd 𝐆 𝐆).left = eqToHom h₁ ≫ (snd X X).left
        ≫ eqToHom hx.symm := by
      rw [conj_eqToHom_iff_heq _ _ h₁ hx]
      exact Eq.ndrec (motive := fun (G : Grp (Over 𝐒)) =>
        HEq (snd G.X G.X).left (snd X X).left) (HEq.refl _) hdef.symm
    have hfstX : (fst X X).left ≫ eqToHom hXL
        = eqToHom tensorEq ≫ Limits.pullback.fst _ _ := rfl
    have hsndX : (snd X X).left ≫ eqToHom hXL
        = eqToHom tensorEq ≫ Limits.pullback.snd _ _ := rfl
    have hχmX : (eqToHom hx.symm).appTop χm
        = (eqToHom hXL).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
            (MonoidAlgebra.single m 1)) := by
      show (eqToHom hx.symm).appTop ((eqToHom hG).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
            (MonoidAlgebra.single m 1))) = _
      rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop, eqToHom_trans]
    have hΓinv : ∀ {R : CommRingCat.{0}} (x : R),
        (Scheme.ΓSpecIso R).hom ((Scheme.ΓSpecIso R).inv.hom x) = x := by
      intro R x
      simp only [← RingHom.comp_apply, ← CommRingCat.hom_comp, Iso.inv_hom_id,
        CommRingCat.hom_id, RingHom.id_apply]
    have hcomul : (Spec.map (CommRingCat.ofHom
          (Bialgebra.comulAlgHom K (MonoidAlgebra K M)))).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
            (MonoidAlgebra.single m 1))
        = (Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).inv.hom
          (MonoidAlgebra.single m (1 : K) ⊗ₜ[K] MonoidAlgebra.single m (1 : K)) := by
      apply hΓSpecIso_hom_inj (R := CommRingCat.of
        (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))
      show (Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).hom
          ((Spec.map (CommRingCat.ofHom
            (Bialgebra.comulAlgHom K (MonoidAlgebra K M)))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1)))
        = (Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).hom
          ((Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).inv.hom
            (MonoidAlgebra.single m (1 : K) ⊗ₜ[K] MonoidAlgebra.single m (1 : K)))
      rw [← CategoryTheory.comp_apply, Scheme.ΓSpecIso_naturality]
      show (Bialgebra.comulAlgHom K (MonoidAlgebra K M))
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).hom
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1)))
        = (Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).hom
          ((Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).inv.hom
            (MonoidAlgebra.single m (1 : K) ⊗ₜ[K] MonoidAlgebra.single m (1 : K)))
      rw [hΓinv, hΓinv]
      exact (MonoidAlgebra.isGroupLikeElem_single_one (R := K) (A := K) (G := M) m).comul_eq_tmul_self
    have hiso : (AlgebraicGeometry.pullbackSpecIso K (MonoidAlgebra K M)
          (MonoidAlgebra K M)).hom.appTop
          ((Scheme.ΓSpecIso (CommRingCat.of
            (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).inv.hom
            (MonoidAlgebra.single m (1 : K) ⊗ₜ[K] MonoidAlgebra.single m (1 : K)))
        = (Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1))
          * (Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1)) := by
      have hinj : Function.Injective
          (AlgebraicGeometry.pullbackSpecIso K (MonoidAlgebra K M)
            (MonoidAlgebra K M)).inv.appTop := by
        apply Function.LeftInverse.injective (g :=
          (AlgebraicGeometry.pullbackSpecIso K (MonoidAlgebra K M)
            (MonoidAlgebra K M)).hom.appTop)
        intro s
        rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop,
          Iso.hom_inv_id]
        simp
      apply hinj
      have hinclude : ∀ (a : MonoidAlgebra K M),
          (Spec.map (CommRingCat.ofHom
            (Algebra.TensorProduct.includeLeftRingHom))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom a)
          = (Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).inv.hom
            (Algebra.TensorProduct.includeLeftRingHom a) := by
        intro a
        apply hΓSpecIso_hom_inj
        show (Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).hom
            ((Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeLeftRingHom))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom a))
          = (Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).inv.hom
              (Algebra.TensorProduct.includeLeftRingHom a))
        rw [← CategoryTheory.comp_apply, Scheme.ΓSpecIso_naturality]
        simp [CategoryTheory.comp_apply]
      have hinclude₂ : ∀ (a : MonoidAlgebra K M),
          (Spec.map (CommRingCat.ofHom
            ((Algebra.TensorProduct.includeRight).toRingHom))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom a)
          = (Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).inv.hom
            ((Algebra.TensorProduct.includeRight).toRingHom a) := by
        intro a
        apply hΓSpecIso_hom_inj
        show (Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).hom
            ((Spec.map (CommRingCat.ofHom
              ((Algebra.TensorProduct.includeRight).toRingHom))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom a))
          = (Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).hom
            ((Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).inv.hom
              ((Algebra.TensorProduct.includeRight).toRingHom a))
        rw [← CategoryTheory.comp_apply, Scheme.ΓSpecIso_naturality]
        simp [CategoryTheory.comp_apply]
      calc (AlgebraicGeometry.pullbackSpecIso K (MonoidAlgebra K M)
              (MonoidAlgebra K M)).inv.appTop
            ((AlgebraicGeometry.pullbackSpecIso K (MonoidAlgebra K M)
              (MonoidAlgebra K M)).hom.appTop
              ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).inv.hom
                (MonoidAlgebra.single m (1 : K) ⊗ₜ[K] MonoidAlgebra.single m (1 : K))))
          = (Scheme.ΓSpecIso (CommRingCat.of
              (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).inv.hom
            (MonoidAlgebra.single m (1 : K) ⊗ₜ[K] MonoidAlgebra.single m (1 : K)) := by
            rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop,
              Iso.inv_hom_id]
            simp
        _ = (AlgebraicGeometry.pullbackSpecIso K (MonoidAlgebra K M)
              (MonoidAlgebra K M)).inv.appTop
            ((Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
                ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                  (MonoidAlgebra.single m 1))
              * (Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
                ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                  (MonoidAlgebra.single m 1))) := by
            have hfst_term : (AlgebraicGeometry.pullbackSpecIso K (MonoidAlgebra K M) (MonoidAlgebra K M)).inv.appTop
                ((Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
                  ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                    (MonoidAlgebra.single m 1)))
                = (Scheme.ΓSpecIso (CommRingCat.of
                    (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).inv.hom
                  (MonoidAlgebra.single m (1 : K) ⊗ₜ[K] (1 : MonoidAlgebra K M)) := by
              rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop,
                AlgebraicGeometry.pullbackSpecIso_inv_fst]
              exact hinclude (MonoidAlgebra.single m 1)
            have hsnd_term : (AlgebraicGeometry.pullbackSpecIso K (MonoidAlgebra K M) (MonoidAlgebra K M)).inv.appTop
                ((Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
                  ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                    (MonoidAlgebra.single m 1)))
                = (Scheme.ΓSpecIso (CommRingCat.of
                    (MonoidAlgebra K M ⊗[K] MonoidAlgebra K M))).inv.hom
                  ((1 : MonoidAlgebra K M) ⊗ₜ[K] MonoidAlgebra.single m (1 : K)) := by
              rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop,
                AlgebraicGeometry.pullbackSpecIso_inv_snd]
              exact hinclude₂ (MonoidAlgebra.single m 1)
            rw [map_mul, hfst_term, hsnd_term, ← map_mul]
            congr 1
            simp [Algebra.TensorProduct.tmul_mul_tmul]
    have hμXL : (μ[X]).left ≫ eqToHom hXL
        = eqToHom tensorEq
          ≫ (AlgebraicGeometry.pullbackSpecIso K (MonoidAlgebra K M)
            (MonoidAlgebra K M)).hom
          ≫ Spec.map (CommRingCat.ofHom
            (Bialgebra.comulAlgHom K (MonoidAlgebra K M))) := by
      rw [TauCeti.hopfSpec_obj_mul_left]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hμX : (μ[X]).left.appTop ((eqToHom hXL).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
            (MonoidAlgebra.single m 1)))
        = (eqToHom tensorEq).appTop ((Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1)))
          * (eqToHom tensorEq).appTop ((Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1))) := by
      calc (μ[X]).left.appTop ((eqToHom hXL).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1)))
          = ((μ[X]).left ≫ eqToHom hXL).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1)) := by
            rw [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
        _ = (eqToHom tensorEq).appTop
            ((AlgebraicGeometry.pullbackSpecIso K (MonoidAlgebra K M)
              (MonoidAlgebra K M)).hom.appTop
              ((Spec.map (CommRingCat.ofHom
                (Bialgebra.comulAlgHom K (MonoidAlgebra K M)))).appTop
                ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                  (MonoidAlgebra.single m 1)))) := by
            rw [hμXL, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
              CategoryTheory.comp_apply, CategoryTheory.comp_apply]
        _ = (eqToHom tensorEq).appTop
            ((Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
                ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                  (MonoidAlgebra.single m 1))
              * (Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
                ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                  (MonoidAlgebra.single m 1))) := by
            rw [hcomul, hiso]
        _ = (eqToHom tensorEq).appTop ((Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                (MonoidAlgebra.single m 1)))
            * (eqToHom tensorEq).appTop ((Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                (MonoidAlgebra.single m 1))) := by
            rw [map_mul]
    have hfstχ : (fst 𝐆 𝐆).left.appTop χm
        = (eqToHom h₁).appTop ((eqToHom tensorEq).appTop
          ((Limits.pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1)))) := by
      rw [hfstG]
      simp only [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
      rw [hχmX]
      congr 1 <;> rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop,
        hfstX, Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
    have hsndχ : (snd 𝐆 𝐆).left.appTop χm
        = (eqToHom h₁).appTop ((eqToHom tensorEq).appTop
          ((Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M)))) (Spec.map (CommRingCat.ofHom (algebraMap K (MonoidAlgebra K M))))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1)))) := by
      rw [hsndG]
      simp only [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
      rw [hχmX]
      congr 1 <;> rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop,
        hsndX, Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
    calc (μ[𝐆]).left.appTop χm
        = (eqToHom h₁).appTop ((μ[X]).left.appTop
            ((eqToHom hXL).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                (MonoidAlgebra.single m 1)))) := by
          rw [hX]
          simp only [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
          rw [hχmX]
      _ = (fst 𝐆 𝐆).left.appTop χm * (snd 𝐆 𝐆).left.appTop χm := by
          rw [hμX, map_mul, ← hfstχ, ← hsndχ]
  have evOfPoint_mul_single_one : ∀ (T : Over 𝐒) (p q : T ⟶ 𝐆) (m : M),
      evOfPoint T (p * q) (MonoidAlgebra.single m 1)
        = evOfPoint T p (MonoidAlgebra.single m 1)
          * evOfPoint T q (MonoidAlgebra.single m 1) := by
    intro T p q m
    have hmul_left : (p * q).left = (CartesianMonoidalCategory.lift p q).left
        ≫ (μ[𝐆]).left := rfl
    calc evOfPoint T (p * q) (MonoidAlgebra.single m 1)
        = ((p * q).left ≫ eqToHom hG).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1)) := rfl
      _ = (p * q).left.appTop ((eqToHom hG).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1))) := by
            rw [Scheme.Hom.comp_appTop]
            rfl
      _ = (CartesianMonoidalCategory.lift p q).left.appTop
            ((μ[𝐆]).left.appTop ((eqToHom hG).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                (MonoidAlgebra.single m 1)))) := by
            rw [hmul_left, Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
      _ = (CartesianMonoidalCategory.lift p q).left.appTop
            ((fst 𝐆 𝐆).left.appTop ((eqToHom hG).appTop
                ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                  (MonoidAlgebra.single m 1)))
              * (snd 𝐆 𝐆).left.appTop ((eqToHom hG).appTop
                ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                  (MonoidAlgebra.single m 1)))) := by
            rw [hμχ m]
      _ = ((CartesianMonoidalCategory.lift p q).left ≫ (fst 𝐆 𝐆).left).appTop
              ((eqToHom hG).appTop
                ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                  (MonoidAlgebra.single m 1)))
            * ((CartesianMonoidalCategory.lift p q).left ≫ (snd 𝐆 𝐆).left).appTop
              ((eqToHom hG).appTop
                ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                  (MonoidAlgebra.single m 1))) := by
            rw [map_mul, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
            simp only [CategoryTheory.comp_apply]
      _ = evOfPoint T p (MonoidAlgebra.single m 1)
            * evOfPoint T q (MonoidAlgebra.single m 1) := by
            have hfst : (CartesianMonoidalCategory.lift p q).left
                ≫ (fst 𝐆 𝐆).left = p.left :=
              congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst p q)
            have hsnd : (CartesianMonoidalCategory.lift p q).left
                ≫ (snd 𝐆 𝐆).left = q.left :=
              congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd p q)
            rw [hfst, hsnd]
            show p.left.appTop _ * q.left.appTop _
              = ((p.left ≫ eqToHom hG).appTop.hom _)
                * ((q.left ≫ eqToHom hG).appTop.hom _)
            rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
              CommRingCat.hom_comp, CommRingCat.hom_comp, RingHom.comp_apply,
              RingHom.comp_apply]
  have hχunit : ∃ u : Γ(𝐆.left, ⊤)ˣ,
      (u : Γ(𝐆.left, ⊤)) = rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 := by
    refine ⟨Units.mkOfMulEqOne
      (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
      (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ (-1)) ?_, rfl⟩
    have h := rankOneTorusCharacterOnOpen_add (𝟙 𝐆.left) ⊤ (1 : ℤ) (-1 : ℤ)
    rw [show (1 : ℤ) + (-1) = 0 from by norm_num,
      rankOneTorusCharacterOnOpen_zero] at h
    exact h.symm
  have hχ : ∀ (T : Over 𝐒) (w : Γ(T.left, ⊤)ˣ),
      (Φpoint T w).left.appTop
          (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
        = (w : Γ(T.left, ⊤)) := by
    intro T w
    rw [hχtop]
    show ((Φpoint T w).left ≫ eqToHom hG).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
          (MonoidAlgebra.single (Multiplicative.ofAdd (Finsupp.single 0 1)) 1))
        = (w : Γ(T.left, ⊤))
    rw [hΦLapp, hev_single]
    simp [hψdef]
  have haffine : IsAffineHom 𝐆.hom := by
    haveI : IsAffine 𝐆.left := hG.symm ▸
      inferInstanceAs (IsAffine (Spec (CommRingCat.of (MonoidAlgebra K M))))
    infer_instance
  refine ⟨haffine, fun T => MonoidHom.mk' (Φpoint T) ?_, ?_, ?_, ?_⟩
  · intro w w'
    apply point_ext
    apply hring_ext T
    · intro x
      rw [evOfPoint_Φpoint]
      exact hev_single_one T (w * w') x
    · intro x
      exact evOfPoint_single_one T _ x
    · intro m x
      have hmul1 : MonoidAlgebra.single m x
          = MonoidAlgebra.single m 1 * MonoidAlgebra.single 1 x := by
        rw [MonoidAlgebra.single_mul_single]
        simp
      rw [evOfPoint_Φpoint, hmul1, map_mul, hev_single_one, map_mul,
        evOfPoint_mul_single_one, evOfPoint_single_one, evOfPoint_Φpoint,
        evOfPoint_Φpoint, hev_single, hev_single, hev_single]
      simp [hψdef, mul_zpow]
  · intro T T' p w
    show p ≫ Φpoint T' w = Φpoint T (Units.map p.left.appTop.hom.toMonoidHom w)
    apply point_ext
    apply hring_ext T
    · intro x
      exact evOfPoint_single_one T _ x
    · intro x
      rw [evOfPoint_Φpoint]
      exact hev_single_one T _ x
    · intro m x
      rw [evOfPoint_Φpoint]
      have hcomp : evOfPoint T (p ≫ Φpoint T' w) (MonoidAlgebra.single m x)
          = p.left.appTop (evRing T' w (MonoidAlgebra.single m x)) := by
        show ((p.left ≫ (Φpoint T' w).left ≫ eqToHom hG).appTop.hom)
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m x)) = _
        rw [hΦL]
        show ((p.left ≫ (T'.left.toSpecΓ
            ≫ Spec.map (CommRingCat.ofHom (evRing T' w)))).appTop.hom) _ = _
        rw [Scheme.Hom.comp_appTop]
        show p.left.appTop ((T'.left.toSpecΓ
            ≫ Spec.map (CommRingCat.ofHom (evRing T' w))).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m x))) = _
        rw [← hΦL]
        exact congrArg _ (hΦLapp T' w (MonoidAlgebra.single m x))
      rw [hcomp, hev_single, hev_single, map_mul]
      have hf0 : p.left.appTop (f0 T' x) = f0 T x := by
        show p.left.appTop (T'.hom.appTop ((Scheme.ΓSpecIso _).inv.hom x))
          = T.hom.appTop ((Scheme.ΓSpecIso _).inv.hom x)
        rw [← CategoryTheory.comp_apply, ← Scheme.Hom.comp_appTop, p.w]
      rw [hf0]
      congr 1
      show p.left.appTop ((w ^ (m.toAdd 0) : Γ(T'.left, ⊤)ˣ) : Γ(T'.left, ⊤))
        = (((Units.map p.left.appTop.hom.toMonoidHom w) ^ (m.toAdd 0)
          : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤))
      simp [Units.coe_map, ← map_zpow, hψdef]
  · intro T w
    show (Φpoint T w).left.appTop _ = _
    exact hχ T w
  · intro T p
    obtain ⟨chiUnit, hchiUnit⟩ := hχunit
    refine ⟨Units.map p.left.appTop.hom.toMonoidHom chiUnit, ?_⟩
    show Φpoint T (Units.map p.left.appTop.hom.toMonoidHom chiUnit) = p
    apply point_ext
    apply hring_ext T
    · intro x
      rw [evOfPoint_Φpoint]
      exact hev_single_one T _ x
    · intro x
      exact evOfPoint_single_one T p x
    · intro m x
      have hχm : (eqToHom hG).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1))
          = ((chiUnit ^ (m.toAdd 0) : Γ(𝐆.left, ⊤)ˣ) : Γ(𝐆.left, ⊤)) := by
        have hchiUnit_eq : chiUnit
            = Units.map ((eqToHom hG).appTop.hom.comp
                (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom).toMonoidHom
              (Units.map (MonoidAlgebra.of K M)
                (toUnits (Multiplicative.ofAdd (Finsupp.single 0 1)))) := by
          apply Units.ext
          show (chiUnit : Γ(𝐆.left, ⊤))
            = (eqToHom hG).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                (MonoidAlgebra.single
                  (Multiplicative.ofAdd (Finsupp.single 0 1)) 1))
          rw [hchiUnit, hχtop]
        calc (eqToHom hG).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
                (MonoidAlgebra.single m 1))
            = ((Units.map ((eqToHom hG).appTop.hom.comp
                (Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom).toMonoidHom
                (Units.map (MonoidAlgebra.of K M) (toUnits m)) : Γ(𝐆.left, ⊤)ˣ)
              : Γ(𝐆.left, ⊤)) := by
              simp [Units.coe_map]
          _ = ((chiUnit ^ (m.toAdd 0) : Γ(𝐆.left, ⊤)ˣ) : Γ(𝐆.left, ⊤)) := by
              rw [hchiUnit_eq]
              have hmk : toUnits m = (toUnits
                  (Multiplicative.ofAdd (Finsupp.single 0 1))) ^ (m.toAdd 0) := by
                rw [← map_zpow, hgen]
              rw [hmk, map_zpow, map_zpow]
      have hmul1 : MonoidAlgebra.single m x
          = MonoidAlgebra.single m 1 * MonoidAlgebra.single 1 x := by
        rw [MonoidAlgebra.single_mul_single]
        simp
      rw [evOfPoint_Φpoint, hmul1, map_mul, map_mul, hev_single_one,
        evOfPoint_single_one, hev_single]
      show (f0 T) 1 * ((ψ T (Units.map p.left.appTop.hom.toMonoidHom chiUnit) m
            : Γ(T.left, ⊤)ˣ) : Γ(T.left, ⊤)) * (f0 T) x
        = ((p.left ≫ eqToHom hG).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1))) * f0 T x
      rw [show ((p.left ≫ eqToHom hG).appTop.hom
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1)))
          = p.left.appTop ((eqToHom hG).appTop
            ((Scheme.ΓSpecIso (CommRingCat.of (MonoidAlgebra K M))).inv.hom
              (MonoidAlgebra.single m 1))) from rfl, hχm]
      simp [hψdef, ← map_zpow, Units.coe_map]

end HodgeAtoms
