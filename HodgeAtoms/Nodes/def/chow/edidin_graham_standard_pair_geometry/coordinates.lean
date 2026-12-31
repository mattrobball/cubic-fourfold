module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.torsor_cocycle
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.block_map
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.character_scalar

/-! # Coordinate functions on a torsor under a split torus -/

public section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms.Stack

universe u

variable {K : Type u} [Field K]

local notation "S" => Spec (CommRingCat.of K)

/-- A function on a scheme with an action of the split torus, multiplied on affine points by a
coordinate of the torus, is multiplied on all points by the unit of the coordinate character. -/
theorem smul_coordinate_of_affine {σ : Type u} [Finite σ] (i : σ) {V : Over S}
    [ModObj (SplitTorus.groupScheme K σ).X V] (x : Γ(V.left, ⊤))
    (hact : ∀ (R : Type u) [CommRing R] [Algebra K R]
      (g : (Spec (CommRingCat.of R)).asOver S ⟶ (SplitTorus.groupScheme K σ).X)
      (v : (Spec (CommRingCat.of R)).asOver S ⟶ V),
      let gi : R := ↑(SplitTorus.schemePointsMulEquiv (R := K) (A := R) g i)
      let gi' : Γ(((Spec (CommRingCat.of R)).asOver S).left, ⊤) :=
        (Scheme.ΓSpecIso (CommRingCat.of R)).inv gi
      (lift g v ≫ γ[(SplitTorus.groupScheme K σ).X, V]).left.appTop x = gi' * v.left.appTop x)
    {Y : Over S} (g : Y ⟶ (SplitTorus.groupScheme K σ).X) (v : Y ⟶ V) :
    (lift g v ≫ γ[(SplitTorus.groupScheme K σ).X, V]).left.appTop x =
      (charUnit (splitTorusOverSpecIso K σ).symm (Finsupp.single i 1) g).val *
        v.left.appTop x := by
  refine Scheme.OpenCover.ext_elem _ _ Y.left.affineCover fun l => ?_
  obtain ⟨R, hR⟩ : ∃ R : CommRingCat.{u}, Y.left.affineCover.X l = Spec R := ⟨_, rfl⟩
  generalize Y.left.affineCover.f l = fl
  revert fl
  rw [hR]
  intro fl
  change fl.appTop.hom _ = fl.appTop.hom _
  letI : Algebra K R := (Spec.preimage (fl ≫ Y.hom)).hom.toAlgebra
  have hw : fl ≫ Y.hom = ((Spec (CommRingCat.of R)).asOver S).hom :=
    (Spec.map_preimage (fl ≫ Y.hom)).symm
  let u : (Spec (CommRingCat.of R)).asOver S ⟶ Y := Over.homMk fl hw
  have h1 := hact R (u ≫ g) (u ≫ v)
  have hu : (charUnit (splitTorusOverSpecIso K σ).symm (Finsupp.single i 1) (u ≫ g)).val =
      (Scheme.ΓSpecIso (CommRingCat.of R)).inv
        (↑(SplitTorus.schemePointsMulEquiv (R := K) (A := R) (u ≫ g) i) : R) := by
    have h2 := charUnit_affine (splitTorusOverSpecIso K σ).symm (Finsupp.single i 1) R
      ((Spec (CommRingCat.of R)).asOver S).hom (u ≫ g)
    have h3 := splitTorus_character_scalar_eq σ i (u ≫ g)
    have h4 := h2.trans h3
    rw [← h4]
    exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso (CommRingCat.of R)).hom_inv_id _).symm
  have hl : (lift (u ≫ g) (u ≫ v) ≫ γ[(SplitTorus.groupScheme K σ).X, V]).left.appTop x =
      fl.appTop.hom ((lift g v ≫ γ[(SplitTorus.groupScheme K σ).X, V]).left.appTop x) := by
    rw [← comp_lift, Category.assoc, Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  have hr : (u ≫ v).left.appTop x = fl.appTop.hom (v.left.appTop x) := by
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  have hc : (charUnit (splitTorusOverSpecIso K σ).symm (Finsupp.single i 1) (u ≫ g)).val =
      fl.appTop.hom (charUnit (splitTorusOverSpecIso K σ).symm (Finsupp.single i 1) g).val :=
    charUnit_comp_val (splitTorusOverSpecIso K σ).symm (Finsupp.single i 1) u g
  rw [map_mul, ← hc, hu, ← hr, ← hl]
  exact h1

/-- A function on the total space of a torsor obtained from an equivariant map is transformed by
the cocycle of the character by which the group acts on it. -/
theorem torsorCocycle_coordinate {B : Scheme.{u}} {σ : Type u} [Finite σ] {Tgrp : Grp (Over B)}
    (split : Tgrp ≅ splitTorusOver B σ) (χ : σ →₀ ℤ) {W E V : Over B} [ModObj Tgrp.X E]
    [ModObj Tgrp.X V] (p : E ⟶ W) [IsFppfGTorsor (G := Tgrp.X) p] {X : Scheme.{u}}
    (b : W.left ≅ X) (q : E ⟶ V) [IsModHom Tgrp.X q] (x : Γ(V.left, ⊤))
    (hx : ∀ {Y : Over B} (g : Y ⟶ Tgrp.X) (v : Y ⟶ V),
      (lift g v ≫ γ[Tgrp.X, V]).left.appTop x = (charUnit split χ g).val * v.left.appTop x)
    {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ E.left)
    (h : f₁ ≫ p.left ≫ b.hom = f₂ ≫ p.left ≫ b.hom) :
    f₂.appTop.hom (q.left.appTop x) =
      (torsorCocycle p b split χ f₁ f₂ h).val * f₁.appTop.hom (q.left.appTop x) := by
  have h' : f₁ ≫ p.left = f₂ ≫ p.left := by
    rw [← cancel_mono b.hom, Category.assoc, Category.assoc]
    exact h
  have h₂ : f₂ ≫ E.hom = f₁ ≫ E.hom := by rw [← Over.w p, reassoc_of% h']
  let F₁ : Over.mk (f₁ ≫ E.hom) ⟶ E := Over.homMk f₁ rfl
  let F₂ : Over.mk (f₁ ≫ E.hom) ⟶ E := Over.homMk f₂ h₂
  have hF : F₂ ≫ p = F₁ ≫ p := by
    apply Over.OverMorphism.ext
    exact h'.symm
  let d := torsorDiff (G := Tgrp.X) p F₁ F₂ hF
  have hd : lift d F₁ ≫ γ[Tgrp.X, E] = F₂ := torsorDiff_smul (G := Tgrp.X) p F₁ F₂ hF
  have hm : F₂ ≫ q = lift d (F₁ ≫ q) ≫ γ[Tgrp.X, V] := by
    have e : γ[Tgrp.X, E] ≫ q = (Tgrp.X ◁ q) ≫ γ[Tgrp.X, V] := IsModHom.smul_hom
    rw [← hd, Category.assoc, e, lift_whiskerLeft_assoc]
  have hc : (torsorCocycle p b split χ f₁ f₂ h).val = (charUnit split χ d).val :=
    torsorCocycle_val p b split χ f₁ f₂ h rfl h₂ hF
  have h1 : (F₂ ≫ q).left.appTop x = f₂.appTop.hom (q.left.appTop x) := by
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  have h3 : (F₁ ≫ q).left.appTop x = f₁.appTop.hom (q.left.appTop x) := by
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  rw [hc, ← h1, ← h3, hm]
  exact hx d (F₁ ≫ q)

/-- A morphism to projective space has given homogeneous coordinates as soon as it is, on every
affine point, the morphism defined by the values of these coordinates. -/
theorem isBlockMap_of_affine_points {κ : Type u} {E : Over S} (s : κ → Γ(E.left, ⊤))
    (hs : ⨆ j, E.left.basicOpen (s j) = ⊤)
    (h : E.left ⟶ Proj (MvPolynomial.homogeneousSubmodule κ K))
    (hpt : ∀ (R : Type u) [CommRing R] [Algebra K R]
      (w : (Spec (CommRingCat.of R)).asOver S ⟶ E),
      ∃ hf : (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule κ K)).toIdeal.map
          (MvPolynomial.eval₂Hom
            (((Spec (CommRingCat.of R)).asOver S).hom.appTop.hom.comp
              (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) (fun j => w.left.appTop (s j))) = ⊤,
        w.left ≫ h = Proj.fromOfGlobalSections (MvPolynomial.homogeneousSubmodule κ K)
          (MvPolynomial.eval₂Hom
            (((Spec (CommRingCat.of R)).asOver S).hom.appTop.hom.comp
              (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) (fun j => w.left.appTop (s j))) hf) :
    IsBlockMap (E.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s h := by
  obtain ⟨h', hh'⟩ := exists_isBlockMap
    (E.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) s hs
  suffices e : h = h' by rwa [e]
  refine Scheme.Cover.hom_ext E.left.affineCover _ _ fun l => ?_
  obtain ⟨R, hR⟩ : ∃ R : CommRingCat.{u}, E.left.affineCover.X l = Spec R := ⟨_, rfl⟩
  generalize E.left.affineCover.f l = fl
  revert fl
  rw [hR]
  intro fl
  letI : Algebra K R := (Spec.preimage (fl ≫ E.hom)).hom.toAlgebra
  have hw : fl ≫ E.hom = ((Spec (CommRingCat.of R)).asOver S).hom :=
    (Spec.map_preimage (fl ≫ E.hom)).symm
  let w : (Spec (CommRingCat.of R)).asOver S ⟶ E := Over.homMk fl hw
  obtain ⟨hf, hwh⟩ := hpt R w
  have h1 := isBlockMap_fromOfGlobalSections _ _ hf
  rw [← hwh] at h1
  have h2 := hh'.comp fl
  have hc : fl.appTop.hom.comp
      (E.hom.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom) =
      ((Spec (CommRingCat.of R)).asOver S).hom.appTop.hom.comp
        (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom := by
    rw [← hw, Scheme.Hom.comp_appTop]
    rfl
  rw [hc] at h2
  refine h1.unique ?_ h2
  have h3 := congrArg (fun U : E.left.Opens => fl ⁻¹ᵁ U) hs
  refine Eq.trans ?_ h3
  change _ = fl ⁻¹ᵁ (⨆ j, E.left.basicOpen (s j))
  rw [Scheme.Hom.preimage_iSup]
  exact iSup_congr fun j => (Scheme.preimage_basicOpen_top fl (s j)).symm

end HodgeAtoms.Stack
