module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
public import Mathlib.AlgebraicGeometry.Gluing
import Mathlib.AlgebraicGeometry.Pullbacks

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Polynomial

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "res[" X ", " h "]" =>
  CommRingCat.Hom.hom ((X).presheaf.map (Quiver.Hom.op (homOfLE h)))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

-- `tp[O]` identifies the functions on an open set with the global functions of the open
-- subscheme.
set_option quotPrecheck false in
local notation "tp[" O "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE (Scheme.Opens.ι O) O ⊤
    (le_of_eq (Scheme.Opens.ι_preimage_self O).symm))

theorem appLE_top_congr {T X : Scheme.{u}} {U : X.Opens} {f g : T ⟶ X} (e : f = g)
    (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U) : f.appLE U ⊤ hf = g.appLE U ⊤ hg := by
  subst e
  rfl

theorem opens_appLE_top_bijective {X : Scheme.{u}} (O : X.Opens) :
    Function.Bijective tp[O] := by
  rw [Scheme.Opens.ι_appLE]
  have h₁ : O.ι ''ᵁ (⊤ : O.toScheme.Opens) ≤ O := by rw [Scheme.Opens.ι_image_top]
  have h₂ : O ≤ O.ι ''ᵁ (⊤ : O.toScheme.Opens) := by rw [Scheme.Opens.ι_image_top]
  have : IsIso (homOfLE h₁) := ⟨homOfLE h₂, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  exact ConcreteCategory.bijective_of_isIso (X.presheaf.map (homOfLE h₁).op)

theorem homOfLE_appLE_top {X : Scheme.{u}} {O P : X.Opens} (h : O ≤ P) (a : Γ(X, P)) :
    pb[X.homOfLE h, ⊤, ⊤, le_top] (tp[P] a) = tp[O] (res[X, h] a) := by
  have e₁ := Scheme.Hom.appLE_comp_appLE (X.homOfLE h) P.ι P ⊤ ⊤
    (le_of_eq (Scheme.Opens.ι_preimage_self P).symm) le_top
  have e₂ : ∀ (f : O.toScheme ⟶ X) (hf : ⊤ ≤ f ⁻¹ᵁ P), f = O.ι →
      f.appLE P ⊤ hf = X.presheaf.map (homOfLE h).op ≫
        O.ι.appLE O ⊤ (le_of_eq (Scheme.Opens.ι_preimage_self O).symm) := by
    rintro f hf rfl
    rw [Scheme.Hom.map_appLE]
  exact congrArg (fun φ => φ.hom a) (e₁.trans (e₂ _ _ (X.homOfLE_ι h)))

theorem comp_appLE_top {T Z X : Scheme.{u}} (f : T ⟶ Z) (g : Z ⟶ X) {U : X.Opens}
    (hg : ⊤ ≤ g ⁻¹ᵁ U) (h : ⊤ ≤ (f ≫ g) ⁻¹ᵁ U) (b : Γ(X, U)) :
    pb[f ≫ g, U, ⊤, h] b = pb[f, ⊤, ⊤, le_top] (pb[g, U, ⊤, hg] b) :=
  (congrArg (fun φ => φ.hom b)
    (Scheme.Hom.appLE_comp_appLE f g U ⊤ ⊤ hg le_top)).symm

/-- A morphism from an affine scheme into an affine open realising a given ring map. -/
theorem exists_hom_appLE_eq {T X : Scheme.{u}} [IsAffine T] {U : X.Opens} (hU : IsAffineOpen U)
    (ρ : Γ(X, U) ⟶ Γ(T, ⊤)) : ∃ (m : T ⟶ X) (h : ⊤ ≤ m ⁻¹ᵁ U), m.appLE U ⊤ h = ρ := by
  have h : ⊤ ≤ (T.isoSpec.hom ≫ Spec.map ρ ≫ hU.fromSpec) ⁻¹ᵁ U := by
    intro x _
    change hU.fromSpec ((Spec.map ρ) (T.isoSpec.hom x)) ∈ (U : Set X)
    rw [← hU.range_fromSpec]
    exact Set.mem_range_self _
  refine ⟨_, h, Spec.map_injective ((cancel_mono hU.fromSpec).mp ?_)⟩
  rw [IsAffineOpen.SpecMap_appLE_fromSpec _ hU (isAffineOpen_top T) h,
    IsAffineOpen.fromSpec_top, Iso.inv_hom_id_assoc]

/-- Two morphisms from an affine scheme into an affine open agree if they pull its functions
back alike. -/
theorem hom_eq_of_appLE_eq {T X : Scheme.{u}} [IsAffine T] {U : X.Opens} (hU : IsAffineOpen U)
    (m₁ m₂ : T ⟶ X) (h₁ : ⊤ ≤ m₁ ⁻¹ᵁ U) (h₂ : ⊤ ≤ m₂ ⁻¹ᵁ U)
    (h : pb[m₁, U, ⊤, h₁] = pb[m₂, U, ⊤, h₂]) : m₁ = m₂ := by
  have e := IsAffineOpen.SpecMap_appLE_fromSpec m₁ hU (isAffineOpen_top T) h₁
  rw [CommRingCat.hom_ext h,
    IsAffineOpen.SpecMap_appLE_fromSpec m₂ hU (isAffineOpen_top T) h₂,
    IsAffineOpen.fromSpec_top] at e
  exact ((cancel_epi T.isoSpec.inv).mp e).symm

/-- Morphisms from an open subscheme agree if they agree near every point. -/
theorem hom_eq_of_locally_eq {X Y : Scheme.{u}} {T : X.Opens} (g₁ g₂ : T.toScheme ⟶ Y)
    (h : ∀ x ∈ T, ∃ (N : X.Opens) (hN : N ≤ T), x ∈ N ∧
      X.homOfLE hN ≫ g₁ = X.homOfLE hN ≫ g₂) : g₁ = g₂ := by
  choose N hN hx he using h
  have hcov : ∀ x : T.toScheme, ∃ (j : T) (y : (N j.1 j.2).toScheme),
      X.homOfLE (hN j.1 j.2) y = x := fun x =>
    ⟨x, ⟨x.1, hx x.1 x.2⟩, Subtype.ext (Scheme.homOfLE_apply (hN x.1 x.2) _)⟩
  exact Scheme.Cover.hom_ext (Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) T
    (fun j => (N j.1 j.2).toScheme) (fun j => X.homOfLE (hN j.1 j.2)) hcov
    (fun j => inferInstance)) g₁ g₂ (fun j => he j.1 j.2)

/-- Morphisms from two open subschemes covering an open that agree on the intersection glue. -/
theorem exists_hom_of_sup_opens {X Y : Scheme.{u}} {T U W : X.Opens} (hU : U ≤ T) (hW : W ≤ T)
    (hc : T ≤ U ⊔ W) (f : U.toScheme ⟶ Y) (g : W.toScheme ⟶ Y)
    (h : X.homOfLE (inf_le_left : U ⊓ W ≤ U) ≫ f = X.homOfLE (inf_le_right : U ⊓ W ≤ W) ≫ g) :
    ∃ e : T.toScheme ⟶ Y, X.homOfLE hU ≫ e = f ∧ X.homOfLE hW ≫ e = g := by
  let Z : Bool → Scheme.{u} := fun b => Bool.rec W.toScheme U.toScheme b
  let m : ∀ b, Z b ⟶ T.toScheme := fun b => Bool.rec (motive := fun b => Z b ⟶ T.toScheme)
    (X.homOfLE hW) (X.homOfLE hU) b
  let k : ∀ b, Z b ⟶ Y := fun b => Bool.rec (motive := fun b => Z b ⟶ Y) g f b
  have hm : ∀ b, IsOpenImmersion (m b) := fun b => by
    cases b
    · exact inferInstanceAs (IsOpenImmersion (X.homOfLE hW))
    · exact inferInstanceAs (IsOpenImmersion (X.homOfLE hU))
  have hcov : ∀ x : T.toScheme, ∃ b y, (m b).base y = x := fun x => by
    rcases Opens.mem_sup.mp (hc x.2) with hx | hx
    · exact ⟨true, ⟨x.1, hx⟩, Subtype.ext (Scheme.homOfLE_apply hU _)⟩
    · exact ⟨false, ⟨x.1, hx⟩, Subtype.ext (Scheme.homOfLE_apply hW _)⟩
  let 𝒰 : T.toScheme.OpenCover :=
    Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) Bool Z m hcov hm
  have hpb := isPullback_opens_inf_le hU hW
  have htf : pullback.fst (X.homOfLE hU) (X.homOfLE hW) ≫ f =
      pullback.snd (X.homOfLE hU) (X.homOfLE hW) ≫ g := by
    rw [← cancel_epi hpb.isoPullback.hom, hpb.isoPullback_hom_fst_assoc,
      hpb.isoPullback_hom_snd_assoc]
    exact h
  have hk : ∀ a b : 𝒰.I₀, pullback.fst (𝒰.f a) (𝒰.f b) ≫ k a =
      pullback.snd (𝒰.f a) (𝒰.f b) ≫ k b := by
    intro (a : Bool) (b : Bool)
    cases a <;> cases b
    · change pullback.fst (X.homOfLE hW) (X.homOfLE hW) ≫ g =
        pullback.snd (X.homOfLE hW) (X.homOfLE hW) ≫ g
      rw [(cancel_mono (X.homOfLE hW)).mp pullback.condition]
    · have e := congrArg ((pullbackSymmetry (X.homOfLE hW) (X.homOfLE hU)).hom ≫ ·) htf
      simp only [pullbackSymmetry_hom_comp_fst_assoc, pullbackSymmetry_hom_comp_snd_assoc] at e
      exact e.symm
    · exact htf
    · change pullback.fst (X.homOfLE hU) (X.homOfLE hU) ≫ f =
        pullback.snd (X.homOfLE hU) (X.homOfLE hU) ≫ f
      rw [(cancel_mono (X.homOfLE hU)).mp pullback.condition]
  exact ⟨𝒰.glueMorphisms k hk, 𝒰.ι_glueMorphisms k hk true, 𝒰.ι_glueMorphisms k hk false⟩

namespace PoleData

variable {S Y X X' : Scheme.{u}} {r : X ⟶ Y} {p : S ⟶ X} {Um : X.Opens}
  {r' : X' ⟶ Y} {p' : S ⟶ X'} {Um' : X'.Opens} {V : Y.Opens}

theorem isAffineOpen_compl [IsAffineHom (Um.ι ≫ r)] (hV : IsAffineOpen V) :
    IsAffineOpen (r ⁻¹ᵁ V ⊓ Um) := by
  have h := (hV.preimage (Um.ι ≫ r)).image_of_isOpenImmersion Um.ι
  have e : Um.ι ''ᵁ ((Um.ι ≫ r) ⁻¹ᵁ V) = r ⁻¹ᵁ V ⊓ Um := by
    rw [Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_comm]
  rwa [e] at h

/-- Two pole charts over `V` whose functions satisfy the same linear relations over the target
are related by a morphism over the target, carrying the marking to the marking and pulling the
second function back to the first. -/
theorem exists_hom_of_same_relations [IsClosedImmersion p] [IsClosedImmersion p']
    [IsClosedImmersion (p ≫ r)] [IsAffineHom (Um.ι ≫ r)] [IsAffineHom (Um'.ι ≫ r')]
    (D : PoleData r p Um V) (D' : PoleData r' p' Um' V) (hV : IsAffineOpen V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hUm' : ∀ x, x ∈ Um' ↔ x ∉ Set.range p')
    (hr' : ∀ W : Y.Opens, IsIso (r'.app W)) (hpp : p ≫ r = p' ≫ r')
    (hrel : ∀ f : Γ(Y, V), (p ≫ r).app V f = 0 → ∃ c : Γ(Y, V),
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f * D.h = pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c ∧
      pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] f * D'.h =
        pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] c) :
    ∃ g : (r ⁻¹ᵁ V).toScheme ⟶ X',
      g ≫ r' = (r ⁻¹ᵁ V).ι ≫ r ∧
      (∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ V).toScheme),
        a ≫ (r ⁻¹ᵁ V).ι = z ≫ p → a ≫ g = z ≫ p') ∧
      ∃ h : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g) ⁻¹ᵁ
          (r' ⁻¹ᵁ V ⊓ Um'),
        pb[X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g, r' ⁻¹ᵁ V ⊓ Um', ⊤, h] D'.h =
          tp[r ⁻¹ᵁ V ⊓ Um] D.h := by
  have hcl' : IsClosedImmersion (p' ≫ r') := hpp ▸ inferInstance
  have hU : IsAffineOpen (r ⁻¹ᵁ V ⊓ Um) := isAffineOpen_compl hV
  have hU' : IsAffineOpen (r' ⁻¹ᵁ V ⊓ Um') := isAffineOpen_compl hV
  have hsh : Function.Surjective
      (eval₂RingHom pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] D'.h) := fun m => by
    obtain ⟨P, hP⟩ := D'.exists_eval_h hUm' hr' hV m
    exact ⟨P, hP⟩
  have hsu : Function.Surjective (eval₂RingHom pb[r', V, D'.W, D'.le] D'.u) := fun m => by
    obtain ⟨P, hP⟩ := D'.exists_eval_u hUm' hr' hV hU' m
    exact ⟨P, hP⟩
  have hh := poleData_eval_h_eq_zero D D' hUm' hr' hpp hrel
  have hu := poleData_eval_u_eq_zero D D' hU' hh
  obtain ⟨σ, hσ⟩ : ∃ σ : Γ(X', r' ⁻¹ᵁ V ⊓ Um') →+* Γ(X, r ⁻¹ᵁ V ⊓ Um),
      σ.comp (eval₂RingHom pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] D'.h) =
        eval₂RingHom pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] D.h :=
    ⟨RingHom.liftOfSurjective _ hsh ⟨_, fun P hP => RingHom.mem_ker.mpr (hh P (RingHom.mem_ker.mp hP))⟩,
      RingHom.liftOfRightInverse_comp _ _ _ _⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : Γ(X', D'.W) →+* Γ(X, D.W),
      τ.comp (eval₂RingHom pb[r', V, D'.W, D'.le] D'.u) =
        eval₂RingHom pb[r, V, D.W, D.le] D.u :=
    ⟨RingHom.liftOfSurjective _ hsu ⟨_, fun P hP => RingHom.mem_ker.mpr (hu P (RingHom.mem_ker.mp hP))⟩,
      RingHom.liftOfRightInverse_comp _ _ _ _⟩
  have hσa : ∀ a, σ (pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] a) =
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a := fun a => by
    have := RingHom.congr_fun hσ (C a)
    simpa using this
  have hσh : σ D'.h = D.h := by
    have := RingHom.congr_fun hσ Polynomial.X
    simpa using this
  have hτa : ∀ a, τ (pb[r', V, D'.W, D'.le] a) = pb[r, V, D.W, D.le] a := fun a => by
    have := RingHom.congr_fun hτ (C a)
    simpa using this
  have hτu : τ D'.u = D.u := by
    have := RingHom.congr_fun hτ Polynomial.X
    simpa using this
  have : IsAffine (r ⁻¹ᵁ V ⊓ Um : X.Opens).toScheme := hU
  have : IsAffine D.W.toScheme := D.isAffine
  obtain ⟨gU, hgU, hgU'⟩ := exists_hom_appLE_eq (T := (r ⁻¹ᵁ V ⊓ Um : X.Opens).toScheme) hU'
    (CommRingCat.ofHom (tp[r ⁻¹ᵁ V ⊓ Um].comp σ))
  obtain ⟨gW, hgW, hgW'⟩ := exists_hom_appLE_eq (T := D.W.toScheme) D'.isAffine
    (CommRingCat.ofHom (tp[D.W].comp τ))
  have hgUa : ∀ b, pb[gU, r' ⁻¹ᵁ V ⊓ Um', ⊤, hgU] b = tp[r ⁻¹ᵁ V ⊓ Um] (σ b) := fun b =>
    congrArg (fun φ => φ.hom b) hgU'
  have hgWa : ∀ c, pb[gW, D'.W, ⊤, hgW] c = tp[D.W] (τ c) := fun c =>
    congrArg (fun φ => φ.hom c) hgW'
  have hagree : X.homOfLE D.basic_le ≫ gU = X.homOfLE (X.basicOpen_le D.u) ≫ gW := by
    have : IsAffine (X.basicOpen D.u).toScheme := D.isAffine.basicOpen D.u
    have h₁ : ⊤ ≤ (X.homOfLE D.basic_le ≫ gU) ⁻¹ᵁ (r' ⁻¹ᵁ V ⊓ Um') := fun x _ =>
      hgU (show X.homOfLE D.basic_le x ∈ (⊤ : Opens _) from trivial)
    have hm₂ : ⊤ ≤ (X.homOfLE (X.basicOpen_le D.u) ≫ gW) ⁻¹ᵁ D'.W := fun x _ =>
      hgW (show X.homOfLE (X.basicOpen_le D.u) x ∈ (⊤ : Opens _) from trivial)
    have hm₂a : ∀ c, pb[X.homOfLE (X.basicOpen_le D.u) ≫ gW, D'.W, ⊤, hm₂] c =
        tp[X.basicOpen D.u] (res[X, X.basicOpen_le D.u] (τ c)) := fun c => by
      rw [comp_appLE_top _ _ hgW, hgWa, homOfLE_appLE_top]
    have hunit : IsUnit (tp[X.basicOpen D.u] (res[X, X.basicOpen_le D.u] D.u)) :=
      D.isUnit_u.map _
    have h₂T : ⊤ ≤ (X.homOfLE (X.basicOpen_le D.u) ≫ gW) ⁻¹ᵁ (X'.basicOpen D'.u) := by
      have e := Scheme.basicOpen_appLE (X.homOfLE (X.basicOpen_le D.u) ≫ gW) ⊤ D'.W hm₂ D'.u
      rw [hm₂a, hτu, Scheme.basicOpen_of_isUnit _ hunit] at e
      exact e.le.trans inf_le_right
    have h₂ : ⊤ ≤ (X.homOfLE (X.basicOpen_le D.u) ≫ gW) ⁻¹ᵁ (r' ⁻¹ᵁ V ⊓ Um') :=
      h₂T.trans ((Opens.map _).monotone D'.basic_le)
    refine hom_eq_of_appLE_eq hU' _ _ h₁ h₂ ?_
    obtain ⟨β, hβ⟩ : ∃ β : Γ(X', X'.basicOpen D'.u) →+* Γ((X.basicOpen D.u).toScheme, ⊤),
        β = pb[X.homOfLE (X.basicOpen_le D.u) ≫ gW, X'.basicOpen D'.u, ⊤, h₂T] := ⟨_, rfl⟩
    have hβW : ∀ c, β (res[X', X'.basicOpen_le D'.u] c) =
        tp[X.basicOpen D.u] (res[X, X.basicOpen_le D.u] (τ c)) := fun c => by
      rw [hβ, ← hm₂a]
      exact congrArg (fun φ => φ.hom c)
        (Scheme.Hom.map_appLE _ h₂T (homOfLE (X'.basicOpen_le D'.u)).op)
    have hβU : ∀ b, pb[X.homOfLE (X.basicOpen_le D.u) ≫ gW, r' ⁻¹ᵁ V ⊓ Um', ⊤, h₂] b =
        β (res[X', D'.basic_le] b) := fun b => by
      rw [hβ]
      exact (congrArg (fun φ => φ.hom b)
        (Scheme.Hom.map_appLE _ h₂T (homOfLE D'.basic_le).op)).symm
    have h₁b : ∀ b, pb[X.homOfLE D.basic_le ≫ gU, r' ⁻¹ᵁ V ⊓ Um', ⊤, h₁] b =
        tp[X.basicOpen D.u] (res[X, D.basic_le] (σ b)) := fun b => by
      rw [comp_appLE_top _ _ hgU, hgUa, homOfLE_appLE_top]
    refine (RingHom.cancel_right hsh).mp (Polynomial.ringHom_ext (fun a => ?_) ?_)
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      have hres : res[X', D'.basic_le] (pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] a) =
          res[X', X'.basicOpen_le D'.u] (pb[r', V, D'.W, D'.le] a) := by
        rw [functionRestrict_appLE, functionRestrict_appLE]
      rw [h₁b, hβU, hres, hβW, hσa, hτa, functionRestrict_appLE, functionRestrict_appLE]
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      rw [h₁b, hβU, hσh]
      have hmul' : res[X', D'.basic_le] D'.h * res[X', X'.basicOpen_le D'.u] D'.u = 1 := D'.mul
      have hmul : res[X, D.basic_le] D.h * res[X, X.basicOpen_le D.u] D.u = 1 := D.mul
      have e₁ := congrArg β hmul'
      rw [map_mul, map_one, hβW, hτu] at e₁
      have e₂ := congrArg (tp[X.basicOpen D.u]) hmul
      rw [map_mul, map_one] at e₂
      exact hunit.mul_right_cancel (e₂.trans e₁.symm)
  have hle : (r ⁻¹ᵁ V ⊓ Um) ⊓ D.W ≤ X.basicOpen D.u :=
    (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans D.basic_u.ge
  obtain ⟨g, hg₁, hg₂⟩ := exists_hom_of_sup_opens (T := r ⁻¹ᵁ V)
    (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) D.le
    (fun x hx => by
      rcases Opens.mem_sup.mp (D.cover hx) with h | h
      · exact Opens.mem_sup.mpr (Or.inl ⟨hx, h⟩)
      · exact Opens.mem_sup.mpr (Or.inr h))
    gU gW (by
      rw [← X.homOfLE_homOfLE hle D.basic_le, ← X.homOfLE_homOfLE hle (X.basicOpen_le D.u),
        Category.assoc, Category.assoc, hagree])
  have hUr : gU ≫ r' = (r ⁻¹ᵁ V ⊓ Um : X.Opens).ι ≫ r := by
    have h₁ : ⊤ ≤ (gU ≫ r') ⁻¹ᵁ V := hgU.trans ((Opens.map _).monotone inf_le_left)
    have h₂ : ⊤ ≤ ((r ⁻¹ᵁ V ⊓ Um : X.Opens).ι ≫ r) ⁻¹ᵁ V := fun x _ => x.2.1
    refine hom_eq_of_appLE_eq hV _ _ h₁ h₂ (RingHom.ext fun a => ?_)
    have e₁ : pb[gU ≫ r', V, ⊤, h₁] a =
        pb[gU, r' ⁻¹ᵁ V ⊓ Um', ⊤, hgU] (pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] a) :=
      (congrArg (fun φ => φ.hom a)
        (Scheme.Hom.appLE_comp_appLE gU r' V (r' ⁻¹ᵁ V ⊓ Um') ⊤ inf_le_left hgU)).symm
    have e₂ : pb[(r ⁻¹ᵁ V ⊓ Um : X.Opens).ι ≫ r, V, ⊤, h₂] a =
        tp[r ⁻¹ᵁ V ⊓ Um] (pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] a) :=
      (congrArg (fun φ => φ.hom a) (Scheme.Hom.appLE_comp_appLE
        (r ⁻¹ᵁ V ⊓ Um : X.Opens).ι r V (r ⁻¹ᵁ V ⊓ Um) ⊤ inf_le_left
        (le_of_eq (Scheme.Opens.ι_preimage_self _).symm))).symm
    rw [e₁, e₂, hgUa, hσa]
  have hWr : gW ≫ r' = D.W.ι ≫ r := by
    have h₁ : ⊤ ≤ (gW ≫ r') ⁻¹ᵁ V := hgW.trans ((Opens.map _).monotone D'.le)
    have h₂ : ⊤ ≤ (D.W.ι ≫ r) ⁻¹ᵁ V := fun x _ => D.le x.2
    refine hom_eq_of_appLE_eq hV _ _ h₁ h₂ (RingHom.ext fun a => ?_)
    have e₁ : pb[gW ≫ r', V, ⊤, h₁] a =
        pb[gW, D'.W, ⊤, hgW] (pb[r', V, D'.W, D'.le] a) :=
      (congrArg (fun φ => φ.hom a)
        (Scheme.Hom.appLE_comp_appLE gW r' V D'.W ⊤ D'.le hgW)).symm
    have e₂ : pb[D.W.ι ≫ r, V, ⊤, h₂] a = tp[D.W] (pb[r, V, D.W, D.le] a) :=
      (congrArg (fun φ => φ.hom a) (Scheme.Hom.appLE_comp_appLE D.W.ι r V D.W ⊤ D.le
        (le_of_eq (Scheme.Opens.ι_preimage_self _).symm))).symm
    rw [e₁, e₂, hgWa, hτa]
  have hgr : g ≫ r' = (r ⁻¹ᵁ V).ι ≫ r := by
    refine hom_eq_of_locally_eq _ _ fun x hx => ?_
    rcases Opens.mem_sup.mp (D.cover hx) with h | h
    · refine ⟨r ⁻¹ᵁ V ⊓ Um, inf_le_left, ⟨hx, h⟩, ?_⟩
      rw [← Category.assoc, hg₁, hUr, ← Category.assoc, X.homOfLE_ι]
    · refine ⟨D.W, D.le, h, ?_⟩
      rw [← Category.assoc, hg₂, hWr, ← Category.assoc, X.homOfLE_ι]
  have hmark : (p ∣_ (r ⁻¹ᵁ V)) ≫ g = (p ⁻¹ᵁ (r ⁻¹ᵁ V)).ι ≫ p' := by
    have hpre := D.appLE_marking hUm
    have hOW : p ⁻¹ᵁ (r ⁻¹ᵁ V) ≤ p ⁻¹ᵁ D.W := hpre.ge
    have hk : p ∣_ (r ⁻¹ᵁ V) = p.resLE D.W (p ⁻¹ᵁ (r ⁻¹ᵁ V)) hOW ≫ X.homOfLE D.le := by
      rw [← cancel_mono (r ⁻¹ᵁ V).ι, morphismRestrict_ι, Category.assoc, X.homOfLE_ι,
        Scheme.Hom.resLE_comp_ι]
    rw [hk, Category.assoc, hg₂]
    have : IsAffine (p ⁻¹ᵁ (r ⁻¹ᵁ V)).toScheme := hV.preimage (p ≫ r)
    have h₁ : ⊤ ≤ (p.resLE D.W (p ⁻¹ᵁ (r ⁻¹ᵁ V)) hOW ≫ gW) ⁻¹ᵁ D'.W := fun x _ =>
      hgW (show p.resLE D.W (p ⁻¹ᵁ (r ⁻¹ᵁ V)) hOW x ∈ (⊤ : Opens _) from trivial)
    have h₂ : ⊤ ≤ ((p ⁻¹ᵁ (r ⁻¹ᵁ V)).ι ≫ p') ⁻¹ᵁ D'.W := fun x _ => by
      have e := D'.appLE_marking hUm'
      have hx : x.1 ∈ (p' ≫ r') ⁻¹ᵁ V := by
        rw [← hpp]
        exact x.2
      rw [← e] at hx
      exact hx
    refine hom_eq_of_appLE_eq D'.isAffine _ _ h₁ h₂ ?_
    refine (RingHom.cancel_right hsu).mp (Polynomial.ringHom_ext (fun a => ?_) ?_)
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      have key : (p.resLE D.W (p ⁻¹ᵁ (r ⁻¹ᵁ V)) hOW ≫ gW) ≫ r' =
          ((p ⁻¹ᵁ (r ⁻¹ᵁ V)).ι ≫ p') ≫ r' := by
        rw [Category.assoc, hWr, ← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc,
          Category.assoc, hpp]
      have h₃ : ⊤ ≤ ((p.resLE D.W (p ⁻¹ᵁ (r ⁻¹ᵁ V)) hOW ≫ gW) ≫ r') ⁻¹ᵁ V :=
        h₁.trans ((Opens.map _).monotone D'.le)
      have h₄ : ⊤ ≤ (((p ⁻¹ᵁ (r ⁻¹ᵁ V)).ι ≫ p') ≫ r') ⁻¹ᵁ V :=
        h₂.trans ((Opens.map _).monotone D'.le)
      have e := congrArg (fun φ => φ.hom a) (appLE_top_congr key h₃ h₄)
      have e₁ := congrArg (fun φ => φ.hom a) (Scheme.Hom.appLE_comp_appLE
        (p.resLE D.W (p ⁻¹ᵁ (r ⁻¹ᵁ V)) hOW ≫ gW) r' V D'.W ⊤ D'.le h₁)
      have e₂ := congrArg (fun φ => φ.hom a) (Scheme.Hom.appLE_comp_appLE
        ((p ⁻¹ᵁ (r ⁻¹ᵁ V)).ι ≫ p') r' V D'.W ⊤ D'.le h₂)
      exact e₁.trans (e.trans e₂.symm)
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      have hzero : ∀ {Z : Scheme.{u}} (q : S ⟶ Z) [IsClosedImmersion q] (N : Z.affineOpens)
          (w : Γ(Z, N)) (_ : w ∈ q.ker.ideal N)
          (hq : ⊤ ≤ ((p ⁻¹ᵁ (r ⁻¹ᵁ V)).ι ≫ q) ⁻¹ᵁ (N : Z.Opens))
          (hq' : p ⁻¹ᵁ (r ⁻¹ᵁ V) ≤ q ⁻¹ᵁ (N : Z.Opens)),
          pb[(p ⁻¹ᵁ (r ⁻¹ᵁ V)).ι ≫ q, (N : Z.Opens), ⊤, hq] w = 0 := by
        intro Z q _ N w hw hq hq'
        have e := congrArg (fun φ => φ.hom w) (Scheme.Hom.appLE_comp_appLE
          (p ⁻¹ᵁ (r ⁻¹ᵁ V)).ι q (N : Z.Opens) (p ⁻¹ᵁ (r ⁻¹ᵁ V)) ⊤ hq'
          (le_of_eq (Scheme.Opens.ι_preimage_self _).symm))
        have h0 : pb[q, (N : Z.Opens), p ⁻¹ᵁ (r ⁻¹ᵁ V), hq'] w = 0 := by
          rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hw
          have e' : q.appLE (N : Z.Opens) (p ⁻¹ᵁ (r ⁻¹ᵁ V)) hq' =
              q.app N ≫ S.presheaf.map (homOfLE hq').op := by
            rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map]
          rw [e', CommRingCat.comp_apply, hw, map_zero]
        refine e.symm.trans ?_
        change tp[p ⁻¹ᵁ (r ⁻¹ᵁ V)] (pb[q, (N : Z.Opens), p ⁻¹ᵁ (r ⁻¹ᵁ V), hq'] w) = 0
        rw [h0, map_zero]
      have hq'₂ : p ⁻¹ᵁ (r ⁻¹ᵁ V) ≤ p' ⁻¹ᵁ D'.W := by
        rw [D'.appLE_marking hUm', ← hpp]
        rfl
      have hu' : D'.u ∈ p'.ker.ideal ⟨D'.W, D'.isAffine⟩ := by
        rw [D'.ker]
        exact Ideal.mem_span_singleton_self _
      have hu₀ : D.u ∈ p.ker.ideal ⟨D.W, D.isAffine⟩ := by
        rw [D.ker]
        exact Ideal.mem_span_singleton_self _
      rw [hzero p' ⟨D'.W, D'.isAffine⟩ D'.u hu' h₂ hq'₂]
      have h₅ : ⊤ ≤ ((p ⁻¹ᵁ (r ⁻¹ᵁ V)).ι ≫ p) ⁻¹ᵁ D.W := fun x _ => hOW x.2
      have e₃ : pb[p.resLE D.W (p ⁻¹ᵁ (r ⁻¹ᵁ V)) hOW ≫ gW, D'.W, ⊤, h₁] D'.u =
          pb[p.resLE D.W (p ⁻¹ᵁ (r ⁻¹ᵁ V)) hOW, ⊤, ⊤, le_top] (tp[D.W] D.u) := by
        rw [comp_appLE_top _ _ hgW, hgWa, hτu]
      have h₆ : ⊤ ≤ (p.resLE D.W (p ⁻¹ᵁ (r ⁻¹ᵁ V)) hOW ≫ D.W.ι) ⁻¹ᵁ D.W := fun x _ =>
        (p.resLE D.W (p ⁻¹ᵁ (r ⁻¹ᵁ V)) hOW x).2
      have e₄ := comp_appLE_top (p.resLE D.W (p ⁻¹ᵁ (r ⁻¹ᵁ V)) hOW) D.W.ι
        (le_of_eq (Scheme.Opens.ι_preimage_self _).symm) h₆ D.u
      have e₅ := congrArg (fun φ => φ.hom D.u)
        (appLE_top_congr (p.resLE_comp_ι hOW) h₆ h₅)
      exact e₃.trans (e₄.symm.trans (e₅.trans
        (hzero p ⟨D.W, D.isAffine⟩ D.u hu₀ h₅ hOW)))
  refine ⟨g, hgr, ?_, ?_⟩
  · intro Z z a ha
    have hz : Set.range z ⊆ Set.range (p ⁻¹ᵁ (r ⁻¹ᵁ V)).ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change p (z x) ∈ r ⁻¹ᵁ V
      have e : (a ≫ (r ⁻¹ᵁ V).ι) x = p (z x) := by rw [ha]; rfl
      rw [← e]
      exact (a x).2
    obtain ⟨z₀, hz₀⟩ : ∃ z₀ : Z ⟶ (p ⁻¹ᵁ (r ⁻¹ᵁ V)).toScheme,
        z₀ ≫ (p ⁻¹ᵁ (r ⁻¹ᵁ V)).ι = z :=
      ⟨IsOpenImmersion.lift _ z hz, IsOpenImmersion.lift_fac _ _ _⟩
    have e : a = z₀ ≫ (p ∣_ (r ⁻¹ᵁ V)) := by
      rw [← cancel_mono (r ⁻¹ᵁ V).ι, Category.assoc, morphismRestrict_ι, reassoc_of% hz₀, ha]
    rw [e, Category.assoc, hmark, reassoc_of% hz₀]
  · have h : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g) ⁻¹ᵁ
        (r' ⁻¹ᵁ V ⊓ Um') := by
      rw [hg₁]
      exact hgU
    refine ⟨h, ?_⟩
    rw [appLE_top_congr hg₁ h hgU, hgUa, hσh]

/-- There is only one morphism over the target that carries the marking to the marking and
pulls the second function back to the first. -/
theorem hom_unique_of_same_relations [IsClosedImmersion p] [IsClosedImmersion p']
    [IsClosedImmersion (p ≫ r)] [IsAffineHom (Um.ι ≫ r)] [IsAffineHom (Um'.ι ≫ r')]
    (D : PoleData r p Um V) (D' : PoleData r' p' Um' V) (hV : IsAffineOpen V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hUm' : ∀ x, x ∈ Um' ↔ x ∉ Set.range p')
    (hr' : ∀ W : Y.Opens, IsIso (r'.app W)) (hpp : p ≫ r = p' ≫ r')
    (g₁ g₂ : (r ⁻¹ᵁ V).toScheme ⟶ X')
    (hg₁ : g₁ ≫ r' = (r ⁻¹ᵁ V).ι ≫ r) (hg₂ : g₂ ≫ r' = (r ⁻¹ᵁ V).ι ≫ r)
    (hm₁ : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ V).toScheme),
      a ≫ (r ⁻¹ᵁ V).ι = z ≫ p → a ≫ g₁ = z ≫ p')
    (hm₂ : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ V).toScheme),
      a ≫ (r ⁻¹ᵁ V).ι = z ≫ p → a ≫ g₂ = z ≫ p')
    (hh₁ : ∃ h : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g₁) ⁻¹ᵁ
        (r' ⁻¹ᵁ V ⊓ Um'),
      pb[X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g₁, r' ⁻¹ᵁ V ⊓ Um', ⊤, h] D'.h =
        tp[r ⁻¹ᵁ V ⊓ Um] D.h)
    (hh₂ : ∃ h : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g₂) ⁻¹ᵁ
        (r' ⁻¹ᵁ V ⊓ Um'),
      pb[X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g₂, r' ⁻¹ᵁ V ⊓ Um', ⊤, h] D'.h =
        tp[r ⁻¹ᵁ V ⊓ Um] D.h) : g₁ = g₂ := by
  have hcl' : IsClosedImmersion (p' ≫ r') := hpp ▸ inferInstance
  have hU : IsAffineOpen (r ⁻¹ᵁ V ⊓ Um) := isAffineOpen_compl hV
  have hU' : IsAffineOpen (r' ⁻¹ᵁ V ⊓ Um') := isAffineOpen_compl hV
  have : IsAffine (r ⁻¹ᵁ V ⊓ Um : X.Opens).toScheme := hU
  have hsh : Function.Surjective
      (eval₂RingHom pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] D'.h) := fun m => by
    obtain ⟨P, hP⟩ := D'.exists_eval_h hUm' hr' hV m
    exact ⟨P, hP⟩
  have hagree : X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g₁ =
      X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g₂ := by
    obtain ⟨h₁, e₁⟩ := hh₁
    obtain ⟨h₂, e₂⟩ := hh₂
    refine hom_eq_of_appLE_eq hU' _ _ h₁ h₂ ?_
    refine (RingHom.cancel_right hsh).mp (Polynomial.ringHom_ext (fun a => ?_) ?_)
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      have key : (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g₁) ≫ r' =
          (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g₂) ≫ r' := by
        rw [Category.assoc, Category.assoc, hg₁, hg₂]
      have h₃ : ⊤ ≤ ((X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g₁) ≫ r') ⁻¹ᵁ V :=
        h₁.trans ((Opens.map _).monotone inf_le_left)
      have h₄ : ⊤ ≤ ((X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g₂) ≫ r') ⁻¹ᵁ V :=
        h₂.trans ((Opens.map _).monotone inf_le_left)
      have e := congrArg (fun φ => φ.hom a) (appLE_top_congr key h₃ h₄)
      have f₁ := congrArg (fun φ => φ.hom a) (Scheme.Hom.appLE_comp_appLE
        (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g₁) r' V (r' ⁻¹ᵁ V ⊓ Um') ⊤
        inf_le_left h₁)
      have f₂ := congrArg (fun φ => φ.hom a) (Scheme.Hom.appLE_comp_appLE
        (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g₂) r' V (r' ⁻¹ᵁ V ⊓ Um') ⊤
        inf_le_left h₂)
      exact f₁.trans (e.trans f₂.symm)
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      rw [e₁, e₂]
  refine hom_eq_of_locally_eq _ _ fun x hx => ?_
  by_cases hxm : x ∈ Um
  · exact ⟨r ⁻¹ᵁ V ⊓ Um, inf_le_left, ⟨hx, hxm⟩, hagree⟩
  have hxp : x ∈ Set.range p := by
    by_contra h
    exact hxm ((hUm x).mpr h)
  have hxW : x ∈ D.W := by
    rcases Opens.mem_sup.mp (D.cover hx) with h | h
    · exact absurd h hxm
    · exact h
  obtain ⟨s, rfl⟩ := hxp
  have hs : s ∈ p ⁻¹ᵁ (r ⁻¹ᵁ V) := hx
  have himg : ∀ g : (r ⁻¹ᵁ V).toScheme ⟶ X',
      (∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ V).toScheme),
        a ≫ (r ⁻¹ᵁ V).ι = z ≫ p → a ≫ g = z ≫ p') → g ⟨p s, hx⟩ ∈ D'.W := by
    intro g hg
    have e := hg (p ⁻¹ᵁ (r ⁻¹ᵁ V)).ι (p ∣_ (r ⁻¹ᵁ V)) (morphismRestrict_ι _ _)
    have e' := congrArg (fun φ : (p ⁻¹ᵁ (r ⁻¹ᵁ V)).toScheme ⟶ X' => φ ⟨s, hs⟩) e
    have hpt : (p ∣_ (r ⁻¹ᵁ V)) ⟨s, hs⟩ = (⟨p s, hx⟩ : (r ⁻¹ᵁ V).toScheme) :=
      Subtype.ext (congrArg (fun φ : (p ⁻¹ᵁ (r ⁻¹ᵁ V)).toScheme ⟶ X => φ ⟨s, hs⟩)
        (morphismRestrict_ι p (r ⁻¹ᵁ V)))
    change g ((p ∣_ (r ⁻¹ᵁ V)) ⟨s, hs⟩) = p' s at e'
    rw [hpt] at e'
    rw [e']
    have hs' : s ∈ (p' ≫ r') ⁻¹ᵁ V := by
      rw [← hpp]
      exact hs
    rw [← D'.appLE_marking hUm'] at hs'
    exact hs'
  have hxΩ : p s ∈ (r ⁻¹ᵁ V).ι ''ᵁ (g₁ ⁻¹ᵁ D'.W ⊓ g₂ ⁻¹ᵁ D'.W) ⊓ D.W :=
    ⟨⟨⟨p s, hx⟩, ⟨himg g₁ hm₁, himg g₂ hm₂⟩, rfl⟩, hxW⟩
  obtain ⟨N, hN, hxN, hsub⟩ := exists_isAffineOpen_mem_and_subset hxΩ
  have hNW : N ≤ D.W := fun y hy => (hsub hy).2
  have hNV : N ≤ r ⁻¹ᵁ V := hNW.trans D.le
  refine ⟨N, hNV, hxN, ?_⟩
  have : IsAffine N.toScheme := hN
  have hland : ∀ g : (r ⁻¹ᵁ V).toScheme ⟶ X',
      (∀ y : (r ⁻¹ᵁ V).toScheme, y.1 ∈ N → g y ∈ D'.W) →
      ⊤ ≤ (X.homOfLE hNV ≫ g) ⁻¹ᵁ D'.W := fun g hg y _ => by
    exact hg (X.homOfLE hNV y)
      ((congrArg (· ∈ N) (Scheme.homOfLE_apply hNV y)).mpr y.2)
  have hin : ∀ y : (r ⁻¹ᵁ V).toScheme, y.1 ∈ N → g₁ y ∈ D'.W ∧ g₂ y ∈ D'.W := by
    intro y hy
    have h1 : y.1 ∈ (r ⁻¹ᵁ V).ι ''ᵁ (g₁ ⁻¹ᵁ D'.W ⊓ g₂ ⁻¹ᵁ D'.W) := (hsub hy).1
    rw [← SetLike.mem_coe, Scheme.Hom.coe_image] at h1
    obtain ⟨w, hw, hwy⟩ := h1
    have : w = y := Subtype.ext hwy
    exact this ▸ hw
  have k₁ := hland g₁ fun y hy => (hin y hy).1
  have k₂ := hland g₂ fun y hy => (hin y hy).2
  refine hom_eq_of_appLE_eq D'.isAffine _ _ k₁ k₂ (RingHom.ext fun c => ?_)
  have hNm : N ⊓ Um ≤ r ⁻¹ᵁ V ⊓ Um := inf_le_inf_right _ hNV
  have hj : X.homOfLE (inf_le_left : N ⊓ Um ≤ N) ≫ X.homOfLE hNV ≫ g₁ =
      X.homOfLE (inf_le_left : N ⊓ Um ≤ N) ≫ X.homOfLE hNV ≫ g₂ := by
    have e : X.homOfLE (inf_le_left : N ⊓ Um ≤ N) ≫ X.homOfLE hNV =
        X.homOfLE hNm ≫ X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) := by
      rw [X.homOfLE_homOfLE, X.homOfLE_homOfLE]
    rw [reassoc_of% e, reassoc_of% e, hagree]
  obtain ⟨c₁, hc₁⟩ := (opens_appLE_top_bijective N).surjective
    (pb[X.homOfLE hNV ≫ g₁, D'.W, ⊤, k₁] c)
  obtain ⟨c₂, hc₂⟩ := (opens_appLE_top_bijective N).surjective
    (pb[X.homOfLE hNV ≫ g₂, D'.W, ⊤, k₂] c)
  have h₅ : ⊤ ≤ (X.homOfLE (inf_le_left : N ⊓ Um ≤ N) ≫ X.homOfLE hNV ≫ g₁) ⁻¹ᵁ D'.W :=
    fun y _ => k₁ (show X.homOfLE (inf_le_left : N ⊓ Um ≤ N) y ∈ (⊤ : Opens _) from trivial)
  have h₆ : ⊤ ≤ (X.homOfLE (inf_le_left : N ⊓ Um ≤ N) ≫ X.homOfLE hNV ≫ g₂) ⁻¹ᵁ D'.W :=
    fun y _ => k₂ (show X.homOfLE (inf_le_left : N ⊓ Um ≤ N) y ∈ (⊤ : Opens _) from trivial)
  have hres : res[X, (inf_le_left : N ⊓ Um ≤ N)] c₁ =
      res[X, (inf_le_left : N ⊓ Um ≤ N)] c₂ := by
    apply (opens_appLE_top_bijective (N ⊓ Um)).injective
    rw [← homOfLE_appLE_top, ← homOfLE_appLE_top, hc₁, hc₂, ← comp_appLE_top _ _ k₁ h₅,
      ← comp_appLE_top _ _ k₂ h₆, appLE_top_congr hj h₅ h₆]
  have : c₁ = c₂ := by
    rw [← sub_eq_zero]
    exact D.eq_zero_of_restrict_eq_zero hN hNW _ (by rw [map_sub, hres, sub_self])
  rw [← hc₁, ← hc₂, this]

/-- Composing the two morphisms between pole charts with the same relations gives the
inclusion. -/
theorem comp_eq_ι_of_same_relations [IsClosedImmersion p] [IsClosedImmersion p']
    [IsClosedImmersion (p ≫ r)] [IsAffineHom (Um.ι ≫ r)] [IsAffineHom (Um'.ι ≫ r')]
    (D : PoleData r p Um V) (D' : PoleData r' p' Um' V) (hV : IsAffineOpen V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hr : ∀ W : Y.Opens, IsIso (r.app W))
    (g : (r ⁻¹ᵁ V).toScheme ⟶ X') (g' : (r' ⁻¹ᵁ V).toScheme ⟶ X)
    (e : (r ⁻¹ᵁ V).toScheme ⟶ (r' ⁻¹ᵁ V).toScheme) (he : e ≫ (r' ⁻¹ᵁ V).ι = g)
    (hg : g ≫ r' = (r ⁻¹ᵁ V).ι ≫ r) (hg' : g' ≫ r = (r' ⁻¹ᵁ V).ι ≫ r')
    (hm : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ V).toScheme),
      a ≫ (r ⁻¹ᵁ V).ι = z ≫ p → a ≫ g = z ≫ p')
    (hm' : ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r' ⁻¹ᵁ V).toScheme),
      a ≫ (r' ⁻¹ᵁ V).ι = z ≫ p' → a ≫ g' = z ≫ p)
    (hh : ∃ h : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g) ⁻¹ᵁ
        (r' ⁻¹ᵁ V ⊓ Um'),
      pb[X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g, r' ⁻¹ᵁ V ⊓ Um', ⊤, h] D'.h =
        tp[r ⁻¹ᵁ V ⊓ Um] D.h)
    (hh' : ∃ h : ⊤ ≤ (X'.homOfLE (inf_le_left : r' ⁻¹ᵁ V ⊓ Um' ≤ r' ⁻¹ᵁ V) ≫ g') ⁻¹ᵁ
        (r ⁻¹ᵁ V ⊓ Um),
      pb[X'.homOfLE (inf_le_left : r' ⁻¹ᵁ V ⊓ Um' ≤ r' ⁻¹ᵁ V) ≫ g', r ⁻¹ᵁ V ⊓ Um, ⊤, h] D.h =
        tp[r' ⁻¹ᵁ V ⊓ Um'] D'.h) : e ≫ g' = (r ⁻¹ᵁ V).ι := by
  obtain ⟨h, hh⟩ := hh
  obtain ⟨h', hh'⟩ := hh'
  obtain ⟨k, hk⟩ : ∃ k : (r ⁻¹ᵁ V ⊓ Um : X.Opens).toScheme ⟶
        (r' ⁻¹ᵁ V ⊓ Um' : X'.Opens).toScheme,
      k ≫ (r' ⁻¹ᵁ V ⊓ Um' : X'.Opens).ι =
        X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g := by
    have hrange : Set.range (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ g) ⊆
        Set.range (r' ⁻¹ᵁ V ⊓ Um' : X'.Opens).ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      exact h (show x ∈ (⊤ : Opens _) from trivial)
    exact ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ _⟩
  have hke : k ≫ X'.homOfLE (inf_le_left : r' ⁻¹ᵁ V ⊓ Um' ≤ r' ⁻¹ᵁ V) =
      X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ e := by
    rw [← cancel_mono (r' ⁻¹ᵁ V).ι, Category.assoc, X'.homOfLE_ι, Category.assoc, he, hk]
  have hcomp : X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ e ≫ g' =
      k ≫ X'.homOfLE (inf_le_left : r' ⁻¹ᵁ V ⊓ Um' ≤ r' ⁻¹ᵁ V) ≫ g' := by
    rw [reassoc_of% hke]
  refine hom_unique_of_same_relations D D hV hUm hUm hr rfl (e ≫ g') (r ⁻¹ᵁ V).ι
    (by rw [Category.assoc, hg', reassoc_of% he, hg]) rfl ?_ (fun Z z a ha => ha) ?_ ?_
  · intro Z z a ha
    have h₁ : (a ≫ e) ≫ (r' ⁻¹ᵁ V).ι = z ≫ p' := by
      rw [Category.assoc, he]
      exact hm z a ha
    rw [← Category.assoc]
    exact hm' z (a ≫ e) h₁
  · have h₁ : ⊤ ≤ (k ≫ X'.homOfLE (inf_le_left : r' ⁻¹ᵁ V ⊓ Um' ≤ r' ⁻¹ᵁ V) ≫ g') ⁻¹ᵁ
        (r ⁻¹ᵁ V ⊓ Um) := fun x _ => h' (show k x ∈ (⊤ : Opens _) from trivial)
    have h₂ : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ e ≫ g') ⁻¹ᵁ
        (r ⁻¹ᵁ V ⊓ Um) := by
      rw [hcomp]
      exact h₁
    refine ⟨h₂, ?_⟩
    have h₃ : ⊤ ≤ (k ≫ (r' ⁻¹ᵁ V ⊓ Um' : X'.Opens).ι) ⁻¹ᵁ (r' ⁻¹ᵁ V ⊓ Um') :=
      fun x _ => (k x).2
    rw [appLE_top_congr hcomp h₂ h₁, comp_appLE_top _ _ h', hh',
      ← comp_appLE_top _ _ _ h₃, appLE_top_congr hk h₃ h, hh]
  · have h₁ : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ (r ⁻¹ᵁ V).ι) ⁻¹ᵁ
        (r ⁻¹ᵁ V ⊓ Um) := by
      rw [X.homOfLE_ι]
      exact le_of_eq (Scheme.Opens.ι_preimage_self _).symm
    refine ⟨h₁, ?_⟩
    rw [appLE_top_congr (X.homOfLE_ι _) h₁
      (le_of_eq (Scheme.Opens.ι_preimage_self _).symm)]

/-- Two pole charts over `V` whose functions satisfy the same linear relations over the target
are isomorphic over the target, compatibly with the markings and the two functions. -/
theorem exists_iso_of_same_relations [IsClosedImmersion p] [IsClosedImmersion p']
    [IsClosedImmersion (p ≫ r)] [IsAffineHom (Um.ι ≫ r)] [IsAffineHom (Um'.ι ≫ r')]
    (D : PoleData r p Um V) (D' : PoleData r' p' Um' V) (hV : IsAffineOpen V)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range p) (hUm' : ∀ x, x ∈ Um' ↔ x ∉ Set.range p')
    (hr : ∀ W : Y.Opens, IsIso (r.app W)) (hr' : ∀ W : Y.Opens, IsIso (r'.app W))
    (hpp : p ≫ r = p' ≫ r')
    (hrel : ∀ f : Γ(Y, V), (p ≫ r).app V f = 0 → ∃ c : Γ(Y, V),
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f * D.h = pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c ∧
      pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] f * D'.h =
        pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] c) :
    ∃ e : (r ⁻¹ᵁ V).toScheme ≅ (r' ⁻¹ᵁ V).toScheme,
      e.hom ≫ (r' ∣_ V) = (r ∣_ V) ∧
      (∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ V).toScheme),
        a ≫ (r ⁻¹ᵁ V).ι = z ≫ p → a ≫ e.hom ≫ (r' ⁻¹ᵁ V).ι = z ≫ p') ∧
      ∃ h : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫
          e.hom ≫ (r' ⁻¹ᵁ V).ι) ⁻¹ᵁ (r' ⁻¹ᵁ V ⊓ Um'),
        pb[X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ e.hom ≫ (r' ⁻¹ᵁ V).ι,
          r' ⁻¹ᵁ V ⊓ Um', ⊤, h] D'.h = tp[r ⁻¹ᵁ V ⊓ Um] D.h := by
  have hcl' : IsClosedImmersion (p' ≫ r') := hpp ▸ inferInstance
  have hrel' : ∀ f : Γ(Y, V), (p' ≫ r').app V f = 0 → ∃ c : Γ(Y, V),
      pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] f * D'.h =
        pb[r', V, r' ⁻¹ᵁ V ⊓ Um', inf_le_left] c ∧
      pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] f * D.h =
        pb[r, V, r ⁻¹ᵁ V ⊓ Um, inf_le_left] c := by
    intro f hf
    have congr : ∀ g g' : S ⟶ Y, g = g' → g.app V f = 0 → g'.app V f = 0 := by
      rintro g g' rfl h
      exact h
    obtain ⟨c, hc, hc'⟩ := hrel f (congr _ _ hpp.symm hf)
    exact ⟨c, hc', hc⟩
  obtain ⟨g, hg, hm, hh⟩ :=
    exists_hom_of_same_relations D D' hV hUm hUm' hr' hpp hrel
  obtain ⟨g', hg', hm', hh'⟩ :=
    exists_hom_of_same_relations D' D hV hUm' hUm hr hpp.symm hrel'
  have lift : ∀ {Z Z' : Scheme.{u}} (s : Z ⟶ Y) (s' : Z' ⟶ Y) (g : (s ⁻¹ᵁ V).toScheme ⟶ Z'),
      g ≫ s' = (s ⁻¹ᵁ V).ι ≫ s →
      ∃ e : (s ⁻¹ᵁ V).toScheme ⟶ (s' ⁻¹ᵁ V).toScheme, e ≫ (s' ⁻¹ᵁ V).ι = g := by
    intro Z Z' s s' g hg
    have hrange : Set.range g ⊆ Set.range (s' ⁻¹ᵁ V).ι := by
      rintro _ ⟨x, rfl⟩
      rw [Scheme.Opens.range_ι]
      change (g ≫ s') x ∈ V
      rw [hg]
      exact x.2
    exact ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨e, he⟩ := lift r r' g hg
  obtain ⟨e', he'⟩ := lift r' r g' hg'
  have h₁ : e ≫ e' = 𝟙 _ := by
    rw [← cancel_mono (r ⁻¹ᵁ V).ι, Category.assoc, he', Category.id_comp]
    exact comp_eq_ι_of_same_relations D D' hV hUm hr g g' e he hg hg' hm hm' hh hh'
  have h₂ : e' ≫ e = 𝟙 _ := by
    rw [← cancel_mono (r' ⁻¹ᵁ V).ι, Category.assoc, he, Category.id_comp]
    exact comp_eq_ι_of_same_relations D' D hV hUm' hr' g' g e' he' hg' hg hm' hm hh' hh
  refine ⟨⟨e, e', h₁, h₂⟩, ?_, ?_, ?_⟩
  · change e ≫ (r' ∣_ V) = (r ∣_ V)
    rw [← cancel_mono V.ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
      reassoc_of% he, hg]
  · change ∀ ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ V).toScheme),
      a ≫ (r ⁻¹ᵁ V).ι = z ≫ p → a ≫ e ≫ (r' ⁻¹ᵁ V).ι = z ≫ p'
    rw [he]
    exact hm
  · change ∃ h : ⊤ ≤ (X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫
          e ≫ (r' ⁻¹ᵁ V).ι) ⁻¹ᵁ (r' ⁻¹ᵁ V ⊓ Um'),
        pb[X.homOfLE (inf_le_left : r ⁻¹ᵁ V ⊓ Um ≤ r ⁻¹ᵁ V) ≫ e ≫ (r' ⁻¹ᵁ V).ι,
          r' ⁻¹ᵁ V ⊓ Um', ⊤, h] D'.h = tp[r ⁻¹ᵁ V ⊓ Um] D.h
    rw [he]
    exact hh

end PoleData

end HodgeAtoms
