module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Polynomial.Laurent
import TauCeti.AlgebraicGeometry.Scheme.Opens
import TauCeti.CategoryTheory.Thin

public noncomputable section

open AlgebraicGeometry CategoryTheory LaurentPolynomial

namespace HodgeAtoms

universe u

/-- If g has a unique fixed unit on each affine scheme over B, it has a unique fixed unit on B. -/
theorem existsUnique_fixedUnit_of_affine_tests
    {B : Scheme.{u}}
    (g : ∀ (U : Scheme.{u}), (U ⟶ B) → Γ(U, ⊤)ˣ → Γ(U, ⊤)ˣ)
    (nat : ∀ {U V : Scheme.{u}} (f : V ⟶ U) (b : U ⟶ B) (t : Γ(U, ⊤)ˣ),
      g V (f ≫ b) (Units.map f.appTop.hom.toMonoidHom t) =
        Units.map f.appTop.hom.toMonoidHom (g U b t))
    (affine : ∀ (U : Scheme.{u}) [IsAffine U] (b : U ⟶ B), ∃! t, g U b t = t) :
    ∃! t : Γ(B, ⊤)ˣ, g B (𝟙 B) t = t := by
  classical
  have topIso_hom_appTop (V : Scheme.{u}) (O : V.Opens) (x : Γ(V, ⊤)) :
      O.topIso.hom (O.ι.appTop x) = V.presheaf.map (homOfLE (le_top : O ≤ ⊤)).op x := by
    rw [Scheme.Opens.topIso_hom, Scheme.Opens.ι_appTop]
    exact CategoryTheory.Functor.map_map_apply V.presheaf _ _ _ x
  have topIso_inv_hom (V : Scheme.{u}) (O : V.Opens) (x : Γ(O, ⊤)) :
      O.topIso.inv.hom (O.topIso.hom.hom x) = x := by
    have h := congrArg (fun (f : Γ(O, ⊤) ⟶ Γ(O, ⊤)) => f.hom x) O.topIso.hom_inv_id
    rw [CommRingCat.hom_comp] at h
    exact h
  have topIso_hom_inv (V : Scheme.{u}) (O : V.Opens) (x : Γ(V, O)) :
      O.topIso.hom.hom (O.topIso.inv.hom x) = x := by
    have h := congrArg (fun (f : Γ(V, O) ⟶ Γ(V, O)) => f.hom x) O.topIso.inv_hom_id
    rw [CommRingCat.hom_comp] at h
    exact h
  have huniq : ∀ (V : Scheme.{u}) (b : V ⟶ B) (s t : Γ(V, ⊤)ˣ),
      g V b s = s → g V b t = t → s = t := by
    intro V b s t hs ht
    apply Units.ext
    apply Scheme.eq_of_forall_affineOpens_map_eq V
    intro O
    have hfix_s :
        g (O.val : Scheme) (O.val.ι ≫ b)
            (Units.map O.val.ι.appTop.hom.toMonoidHom s) =
          Units.map O.val.ι.appTop.hom.toMonoidHom s := by
      have h := nat (f := O.val.ι) (b := b) (t := s)
      rw [hs] at h
      simpa using h
    have hfix_t :
        g (O.val : Scheme) (O.val.ι ≫ b)
            (Units.map O.val.ι.appTop.hom.toMonoidHom t) =
          Units.map O.val.ι.appTop.hom.toMonoidHom t := by
      have h := nat (f := O.val.ι) (b := b) (t := t)
      rw [ht] at h
      simpa using h
    have heq_units :
        Units.map O.val.ι.appTop.hom.toMonoidHom s =
          Units.map O.val.ι.appTop.hom.toMonoidHom t :=
      (affine (O.val : Scheme) (O.val.ι ≫ b)).unique hfix_s hfix_t
    calc V.presheaf.map (homOfLE (le_top : O.val ≤ ⊤)).op s.val
        = O.val.topIso.hom (O.val.ι.appTop s.val) :=
          (topIso_hom_appTop V O.val s.val).symm
      _ = O.val.topIso.hom (O.val.ι.appTop t.val) := by
          rw [show O.val.ι.appTop s.val = O.val.ι.appTop t.val from
            congrArg Units.val heq_units]
      _ = V.presheaf.map (homOfLE (le_top : O.val ≤ ⊤)).op t.val :=
          topIso_hom_appTop V O.val t.val
  have hspec (O : B.affineOpens) :
      ∃! t : Γ(O.val, ⊤)ˣ, g (O.val : Scheme) O.val.ι t = t :=
    affine (O.val : Scheme) O.val.ι
  let tA : ∀ O : B.affineOpens, Γ(O.val, ⊤)ˣ := fun O => (hspec O).choose
  have htA : ∀ O : B.affineOpens, g (O.val : Scheme) O.val.ι (tA O) = tA O :=
    fun O => (hspec O).choose_spec.1
  have huniqA : ∀ (O : B.affineOpens) (t : Γ(O.val, ⊤)ˣ),
      g (O.val : Scheme) O.val.ι t = t → t = tA O :=
    fun O t ht => (hspec O).choose_spec.2 t ht
  let uA : ∀ O : B.affineOpens, Γ(B, O.val)ˣ := fun O =>
    Units.map O.val.topIso.hom.hom.toMonoidHom (tA O)
  have htA_restrict : ∀ (O P : B.affineOpens) (h : P.val ≤ O.val),
      Units.map (B.homOfLE h).appTop.hom.toMonoidHom (tA O) = tA P := by
    intro O P h
    have hnat := nat (f := B.homOfLE h) (b := O.val.ι) (t := tA O)
    rw [htA O] at hnat
    have hcomp : B.homOfLE h ≫ O.val.ι = P.val.ι := Scheme.homOfLE_ι B h
    have hfixed :
        g (P.val : Scheme) P.val.ι
          (Units.map (B.homOfLE h).appTop.hom.toMonoidHom (tA O)) =
        Units.map (B.homOfLE h).appTop.hom.toMonoidHom (tA O) := by
      simpa [hcomp] using hnat
    exact huniqA P _ hfixed
  have huA_compat : ∀ (O P : B.affineOpens) (h : P.val ≤ O.val),
      B.presheaf.map (homOfLE h).op (uA O).val = (uA P).val := by
    intro O P h
    have hO : O.val.topIso.inv.hom (uA O).val = (tA O).val := by
      exact topIso_inv_hom B O.val (tA O).val
    have h1 := AlgebraicGeometry.Scheme.homOfLE_appTop_topIso_inv (X := B) (h := h)
      (a := (uA O).val)
    rw [hO] at h1
    have h2 : (B.homOfLE h).appTop (tA O).val = (tA P).val := by
      simpa using congrArg Units.val (htA_restrict O P h)
    rw [h2] at h1
    have h3 := congrArg (fun z => P.val.topIso.hom.hom z) h1.symm
    calc B.presheaf.map (homOfLE h).op (uA O).val
        = P.val.topIso.hom.hom (P.val.topIso.inv.hom
            (B.presheaf.map (homOfLE h).op (uA O).val)) :=
          (topIso_hom_inv B P.val _).symm
      _ = P.val.topIso.hom.hom (tA P).val := h3
      _ = (uA P).val := rfl
  let vA : ∀ O : B.affineOpens, Γ(B, O.val)ˣ := fun O => (uA O)⁻¹
  have hvA_compat : ∀ (O P : B.affineOpens) (h : P.val ≤ O.val),
      B.presheaf.map (homOfLE h).op (vA O).val = (vA P).val := by
    intro O P h
    have hmap_unit :
        Units.map (B.presheaf.map (homOfLE h).op).hom.toMonoidHom (uA O) = uA P := by
      apply Units.ext
      simpa using huA_compat O P h
    have hmap_inv :
        Units.map (B.presheaf.map (homOfLE h).op).hom.toMonoidHom (vA O) = vA P := by
      have h := congrArg (fun w : Γ(B, P.val)ˣ => w⁻¹) hmap_unit
      simpa [vA] using h
    simpa using congrArg Units.val hmap_inv
  obtain ⟨s, hs, -⟩ := B.existsUnique_gluing_affineOpens
    (fun O : B.affineOpens => (uA O).val) (fun O P h => huA_compat O P h)
  obtain ⟨s', hs', -⟩ := B.existsUnique_gluing_affineOpens
    (fun O : B.affineOpens => (vA O).val) (fun O P h => hvA_compat O P h)
  have hss' : s * s' = 1 := by
    apply Scheme.eq_of_forall_affineOpens_map_eq B
    intro O
    rw [map_mul, hs O, hs' O, map_one]
    simp [vA]
  have hs's : s' * s = 1 := by
    apply Scheme.eq_of_forall_affineOpens_map_eq B
    intro O
    rw [map_mul, hs O, hs' O, map_one]
    simp [vA]
  let t : Γ(B, ⊤)ˣ := ⟨s, s', hss', hs's⟩
  have hpull_tA : ∀ O : B.affineOpens,
      Units.map O.val.ι.appTop.hom.toMonoidHom t = tA O := by
    intro O
    apply Units.ext
    have hcalc :
        O.val.topIso.hom.hom (O.val.ι.appTop t.val) =
          O.val.topIso.hom.hom (tA O).val := by
      calc
        O.val.topIso.hom.hom (O.val.ι.appTop t.val)
            = B.presheaf.map (homOfLE (le_top : O.val ≤ ⊤)).op s := by
              have h := topIso_hom_appTop B O.val t.val
              rw [show t.val = s from rfl] at h
              exact h
        _ = (uA O).val := hs O
        _ = O.val.topIso.hom.hom (tA O).val := rfl
    calc O.val.ι.appTop t.val
        = O.val.topIso.inv.hom (O.val.topIso.hom.hom (O.val.ι.appTop t.val)) :=
          (topIso_inv_hom B O.val _).symm
      _ = O.val.topIso.inv.hom (O.val.topIso.hom.hom (tA O).val) := by rw [hcalc]
      _ = (tA O).val := topIso_inv_hom B O.val _
  have ht : g B (𝟙 B) t = t := by
    apply Units.ext
    apply Scheme.eq_of_forall_affineOpens_map_eq B
    intro O
    change B.presheaf.map (homOfLE (le_top : O.val ≤ ⊤)).op (g B (𝟙 B) t).val =
      B.presheaf.map (homOfLE (le_top : O.val ≤ ⊤)).op s
    rw [hs O]
    have hnat := nat (f := O.val.ι) (b := 𝟙 B) (t := t)
    have hnat' : g (O.val : Scheme) O.val.ι (tA O) =
        Units.map O.val.ι.appTop.hom.toMonoidHom (g B (𝟙 B) t) := by
      calc g (O.val : Scheme) O.val.ι (tA O)
          = g (O.val : Scheme) (O.val.ι ≫ 𝟙 B)
              (Units.map O.val.ι.appTop.hom.toMonoidHom t) := by
                rw [Category.comp_id, hpull_tA O]
        _ = Units.map O.val.ι.appTop.hom.toMonoidHom (g B (𝟙 B) t) := hnat
    rw [htA O] at hnat'
    have hpull_g : Units.map O.val.ι.appTop.hom.toMonoidHom (g B (𝟙 B) t) = tA O :=
      hnat'.symm
    have hval : O.val.ι.appTop (g B (𝟙 B) t).val = (tA O).val := by
      simpa using congrArg Units.val hpull_g
    calc B.presheaf.map (homOfLE (le_top : O.val ≤ ⊤)).op (g B (𝟙 B) t).val
        = O.val.topIso.hom (O.val.ι.appTop (g B (𝟙 B) t).val) :=
          (topIso_hom_appTop B O.val (g B (𝟙 B) t).val).symm
      _ = O.val.topIso.hom (tA O).val := by rw [hval]
      _ = (uA O).val := rfl
  refine ⟨t, ht, ?_⟩
  intro t' ht'
  apply Units.ext
  apply Scheme.eq_of_forall_affineOpens_map_eq B
  intro O
  have hfixed :
      g (O.val : Scheme) O.val.ι (Units.map O.val.ι.appTop.hom.toMonoidHom t') =
        Units.map O.val.ι.appTop.hom.toMonoidHom t' := by
    have h := nat (f := O.val.ι) (b := 𝟙 B) (t := t')
    rw [ht'] at h
    simpa using h
  have hpull' : Units.map O.val.ι.appTop.hom.toMonoidHom t' = tA O :=
    huniqA O _ hfixed
  have hval' : O.val.ι.appTop t'.val = (tA O).val := by
    simpa using congrArg Units.val hpull'
  calc B.presheaf.map (homOfLE (le_top : O.val ≤ ⊤)).op t'.val
      = O.val.topIso.hom (O.val.ι.appTop t'.val) :=
        (topIso_hom_appTop B O.val t'.val).symm
    _ = O.val.topIso.hom (tA O).val := by rw [hval']
    _ = (uA O).val := rfl
    _ = B.presheaf.map (homOfLE (le_top : O.val ≤ ⊤)).op s := (hs O).symm
    _ = B.presheaf.map (homOfLE (le_top : O.val ≤ ⊤)).op t.val := by rfl

end HodgeAtoms
