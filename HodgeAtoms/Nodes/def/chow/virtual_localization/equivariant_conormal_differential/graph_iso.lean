module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Whiskering

public section

open CategoryTheory Opposite

universe u v w

namespace HodgeAtoms

/-- On a site, let `M` and `N` be sheaves of modules over a sheaf of rings `R`. Let `G` be a
relation between sections of `M` and `N` which is local on covering sieves, is compatible with
restriction, addition and scalar multiplication, detects zero, and locally has partners on both
sides. Then there is a unique isomorphism `e : M ≅ N` whose graph is `G`. -/
theorem sheafOfModules_existsUnique_iso_of_graph
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{w}} (M N : SheafOfModules.{w} R)
    (G : ∀ T : C, M.val.obj (op T) → N.val.obj (op T) → Prop)
    (res : ∀ {T T' : C} (f : T' ⟶ T) (y : M.val.obj (op T)) (n : N.val.obj (op T)),
      G T y n → G T' (M.val.map f.op y) (N.val.map f.op n))
    (add : ∀ {T : C} (y y' : M.val.obj (op T)) (n n' : N.val.obj (op T)),
      G T y n → G T y' n' →
        ∃ S : Sieve T, S ∈ J T ∧
          ∀ {T' : C} (f : T' ⟶ T), S f →
            G T' (M.val.map f.op (y + y')) (N.val.map f.op (n + n')))
    (smul : ∀ {T : C} (y : M.val.obj (op T)) (n : N.val.obj (op T))
      (r : R.obj.obj (op T)), G T y n → G T (r • y) (r • n))
    (zero : ∀ {T : C} (y : M.val.obj (op T)) (n : N.val.obj (op T)),
      G T y n → (y = 0 ↔ n = 0))
    (surjM : ∀ {T : C} (y : M.val.obj (op T)),
      ∃ S : Sieve T, S ∈ J T ∧
        ∀ {T' : C} (f : T' ⟶ T), S f →
          ∃ n : N.val.obj (op T'), G T' (M.val.map f.op y) n)
    (surjN : ∀ {T : C} (n : N.val.obj (op T)),
      ∃ S : Sieve T, S ∈ J T ∧
        ∀ {T' : C} (f : T' ⟶ T), S f →
          ∃ y : M.val.obj (op T'), G T' y (N.val.map f.op n)) :
    ∃! e : M ≅ N, ∀ (T : C) (y : M.val.obj (op T)) (n : N.val.obj (op T)),
      G T y n → e.hom.val.app (op T) y = n := by
  classical
  have map_id_apply : ∀ (P : SheafOfModules.{w} R) {T : C} (y : P.val.obj (op T)),
      P.val.map (𝟙 T).op y = y := by
    intro P T y
    change P.val.map (𝟙 (op T)) y = y
    rw [PresheafOfModules.map_id]
    simp [ModuleCat.restrictScalarsId'_inv_app, ModuleCat.restrictScalarsId'App_inv_apply]
    rfl
  have sep : ∀ (P : SheafOfModules.{w} R) {T : C} (S : Sieve T), S ∈ J T →
      ∀ (x y : P.val.obj (op T)),
        (∀ {T' : C} (f : T' ⟶ T), S f → P.val.map f.op x = P.val.map f.op y) →
        x = y := by
    intro P T S hS x y hxy
    have hsep := P.isSheaf.isSeparated
    exact hsep T S hS x y (fun T' f hf => by
      exact hxy f hf)
  have glue : ∀ (P : SheafOfModules.{w} R) {T : C} (S : Sieve T), S ∈ J T →
      ∀ (x : ∀ {T' : C} (f : T' ⟶ T), S f → P.val.obj (op T')),
      (∀ {T' T'' Z : C} (f : T' ⟶ T) (hf : S f) (g : T'' ⟶ T) (hg : S g)
        (a : Z ⟶ T') (b : Z ⟶ T''), a ≫ f = b ≫ g →
        P.val.map a.op (x f hf) = P.val.map b.op (x g hg)) →
      ∃ x₀ : P.val.obj (op T), ∀ {T' : C} (f : T' ⟶ T) (hf : S f),
        P.val.map f.op x₀ = x f hf := by
    intro P T S hS x hx
    let Ptype : Cᵒᵖ ⥤ Type w := P.val.presheaf ⋙ forget AddCommGrpCat.{w}
    have hPtype : Presieve.IsSheaf J Ptype := by
      have h := ((sheafCompose J (forget AddCommGrpCat.{w})).obj
        ⟨P.val.presheaf, P.isSheaf⟩).property
      exact (isSheaf_iff_isSheaf_of_type (J := J) (P := Ptype)).1 h
    let xfam : Presieve.FamilyOfElements Ptype (S : Presieve T) := fun T' f hf => x f hf
    have hcomp : xfam.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ h
      change P.val.map g₁.op (x f₁ h₁) = P.val.map g₂.op (x f₂ h₂)
      exact hx f₁ h₁ f₂ h₂ g₁ g₂ h
    let x₀ : P.val.obj (op T) := (hPtype (X := T) S hS).amalgamate xfam hcomp
    refine ⟨x₀, ?_⟩
    intro T' f hf
    have h := (hPtype (X := T) S hS).valid_glue hcomp f hf
    change P.val.map f.op x₀ = x f hf at h
    exact h
  have exists_map : ∀ (P Q : SheafOfModules.{w} R)
      (H : ∀ T : C, P.val.obj (op T) → Q.val.obj (op T) → Prop),
      (∀ {T T' : C} (f : T' ⟶ T) (y : P.val.obj (op T)) (n : Q.val.obj (op T)),
        H T y n → H T' (P.val.map f.op y) (Q.val.map f.op n)) →
      (∀ {T : C} (y y' : P.val.obj (op T)) (n n' : Q.val.obj (op T)),
        H T y n → H T y' n' →
          ∃ S : Sieve T, S ∈ J T ∧
            ∀ {T' : C} (f : T' ⟶ T), S f →
              H T' (P.val.map f.op (y + y')) (Q.val.map f.op (n + n'))) →
      (∀ {T : C} (y : P.val.obj (op T)) (n : Q.val.obj (op T))
        (r : R.obj.obj (op T)), H T y n → H T (r • y) (r • n)) →
      (∀ {T : C} (y : P.val.obj (op T)) (n : Q.val.obj (op T)),
        H T y n → (y = 0 ↔ n = 0)) →
      (∀ {T : C} (y : P.val.obj (op T)),
        ∃ S : Sieve T, S ∈ J T ∧
          ∀ {T' : C} (f : T' ⟶ T), S f →
            ∃ n : Q.val.obj (op T'), H T' (P.val.map f.op y) n) →
      ∃ f : P ⟶ Q, ∀ (T : C) (y : P.val.obj (op T)) {T' : C}
        (g : T' ⟶ T) (n : Q.val.obj (op T')),
        H T' (P.val.map g.op y) n → Q.val.map g.op (f.val.app (op T) y) = n := by
    intro P Q H hres hadd hsmul hzero hsurj
    have huniq : ∀ {T : C} {y : P.val.obj (op T)} {n n' : Q.val.obj (op T)},
        H T y n → H T y n' → n = n' := by
      intro T y n n' hn hn'
      obtain ⟨S, hS, hS'⟩ :=
        hadd y ((-1 : R.obj.obj (op T)) • y) n ((-1 : R.obj.obj (op T)) • n')
          hn (hsmul y n' (-1) hn')
      have hloc : ∀ {T' : C} (f : T' ⟶ T), S f → Q.val.map f.op (n - n') = 0 := by
        intro T' f hf
        have hgf := hS' f hf
        have hy0 : y + (-1 : R.obj.obj (op T)) • y = 0 := by
          simp
        have hnsub : n + (-1 : R.obj.obj (op T)) • n' = n - n' := by
          simp [sub_eq_add_neg]
        rw [hy0, hnsub] at hgf
        have hP0 : (P.val.map f.op (0 : P.val.obj (op T)) : P.val.obj (op T')) = 0 :=
          map_zero _
        have h0 : H T' (P.val.map f.op 0) (Q.val.map f.op (n - n')) := hgf
        exact (hzero (T := T') (P.val.map f.op 0) (Q.val.map f.op (n - n')) h0).mp hP0
      have hzero_eq : n - n' = 0 := by
        apply sep Q S hS (n - n') 0
        intro T' f hf
        simpa using hloc f hf
      exact sub_eq_zero.mp hzero_eq
    have exists_phi : ∀ (T : C) (y : P.val.obj (op T)),
        ∃ n : Q.val.obj (op T), ∀ {T' : C} (f : T' ⟶ T) (n' : Q.val.obj (op T')),
          H T' (P.val.map f.op y) n' → Q.val.map f.op n = n' := by
      intro T y
      obtain ⟨S, hS, hsurj⟩ := hsurj (T := T) y
      let npart : ∀ {T' : C} (f : T' ⟶ T), S f → Q.val.obj (op T') :=
        fun {T'} f hf => (hsurj f hf).choose
      have hpart : ∀ {T' : C} (f : T' ⟶ T) (hf : S f),
          H T' (P.val.map f.op y) (npart f hf) :=
        fun {T'} f hf => (hsurj f hf).choose_spec
      have hcomp : ∀ {T' T'' Z : C} (f : T' ⟶ T) (hf : S f) (g : T'' ⟶ T) (hg : S g)
          (a : Z ⟶ T') (b : Z ⟶ T''), a ≫ f = b ≫ g →
          Q.val.map a.op (npart f hf) = Q.val.map b.op (npart g hg) := by
        intro T' T'' Z f hf g hg a b hab
        have hfa := hres a (P.val.map f.op y) (npart f hf) (hpart f hf)
        have hgb := hres b (P.val.map g.op y) (npart g hg) (hpart g hg)
        have hmap : P.val.map a.op (P.val.map f.op y) =
            P.val.map b.op (P.val.map g.op y) := by
          rw [← P.val.map_comp_apply f.op a.op y, ← P.val.map_comp_apply g.op b.op y]
          have hop : f.op ≫ a.op = g.op ≫ b.op := by
            rw [← op_comp (f := a) (g := f), ← op_comp (f := b) (g := g), hab]
          rw [hop]
        have hfa' : H Z (P.val.map b.op (P.val.map g.op y))
            (Q.val.map a.op (npart f hf)) := hmap ▸ hfa
        exact huniq hfa' hgb
      obtain ⟨n₀, hn₀⟩ := glue Q S hS npart hcomp
      refine ⟨n₀, ?_⟩
      intro T' f n' hn'
      apply sep Q (S.pullback f) (J.pullback_stable f hS)
      intro Z g hg
      have hgf : S (g ≫ f) := by
        simpa [Sieve.pullback_apply] using hg
      have h1 : Q.val.map g.op (Q.val.map f.op n₀) = npart (g ≫ f) hgf := by
        have hop : (g ≫ f).op = f.op ≫ g.op := by simp
        rw [← Q.val.map_comp_apply f.op g.op n₀, ← hop]
        exact hn₀ (g ≫ f) hgf
      have h2 : Q.val.map g.op n' = npart (g ≫ f) hgf := by
        have hres' := hres g (P.val.map f.op y) n' hn'
        have hmy : P.val.map (g ≫ f).op y =
            P.val.map g.op (P.val.map f.op y) := by
          rw [show (g ≫ f).op = f.op ≫ g.op by simp, P.val.map_comp_apply]
        have hres'' : H Z (P.val.map (g ≫ f).op y) (Q.val.map g.op n') := by
          rw [hmy]
          exact hres'
        exact (huniq (hpart (g ≫ f) hgf) hres'').symm
      rw [h1, h2]
    let phi : ∀ (T : C) (y : P.val.obj (op T)), Q.val.obj (op T) :=
      fun T y => Classical.choose (exists_phi T y)
    have hphi : ∀ (T : C) (y : P.val.obj (op T)) {T' : C}
        (g : T' ⟶ T) (n : Q.val.obj (op T')),
        H T' (P.val.map g.op y) n → Q.val.map g.op (phi T y) = n :=
      fun T y _ g n h => Classical.choose_spec (exists_phi T y) g n h
    have hphi_add : ∀ (T : C) (y y' : P.val.obj (op T)),
        phi T (y + y') = phi T y + phi T y' := by
      intro T y y'
      obtain ⟨S1, hS1, h1⟩ := hsurj (T := T) y
      obtain ⟨S2, hS2, h2⟩ := hsurj (T := T) y'
      let n1 : ∀ {T' : C} (f : T' ⟶ T), S1 f → Q.val.obj (op T') :=
        fun {T'} f hf => (h1 f hf).choose
      have hn1 : ∀ {T' : C} (f : T' ⟶ T) (hf : S1 f),
          H T' (P.val.map f.op y) (n1 f hf) :=
        fun {T'} f hf => (h1 f hf).choose_spec
      let n2 : ∀ {T' : C} (f : T' ⟶ T), S2 f → Q.val.obj (op T') :=
        fun {T'} f hf => (h2 f hf).choose
      have hn2 : ∀ {T' : C} (f : T' ⟶ T) (hf : S2 f),
          H T' (P.val.map f.op y') (n2 f hf) :=
        fun {T'} f hf => (h2 f hf).choose_spec
      let S : Sieve T := S1 ⊓ S2
      have hS : S ∈ J T := J.intersection_covering hS1 hS2
      apply sep Q S hS
      intro T' f hf
      have hf1 : S1 f := hf.1
      have hf2 : S2 f := hf.2
      obtain ⟨S3, hS3, h3⟩ :=
        hadd (T := T') (P.val.map f.op y) (P.val.map f.op y') (n1 f hf1) (n2 f hf2)
          (hn1 f hf1) (hn2 f hf2)
      apply sep Q S3 hS3
      intro Z g hg
      have hg3 := h3 g hg
      have hMsum : P.val.map (g ≫ f).op (y + y') =
          P.val.map g.op (P.val.map f.op y + P.val.map f.op y') := by
        rw [show (g ≫ f).op = f.op ≫ g.op by simp]
        rw [P.val.map_comp_apply]
        rw [map_add]
      have hH : H Z (P.val.map (g ≫ f).op (y + y'))
          (Q.val.map g.op (n1 f hf1 + n2 f hf2)) := by
        rw [hMsum]
        exact hg3
      have hleft : Q.val.map g.op (Q.val.map f.op (phi T (y + y'))) =
          Q.val.map g.op (n1 f hf1 + n2 f hf2) := by
        have hop : (g ≫ f).op = f.op ≫ g.op := by simp
        rw [← Q.val.map_comp_apply f.op g.op (phi T (y + y')), ← hop]
        exact hphi T (y + y') (g ≫ f) _ hH
      have hright : Q.val.map g.op (Q.val.map f.op (phi T y + phi T y')) =
          Q.val.map g.op (n1 f hf1 + n2 f hf2) := by
        have hinner : Q.val.map f.op (phi T y + phi T y') = n1 f hf1 + n2 f hf2 := by
          rw [map_add, hphi T y f (n1 f hf1) (hn1 f hf1),
            hphi T y' f (n2 f hf2) (hn2 f hf2)]
          rfl
        exact congrArg (fun z => Q.val.map g.op z) hinner
      exact hleft.trans hright.symm
    have hphi_smul : ∀ (T : C) (y : P.val.obj (op T)) (r : R.obj.obj (op T)),
        phi T (r • y) = r • phi T y := by
      intro T y r
      obtain ⟨S, hS, hsurj⟩ := hsurj (T := T) y
      let npart : ∀ {T' : C} (f : T' ⟶ T), S f → Q.val.obj (op T') :=
        fun {T'} f hf => (hsurj f hf).choose
      have hpart : ∀ {T' : C} (f : T' ⟶ T) (hf : S f),
          H T' (P.val.map f.op y) (npart f hf) :=
        fun {T'} f hf => (hsurj f hf).choose_spec
      apply sep Q S hS
      intro T' f hf
      have h1 : Q.val.map f.op (phi T (r • y)) =
          (R.obj.map f.op r) • npart f hf := by
        apply hphi T (r • y) f
        have hs := hsmul (T := T') (P.val.map f.op y) (npart f hf) (R.obj.map f.op r) (hpart f hf)
        have hms : P.val.map f.op (r • y) =
            (R.obj.map f.op r) • P.val.map f.op y := P.val.map_smul f.op r y
        rw [hms]
        exact hs
      have h2 : Q.val.map f.op (r • phi T y) =
          (R.obj.map f.op r) • npart f hf := by
        rw [Q.val.map_smul f.op r (phi T y), hphi T y f (npart f hf) (hpart f hf)]
        rfl
      exact h1.trans h2.symm
    have hphi_nat : ∀ {T T' : C} (f : T' ⟶ T) (y : P.val.obj (op T)),
        phi T' (P.val.map f.op y) = Q.val.map f.op (phi T y) := by
      intro T T' f y
      obtain ⟨S, hS, hsurj⟩ := hsurj (T := T) y
      let npart : ∀ {T' : C} (f : T' ⟶ T), S f → Q.val.obj (op T') :=
        fun {T'} f hf => (hsurj f hf).choose
      have hpart : ∀ {T' : C} (f : T' ⟶ T) (hf : S f),
          H T' (P.val.map f.op y) (npart f hf) :=
        fun {T'} f hf => (hsurj f hf).choose_spec
      apply sep Q (S.pullback f) (J.pullback_stable f hS)
      intro Z g hg
      have hgf : S (g ≫ f) := by
        simpa [Sieve.pullback_apply] using hg
      have h1 : Q.val.map g.op (phi T' (P.val.map f.op y)) =
          npart (g ≫ f) hgf := by
        apply hphi T' (P.val.map f.op y) g
        have hm : P.val.map g.op (P.val.map f.op y) =
            P.val.map (g ≫ f).op y := by
          rw [show (g ≫ f).op = f.op ≫ g.op by simp, P.val.map_comp_apply]
        rw [hm]
        exact hpart (g ≫ f) hgf
      have h2 : Q.val.map g.op (Q.val.map f.op (phi T y)) =
          npart (g ≫ f) hgf := by
        have hop : (g ≫ f).op = f.op ≫ g.op := by simp
        rw [← Q.val.map_comp_apply f.op g.op (phi T y), ← hop]
        exact hphi T y (g ≫ f) (npart (g ≫ f) hgf) (hpart (g ≫ f) hgf)
      exact h1.trans h2.symm
    let φab : P.val.presheaf ⟶ Q.val.presheaf :=
      { app := fun X =>
          AddCommGrpCat.ofHom
            (AddMonoidHom.mk' (fun y => phi X.unop y)
              (fun y y' => hphi_add X.unop y y'))
        naturality := by
          intro X Y f
          obtain ⟨T⟩ := X
          obtain ⟨T'⟩ := Y
          ext y
          change phi T' (P.val.map f y) = Q.val.map f (phi T y)
          have h := hphi_nat (T := T) (T' := T') f.unop y
          simpa using h }
    let fm : P ⟶ Q :=
      ⟨PresheafOfModules.homMk (R := R.obj) φab (fun X r m => by
        obtain ⟨T⟩ := X
        change phi T (r • m) = r • phi T m
        exact hphi_smul T m r)⟩
    refine ⟨fm, ?_⟩
    intro T y T' g n hg
    change Q.val.map g.op (phi T y) = n
    exact hphi T y g n hg
  obtain ⟨φ, hφ⟩ := exists_map M N G res add smul zero surjM
  let G' : ∀ T : C, N.val.obj (op T) → M.val.obj (op T) → Prop :=
    fun T n y => G T y n
  obtain ⟨ψ, hψ⟩ := exists_map N M G'
    (fun {T T'} f y n h => res f n y h)
    (fun {T} y y' n n' h h' => add n n' y y' h h')
    (fun {T} y n r h => smul n y r h)
    (fun {T} y n h => (zero n y h).symm)
    (fun {T} y => surjN y)
  have hψφ : ∀ (T : C) (y : M.val.obj (op T)),
      ψ.val.app (op T) (φ.val.app (op T) y) = y := by
    intro T y
    obtain ⟨S, hS, hsurj⟩ := surjM (T := T) y
    let npart : ∀ {T' : C} (f : T' ⟶ T), S f → N.val.obj (op T') :=
      fun {T'} f hf => (hsurj f hf).choose
    have hpart : ∀ {T' : C} (f : T' ⟶ T) (hf : S f),
        G T' (M.val.map f.op y) (npart f hf) :=
      fun {T'} f hf => (hsurj f hf).choose_spec
    apply sep M S hS
    intro T' f hf
    have h1 : N.val.map f.op (φ.val.app (op T) y) = npart f hf :=
      hφ T y f (npart f hf) (hpart f hf)
    have hh : G' T' (N.val.map f.op (φ.val.app (op T) y)) (M.val.map f.op y) := by
      change G T' (M.val.map f.op y) (N.val.map f.op (φ.val.app (op T) y))
      rw [h1]
      exact hpart f hf
    exact hψ T (φ.val.app (op T) y) f (M.val.map f.op y) hh
  have hφψ : ∀ (T : C) (n : N.val.obj (op T)),
      φ.val.app (op T) (ψ.val.app (op T) n) = n := by
    intro T n
    obtain ⟨S, hS, hsurj⟩ := surjN (T := T) n
    let ypart : ∀ {T' : C} (f : T' ⟶ T), S f → M.val.obj (op T') :=
      fun {T'} f hf => (hsurj f hf).choose
    have hpart : ∀ {T' : C} (f : T' ⟶ T) (hf : S f),
        G T' (ypart f hf) (N.val.map f.op n) :=
      fun {T'} f hf => (hsurj f hf).choose_spec
    apply sep N S hS
    intro T' f hf
    have h1 : M.val.map f.op (ψ.val.app (op T) n) = ypart f hf :=
      hψ T n f (ypart f hf) (hpart f hf)
    have hh : G T' (M.val.map f.op (ψ.val.app (op T) n)) (N.val.map f.op n) := by
      rw [h1]
      exact hpart f hf
    exact hφ T (ψ.val.app (op T) n) f (N.val.map f.op n) hh
  let e : M ≅ N :=
    { hom := φ
      inv := ψ
      hom_inv_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro X
        ext y
        simpa using hψφ X.unop y
      inv_hom_id := by
        apply SheafOfModules.hom_ext
        apply PresheafOfModules.hom_ext
        intro X
        ext y
        simpa using hφψ X.unop y }
  refine ⟨e, ?_, ?_⟩
  · intro T y n hG
    have h1 := hφ T y (𝟙 T) n (by
      rw [map_id_apply M y]
      exact hG)
    have h2 : N.val.map (𝟙 T).op (φ.val.app (op T) y) = n := h1
    rw [map_id_apply N] at h2
    exact h2
  · intro e' he'
    apply CategoryTheory.Iso.ext
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro X
    obtain ⟨T⟩ := X
    ext y
    obtain ⟨S, hS, hsurj⟩ := surjM (T := T) y
    let npart : ∀ {T' : C} (f : T' ⟶ T), S f → N.val.obj (op T') :=
      fun {T'} f hf => (hsurj f hf).choose
    have hpart : ∀ {T' : C} (f : T' ⟶ T) (hf : S f),
        G T' (M.val.map f.op y) (npart f hf) :=
      fun {T'} f hf => (hsurj f hf).choose_spec
    apply sep N S hS
    intro T' f hf
    have h1 : N.val.map f.op (e'.hom.val.app (op T) y) = npart f hf := by
      rw [← PresheafOfModules.naturality_apply e'.hom.val f.op y]
      exact he' T' (M.val.map f.op y) (npart f hf) (hpart f hf)
    have h2 : N.val.map f.op (φ.val.app (op T) y) = npart f hf :=
      hφ T y f (npart f hf) (hpart f hf)
    exact h1.trans h2.symm

end HodgeAtoms
