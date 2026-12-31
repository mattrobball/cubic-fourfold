module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Gluing

public section

open CategoryTheory AlgebraicGeometry Limits

namespace HodgeAtoms

universe u

/-- An isomorphism over an open `W` of the base restricts to every smaller open. -/
theorem exists_iso_over_restrict {Y X X' : Scheme.{u}} {r : X ⟶ Y} {r' : X' ⟶ Y}
    {W W' : Y.Opens} (h : W' ≤ W) (e : (r ⁻¹ᵁ W).toScheme ≅ (r' ⁻¹ᵁ W).toScheme)
    (he : e.hom ≫ (r' ∣_ W) = r ∣_ W) :
    ∃ e' : (r ⁻¹ᵁ W').toScheme ≅ (r' ⁻¹ᵁ W').toScheme,
      e'.hom ≫ (r' ∣_ W') = r ∣_ W' ∧
      e'.hom ≫ (r' ⁻¹ᵁ W').ι =
        X.homOfLE (r.preimage_mono h) ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι := by
  have h1 : e.hom ≫ (r' ⁻¹ᵁ W).ι ≫ r' = (r ⁻¹ᵁ W).ι ≫ r := by
    rw [← morphismRestrict_ι, ← Category.assoc, he, morphismRestrict_ι]
  have h2 : e.inv ≫ (r ⁻¹ᵁ W).ι ≫ r = (r' ⁻¹ᵁ W).ι ≫ r' := by
    rw [← h1, e.inv_hom_id_assoc]
  obtain ⟨f, hfdef⟩ : ∃ f, f = X.homOfLE (r.preimage_mono h) ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι :=
    ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g, g = X'.homOfLE (r'.preimage_mono h) ≫ e.inv ≫ (r ⁻¹ᵁ W).ι :=
    ⟨_, rfl⟩
  have hf : f ≫ r' = (r ⁻¹ᵁ W').ι ≫ r := by
    rw [hfdef, Category.assoc, Category.assoc, h1, X.homOfLE_ι_assoc]
  have hg : g ≫ r = (r' ⁻¹ᵁ W').ι ≫ r' := by
    rw [hgdef, Category.assoc, Category.assoc, h2, X'.homOfLE_ι_assoc]
  have hfr : Set.range f ⊆ Set.range (r' ⁻¹ᵁ W').ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change r' (f z) ∈ W'
    have : r' (f z) = r ((r ⁻¹ᵁ W').ι z) := by
      change (f ≫ r') z = ((r ⁻¹ᵁ W').ι ≫ r) z
      rw [hf]
    rw [this]
    exact z.2
  have hgr : Set.range g ⊆ Set.range (r ⁻¹ᵁ W').ι := by
    rintro _ ⟨z, rfl⟩
    rw [Scheme.Opens.range_ι]
    change r (g z) ∈ W'
    have : r (g z) = r' ((r' ⁻¹ᵁ W').ι z) := by
      change (g ≫ r) z = ((r' ⁻¹ᵁ W').ι ≫ r') z
      rw [hg]
    rw [this]
    exact z.2
  obtain ⟨F, hF⟩ : ∃ F : (r ⁻¹ᵁ W').toScheme ⟶ (r' ⁻¹ᵁ W').toScheme,
      F ≫ (r' ⁻¹ᵁ W').ι = f :=
    ⟨IsOpenImmersion.lift _ _ hfr, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨G, hG⟩ : ∃ G : (r' ⁻¹ᵁ W').toScheme ⟶ (r ⁻¹ᵁ W').toScheme,
      G ≫ (r ⁻¹ᵁ W').ι = g :=
    ⟨IsOpenImmersion.lift _ _ hgr, IsOpenImmersion.lift_fac _ _ _⟩
  have hFh : F ≫ X'.homOfLE (r'.preimage_mono h) =
      X.homOfLE (r.preimage_mono h) ≫ e.hom := by
    rw [← cancel_mono (r' ⁻¹ᵁ W).ι, Category.assoc, X'.homOfLE_ι, hF, hfdef, Category.assoc]
  have hGh : G ≫ X.homOfLE (r.preimage_mono h) =
      X'.homOfLE (r'.preimage_mono h) ≫ e.inv := by
    rw [← cancel_mono (r ⁻¹ᵁ W).ι, Category.assoc, X.homOfLE_ι, hG, hgdef, Category.assoc]
  have hFG : F ≫ G = 𝟙 _ := by
    rw [← cancel_mono (r ⁻¹ᵁ W').ι, Category.assoc, hG, hgdef, ← Category.assoc, hFh,
      Category.assoc, e.hom_inv_id_assoc, X.homOfLE_ι, Category.id_comp]
  have hGF : G ≫ F = 𝟙 _ := by
    rw [← cancel_mono (r' ⁻¹ᵁ W').ι, Category.assoc, hF, hfdef, ← Category.assoc, hGh,
      Category.assoc, e.inv_hom_id_assoc, X'.homOfLE_ι, Category.id_comp]
  refine ⟨⟨F, G, hFG, hGF⟩, ?_, ?_⟩
  · change F ≫ (r' ∣_ W') = r ∣_ W'
    rw [← cancel_mono W'.ι, Category.assoc, morphismRestrict_ι, morphismRestrict_ι,
      ← Category.assoc, hF, hf]
  · change F ≫ (r' ⁻¹ᵁ W').ι = _
    rw [hF, hfdef]

/-- **Gluing local isomorphisms over the base.** Let `r : X ⟶ Y` and `r' : X' ⟶ Y`, with
markings `p i`, `p' i`. If near every point of `Y` the two sources
are isomorphic over `Y` compatibly with the markings, and if every automorphism of `X` over `Y`
fixing the markings is the identity near every point, then there is a global isomorphism over `Y`
carrying `p i` to `p' i`. -/
theorem exists_iso_of_local_isos {S Y X X' : Scheme.{u}} {r : X ⟶ Y} {r' : X' ⟶ Y}
    {ι : Type*} (p : ι → (S ⟶ X)) (p' : ι → (S ⟶ X'))
    (hex : ∀ y : Y, ∃ W : Y.Opens, y ∈ W ∧
      ∃ e : (r ⁻¹ᵁ W).toScheme ≅ (r' ⁻¹ᵁ W).toScheme,
        e.hom ≫ (r' ∣_ W) = r ∣_ W ∧
        ∀ (i : ι) ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
          a ≫ (r ⁻¹ᵁ W).ι = z ≫ p i → a ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι = z ≫ p' i)
    (huniq : ∀ (y : Y) (W : Y.Opens), y ∈ W →
      ∀ σ : (r ⁻¹ᵁ W).toScheme ≅ (r ⁻¹ᵁ W).toScheme, σ.hom ≫ (r ∣_ W) = r ∣_ W →
        (∀ (i : ι) ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
          a ≫ (r ⁻¹ᵁ W).ι = z ≫ p i → a ≫ σ.hom ≫ (r ⁻¹ᵁ W).ι = z ≫ p i) →
        ∃ (W' : Y.Opens) (h : W' ≤ W), y ∈ W' ∧
          X.homOfLE (r.preimage_mono h) ≫ σ.hom = X.homOfLE (r.preimage_mono h)) :
    ∃ e : X ≅ X', e.hom ≫ r' = r ∧ ∀ i, p i ≫ e.hom = p' i := by
  choose W hW e he hc using hex
  have hcov : TopologicalSpace.IsOpenCover (fun y : Y => r ⁻¹ᵁ W y) :=
    TopologicalSpace.IsOpenCover.mk (top_unique fun x _ =>
      TopologicalSpace.Opens.mem_iSup.mpr ⟨r x, hW (r x)⟩)
  have hcov' : TopologicalSpace.IsOpenCover (fun y : Y => r' ⁻¹ᵁ W y) :=
    TopologicalSpace.IsOpenCover.mk (top_unique fun x _ =>
      TopologicalSpace.Opens.mem_iSup.mpr ⟨r' x, hW (r' x)⟩)
  -- any two of the local isomorphisms agree on overlaps
  have key : ∀ (y₁ y₂ : Y) {Z : Scheme.{u}} (a₁ : Z ⟶ (r ⁻¹ᵁ W y₁).toScheme)
      (a₂ : Z ⟶ (r ⁻¹ᵁ W y₂).toScheme), a₁ ≫ (r ⁻¹ᵁ W y₁).ι = a₂ ≫ (r ⁻¹ᵁ W y₂).ι →
      a₁ ≫ (e y₁).hom ≫ (r' ⁻¹ᵁ W y₁).ι = a₂ ≫ (e y₂).hom ≫ (r' ⁻¹ᵁ W y₂).ι := by
    intro y₁ y₂ Z a₁ a₂ ha
    obtain ⟨e₁₂, he₁₂, hr₁₂⟩ := exists_iso_over_restrict
      (inf_le_left : W y₁ ⊓ W y₂ ≤ W y₁) (e y₁) (he y₁)
    obtain ⟨e₂₂, he₂₂, hr₂₂⟩ := exists_iso_over_restrict
      (inf_le_right : W y₁ ⊓ W y₂ ≤ W y₂) (e y₂) (he y₂)
    have hc₁ : ∀ (i : ι) ⦃T : Scheme.{u}⦄ (t : T ⟶ S)
        (a : T ⟶ (r ⁻¹ᵁ (W y₁ ⊓ W y₂)).toScheme),
        a ≫ (r ⁻¹ᵁ (W y₁ ⊓ W y₂)).ι = t ≫ p i →
          a ≫ e₁₂.hom ≫ (r' ⁻¹ᵁ (W y₁ ⊓ W y₂)).ι = t ≫ p' i := by
      intro i T t a h
      rw [hr₁₂, ← Category.assoc]
      exact hc y₁ i t _ (by rw [Category.assoc, X.homOfLE_ι, h])
    have hc₂ : ∀ (i : ι) ⦃T : Scheme.{u}⦄ (t : T ⟶ S)
        (a : T ⟶ (r ⁻¹ᵁ (W y₁ ⊓ W y₂)).toScheme),
        a ≫ (r ⁻¹ᵁ (W y₁ ⊓ W y₂)).ι = t ≫ p i →
          a ≫ e₂₂.hom ≫ (r' ⁻¹ᵁ (W y₁ ⊓ W y₂)).ι = t ≫ p' i := by
      intro i T t a h
      rw [hr₂₂, ← Category.assoc]
      exact hc y₂ i t _ (by rw [Category.assoc, X.homOfLE_ι, h])
    have hσ : (e₁₂ ≪≫ e₂₂.symm).hom ≫ (r ∣_ (W y₁ ⊓ W y₂)) = r ∣_ (W y₁ ⊓ W y₂) := by
      have h' : e₂₂.inv ≫ (r ∣_ (W y₁ ⊓ W y₂)) = r' ∣_ (W y₁ ⊓ W y₂) := by
        rw [← he₂₂, e₂₂.inv_hom_id_assoc]
      rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, h', he₁₂]
    have hσp : ∀ (i : ι) ⦃T : Scheme.{u}⦄ (t : T ⟶ S)
        (a : T ⟶ (r ⁻¹ᵁ (W y₁ ⊓ W y₂)).toScheme),
        a ≫ (r ⁻¹ᵁ (W y₁ ⊓ W y₂)).ι = t ≫ p i →
          a ≫ (e₁₂ ≪≫ e₂₂.symm).hom ≫ (r ⁻¹ᵁ (W y₁ ⊓ W y₂)).ι = t ≫ p i := by
      intro i T t a h
      have h12 : a ≫ e₁₂.hom = a ≫ e₂₂.hom := by
        rw [← cancel_mono (r' ⁻¹ᵁ (W y₁ ⊓ W y₂)).ι, Category.assoc, Category.assoc,
          hc₁ i t a h, hc₂ i t a h]
      have h3 : a ≫ (e₁₂ ≪≫ e₂₂.symm).hom = a := by
        rw [Iso.trans_hom, Iso.symm_hom, ← Category.assoc, h12, Category.assoc,
          e₂₂.hom_inv_id, Category.comp_id]
      rw [← Category.assoc, h3, h]
    have hloc : ∀ z : Z, ∃ O : Z.Opens, z ∈ O ∧
        O.ι ≫ a₁ ≫ (e y₁).hom ≫ (r' ⁻¹ᵁ W y₁).ι =
          O.ι ≫ a₂ ≫ (e y₂).hom ≫ (r' ⁻¹ᵁ W y₂).ι := by
      intro z
      obtain ⟨x, hx⟩ : ∃ x, x = (a₁ ≫ (r ⁻¹ᵁ W y₁).ι) z := ⟨_, rfl⟩
      have hx1 : r x ∈ W y₁ := by
        rw [hx]
        exact (a₁ z).2
      have hx2 : r x ∈ W y₂ := by
        rw [hx, ha]
        exact (a₂ z).2
      obtain ⟨W', hW', hxW', hid⟩ := huniq (r x) (W y₁ ⊓ W y₂) ⟨hx1, hx2⟩ (e₁₂ ≪≫ e₂₂.symm)
        hσ hσp
      have h₁ : W' ≤ W y₁ := hW'.trans inf_le_left
      have h₂ : W' ≤ W y₂ := hW'.trans inf_le_right
      have hid' : X.homOfLE (r.preimage_mono hW') ≫ e₁₂.hom =
          X.homOfLE (r.preimage_mono hW') ≫ e₂₂.hom := by
        have := congrArg (· ≫ e₂₂.hom) hid
        simpa [Iso.trans_hom, Iso.symm_hom] using this
      have hcomp1 : X.homOfLE (r.preimage_mono h₁) = X.homOfLE (r.preimage_mono hW') ≫
          X.homOfLE (r.preimage_mono (inf_le_left : W y₁ ⊓ W y₂ ≤ W y₁)) := by
        rw [← cancel_mono (r ⁻¹ᵁ W y₁).ι, Category.assoc, X.homOfLE_ι, X.homOfLE_ι, X.homOfLE_ι]
      have hcomp2 : X.homOfLE (r.preimage_mono h₂) = X.homOfLE (r.preimage_mono hW') ≫
          X.homOfLE (r.preimage_mono (inf_le_right : W y₁ ⊓ W y₂ ≤ W y₂)) := by
        rw [← cancel_mono (r ⁻¹ᵁ W y₂).ι, Category.assoc, X.homOfLE_ι, X.homOfLE_ι, X.homOfLE_ι]
      have hstep : X.homOfLE (r.preimage_mono hW') ≫ e₁₂.hom ≫ (r' ⁻¹ᵁ (W y₁ ⊓ W y₂)).ι =
          X.homOfLE (r.preimage_mono hW') ≫ e₂₂.hom ≫ (r' ⁻¹ᵁ (W y₁ ⊓ W y₂)).ι := by
        rw [← Category.assoc, hid', Category.assoc]
      refine ⟨(a₁ ≫ (r ⁻¹ᵁ W y₁).ι) ⁻¹ᵁ (r ⁻¹ᵁ W'), ?_, ?_⟩
      · change r ((a₁ ≫ (r ⁻¹ᵁ W y₁).ι) z) ∈ W'
        rw [← hx]
        exact hxW'
      · obtain ⟨O, hO⟩ : ∃ O : Z.Opens, O = (a₁ ≫ (r ⁻¹ᵁ W y₁).ι) ⁻¹ᵁ (r ⁻¹ᵁ W') :=
          ⟨_, rfl⟩
        rw [← hO]
        have hrange : Set.range (O.ι ≫ a₁ ≫ (r ⁻¹ᵁ W y₁).ι) ⊆ Set.range (r ⁻¹ᵁ W').ι := by
          rintro _ ⟨t, rfl⟩
          rw [Scheme.Opens.range_ι]
          have ht : t.1 ∈ (a₁ ≫ (r ⁻¹ᵁ W y₁).ι) ⁻¹ᵁ (r ⁻¹ᵁ W') := by
            rw [← hO]
            exact t.2
          exact ht
        obtain ⟨b, hb⟩ : ∃ b : O.toScheme ⟶ (r ⁻¹ᵁ W').toScheme,
            b ≫ (r ⁻¹ᵁ W').ι = O.ι ≫ a₁ ≫ (r ⁻¹ᵁ W y₁).ι :=
          ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ _⟩
        have hb₁ : b ≫ X.homOfLE (r.preimage_mono h₁) = O.ι ≫ a₁ := by
          rw [← cancel_mono (r ⁻¹ᵁ W y₁).ι, Category.assoc, X.homOfLE_ι, hb, Category.assoc]
        have hb₂ : b ≫ X.homOfLE (r.preimage_mono h₂) = O.ι ≫ a₂ := by
          rw [← cancel_mono (r ⁻¹ᵁ W y₂).ι, Category.assoc, X.homOfLE_ι, hb, Category.assoc,
            ha]
        calc O.ι ≫ a₁ ≫ (e y₁).hom ≫ (r' ⁻¹ᵁ W y₁).ι
            = b ≫ X.homOfLE (r.preimage_mono h₁) ≫ (e y₁).hom ≫ (r' ⁻¹ᵁ W y₁).ι := by
              rw [← Category.assoc, ← hb₁, Category.assoc]
          _ = b ≫ X.homOfLE (r.preimage_mono hW') ≫ e₁₂.hom ≫ (r' ⁻¹ᵁ (W y₁ ⊓ W y₂)).ι := by
              rw [hcomp1, Category.assoc, ← hr₁₂]
          _ = b ≫ X.homOfLE (r.preimage_mono hW') ≫ e₂₂.hom ≫ (r' ⁻¹ᵁ (W y₁ ⊓ W y₂)).ι := by
              rw [hstep]
          _ = b ≫ X.homOfLE (r.preimage_mono h₂) ≫ (e y₂).hom ≫ (r' ⁻¹ᵁ W y₂).ι := by
              rw [hr₂₂, hcomp2, Category.assoc]
          _ = O.ι ≫ a₂ ≫ (e y₂).hom ≫ (r' ⁻¹ᵁ W y₂).ι := by
              rw [← Category.assoc b, hb₂, Category.assoc]
    choose O hzO hO using hloc
    have hOcov : TopologicalSpace.IsOpenCover O :=
      TopologicalSpace.IsOpenCover.mk (top_unique fun z _ =>
        TopologicalSpace.Opens.mem_iSup.mpr ⟨z, hzO z⟩)
    exact Scheme.Cover.hom_ext (Z.openCoverOfIsOpenCover O hOcov) _ _ fun z => hO z
  -- glue them
  have hcompat : ∀ y₁ y₂ : Y,
      pullback.fst (r ⁻¹ᵁ W y₁).ι (r ⁻¹ᵁ W y₂).ι ≫ (e y₁).hom ≫ (r' ⁻¹ᵁ W y₁).ι =
        pullback.snd (r ⁻¹ᵁ W y₁).ι (r ⁻¹ᵁ W y₂).ι ≫ (e y₂).hom ≫ (r' ⁻¹ᵁ W y₂).ι :=
    fun y₁ y₂ => key y₁ y₂ _ _ pullback.condition
  obtain ⟨φ, hφ⟩ : ∃ φ : X ⟶ X', ∀ y : Y,
      (r ⁻¹ᵁ W y).ι ≫ φ = (e y).hom ≫ (r' ⁻¹ᵁ W y).ι :=
    ⟨Scheme.Cover.glueMorphisms (X.openCoverOfIsOpenCover _ hcov)
      (fun y => (e y).hom ≫ (r' ⁻¹ᵁ W y).ι) hcompat,
      fun y => Scheme.Cover.ι_glueMorphisms (X.openCoverOfIsOpenCover _ hcov) _ hcompat y⟩
  have hinvcompat : ∀ y₁ y₂ : Y,
      pullback.fst (r' ⁻¹ᵁ W y₁).ι (r' ⁻¹ᵁ W y₂).ι ≫ (e y₁).inv ≫ (r ⁻¹ᵁ W y₁).ι =
        pullback.snd (r' ⁻¹ᵁ W y₁).ι (r' ⁻¹ᵁ W y₂).ι ≫ (e y₂).inv ≫ (r ⁻¹ᵁ W y₂).ι := by
    intro y₁ y₂
    obtain ⟨b₁, hb₁⟩ : ∃ b, b = pullback.fst (r' ⁻¹ᵁ W y₁).ι (r' ⁻¹ᵁ W y₂).ι := ⟨_, rfl⟩
    obtain ⟨b₂, hb₂⟩ : ∃ b, b = pullback.snd (r' ⁻¹ᵁ W y₁).ι (r' ⁻¹ᵁ W y₂).ι := ⟨_, rfl⟩
    have hb : b₁ ≫ (r' ⁻¹ᵁ W y₁).ι = b₂ ≫ (r' ⁻¹ᵁ W y₂).ι := by
      rw [hb₁, hb₂]
      exact pullback.condition
    rw [← hb₁, ← hb₂]
    -- the two inverses agree after the (monomorphic) local isomorphism
    have h1 : ∀ y : Y, (e y).inv ≫ (r ⁻¹ᵁ W y).ι ≫ φ = (r' ⁻¹ᵁ W y).ι := by
      intro y
      rw [hφ, (e y).inv_hom_id_assoc]
    have h2 : (b₁ ≫ (e y₁).inv ≫ (r ⁻¹ᵁ W y₁).ι) ≫ r =
        (b₂ ≫ (e y₂).inv ≫ (r ⁻¹ᵁ W y₂).ι) ≫ r := by
      have h3 : ∀ y : Y, (e y).inv ≫ (r ⁻¹ᵁ W y).ι ≫ r = (r' ⁻¹ᵁ W y).ι ≫ r' := by
        intro y
        have h4 : (e y).hom ≫ (r' ⁻¹ᵁ W y).ι ≫ r' = (r ⁻¹ᵁ W y).ι ≫ r := by
          rw [← morphismRestrict_ι, ← Category.assoc, he y, morphismRestrict_ι]
        rw [← h4, (e y).inv_hom_id_assoc]
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, h3, h3,
        ← Category.assoc, hb, Category.assoc]
    -- `b₁` followed by the first inverse lies over `W y₂` as well
    have hrange : Set.range (b₁ ≫ (e y₁).inv ≫ (r ⁻¹ᵁ W y₁).ι) ⊆
        Set.range (r ⁻¹ᵁ W y₂).ι := by
      rintro _ ⟨t, rfl⟩
      rw [Scheme.Opens.range_ι]
      change r ((b₁ ≫ (e y₁).inv ≫ (r ⁻¹ᵁ W y₁).ι) t) ∈ W y₂
      have : r ((b₁ ≫ (e y₁).inv ≫ (r ⁻¹ᵁ W y₁).ι) t) =
          r ((b₂ ≫ (e y₂).inv ≫ (r ⁻¹ᵁ W y₂).ι) t) := by
        change ((b₁ ≫ (e y₁).inv ≫ (r ⁻¹ᵁ W y₁).ι) ≫ r) t =
          ((b₂ ≫ (e y₂).inv ≫ (r ⁻¹ᵁ W y₂).ι) ≫ r) t
        rw [h2]
      rw [this]
      exact ((e y₂).inv (b₂ t)).2
    obtain ⟨c, hc'⟩ : ∃ c, c ≫ (r ⁻¹ᵁ W y₂).ι = b₁ ≫ (e y₁).inv ≫ (r ⁻¹ᵁ W y₁).ι :=
      ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ _⟩
    have h5 := key y₁ y₂ (b₁ ≫ (e y₁).inv) c (by rw [Category.assoc, hc'])
    rw [Category.assoc, (e y₁).inv_hom_id_assoc, hb] at h5
    have h6 : c ≫ (e y₂).hom = b₂ := by
      rw [← cancel_mono (r' ⁻¹ᵁ W y₂).ι, Category.assoc, ← h5]
    rw [← hc', ← h6, Category.assoc, (e y₂).hom_inv_id_assoc]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : X' ⟶ X, ∀ y : Y,
      (r' ⁻¹ᵁ W y).ι ≫ ψ = (e y).inv ≫ (r ⁻¹ᵁ W y).ι :=
    ⟨Scheme.Cover.glueMorphisms (X'.openCoverOfIsOpenCover _ hcov')
      (fun y => (e y).inv ≫ (r ⁻¹ᵁ W y).ι) hinvcompat,
      fun y => Scheme.Cover.ι_glueMorphisms (X'.openCoverOfIsOpenCover _ hcov') _ hinvcompat y⟩
  have hφψ : φ ≫ ψ = 𝟙 X := by
    refine Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover _ hcov) _ _ fun (y : Y) => ?_
    have h : (r ⁻¹ᵁ W y).ι ≫ φ ≫ ψ = (r ⁻¹ᵁ W y).ι ≫ 𝟙 X := by
      rw [← Category.assoc, hφ, Category.assoc, hψ, (e y).hom_inv_id_assoc, Category.comp_id]
    exact h
  have hψφ : ψ ≫ φ = 𝟙 X' := by
    refine Scheme.Cover.hom_ext (X'.openCoverOfIsOpenCover _ hcov') _ _ fun (y : Y) => ?_
    have h : (r' ⁻¹ᵁ W y).ι ≫ ψ ≫ φ = (r' ⁻¹ᵁ W y).ι ≫ 𝟙 X' := by
      rw [← Category.assoc, hψ, Category.assoc, hφ, (e y).inv_hom_id_assoc, Category.comp_id]
    exact h
  refine ⟨⟨φ, ψ, hφψ, hψφ⟩, ?_, fun i => ?_⟩
  · change φ ≫ r' = r
    refine Scheme.Cover.hom_ext (X.openCoverOfIsOpenCover _ hcov) _ _ fun (y : Y) => ?_
    have h : (r ⁻¹ᵁ W y).ι ≫ φ ≫ r' = (r ⁻¹ᵁ W y).ι ≫ r := by
      rw [← Category.assoc, hφ, Category.assoc, ← morphismRestrict_ι, ← Category.assoc, he y,
        morphismRestrict_ι]
    exact h
  · change p i ≫ φ = p' i
    have hScov : TopologicalSpace.IsOpenCover (fun y : Y => (p i ≫ r) ⁻¹ᵁ W y) :=
      TopologicalSpace.IsOpenCover.mk (top_unique fun s _ =>
        TopologicalSpace.Opens.mem_iSup.mpr ⟨(p i ≫ r) s, hW _⟩)
    refine Scheme.Cover.hom_ext (S.openCoverOfIsOpenCover _ hScov) _ _ fun (y : Y) => ?_
    have h : ((p i ≫ r) ⁻¹ᵁ W y).ι ≫ p i ≫ φ = ((p i ≫ r) ⁻¹ᵁ W y).ι ≫ p' i := by
      obtain ⟨j, hj⟩ : ∃ j : ((p i ≫ r) ⁻¹ᵁ W y).toScheme ⟶ S,
          j = ((p i ≫ r) ⁻¹ᵁ W y).ι := ⟨_, rfl⟩
      rw [← hj]
      have hrange : Set.range (j ≫ p i) ⊆ Set.range (r ⁻¹ᵁ W y).ι := by
        rw [hj]
        rintro _ ⟨t, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact t.2
      obtain ⟨a, ha⟩ : ∃ a, a ≫ (r ⁻¹ᵁ W y).ι = j ≫ p i :=
        ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ _⟩
      rw [← Category.assoc, ← ha, Category.assoc, hφ]
      exact hc y i j a ha
    exact h

/-- Where `r` and `r'` are both isomorphisms over `W`, the two sources are isomorphic over `W`,
compatibly with any markings having the same images in the base. -/
theorem exists_iso_over_of_isIso_morphismRestrict {S Y X X' : Scheme.{u}} {r : X ⟶ Y}
    {r' : X' ⟶ Y} {ι : Type*} (p : ι → (S ⟶ X)) (p' : ι → (S ⟶ X'))
    (hpp : ∀ i, p i ≫ r = p' i ≫ r') (W : Y.Opens) [IsIso (r ∣_ W)] [IsIso (r' ∣_ W)] :
    ∃ e : (r ⁻¹ᵁ W).toScheme ≅ (r' ⁻¹ᵁ W).toScheme,
      e.hom ≫ (r' ∣_ W) = r ∣_ W ∧
      ∀ (i : ι) ⦃Z : Scheme.{u}⦄ (z : Z ⟶ S) (a : Z ⟶ (r ⁻¹ᵁ W).toScheme),
        a ≫ (r ⁻¹ᵁ W).ι = z ≫ p i → a ≫ e.hom ≫ (r' ⁻¹ᵁ W).ι = z ≫ p' i := by
  have he : (asIso (r ∣_ W) ≪≫ (asIso (r' ∣_ W)).symm).hom ≫ (r' ∣_ W) = r ∣_ W := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, asIso_inv, IsIso.inv_hom_id,
      Category.comp_id, asIso_hom]
  refine ⟨asIso (r ∣_ W) ≪≫ (asIso (r' ∣_ W)).symm, he, fun i Z z a ha => ?_⟩
  have hbase : (z ≫ p' i) ≫ r' = a ≫ (r ⁻¹ᵁ W).ι ≫ r := by
    rw [Category.assoc, ← hpp, ← Category.assoc, ← ha, Category.assoc]
  have hrange : Set.range (z ≫ p' i) ⊆ Set.range (r' ⁻¹ᵁ W).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    change r' ((z ≫ p' i) t) ∈ W
    have : r' ((z ≫ p' i) t) = r ((r ⁻¹ᵁ W).ι (a t)) := by
      change ((z ≫ p' i) ≫ r') t = (a ≫ (r ⁻¹ᵁ W).ι ≫ r) t
      rw [hbase]
    rw [this]
    exact (a t).2
  obtain ⟨b, hb⟩ : ∃ b : Z ⟶ (r' ⁻¹ᵁ W).toScheme, b ≫ (r' ⁻¹ᵁ W).ι = z ≫ p' i :=
    ⟨IsOpenImmersion.lift _ _ hrange, IsOpenImmersion.lift_fac _ _ _⟩
  have hab : a ≫ (asIso (r ∣_ W) ≪≫ (asIso (r' ∣_ W)).symm).hom = b := by
    rw [← cancel_mono (r' ∣_ W), Category.assoc, he, ← cancel_mono W.ι, Category.assoc,
      Category.assoc, morphismRestrict_ι, morphismRestrict_ι, ← Category.assoc b, hb, hbase]
  rw [← Category.assoc, hab, hb]

end HodgeAtoms
