module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

open CategoryTheory Limits

namespace HodgeAtoms

/-- Let `A` be an abelian category in which every integer-indexed cochain complex has a
quasi-isomorphism to a K-injective complex. A functor `T` on cochain complexes that factors
through the homotopy category has a total right derived functor along the quasi-isomorphisms,
and the unit of that derived functor is an isomorphism at every K-injective complex. -/
@[blueprint "kinjective_right_derived_unit_iso"]
theorem rightDerived_of_kInjective_replacement
    {A H : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [Category* H]
    (hReplace : ∀ X : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (i : X ⟶ I),
      QuasiIso i ∧ CochainComplex.IsKInjective I)
    (T : CochainComplex A ℤ ⥤ H) (Th : HomotopyCategory A (ComplexShape.up ℤ) ⥤ H)
    (e : HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙ Th ≅ T) :
    ∃ _ : T.HasRightDerivedFunctor (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)),
      ∀ (I : CochainComplex A ℤ) [CochainComplex.IsKInjective I],
        IsIso ((T.totalRightDerivedUnit DerivedCategory.Q
          (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))).app I) := by
  let W := HomologicalComplex.quasiIso A (ComplexShape.up ℤ)
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let Qh : HomotopyCategory A (ComplexShape.up ℤ) ⥤ DerivedCategory A := DerivedCategory.Qh
  let Q : CochainComplex A ℤ ⥤ DerivedCategory A := DerivedCategory.Q
  obtain ⟨qQ⟩ : Nonempty (q ⋙ Qh ≅ Q) := ⟨DerivedCategory.quotientCompQhIso A⟩
  have hb : ∀ (Z : HomotopyCategory A (ComplexShape.up ℤ)) (I : CochainComplex A ℤ)
      [CochainComplex.IsKInjective I],
      Function.Bijective (Qh.map : (Z ⟶ q.obj I) → (Qh.obj Z ⟶ Qh.obj (q.obj I))) :=
    fun Z I _ => CochainComplex.IsKInjective.Qh_map_bijective Z I
  -- Step 1: `Qh` has a right adjoint, because K-injective replacements are terminal.
  have hTerminal : ∀ Y : DerivedCategory A, HasTerminal (CostructuredArrow Qh Y) := by
    intro Y
    have : Q.EssSurj := Localization.essSurj Q W
    obtain ⟨I, i, hi, hI⟩ := hReplace (Q.objPreimage Y)
    have := hi
    have := hI
    have : IsIso (Q.map i) := Localization.inverts Q W i hi
    let u : Qh.obj (q.obj I) ≅ Y :=
      qQ.app I ≪≫ (asIso (Q.map i)).symm ≪≫ Q.objObjPreimageIso Y
    let lift : ∀ Z : CostructuredArrow Qh Y, Z.left ⟶ q.obj I := fun Z =>
      ((hb Z.left I).surjective (Z.hom ≫ u.inv)).choose
    have hlift : ∀ Z : CostructuredArrow Qh Y, Qh.map (lift Z) = Z.hom ≫ u.inv := fun Z =>
      ((hb Z.left I).surjective (Z.hom ≫ u.inv)).choose_spec
    refine IsTerminal.hasTerminal (X := CostructuredArrow.mk u.hom)
      (IsTerminal.ofUniqueHom
        (fun Z => CostructuredArrow.homMk (lift Z) (by simp [hlift])) ?_)
    intro Z m
    ext
    apply (hb Z.left I).injective
    change Qh.map m.left = Qh.map (lift Z)
    have hm : Qh.map m.left ≫ u.hom = Z.hom := CostructuredArrow.w m
    rw [hlift, Iso.eq_comp_inv]
    exact hm
  have hLeft : Qh.IsLeftAdjoint := isLeftAdjoint_of_costructuredArrowTerminals Qh
  obtain ⟨ρ, ⟨adj⟩⟩ : ∃ ρ, Nonempty (Qh ⊣ ρ) := ⟨_, ⟨Adjunction.ofIsLeftAdjoint Qh⟩⟩
  -- Step 2: the adjunction unit is an isomorphism at K-injective complexes.
  have hUnit : ∀ (I : CochainComplex A ℤ) [CochainComplex.IsKInjective I],
      IsIso (adj.unit.app (q.obj I)) := by
    intro I _
    obtain ⟨r, hr⟩ := (hb (ρ.obj (Qh.obj (q.obj I))) I).surjective
      (adj.counit.app (Qh.obj (q.obj I)))
    refine ⟨r, ?_, ?_⟩
    · apply (hb (q.obj I) I).injective
      rw [CategoryTheory.Functor.map_comp, hr]
      exact (adj.left_triangle_components (q.obj I)).trans (Qh.map_id _).symm
    · apply (adj.homEquiv _ _).symm.injective
      simp [Adjunction.homEquiv_counit, hr]
  -- Step 3: `ρ ⋙ Th` with the unit below is a left Kan extension of `T` along `Q`.
  let α : T ⟶ Q ⋙ ρ ⋙ Th :=
    { app := fun X => e.inv.app X ≫ Th.map (adj.unit.app (q.obj X)) ≫
        Th.map (ρ.map (qQ.hom.app X))
      naturality := fun X X' f => by
        have h1 : T.map f ≫ e.inv.app X' = e.inv.app X ≫ Th.map (q.map f) :=
          e.inv.naturality f
        have h2 : q.map f ≫ adj.unit.app (q.obj X') =
            adj.unit.app (q.obj X) ≫ ρ.map (Qh.map (q.map f)) := adj.unit.naturality (q.map f)
        have h3 : Qh.map (q.map f) ≫ qQ.hom.app X' = qQ.hom.app X ≫ Q.map f :=
          qQ.hom.naturality f
        have h4 : q.map f ≫ adj.unit.app (q.obj X') ≫ ρ.map (qQ.hom.app X') =
            adj.unit.app (q.obj X) ≫ ρ.map (qQ.hom.app X) ≫ ρ.map (Q.map f) := by
          rw [← Category.assoc, h2, Category.assoc, ← ρ.map_comp, h3, ρ.map_comp]
        dsimp
        rw [reassoc_of% h1]
        simp only [← Th.map_comp]
        rw [h4]
        simp only [Th.map_comp, Category.assoc] }
  have hDesc : ∀ (G : DerivedCategory A ⥤ H) (β : T ⟶ Q ⋙ G),
      ∃ d : ρ ⋙ Th ⟶ G, α ≫ Functor.whiskerLeft Q d = β ∧
        ∀ γ : ρ ⋙ Th ⟶ G, α ≫ Functor.whiskerLeft Q γ = β → γ = d := by
    intro G β
    let τ : q ⋙ Th ⟶ q ⋙ Qh ⋙ G :=
      e.hom ≫ β ≫ Functor.whiskerRight qQ.inv G ≫ (Functor.associator q Qh G).hom
    let βh : Th ⟶ Qh ⋙ G := CategoryTheory.Quotient.natTransLift _ τ
    have hβ : ∀ X, βh.app (q.obj X) = e.hom.app X ≫ β.app X ≫ G.map (qQ.inv.app X) := by
      intro X
      change τ.app X = _
      simp [τ]
    let d : ρ ⋙ Th ⟶ G :=
      { app := fun Y => βh.app (ρ.obj Y) ≫ G.map (adj.counit.app Y)
        naturality := fun Y Y' g => by
          have h1 : Th.map (ρ.map g) ≫ βh.app (ρ.obj Y') =
              βh.app (ρ.obj Y) ≫ G.map (Qh.map (ρ.map g)) := βh.naturality (ρ.map g)
          have h2 : Qh.map (ρ.map g) ≫ adj.counit.app Y' = adj.counit.app Y ≫ g :=
            adj.counit.naturality g
          dsimp
          rw [reassoc_of% h1, ← G.map_comp, h2, G.map_comp, Category.assoc] }
    refine ⟨d, ?_, ?_⟩
    · ext X
      have hn1 : Th.map (ρ.map (qQ.hom.app X)) ≫ βh.app (ρ.obj (Q.obj X)) =
          βh.app (ρ.obj (Qh.obj (q.obj X))) ≫ G.map (Qh.map (ρ.map (qQ.hom.app X))) :=
        βh.naturality _
      have hn2 : Th.map (adj.unit.app (q.obj X)) ≫ βh.app (ρ.obj (Qh.obj (q.obj X))) =
          βh.app (q.obj X) ≫ G.map (Qh.map (adj.unit.app (q.obj X))) := βh.naturality _
      have hc : Qh.map (ρ.map (qQ.hom.app X)) ≫ adj.counit.app (Q.obj X) =
          adj.counit.app (Qh.obj (q.obj X)) ≫ qQ.hom.app X := adj.counit.naturality _
      have ht : Qh.map (adj.unit.app (q.obj X)) ≫ adj.counit.app (Qh.obj (q.obj X)) = 𝟙 _ :=
        adj.left_triangle_components (q.obj X)
      have hG : G.map (Qh.map (adj.unit.app (q.obj X))) ≫
          G.map (Qh.map (ρ.map (qQ.hom.app X))) ≫ G.map (adj.counit.app (Q.obj X)) =
          G.map (qQ.hom.app X) := by
        rw [← G.map_comp, ← G.map_comp, hc, reassoc_of% ht]
      have hinv : G.map (qQ.inv.app X) ≫ G.map (qQ.hom.app X) = 𝟙 _ := by
        rw [← G.map_comp]
        simp
      change (e.inv.app X ≫ Th.map (adj.unit.app (q.obj X)) ≫
        Th.map (ρ.map (qQ.hom.app X))) ≫ βh.app (ρ.obj (Q.obj X)) ≫
          G.map (adj.counit.app (Q.obj X)) = β.app X
      simp only [Category.assoc]
      rw [reassoc_of% hn1, reassoc_of% hn2, hG, hβ]
      simp [hinv]
    · intro γ hγ
      have hkey : ∀ Z, βh.app Z = Th.map (adj.unit.app Z) ≫ γ.app (Qh.obj Z) := by
        rintro ⟨X⟩
        change βh.app (q.obj X) = Th.map (adj.unit.app (q.obj X)) ≫ γ.app (Qh.obj (q.obj X))
        have hX : (e.inv.app X ≫ Th.map (adj.unit.app (q.obj X)) ≫
            Th.map (ρ.map (qQ.hom.app X))) ≫ γ.app (Q.obj X) = β.app X :=
          congr_app hγ X
        have hn : Th.map (ρ.map (qQ.hom.app X)) ≫ γ.app (Q.obj X) =
            γ.app (Qh.obj (q.obj X)) ≫ G.map (qQ.hom.app X) := γ.naturality _
        have hinv : G.map (qQ.hom.app X) ≫ G.map (qQ.inv.app X) = 𝟙 _ := by
          rw [← G.map_comp]
          simp
        rw [hβ, ← hX]
        simp only [Category.assoc]
        rw [reassoc_of% hn]
        simp [hinv]
      ext Y
      have hn : Th.map (ρ.map (adj.counit.app Y)) ≫ γ.app Y =
          γ.app (Qh.obj (ρ.obj Y)) ≫ G.map (adj.counit.app Y) := γ.naturality _
      have ht : adj.unit.app (ρ.obj Y) ≫ ρ.map (adj.counit.app Y) = 𝟙 _ :=
        adj.right_triangle_components Y
      change γ.app Y = βh.app (ρ.obj Y) ≫ G.map (adj.counit.app Y)
      rw [hkey, Category.assoc, ← hn, ← Th.map_comp_assoc, ht]
      simp
  have hKan : (ρ ⋙ Th).IsRightDerivedFunctor α W := by
    rw [Functor.isRightDerivedFunctor_iff_isLeftKanExtension]
    refine ⟨⟨IsInitial.ofUniqueHom
      (fun G => StructuredArrow.homMk (hDesc G.right G.hom).choose
        (hDesc G.right G.hom).choose_spec.1) ?_⟩⟩
    intro G m
    ext1
    exact (hDesc G.right G.hom).choose_spec.2 m.right (StructuredArrow.w m)
  have hHas : T.HasRightDerivedFunctor W := Functor.HasRightDerivedFunctor.mk' (ρ ⋙ Th) α
  refine ⟨hHas, fun I _ => ?_⟩
  -- Step 4: compare the chosen derived functor with `ρ ⋙ Th`.
  let U := T.totalRightDerivedUnit Q W
  let φ := (T.totalRightDerived Q W).rightDerivedDesc U W (ρ ⋙ Th) α
  have hφ : IsIso φ :=
    (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc _ U W _ α).1 hKan
  have hfac : U.app I ≫ φ.app (Q.obj I) = α.app I :=
    Functor.rightDerived_fac_app _ U W _ α I
  have hηI := hUnit I
  have hα : IsIso (α.app I) := by
    change IsIso (e.inv.app I ≫ Th.map (adj.unit.app (q.obj I)) ≫
      Th.map (ρ.map (qQ.hom.app I)))
    infer_instance
  have hcomp : IsIso (U.app I ≫ φ.app (Q.obj I)) := by
    rw [hfac]
    exact hα
  exact IsIso.of_isIso_comp_right (U.app I) (φ.app (Q.obj I))

end HodgeAtoms
