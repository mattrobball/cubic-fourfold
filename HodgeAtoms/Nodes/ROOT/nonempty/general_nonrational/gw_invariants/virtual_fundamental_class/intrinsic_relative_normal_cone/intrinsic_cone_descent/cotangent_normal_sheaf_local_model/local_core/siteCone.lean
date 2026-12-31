module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.pullCone
public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open CochainComplex CochainComplex.mappingCone
namespace HodgeAtoms.Stack.CotangentLocal

/-- Comparing two cone descriptions over different abelian categories.
The lower degree comparison may be verified on lifted generators. -/
theorem conormalCone_siteChange {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    {F : A ⥤ B} {R : B ⥤ A} [F.Additive] [R.Additive] (adj : F ⊣ R)
    {D E : Type*} [Category* D] [Category* E]
    (Q : CochainComplex A ℤ ⥤ D) (Q' : CochainComplex B ℤ ⥤ E) (L : D ⥤ E)
    (τ : Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q')
    {X Y G K : CochainComplex A ℤ} {X' Y' G' K' : CochainComplex B ℤ}
    (p : X ⟶ G) (u : X ⟶ Y) (p' : X' ⟶ G') (u' : X' ⟶ Y') :
    let P := F.mapHomologicalComplex (ComplexShape.up ℤ)
    ∀ (x : P.obj X ⟶ X') (g : P.obj G ⟶ G') (y : P.obj Y ⟶ Y'),
    P.map p ≫ g = x ≫ p' → P.map u ≫ y = x ≫ u' →
    let φ := biprod.lift p u
    let ψ := biprod.lift p' u'
    let H := mappingCone φ
    let H' := mappingCone ψ
    let π := H.πTruncGE (-1)
    let π' := H'.πTruncGE (-1)
    let Yι := (biprod.inr : Y ⟶ G ⊞ Y) ≫ inr φ ≫ π
    let Yι' := (biprod.inr : Y' ⟶ G' ⊞ Y') ≫ inr ψ ≫ π'
    let Gι := (biprod.inl : G ⟶ G ⊞ Y) ≫ inr φ ≫ π
    let Gι' := (biprod.inl : G' ⟶ G' ⊞ Y') ≫ inr ψ ≫ π'
    ∀ (k : P.obj K ⟶ K') (j : K ⟶ H.truncGE (-1)) (j' : K' ⟶ H'.truncGE (-1))
      (c : Q.obj Y ⟶ Q.obj K) (c' : Q'.obj Y' ⟶ Q'.obj K'),
    IsIso (Q'.map j') →
    c ≫ Q.map j = Q.map Yι →
    c' ≫ Q'.map j' = Q'.map Yι' →
    (∀ r : P.obj (H.truncGE (-1)) ⟶ H'.truncGE (-1),
      P.map Gι ≫ r = g ≫ Gι' →
      F.map ((inl φ).v 0 (-1) rfl ≫ π.f (-1)) ≫ r.f (-1) =
        x.f 0 ≫ (inl ψ).v 0 (-1) rfl ≫ π'.f (-1) →
      P.map j ≫ r = k ≫ j') →
    L.map c ≫ τ.app K ≫ Q'.map k = τ.app Y ≫ Q'.map y ≫ c' := by
  intro P x g y hp hu φ ψ H H' π π' Yι Yι' Gι Gι' k j j' c c' hi hc hc' hj
  let t : P.obj (G ⊞ Y) ⟶ G' ⊞ Y' :=
    biprod.lift (P.map biprod.fst ≫ g) (P.map biprod.snd ≫ y)
  have hs : P.map φ ≫ t = x ≫ ψ := by
    apply biprod.hom_ext <;> simp [φ, ψ, t, ← P.map_comp_assoc, hp, hu]
  obtain ⟨r, hr, h₁⟩ := conormalCone_pullback adj φ ψ x t hs
  have hy : P.map Yι ≫ r = y ≫ Yι' := by
    dsimp only [Yι, Yι']
    rw [P.map_comp, Category.assoc, hr]
    have h : P.map (biprod.inr : Y ⟶ G ⊞ Y) ≫ t = y ≫ biprod.inr := by
      apply biprod.hom_ext <;> simp [t, ← P.map_comp_assoc]
    rw [reassoc_of% h]
  have hg : P.map Gι ≫ r = g ≫ Gι' := by
    dsimp only [Gι, Gι']
    rw [P.map_comp, Category.assoc, hr]
    have h : P.map (biprod.inl : G ⟶ G ⊞ Y) ≫ t = g ≫ biprod.inl := by
      apply biprod.hom_ext <;> simp [t, ← P.map_comp_assoc]
    rw [reassoc_of% h]
  have hn (U V : CochainComplex A ℤ) (f : U ⟶ V) :
      L.map (Q.map f) ≫ τ.app V = τ.app U ≫ Q'.map (P.map f) := τ.naturality f
  apply (cancel_mono (Q'.map j')).mp
  rw [Category.assoc, Category.assoc, ← Q'.map_comp, ← hj r hg h₁, Q'.map_comp,
    ← reassoc_of% (hn _ _ j), ← Category.assoc (L.map _), ← L.map_comp, hc,
    reassoc_of% (hn _ _ Yι), ← Q'.map_comp, hy, Q'.map_comp,
    Category.assoc, Category.assoc, hc']

end HodgeAtoms.Stack.CotangentLocal
