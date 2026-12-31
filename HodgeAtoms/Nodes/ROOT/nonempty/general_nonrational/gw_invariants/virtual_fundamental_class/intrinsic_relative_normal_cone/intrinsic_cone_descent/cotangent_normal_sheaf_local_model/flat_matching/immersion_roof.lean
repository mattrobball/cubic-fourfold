module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.signed_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.signed_retraction
public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex.mappingCone
open DerivedCategory (Q homologyFunctorFactors singleFunctorCompHomologyFunctorIso)
namespace HodgeAtoms.Stack
universe w

/-- Transport a projection to a single term along a common resolution,
keeping the normalization on the bottom homology. -/
theorem signedRoof_transport {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory.{w} E]
    {M : E} {W T L : CochainComplex E ℤ} (q : W ⟶ L) (t : W ⟶ T)
    [QuasiIso q] [QuasiIso t]
    (k : M ⟶ L.homology (-1)) (e : L.homology (-1) ≅ T.homology (-1))
    (he : homologyMap q (-1) ≫ e.hom = homologyMap t (-1))
    (b : Q.obj L ⟶ (DerivedCategory.singleFunctor E (-1)).obj M)
    (hk : k ≫ (homologyFunctorFactors E (-1)).inv.app L ≫
      (DerivedCategory.homologyFunctor E (-1)).map b ≫
      (singleFunctorCompHomologyFunctorIso E (-1)).hom.app M = 𝟙 M) :
    ∃ b' : Q.obj T ⟶ (DerivedCategory.singleFunctor E (-1)).obj M,
      Q.map t ≫ b' = Q.map q ≫ b ∧
      (k ≫ e.hom) ≫ (homologyFunctorFactors E (-1)).inv.app T ≫
        (DerivedCategory.homologyFunctor E (-1)).map b' ≫
        (singleFunctorCompHomologyFunctorIso E (-1)).hom.app M = 𝟙 M := by
  have := (DerivedCategory.isIso_Q_map_iff_quasiIso _ t).mpr inferInstance
  let b' := inv (Q.map t) ≫ Q.map q ≫ b
  have hb : Q.map t ≫ b' = Q.map q ≫ b := by simp [b']
  refine ⟨b', hb, ?_⟩
  let F := homologyFunctorFactors E (-1)
  let H := DerivedCategory.homologyFunctor E (-1)
  have hn {A B : CochainComplex E ℤ} (f : A ⟶ B) :
      homologyMap f (-1) ≫ F.inv.app B = F.inv.app A ≫ H.map (Q.map f) :=
    F.inv.naturality f
  have h : e.hom ≫ F.inv.app T ≫ H.map b' = F.inv.app L ≫ H.map b := by
    apply (cancel_epi (homologyMap q (-1))).mp
    rw [← Category.assoc, he, ← Category.assoc, hn, ← Category.assoc (homologyMap q _),
      hn, Category.assoc, Category.assoc, ← H.map_comp, ← H.map_comp, hb]
  rw [Category.assoc, reassoc_of% h]
  exact hk

/-- The derived comparison with the double respects the immersion
arrow of a tower whenever its shifted generators have the normalized classes. -/
theorem conormalRoof_immersion {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory.{w} E]
    {M G : E} (d : M ⟶ G) {X Y W L B : CochainComplex E ℤ}
    (u : X ⟶ Y) (p : X ⟶ (single E (ComplexShape.up ℤ) 0).obj G) :
    let G₀ := (single E (ComplexShape.up ℤ) 0).obj G
    let S := (single E (ComplexShape.up ℤ) (-1)).obj M
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    let φ := biprod.lift p u
    let H := CochainComplex.mappingCone φ
    let T := CochainComplex.mappingCone u
    let r := inr φ
    let πH := H.πTruncGE (-1)
    let _πT := T.πTruncGE (-1)
    ∀ (j : double d h ⟶ H.truncGE (-1)) (π : double d h ⟶ S)
      (k : M ⟶ L.homology (-1)) (e : L.homology (-1) ≅ T.homology (-1)),
      (doubleXIso₁ d h (by decide)).inv ≫ j.f 0 =
        (singleObjXSelf (ComplexShape.up ℤ) 0 G).inv ≫
          (biprod.inl : G₀ ⟶ G₀ ⊞ Y).f 0 ≫ r.f 0 ≫ πH.f 0 →
      π.f (-1) = (doubleXIso₀ d h).hom ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv →
      (∀ b : (H.truncGE (-1)).X (-1) ⟶ T.opcycles (-1),
        (inl φ).v 0 (-1) rfl ≫ πH.f (-1) ≫ b =
          (inl u).v 0 (-1) rfl ≫ T.pOpcycles (-1) →
        (doubleXIso₀ d h).inv ≫ j.f (-1) ≫ b = (k ≫ e.hom) ≫ T.homologyι (-1)) →
      ∀ (q : W ⟶ L) (t : W ⟶ T) (l : B ⟶ W) (m : B ⟶ Y)
        (b : Q.obj L ⟶ (DerivedCategory.singleFunctor E (-1)).obj M)
        (c : Q.obj Y ⟶ Q.obj (double d h)),
        QuasiIso q → QuasiIso t →
        homologyMap q (-1) ≫ e.hom = homologyMap t (-1) →
        l ≫ t = m ≫ inr u →
        k ≫ (homologyFunctorFactors E (-1)).inv.app L ≫
          (DerivedCategory.homologyFunctor E (-1)).map b ≫
          (singleFunctorCompHomologyFunctorIso E (-1)).hom.app M = 𝟙 M →
        c ≫ Q.map j = Q.map (biprod.inr ≫ r) ≫ Q.map πH →
        Q.map m ≫ c ≫ Q.map π = Q.map (l ≫ q) ≫ b := by
  intro G₀ S h φ H T r πH πT j π k e hj hπ hk q t l m b c hq ht he hl hb hc
  obtain ⟨a, g, ha, hjg, hg⟩ := exists_signedConeFactor d u p j π (k ≫ e.hom) hj hπ hk
  obtain ⟨b', hb', hv⟩ := signedRoof_transport q t k e he b hb
  obtain ⟨v, hπv, hgv⟩ := exists_signedFactorRetraction b' (k ≫ e.hom) g hg hv
  have eq : Q.map π = Q.map j ≫ Q.map a ≫ v := by
    rw [← Category.assoc (Q.map j), ← Q.map_comp j a, hjg, Q.map_comp, Category.assoc, hgv, Category.comp_id]
  have h₁ : Q.map (biprod.inr ≫ r) ≫ Q.map πH ≫ Q.map a = Q.map (inr u) ≫ Q.map πT := by
    rw [← Q.map_comp πH a, ← Q.map_comp, ha, Q.map_comp]
  have h₂ := congrArg (fun x => Q.map x) hl
  simp only [Functor.map_comp] at h₂
  have h₃ : c ≫ Q.map π = Q.map (inr u) ≫ b' := by
    rw [eq, ← Category.assoc, hc, Category.assoc, ← Category.assoc (Q.map πH),
      ← Category.assoc, h₁, Category.assoc, hπv]
  rw [h₃, ← Category.assoc, ← h₂, Category.assoc, hb', Q.map_comp, Category.assoc]
end HodgeAtoms.Stack
