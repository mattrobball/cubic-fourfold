module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.dualTensorTransport_eval

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false in
/-- Base change for the trace-duality morphism along a monoidal mate square:
if the evaluations are compatible with the coefficient comparison and the
traces are compatible with the mate, then the trace-duality morphisms agree
after pullback and the internal-dual comparisons. -/
theorem traceDualityMorphism_baseChange_of_mate
    {A B A' B' : Type*} [Category* A] [Category* B]
    [Category* A'] [Category* B']
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
    [BraidedCategory B] [BraidedCategory B']
    [MonoidalClosed B] [MonoidalClosed B']
    {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) [L.Monoidal]
    {L' : B' ⥤ A'} {R' : A' ⥤ B'} (adj' : L' ⊣ R') [L'.Monoidal]
    {G : B ⥤ B'} [G.Braided]
    {K : A ⥤ A'} [K.Monoidal]
    (φ : G ⋙ L' ⟶ L ⋙ K) [NatTrans.IsMonoidal φ]
    {X T E : A} {U : B} {T' E' : A'} {U' : B'}
    (ev : T ⊗ X ⟶ E) (ev' : T' ⊗ K.obj X ⟶ E')
    (coeff : K.obj T ⟶ T') (lineComp : K.obj E ⟶ E') (ηU : G.obj U ⟶ U')
    (τ : R.obj E ⟶ U) (τ' : R'.obj E' ⟶ U')
    (hEv : Functor.OplaxMonoidal.δ K T X ≫ (coeff ▷ K.obj X) ≫ ev' =
      K.map ev ≫ lineComp)
    (hτ : (mateEquiv adj adj' φ).app E ≫ R'.map lineComp ≫ τ' = G.map τ ≫ ηU) :
    letI := adj.rightAdjointLaxMonoidal
    letI := adj'.rightAdjointLaxMonoidal
    G.map (traceDualityMorphism adj ev τ) ≫
        ((G.ihomComparison (R.obj X)).app U ≫ (ihom (G.obj (R.obj X))).map ηU) =
      (mateEquiv adj adj' φ).app T ≫ R'.map coeff ≫ traceDualityMorphism adj' ev' τ' ≫
        (pre ((mateEquiv adj adj' φ).app X)).app U' := by
  letI := adj.rightAdjointLaxMonoidal
  letI := adj'.rightAdjointLaxMonoidal
  haveI : adj.IsMonoidal := inferInstance
  haveI : adj'.IsMonoidal := inferInstance
  haveI : NatTrans.IsMonoidal (mateEquiv adj adj' φ) := by
    change NatTrans.IsMonoidal ((mateEquiv adj adj').toFun φ)
    dsimp only [mateEquiv, Equiv.coe_fn_mk]
    infer_instance
  have hE1 : ∀ {P Q U U' : B'} (η : U ⟶ U') (y : Q ⟶ (ihom P).obj U),
      MonoidalClosed.uncurry (y ≫ (ihom P).map η) = MonoidalClosed.uncurry y ≫ η := by
    intro P Q U U' η y
    simp only [MonoidalClosed.uncurry, Adjunction.homEquiv_symm_apply, Functor.map_comp]
    rw [Category.assoc, Category.assoc]
    congr 1
    exact (ihom.ev P).naturality η
  have hE2 : ∀ {P Q Q' U : B'} (a : Q ⟶ Q') (b : Q' ⟶ (ihom P).obj U),
      MonoidalClosed.uncurry (a ≫ b) = (P ◁ a) ≫ MonoidalClosed.uncurry b := by
    intro P Q Q' U a b
    calc MonoidalClosed.uncurry (a ≫ b)
        = (P ◁ (a ≫ b)) ≫ (ihom.ev P).app U := rfl
      _ = (P ◁ a) ≫ (P ◁ b) ≫ (ihom.ev P).app U := by rw [whiskerLeft_comp, Category.assoc]
      _ = (P ◁ a) ≫ MonoidalClosed.uncurry b := rfl
  have hE3 : ∀ {P P' Q U : B'} (f : P' ⟶ P) (z : Q ⟶ (ihom P).obj U),
      MonoidalClosed.uncurry (z ≫ (MonoidalClosed.pre f).app U) =
        (f ▷ Q) ≫ MonoidalClosed.uncurry z := by
    intro P P' Q U f z
    apply ((ihom.adjunction P').homEquiv Q U).injective
    change MonoidalClosed.curry (MonoidalClosed.uncurry (z ≫ (MonoidalClosed.pre f).app U)) =
      MonoidalClosed.curry ((f ▷ Q) ≫ MonoidalClosed.uncurry z)
    simp only [MonoidalClosed.curry_uncurry]
    rw [← MonoidalClosed.curry_pre_app, MonoidalClosed.curry_uncurry]
  have hδ : MonoidalClosed.uncurry (traceDualityMorphism adj ev τ) =
      (β_ (R.obj X) (R.obj T)).hom ≫ Functor.LaxMonoidal.μ R T X ≫ R.map ev ≫ τ :=
    traceDualityMorphism_uncurry adj ev τ
  have hδ' : MonoidalClosed.uncurry (traceDualityMorphism adj' ev' τ') =
      (β_ (R'.obj (K.obj X)) (R'.obj T')).hom ≫ Functor.LaxMonoidal.μ R' T' (K.obj X) ≫
        R'.map ev' ≫ τ' :=
    traceDualityMorphism_uncurry adj' ev' τ'
  have hunc : (R.obj X ◁ traceDualityMorphism adj ev τ) ≫ (ihom.ev (R.obj X)).app U =
      (β_ (R.obj X) (R.obj T)).hom ≫ Functor.LaxMonoidal.μ R T X ≫ R.map ev ≫ τ := hδ
  have hL : MonoidalClosed.uncurry (G.map (traceDualityMorphism adj ev τ) ≫
        ((G.ihomComparison (R.obj X)).app U ≫ (ihom (G.obj (R.obj X))).map ηU)) =
      Functor.LaxMonoidal.μ G (R.obj X) (R.obj T) ≫
        G.map ((β_ (R.obj X) (R.obj T)).hom ≫ Functor.LaxMonoidal.μ R T X ≫ R.map ev ≫ τ) ≫
        ηU := by
    rw [(Category.assoc _ _ _).symm, hE1, hE2, CategoryTheory.Functor.uncurry_ihomComparison]
    simp only [Category.assoc]
    rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp_assoc, hunc]
  have hR : MonoidalClosed.uncurry ((mateEquiv adj adj' φ).app T ≫ R'.map coeff ≫
        traceDualityMorphism adj' ev' τ' ≫ (pre ((mateEquiv adj adj' φ).app X)).app U') =
      ((mateEquiv adj adj' φ).app X ▷ G.obj (R.obj T)) ≫
        (R'.obj (K.obj X) ◁ (mateEquiv adj adj' φ).app T) ≫
        (R'.obj (K.obj X) ◁ R'.map coeff) ≫
        (β_ (R'.obj (K.obj X)) (R'.obj T')).hom ≫ Functor.LaxMonoidal.μ R' T' (K.obj X) ≫
        R'.map ev' ≫ τ' := by
    have hassoc : (mateEquiv adj adj' φ).app T ≫ R'.map coeff ≫
          traceDualityMorphism adj' ev' τ' ≫ (pre ((mateEquiv adj adj' φ).app X)).app U' =
        ((mateEquiv adj adj' φ).app T ≫ R'.map coeff ≫ traceDualityMorphism adj' ev' τ') ≫
          (pre ((mateEquiv adj adj' φ).app X)).app U' := by
      rw [Category.assoc, Category.assoc]
    rw [hassoc, hE3, hE2, hE2, hδ']
    exact Eq.refl _
  have hμ : ∀ {Z : B'} (h : (K ⋙ R').obj (T ⊗ X) ⟶ Z),
      Functor.LaxMonoidal.μ (R ⋙ G) T X ≫ (mateEquiv adj adj' φ).app (T ⊗ X) ≫ h =
        ((mateEquiv adj adj' φ).app T ⊗ₘ (mateEquiv adj adj' φ).app X) ≫
          Functor.LaxMonoidal.μ (K ⋙ R') T X ≫ h := by
    intro Z h
    rw [← Category.assoc, NatTrans.IsMonoidal.tensor, Category.assoc]
  have hμRG : ∀ {Z : B'} (h : (R ⋙ G).obj (T ⊗ X) ⟶ Z),
      Functor.LaxMonoidal.μ G (R.obj T) (R.obj X) ≫ G.map (Functor.LaxMonoidal.μ R T X) ≫ h =
        Functor.LaxMonoidal.μ (R ⋙ G) T X ≫ h := by
    intro Z h
    have hm : Functor.LaxMonoidal.μ (R ⋙ G) T X =
        Functor.LaxMonoidal.μ G (R.obj T) (R.obj X) ≫ G.map (Functor.LaxMonoidal.μ R T X) := by
      simp
    rw [← Category.assoc, ← hm]
  have hμKR : ∀ {Z : B'} (h : R'.obj (K.obj (T ⊗ X)) ⟶ Z),
      Functor.LaxMonoidal.μ (K ⋙ R') T X ≫ h =
        Functor.LaxMonoidal.μ R' (K.obj T) (K.obj X) ≫ R'.map (Functor.LaxMonoidal.μ K T X) ≫
          h := by
    intro Z h
    have hm : Functor.LaxMonoidal.μ (K ⋙ R') T X =
        Functor.LaxMonoidal.μ R' (K.obj T) (K.obj X) ≫ R'.map (Functor.LaxMonoidal.μ K T X) := by
      simp
    rw [hm, Category.assoc]
  have hβG : ∀ {Z : B'} (h : G.obj (R.obj T ⊗ R.obj X) ⟶ Z),
      Functor.LaxMonoidal.μ G (R.obj X) (R.obj T) ≫ G.map (β_ (R.obj X) (R.obj T)).hom ≫ h =
        (β_ (G.obj (R.obj X)) (G.obj (R.obj T))).hom ≫
          Functor.LaxMonoidal.μ G (R.obj T) (R.obj X) ≫ h := by
    intro Z h
    rw [← Category.assoc, Functor.LaxBraided.braided, Category.assoc]
  have hδμ : ∀ {Y Z : A}, Functor.LaxMonoidal.μ K Y Z ≫ Functor.OplaxMonoidal.δ K Y Z = 𝟙 _ := by
    intro Y Z
    simp
  have hnta : ∀ {Z : B'} (h : R'.obj (K.obj E) ⟶ Z),
      G.map (R.map ev) ≫ (mateEquiv adj adj' φ).app E ≫ h =
        (mateEquiv adj adj' φ).app (T ⊗ X) ≫ R'.map (K.map ev) ≫ h := by
    intro Z h
    have hnat := (mateEquiv adj adj' φ).naturality ev
    simp only [Functor.comp_map] at hnat
    rw [← Category.assoc, hnat, Category.assoc]
  have hh : R'.map (Functor.OplaxMonoidal.δ K T X) ≫ R'.map (coeff ▷ K.obj X) ≫
        R'.map ev' ≫ τ' =
      R'.map (K.map ev) ≫ R'.map lineComp ≫ τ' := by
    simp only [← Functor.map_comp_assoc, hEv]
  have htensora : ∀ {X₁ Y₁ X₂ Y₂ X₁' Y₂' : B'} {Z : B'} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂)
      (f' : Y₁ ⟶ X₁') (g' : Y₂ ⟶ Y₂') (h : X₁' ⊗ Y₂' ⟶ Z),
      (f ⊗ₘ g) ≫ (f' ⊗ₘ g') ≫ h = ((f ≫ f') ⊗ₘ (g ≫ g')) ≫ h := by
    intro X₁ Y₁ X₂ Y₂ X₁' Y₂' Z f g f' g' h
    rw [← Category.assoc, tensorHom_comp_tensorHom]
  have hwhisk : ∀ {W U V W' Z : B'} (f : U ⟶ V) (g : V ⟶ W') (h : W ⊗ W' ⟶ Z),
      (W ◁ f) ≫ (W ◁ g) ≫ h = (W ◁ (f ≫ g)) ≫ h := by
    intro W U V W' Z f g h
    rw [← Category.assoc, ← whiskerLeft_comp]
  have hexch : ∀ {W X Y Z : B'} (f : W ⟶ X) (g : Y ⟶ Z) {Z' : B'} (h : X ⊗ Z ⟶ Z'),
      (W ◁ g) ≫ (f ▷ Z) ≫ h = (f ▷ Y) ≫ (X ◁ g) ≫ h := by
    intro W X Y Z f g Z' h
    rw [← Category.assoc, whisker_exchange, Category.assoc]
  have hsplit : ∀ {X Y X' Y' : B'} {Z : B'} (f : X ⟶ Y) (g : X' ⟶ Y') (h : Y ⊗ Y' ⟶ Z),
      (f ⊗ₘ g) ≫ h = (f ⊗ₘ 𝟙 X') ≫ (𝟙 Y ⊗ₘ g) ≫ h := by
    intro X Y X' Y' Z f g h
    rw [← Category.assoc, tensorHom_comp_tensorHom]
    simp
  apply ((ihom.adjunction (G.obj (R.obj X))).homEquiv (G.obj (R.obj T)) U').symm.injective
  change MonoidalClosed.uncurry (G.map (traceDualityMorphism adj ev τ) ≫
      (G.ihomComparison (R.obj X)).app U ≫ (ihom (G.obj (R.obj X))).map ηU) =
    MonoidalClosed.uncurry ((mateEquiv adj adj' φ).app T ≫ R'.map coeff ≫
      traceDualityMorphism adj' ev' τ' ≫ (pre ((mateEquiv adj adj' φ).app X)).app U')
  rw [hL, hR]
  calc Functor.LaxMonoidal.μ G (R.obj X) (R.obj T) ≫
        G.map ((β_ (R.obj X) (R.obj T)).hom ≫ Functor.LaxMonoidal.μ R T X ≫ R.map ev ≫ τ) ≫ ηU
      = Functor.LaxMonoidal.μ G (R.obj X) (R.obj T) ≫ G.map (β_ (R.obj X) (R.obj T)).hom ≫
          G.map (Functor.LaxMonoidal.μ R T X) ≫ (mateEquiv adj adj' φ).app (T ⊗ X) ≫
          R'.map (K.map ev) ≫ R'.map lineComp ≫ τ' := by
        simp only [Functor.map_comp, Category.assoc, ← hτ, hnta]
    _ = Functor.LaxMonoidal.μ G (R.obj X) (R.obj T) ≫ G.map (β_ (R.obj X) (R.obj T)).hom ≫
          G.map (Functor.LaxMonoidal.μ R T X) ≫ (mateEquiv adj adj' φ).app (T ⊗ X) ≫
          R'.map (Functor.OplaxMonoidal.δ K T X) ≫ R'.map (coeff ▷ K.obj X) ≫ R'.map ev' ≫
          τ' := by
        rw [← hh]
    _ = (β_ (G.obj (R.obj X)) (G.obj (R.obj T))).hom ≫
          Functor.LaxMonoidal.μ G (R.obj T) (R.obj X) ≫ G.map (Functor.LaxMonoidal.μ R T X) ≫
          (mateEquiv adj adj' φ).app (T ⊗ X) ≫ R'.map (Functor.OplaxMonoidal.δ K T X) ≫
          R'.map (coeff ▷ K.obj X) ≫ R'.map ev' ≫ τ' := by
        rw [hβG]
    _ = (β_ (G.obj (R.obj X)) (G.obj (R.obj T))).hom ≫
          ((mateEquiv adj adj' φ).app T ⊗ₘ (mateEquiv adj adj' φ).app X) ≫
          Functor.LaxMonoidal.μ R' (K.obj T) (K.obj X) ≫
          R'.map (Functor.LaxMonoidal.μ K T X) ≫ R'.map (Functor.OplaxMonoidal.δ K T X) ≫
          R'.map (coeff ▷ K.obj X) ≫ R'.map ev' ≫ τ' := by
        rw [hμRG, hμ, hμKR]
    _ = (β_ (G.obj (R.obj X)) (G.obj (R.obj T))).hom ≫
          ((mateEquiv adj adj' φ).app T ⊗ₘ (mateEquiv adj adj' φ).app X) ≫
          Functor.LaxMonoidal.μ R' (K.obj T) (K.obj X) ≫ R'.map (coeff ▷ K.obj X) ≫
          R'.map ev' ≫ τ' := by
        rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, hδμ, Category.id_comp]
    _ = (β_ (G.obj (R.obj X)) (G.obj (R.obj T))).hom ≫
          (((mateEquiv adj adj' φ).app T ≫ R'.map coeff) ⊗ₘ (mateEquiv adj adj' φ).app X) ≫
          Functor.LaxMonoidal.μ R' T' (K.obj X) ≫ R'.map ev' ≫ τ' := by
        rw [← Functor.LaxMonoidal.μ_natural_left_assoc, ← tensorHom_id, htensora]
        simp
    _ = ((mateEquiv adj adj' φ).app X ▷ G.obj (R.obj T)) ≫
          (R'.obj (K.obj X) ◁ (mateEquiv adj adj' φ).app T) ≫
          (R'.obj (K.obj X) ◁ R'.map coeff) ≫
          (β_ (R'.obj (K.obj X)) (R'.obj T')).hom ≫ Functor.LaxMonoidal.μ R' T' (K.obj X) ≫
          R'.map ev' ≫ τ' := by
        symm
        rw [hwhisk, BraidedCategory.braiding_naturality_right_assoc]
        have hβL : ((mateEquiv adj adj' φ).app X ▷ G.obj (R.obj T)) ≫
              (β_ (R'.obj (K.obj X)) (G.obj (R.obj T))).hom ≫
              (((mateEquiv adj adj' φ).app T ≫ R'.map coeff) ▷ R'.obj (K.obj X) ≫
                Functor.LaxMonoidal.μ R' T' (K.obj X) ≫ R'.map ev' ≫ τ') =
            (β_ (G.obj (R.obj X)) (G.obj (R.obj T))).hom ≫
              (G.obj (R.obj T) ◁ (mateEquiv adj adj' φ).app X) ≫
              (((mateEquiv adj adj' φ).app T ≫ R'.map coeff) ▷ R'.obj (K.obj X) ≫
                Functor.LaxMonoidal.μ R' T' (K.obj X) ≫ R'.map ev' ≫ τ') :=
          BraidedCategory.braiding_naturality_left_assoc _ _ _
        rw [hβL, tensorHom_def]
        simp only [← Functor.comp_obj]
        rw [hexch ((mateEquiv adj adj' φ).app T ≫ R'.map coeff) ((mateEquiv adj adj' φ).app X)
          (Functor.LaxMonoidal.μ R' T' (K.obj X) ≫ R'.map ev' ≫ τ')]
        simp only [Category.assoc]

set_option linter.style.haveILetI false in
/-- The dual-tensor transport is compatible with evaluation: transporting the
dual tensor and then evaluating equals evaluating and transporting the line. -/
theorem dualTensorTransport_ev_compat
    {A A' : Type*} [Category* A] [Category* A']
    [MonoidalCategory A] [MonoidalCategory A'] [BraidedCategory A] [BraidedCategory A']
    [MonoidalClosed A] [MonoidalClosed A']
    {K : A ⥤ A'} [K.Braided]
    {X H : A} {H' : A'} (lineComp : K.obj H ⟶ H') :
    Functor.OplaxMonoidal.δ K ((ihom X).obj (𝟙_ A) ⊗ H) X ≫
        (dualTensorTransport K (Iso.refl _) lineComp ▷ K.obj X) ≫
        (β_ ((ihom (K.obj X)).obj (𝟙_ A') ⊗ H') (K.obj X)).hom ≫
        (α_ (K.obj X) ((ihom (K.obj X)).obj (𝟙_ A')) H').inv ≫
        ((ihom.ev (K.obj X)).app (𝟙_ A') ▷ H') ≫ (λ_ H').hom =
      K.map ((β_ ((ihom X).obj (𝟙_ A) ⊗ H) X).hom ≫
        (α_ X ((ihom X).obj (𝟙_ A)) H).inv ≫ ((ihom.ev X).app (𝟙_ A) ▷ H) ≫ (λ_ H).hom) ≫
        lineComp := by
  have h := dualTensorTransport_eval (a := Iso.refl (K.obj X)) (l := lineComp)
  rw [Iso.refl_hom] at h
  rw [tensorHom_id] at h
  rw [← h, ← Category.assoc, Functor.Monoidal.δ_μ, Category.id_comp]

end HodgeAtoms
