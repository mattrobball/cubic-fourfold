module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport.api

/-!
# Base change of a transposed trace pairing

All categories here are abstract monoidal categories. `adj : L ⊣ R` and `adj' : L' ⊣ R'` play
the role of pullback and direct image along a morphism and its base change, `K` and `G` of the
pullbacks along the two base-change maps, and `b : R ⋙ G ⟶ K ⋙ R'` of the base-change map.
-/

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HodgeAtoms

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
  {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) {L' : B' ⥤ A'} {R' : A' ⥤ B'} (adj' : L' ⊣ R')
  [L.OplaxMonoidal] [L'.OplaxMonoidal] {K : A ⥤ A'} {G : B ⥤ B'} [K.Monoidal]

/-- The base-change map attached to a monoidal comparison of the two composite pullbacks is
compatible with the lax monoidal structures of the direct images. -/
theorem baseChange_lax_tensor [G.Monoidal] (s : G ⋙ L' ⟶ L ⋙ K) (b : R ⋙ G ⟶ K ⋙ R')
    (hb : ∀ X : A, L'.map (b.app X) ≫ adj'.counit.app (K.obj X) =
      s.app (R.obj X) ≫ K.map (adj.counit.app X))
    (hs : ∀ U V : B, L'.map (μ G U V) ≫ s.app (U ⊗ V) ≫ K.map (δ L U V) =
      δ L' (G.obj U) (G.obj V) ≫ (s.app U ⊗ₘ s.app V) ≫ μ K (L.obj U) (L.obj V))
    (X Y : A) :
    letI := adj.rightAdjointLaxMonoidal
    letI := adj'.rightAdjointLaxMonoidal
    μ G (R.obj X) (R.obj Y) ≫ G.map (μ R X Y) ≫ b.app (X ⊗ Y) =
      (b.app X ⊗ₘ b.app Y) ≫ μ R' (K.obj X) (K.obj Y) ≫ R'.map (μ K X Y) := by
  letI := adj.rightAdjointLaxMonoidal
  letI := adj'.rightAdjointLaxMonoidal
  have h1 : ∀ X Y : A, L.map (μ R X Y) ≫ adj.counit.app (X ⊗ Y) =
      δ L (R.obj X) (R.obj Y) ≫ (adj.counit.app X ⊗ₘ adj.counit.app Y) := fun X Y =>
    adj.map_μ_comp_counit_app_tensor X Y
  have h2 : ∀ X Y : A', L'.map (μ R' X Y) ≫ adj'.counit.app (X ⊗ Y) =
      δ L' (R'.obj X) (R'.obj Y) ≫ (adj'.counit.app X ⊗ₘ adj'.counit.app Y) := fun X Y =>
    adj'.map_μ_comp_counit_app_tensor X Y
  apply (adj'.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
  have hnat : L'.map (G.map (μ R X Y)) ≫ s.app (R.obj (X ⊗ Y)) =
      s.app (R.obj X ⊗ R.obj Y) ≫ K.map (L.map (μ R X Y)) := s.naturality (μ R X Y)
  calc
    _ = L'.map (μ G (R.obj X) (R.obj Y)) ≫ L'.map (G.map (μ R X Y)) ≫
          s.app (R.obj (X ⊗ Y)) ≫ K.map (adj.counit.app (X ⊗ Y)) := by
        rw [← hb]; simp only [Functor.map_comp, Category.assoc]
    _ = L'.map (μ G (R.obj X) (R.obj Y)) ≫ s.app (R.obj X ⊗ R.obj Y) ≫
          K.map (δ L (R.obj X) (R.obj Y)) ≫ K.map (adj.counit.app X ⊗ₘ adj.counit.app Y) := by
        rw [reassoc_of% hnat, ← K.map_comp, ← K.map_comp, h1]
    _ = δ L' (G.obj (R.obj X)) (G.obj (R.obj Y)) ≫ (s.app (R.obj X) ⊗ₘ s.app (R.obj Y)) ≫
          μ K _ _ ≫ K.map (adj.counit.app X ⊗ₘ adj.counit.app Y) := by
        have := hs (R.obj X) (R.obj Y)
        rw [reassoc_of% this]
    _ = δ L' (G.obj (R.obj X)) (G.obj (R.obj Y)) ≫
          ((s.app (R.obj X) ≫ K.map (adj.counit.app X)) ⊗ₘ
            (s.app (R.obj Y) ≫ K.map (adj.counit.app Y))) ≫ μ K X Y := by
        rw [← μ_natural, ← tensorHom_comp_tensorHom_assoc]
        rfl
    _ = δ L' (G.obj (R.obj X)) (G.obj (R.obj Y)) ≫
          ((L'.map (b.app X) ≫ adj'.counit.app (K.obj X)) ⊗ₘ
            (L'.map (b.app Y) ≫ adj'.counit.app (K.obj Y))) ≫ μ K X Y := by
        rw [hb, hb]
    _ = L'.map (b.app X ⊗ₘ b.app Y) ≫ L'.map (μ R' (K.obj X) (K.obj Y)) ≫
          adj'.counit.app (K.obj X ⊗ K.obj Y) ≫ μ K X Y := by
        rw [reassoc_of% (h2 (K.obj X) (K.obj Y)), ← tensorHom_comp_tensorHom_assoc]
        exact δ_natural_assoc (F := L') (b.app X) (b.app Y) _
    _ = _ := by
        simp only [Functor.map_comp, Category.assoc]
        congr 2
        exact (adj'.counit.naturality (μ K X Y)).symm

variable [BraidedCategory B] [BraidedCategory B'] [MonoidalClosed B] [MonoidalClosed B']
  [G.Braided]

/-- Trace duality commutes with base change: if the base-change map is compatible with the lax
monoidal structures, and the pairings and traces correspond under base change, then the transposed
trace pairings correspond. -/
theorem traceDualityMorphism_baseChange (b : R ⋙ G ⟶ K ⋙ R')
    (hb : letI := adj.rightAdjointLaxMonoidal
      letI := adj'.rightAdjointLaxMonoidal
      ∀ X Y : A, μ G (R.obj X) (R.obj Y) ≫ G.map (μ R X Y) ≫ b.app (X ⊗ Y) =
        (b.app X ⊗ₘ b.app Y) ≫ μ R' (K.obj X) (K.obj Y) ≫ R'.map (μ K X Y))
    {X T E : A} {U : B} (ev : T ⊗ X ⟶ E) (tr : R.obj E ⟶ U)
    {X' T' E' : A'} {U' : B'} (ev' : T' ⊗ X' ⟶ E') (tr' : R'.obj E' ⟶ U')
    (t : K.obj T ⟶ T') (x : K.obj X ⟶ X') (e : K.obj E ⟶ E') (u : G.obj U ⟶ U')
    (hev : μ K T X ≫ K.map ev ≫ e = (t ⊗ₘ x) ≫ ev')
    (htr : G.map tr ≫ u = b.app E ≫ R'.map e ≫ tr')
    (p : G.obj (R.obj X) ≅ R'.obj X') (hp : p.hom = b.app X ≫ R'.map x) :
    G.map (traceDualityMorphism adj ev tr) ≫ dualityTargetTransport G p u =
      (b.app T ≫ R'.map t) ≫ traceDualityMorphism adj' ev' tr' := by
  letI := adj.rightAdjointLaxMonoidal
  letI := adj'.rightAdjointLaxMonoidal
  have hδ : uncurry (traceDualityMorphism adj ev tr) =
      (β_ (R.obj X) (R.obj T)).hom ≫ μ R T X ≫ R.map ev ≫ tr :=
    traceDualityMorphism_uncurry adj ev tr
  have hδ' : uncurry (traceDualityMorphism adj' ev' tr') =
      (β_ (R'.obj X') (R'.obj T')).hom ≫ μ R' T' X' ≫ R'.map ev' ≫ tr' :=
    traceDualityMorphism_uncurry adj' ev' tr'
  apply uncurry_injective
  rw [← cancel_epi (p.hom ▷ G.obj (R.obj T))]
  -- left side
  have hL : p.hom ▷ G.obj (R.obj T) ≫ uncurry (G.map (traceDualityMorphism adj ev tr) ≫
        dualityTargetTransport G p u) =
      (β_ _ _).hom ≫ (b.app T ⊗ₘ b.app X) ≫ μ R' (K.obj T) (K.obj X) ≫
        R'.map (μ K T X ≫ K.map ev ≫ e) ≫ tr' := by
    have hbn : G.map (R.map ev) ≫ b.app E = b.app (T ⊗ X) ≫ R'.map (K.map ev) :=
      b.naturality ev
    have hbr : μ G (R.obj X) (R.obj T) ≫ G.map (β_ (R.obj X) (R.obj T)).hom =
        (β_ (G.obj (R.obj X)) (G.obj (R.obj T))).hom ≫ μ G (R.obj T) (R.obj X) :=
      Functor.LaxBraided.braided (F := G) (R.obj X) (R.obj T)
    calc
      _ = G.obj (R.obj X) ◁ G.map (traceDualityMorphism adj ev tr) ≫
            μ G (R.obj X) ((ihom (R.obj X)).obj U) ≫
              G.map ((ihom.ev (R.obj X)).app U) ≫ u := by
          rw [uncurry_natural_left, ← whisker_exchange_assoc, uncurry_dualityTargetTransport]
      _ = μ G (R.obj X) (R.obj T) ≫ G.map (uncurry (traceDualityMorphism adj ev tr)) ≫ u := by
          rw [uncurry_eq, G.map_comp, Category.assoc, ← μ_natural_right_assoc]
      _ = μ G (R.obj X) (R.obj T) ≫ G.map (β_ (R.obj X) (R.obj T)).hom ≫ G.map (μ R T X) ≫
            G.map (R.map ev) ≫ G.map tr ≫ u := by
          rw [hδ]; simp only [Functor.map_comp, Category.assoc]
      _ = (β_ _ _).hom ≫ μ G (R.obj T) (R.obj X) ≫ G.map (μ R T X) ≫
            b.app (T ⊗ X) ≫ R'.map (K.map ev) ≫ R'.map e ≫ tr' := by
          rw [htr, reassoc_of% hbn, reassoc_of% hbr]
      _ = _ := by
          have := hb T X
          rw [reassoc_of% this]
          simp only [Functor.map_comp, Category.assoc]
          rfl
  rw [hL, hev, uncurry_natural_left, hδ', hp]
  simp only [Functor.map_comp, Category.assoc]
  have hμ : μ R' (K.obj T) (K.obj X) ≫ R'.map (t ⊗ₘ x) =
      (R'.map t ⊗ₘ R'.map x) ≫ μ R' T' X' := (μ_natural (F := R') t x).symm
  have hβ : (b.app X ≫ R'.map x) ▷ G.obj (R.obj T) ≫ R'.obj X' ◁ (b.app T ≫ R'.map t) ≫
      (β_ (R'.obj X') (R'.obj T')).hom = (β_ (G.obj (R.obj X)) (G.obj (R.obj T))).hom ≫
        (b.app T ⊗ₘ b.app X) ≫ (R'.map t ⊗ₘ R'.map x) := by
    rw [tensorHom_comp_tensorHom, ← tensorHom_def_assoc]
    exact BraidedCategory.braiding_naturality (b.app X ≫ R'.map x) (b.app T ≫ R'.map t)
  rw [reassoc_of% hμ, reassoc_of% hβ]
  rfl

end HodgeAtoms
