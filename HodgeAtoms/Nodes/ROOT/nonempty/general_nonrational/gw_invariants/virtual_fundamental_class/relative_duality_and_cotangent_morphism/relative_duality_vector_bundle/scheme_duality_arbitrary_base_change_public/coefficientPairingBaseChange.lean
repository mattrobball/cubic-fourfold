module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.traceDualityMorphism_baseChange

/-!
# Base change of the coefficient pairing

All categories here are abstract monoidal categories. The pairing is the one used for a vector
bundle `V`, its dual `D` and a line `ω`: a map `s` into `D ⊗ ω` and a pairing `q` of `V` and `D`.
-/

public noncomputable section

open CategoryTheory MonoidalCategory MonoidalClosed
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace HodgeAtoms

section Pairing

variable {A A' : Type*} [Category* A] [Category* A'] [MonoidalCategory A] [MonoidalCategory A']
  [BraidedCategory A] [BraidedCategory A']

/-- A braided monoidal functor carries the pairing built from `s : T ⟶ D ⊗ ω` and
`q : V ⊗ D ⟶ 𝟙_ A` to the pairing built from the corresponding maps. -/
theorem coefficientPairing_baseChange (K : A ⥤ A') [K.Braided]
    {T D ω V : A} {T' D' ω' V' : A'} (s : T ⟶ D ⊗ ω) (q : V ⊗ D ⟶ 𝟙_ A)
    (s' : T' ⟶ D' ⊗ ω') (q' : V' ⊗ D' ⟶ 𝟙_ A')
    (t : K.obj T ⟶ T') (d : K.obj D ⟶ D') (e : K.obj ω ⟶ ω') (x : K.obj V ⟶ V')
    (hs : K.map s ≫ δ K D ω ≫ (d ⊗ₘ e) = t ≫ s')
    (hq : δ K V D ≫ (x ⊗ₘ d) ≫ q' = K.map q ≫ η K) :
    μ K T V ≫ K.map (s ▷ V ≫ (β_ (D ⊗ ω) V).hom ≫ (α_ V D ω).inv ≫ q ▷ ω ≫ (λ_ ω).hom) ≫ e =
      (t ⊗ₘ x) ≫ s' ▷ V' ≫ (β_ (D' ⊗ ω') V').hom ≫ (α_ V' D' ω').inv ≫ q' ▷ ω' ≫
        (λ_ ω').hom := by
  have hR : (t ⊗ₘ x) ≫ s' ▷ V' = (K.map s ≫ δ K D ω) ▷ K.obj V ≫ ((d ⊗ₘ e) ⊗ₘ x) := by
    rw [← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp, Category.assoc, hs]
  have hα : (x ⊗ₘ (d ⊗ₘ e)) ≫ (α_ V' D' ω').inv = (α_ _ _ _).inv ≫ ((x ⊗ₘ d) ⊗ₘ e) :=
    associator_inv_naturality x d e
  have hβ : ((d ⊗ₘ e) ⊗ₘ x) ≫ (β_ (D' ⊗ ω') V').hom = (β_ _ _).hom ≫ (x ⊗ₘ (d ⊗ₘ e)) :=
    BraidedCategory.braiding_naturality (d ⊗ₘ e) x
  have hlast : ((x ⊗ₘ d) ⊗ₘ e) ≫ q' ▷ ω' ≫ (λ_ ω').hom =
      ((x ⊗ₘ d) ≫ q') ▷ K.obj ω ≫ (λ_ (K.obj ω)).hom ≫ e := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, tensorHom_def,
      Category.assoc, leftUnitor_naturality]
  rw [reassoc_of% hR, reassoc_of% hβ, reassoc_of% hα, hlast]
  have hm : μ K V D ▷ K.obj ω ≫ K.map q ▷ K.obj ω ≫ η K ▷ K.obj ω =
      ((x ⊗ₘ d) ≫ q') ▷ K.obj ω := by
    rw [← comp_whiskerRight, ← comp_whiskerRight, ← hq, Functor.Monoidal.μ_δ_assoc]
  have hβ' : δ K D ω ▷ K.obj V ≫ (β_ (K.obj D ⊗ K.obj ω) (K.obj V)).hom =
      (β_ _ _).hom ≫ K.obj V ◁ δ K D ω :=
    BraidedCategory.braiding_naturality_left (δ K D ω) (K.obj V)
  rw [comp_whiskerRight, Category.assoc, reassoc_of% hβ', ← hm]
  simp only [Functor.map_comp, Functor.Monoidal.map_whiskerRight, Functor.map_braiding,
    Functor.Monoidal.map_associator_inv, Functor.Monoidal.map_leftUnitor, Category.assoc,
    Functor.Monoidal.μ_δ_assoc]

variable [MonoidalClosed A]

/-- The coefficient pairing is the evaluation pairing precomposed with the transposed
pairing. -/
theorem coefficientPairing_eq_evaluation {T D ω V : A} (s : T ⟶ D ⊗ ω) (q : V ⊗ D ⟶ 𝟙_ A) :
    (s ≫ (curry q ⊗ₘ 𝟙 ω)) ▷ V ≫ (β_ ((ihom V).obj (𝟙_ A) ⊗ ω) V).hom ≫
        (α_ V ((ihom V).obj (𝟙_ A)) ω).inv ≫ ((ihom.ev V).app (𝟙_ A)) ▷ ω ≫ (λ_ ω).hom =
      s ▷ V ≫ (β_ (D ⊗ ω) V).hom ≫ (α_ V D ω).inv ≫ q ▷ ω ≫ (λ_ ω).hom := by
  have h1 : V ◁ curry q ≫ (ihom.ev V).app (𝟙_ A) = q := by
    rw [← uncurry_eq, uncurry_curry]
  have h2 : (curry q ▷ ω) ▷ V ≫ (β_ ((ihom V).obj (𝟙_ A) ⊗ ω) V).hom =
      (β_ (D ⊗ ω) V).hom ≫ V ◁ (curry q ▷ ω) :=
    BraidedCategory.braiding_naturality_left (curry q ▷ ω) V
  have h3 : V ◁ (curry q ▷ ω) ≫ (α_ V ((ihom V).obj (𝟙_ A)) ω).inv =
      (α_ V D ω).inv ≫ (V ◁ curry q) ▷ ω :=
    associator_inv_naturality_middle V (curry q) ω
  rw [tensorHom_id, comp_whiskerRight, Category.assoc, reassoc_of% h2, reassoc_of% h3,
    ← comp_whiskerRight_assoc, h1]

end Pairing

section Duality

variable {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory A'] [MonoidalCategory B']
  [BraidedCategory A] [BraidedCategory A'] [MonoidalClosed A] [MonoidalClosed A']
  [BraidedCategory B] [BraidedCategory B'] [MonoidalClosed B] [MonoidalClosed B']
  {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) {L' : B' ⥤ A'} {R' : A' ⥤ B'} (adj' : L' ⊣ R')
  [L.OplaxMonoidal] [L'.OplaxMonoidal] {K : A ⥤ A'} {G : B ⥤ B'} [K.Braided] [G.Braided]

/-- The evaluation pairing `((V ⟶[A] 𝟙) ⊗ ω) ⊗ V ⟶ ω` absorbs the comparison of coefficients:
the direct image of the comparison followed by the transposed evaluation pairing is the transposed
coefficient pairing. -/
theorem map_comp_traceDualityMorphism_evaluation {T D ω V : A} {U : B}
    (s : T ⟶ D ⊗ ω) (q : V ⊗ D ⟶ 𝟙_ A) (tr : R.obj ω ⟶ U) :
    R.map (s ≫ (curry q ⊗ₘ 𝟙 ω)) ≫
        traceDualityMorphism adj ((β_ ((ihom V).obj (𝟙_ A) ⊗ ω) V).hom ≫
          (α_ V ((ihom V).obj (𝟙_ A)) ω).inv ≫ ((ihom.ev V).app (𝟙_ A)) ▷ ω ≫ (λ_ ω).hom) tr =
      traceDualityMorphism adj
        (s ▷ V ≫ (β_ (D ⊗ ω) V).hom ≫ (α_ V D ω).inv ≫ q ▷ ω ≫ (λ_ ω).hom) tr := by
  rw [← coefficientPairing_eq_evaluation s q]
  have h := traceDualityMorphism_natural adj
    ((s ≫ (curry q ⊗ₘ 𝟙 ω)) ▷ V ≫ (β_ ((ihom V).obj (𝟙_ A) ⊗ ω) V).hom ≫
        (α_ V ((ihom V).obj (𝟙_ A)) ω).inv ≫ ((ihom.ev V).app (𝟙_ A)) ▷ ω ≫ (λ_ ω).hom)
    ((β_ ((ihom V).obj (𝟙_ A) ⊗ ω) V).hom ≫
        (α_ V ((ihom V).obj (𝟙_ A)) ω).inv ≫ ((ihom.ev V).app (𝟙_ A)) ▷ ω ≫ (λ_ ω).hom) tr
    (s ≫ (curry q ⊗ₘ 𝟙 ω)) (𝟙 V) (by rw [whiskerLeft_id, Category.id_comp])
  rw [h, CategoryTheory.Functor.map_id, pre_id, NatTrans.id_app]
  exact Category.comp_id _

/-- Base change of the transposed coefficient pairing: if the structure maps of the pairing and
the traces correspond under base change, then so do the duality morphisms, also after
precomposition with corresponding maps into the direct images. -/
theorem coefficientDuality_baseChange (b : R ⋙ G ⟶ K ⋙ R')
    (hb : letI := adj.rightAdjointLaxMonoidal
      letI := adj'.rightAdjointLaxMonoidal
      ∀ X Y : A, μ G (R.obj X) (R.obj Y) ≫ G.map (μ R X Y) ≫ b.app (X ⊗ Y) =
        (b.app X ⊗ₘ b.app Y) ≫ μ R' (K.obj X) (K.obj Y) ≫ R'.map (μ K X Y))
    {T D ω V : A} {T' D' ω' V' : A'} {U Q : B} {U' Q' : B'}
    (s : T ⟶ D ⊗ ω) (q : V ⊗ D ⟶ 𝟙_ A) (tr : R.obj ω ⟶ U)
    (s' : T' ⟶ D' ⊗ ω') (q' : V' ⊗ D' ⟶ 𝟙_ A') (tr' : R'.obj ω' ⟶ U')
    (t : K.obj T ⟶ T') (d : K.obj D ⟶ D') (e : K.obj ω ⟶ ω') (x : K.obj V ⟶ V')
    (u : G.obj U ⟶ U')
    (hs : K.map s ≫ δ K D ω ≫ (d ⊗ₘ e) = t ≫ s')
    (hq : δ K V D ≫ (x ⊗ₘ d) ≫ q' = K.map q ≫ η K)
    (htr : G.map tr ≫ u = b.app ω ≫ R'.map e ≫ tr')
    (p : G.obj (R.obj V) ≅ R'.obj V') (hp : p.hom = b.app V ≫ R'.map x)
    (r : Q ⟶ R.obj T) (r' : Q' ⟶ R'.obj T') (c : G.obj Q ⟶ Q')
    (hr : c ≫ r' = G.map r ≫ b.app T ≫ R'.map t) :
    c ≫ r' ≫ R'.map (s' ≫ (curry q' ⊗ₘ 𝟙 ω')) ≫
        traceDualityMorphism adj' ((β_ ((ihom V').obj (𝟙_ A') ⊗ ω') V').hom ≫
          (α_ V' ((ihom V').obj (𝟙_ A')) ω').inv ≫ ((ihom.ev V').app (𝟙_ A')) ▷ ω' ≫
            (λ_ ω').hom) tr' =
      G.map (r ≫ R.map (s ≫ (curry q ⊗ₘ 𝟙 ω)) ≫
        traceDualityMorphism adj ((β_ ((ihom V).obj (𝟙_ A) ⊗ ω) V).hom ≫
          (α_ V ((ihom V).obj (𝟙_ A)) ω).inv ≫ ((ihom.ev V).app (𝟙_ A)) ▷ ω ≫
            (λ_ ω).hom) tr) ≫
        dualityTargetTransport G p u := by
  rw [map_comp_traceDualityMorphism_evaluation, map_comp_traceDualityMorphism_evaluation,
    Functor.map_comp, Category.assoc,
    traceDualityMorphism_baseChange adj adj' b hb _ tr _ tr' t x e u
      (coefficientPairing_baseChange K s q s' q' t d e x hs hq) htr p hp,
    reassoc_of% hr, Category.assoc]

/-- For a functor whose oplax tensor and unit comparisons are isomorphisms, compatibility of the
oplax tensor comparison with the braidings gives compatibility of its inverse. -/
theorem laxTensor_braided_of_oplaxTensor (F : A ⥤ A') [F.OplaxMonoidal]
    (h₁ : ∀ X Y, IsIso (δ F X Y)) (h₂ : IsIso (η F))
    (h : ∀ X Y : A, F.map (β_ X Y).hom ≫ δ F Y X = δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom)
    (X Y : A) :
    letI : F.Monoidal := Functor.Monoidal.ofOplaxMonoidal F
    μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X := by
  letI : F.Monoidal := Functor.Monoidal.ofOplaxMonoidal F
  rw [← cancel_mono (δ F Y X), Category.assoc, Category.assoc, h X Y,
    Functor.Monoidal.μ_δ_assoc, Functor.Monoidal.μ_δ, Category.comp_id]

/-- Base change of the transposed coefficient pairing, for functors `K` and `G` given by oplax
comparisons that are isomorphisms and compatible with the braidings, with every composite named by
a separate morphism. -/
theorem coefficientDuality_baseChange_of_oplax (K : A ⥤ A') (G : B ⥤ B')
    [K.OplaxMonoidal] [G.OplaxMonoidal]
    (hK : ∀ X Y, IsIso (δ K X Y)) (hK' : IsIso (η K))
    (hG : ∀ X Y, IsIso (δ G X Y)) (hG' : IsIso (η G))
    (hβK : ∀ X Y : A, K.map (β_ X Y).hom ≫ δ K Y X = δ K X Y ≫ (β_ (K.obj X) (K.obj Y)).hom)
    (hβG : ∀ X Y : B, G.map (β_ X Y).hom ≫ δ G Y X = δ G X Y ≫ (β_ (G.obj X) (G.obj Y)).hom)
    (b : R ⋙ G ⟶ K ⋙ R')
    (hb : letI := adj.rightAdjointLaxMonoidal
      letI := adj'.rightAdjointLaxMonoidal
      letI : K.Monoidal := Functor.Monoidal.ofOplaxMonoidal K
      letI : G.Monoidal := Functor.Monoidal.ofOplaxMonoidal G
      ∀ X Y : A, μ G (R.obj X) (R.obj Y) ≫ G.map (μ R X Y) ≫ b.app (X ⊗ Y) =
        (b.app X ⊗ₘ b.app Y) ≫ μ R' (K.obj X) (K.obj Y) ≫ R'.map (μ K X Y))
    {T D ω V : A} {T' D' ω' V' : A'} {U Q : B} {U' Q' : B'}
    (s : T ⟶ D ⊗ ω) (q : V ⊗ D ⟶ 𝟙_ A) (tr : R.obj ω ⟶ U)
    (s' : T' ⟶ D' ⊗ ω') (q' : V' ⊗ D' ⟶ 𝟙_ A') (tr' : R'.obj ω' ⟶ U')
    (t : K.obj T ⟶ T') (d : K.obj D ⟶ D') (e : K.obj ω ⟶ ω') (x : K.obj V ⟶ V')
    (u : G.obj U ⟶ U')
    (hs : K.map s ≫ δ K D ω ≫ (d ⊗ₘ e) = t ≫ s')
    (hq : δ K V D ≫ (x ⊗ₘ d) ≫ q' = K.map q ≫ η K)
    (htr : G.map tr ≫ u = b.app ω ≫ R'.map e ≫ tr')
    (p : G.obj (R.obj V) ≅ R'.obj V') (hp : p.hom = b.app V ≫ R'.map x)
    (r : Q ⟶ R.obj T) (r' : Q' ⟶ R'.obj T') (c : G.obj Q ⟶ Q')
    (hr : c ≫ r' = G.map r ≫ b.app T ≫ R'.map t)
    (m : T ⟶ (ihom V).obj (𝟙_ A) ⊗ ω) (hm : m = s ≫ (curry q ⊗ₘ 𝟙 ω))
    (m' : T' ⟶ (ihom V').obj (𝟙_ A') ⊗ ω') (hm' : m' = s' ≫ (curry q' ⊗ₘ 𝟙 ω'))
    (n : R.obj ((ihom V).obj (𝟙_ A) ⊗ ω) ⟶ (ihom (R.obj V)).obj U)
    (hn : n = traceDualityMorphism adj ((β_ ((ihom V).obj (𝟙_ A) ⊗ ω) V).hom ≫
      (α_ V ((ihom V).obj (𝟙_ A)) ω).inv ≫ ((ihom.ev V).app (𝟙_ A)) ▷ ω ≫ (λ_ ω).hom) tr)
    (n' : R'.obj ((ihom V').obj (𝟙_ A') ⊗ ω') ⟶ (ihom (R'.obj V')).obj U')
    (hn' : n' = traceDualityMorphism adj' ((β_ ((ihom V').obj (𝟙_ A') ⊗ ω') V').hom ≫
      (α_ V' ((ihom V').obj (𝟙_ A')) ω').inv ≫ ((ihom.ev V').app (𝟙_ A')) ▷ ω' ≫
        (λ_ ω').hom) tr')
    (v : G.obj ((ihom (R.obj V)).obj U) ⟶ (ihom (R'.obj V')).obj U')
    (hv : letI : G.Monoidal := Functor.Monoidal.ofOplaxMonoidal G
      v = dualityTargetTransport G p u) :
    c ≫ r' ≫ R'.map m' ≫ n' = G.map (r ≫ R.map m ≫ n) ≫ v := by
  letI : K.Braided :=
    { toMonoidal := Functor.Monoidal.ofOplaxMonoidal K
      braided := laxTensor_braided_of_oplaxTensor K hK hK' hβK }
  letI : G.Braided :=
    { toMonoidal := Functor.Monoidal.ofOplaxMonoidal G
      braided := laxTensor_braided_of_oplaxTensor G hG hG' hβG }
  rw [hm, hm', hn, hn', hv]
  exact coefficientDuality_baseChange adj adj' b hb s q tr s' q' tr' t d e x u hs hq htr p hp
    r r' c hr

end Duality

end HodgeAtoms
