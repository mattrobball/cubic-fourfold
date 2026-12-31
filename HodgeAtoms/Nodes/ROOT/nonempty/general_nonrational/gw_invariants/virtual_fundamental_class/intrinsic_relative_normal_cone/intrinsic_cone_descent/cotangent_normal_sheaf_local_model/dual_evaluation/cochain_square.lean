module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.module_square
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale

/-! # Comparisons of pullbacks of signed duals around a square -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512

namespace HodgeAtoms.Stack

universe w

/-- The terms of the signed dual of a complex are the duals of its terms. -/
private noncomputable def signedDualTerm {C : Type w} [SmallCategory.{w} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) (i : ℤ) :
    ((sheafCochainDual R).obj (op P)).X i ≅ (ihom (P.X (-i))).obj (𝟙_ _) :=
  CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) i

/-- In the canonical identification of its terms with duals, the signed dual of a map of complexes
is precomposition with the terms of the map. -/
private theorem sheafCochainDual_map_f {C : Type w} [SmallCategory.{w} C]
    {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {P P' : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ} (φ : P' ⟶ P) (i : ℤ) :
    ((sheafCochainDual R).map φ.op).f i ≫ (signedDualTerm R P' i).hom =
      (signedDualTerm R P i).hom ≫ (pre (φ.f (-i))).app (𝟙_ _) := by
  have h : ((sheafCochainDual R).map φ.op).f i =
      (signedDualTerm R P i).hom ≫ (pre (φ.f (-i))).app (𝟙_ _) ≫ (signedDualTerm R P' i).inv := by
    simp only [sheafCochainDual, Functor.comp_map,
      CochainComplex.scaleDifferentialFunctor_map, CochainComplex.scaleDifferentialMap_f,
      Functor.mapHomologicalComplex_map_f, CochainComplex.opEquivalence,
      ChainComplex.cochainComplexEquivalence]
    rfl
  rw [h, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The comparison of the pullback of the signed dual with the signed dual of the pullback, in one
degree. -/
private theorem pullbackCochainDualComparison_term {C D : Type w} [SmallCategory.{w} C]
    [SmallCategory.{w} D] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)
    [hadd : (modulePullback R S g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) (i : ℤ) :
    letI : (modulePullback R S g).Monoidal := modulePullbackMonoidal R S g
    (pullbackCochainDualComparison R S g P).f i ≫
        (signedDualTerm S (((modulePullback R S g).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) i).hom =
      (modulePullback R S g).map (signedDualTerm R P i).hom ≫
        monoidalInternalDualComparison (modulePullback R S g) (P.X (-i)) :=
  pullbackCochainDualComparison_f R S g P i

attribute [local irreducible] signedDualTerm

/-- Pasting of the squares which describe one degree of the comparison around a square. -/
private theorem glue_degree {A : Type*} [Category* A]
    {M₀ M₁ M₂ N₀ N₁ N₂ V U U' W Y Z : A} {a₁ : M₀ ⟶ M₁} {b₁ : M₁ ⟶ M₂} {t : M₂ ⟶ Z} [Mono t]
    {u : M₁ ⟶ U} {c₁ : U ⟶ Z} (h₁ : b₁ ≫ t = u ≫ c₁)
    {v : M₀ ⟶ V} {w₁ : V ⟶ U} (h₂ : a₁ ≫ u = v ≫ w₁)
    {s : V ⟶ W} {w₂ : W ⟶ U'} {c₂ : U' ⟶ Y} {p : Y ⟶ Z} (h₃ : w₁ ≫ c₁ = s ≫ (w₂ ≫ c₂) ≫ p)
    {s₀ : M₀ ⟶ N₀} {v' : N₀ ⟶ W} (h₄ : v ≫ s = s₀ ≫ v')
    {a₂ : N₀ ⟶ N₁} {u₂ : N₁ ⟶ U'} (h₅ : a₂ ≫ u₂ = v' ≫ w₂)
    {b₂ : N₁ ⟶ N₂} {t₂ : N₂ ⟶ Y} (h₆ : b₂ ≫ t₂ = u₂ ≫ c₂)
    {d : N₂ ⟶ M₂} (h₇ : d ≫ t = t₂ ≫ p) :
    a₁ ≫ b₁ = s₀ ≫ a₂ ≫ b₂ ≫ d := by
  rw [← cancel_mono t]
  simp only [Category.assoc]
  rw [h₁, reassoc_of% h₂, h₃, reassoc_of% h₄, h₇, reassoc_of% h₆, reassoc_of% h₅]
  simp only [Category.assoc]

/-- Pasting of the squares which describe one degree of the naturality of the comparison. -/
private theorem glue_naturality {A : Type*} [Category* A] {M M' N N' U U' Y Y' : A}
    {a : M ⟶ M'} {b : M' ⟶ N'} {c : M ⟶ N} {d : N ⟶ N'} {t' : N' ⟶ Y'} [Mono t'] {t : N ⟶ Y}
    {u : M ⟶ U} {u' : M' ⟶ U'} {k : U ⟶ Y} {k' : U' ⟶ Y'} {p : U ⟶ U'} {q : Y ⟶ Y'}
    (h₁ : c ≫ t = u ≫ k) (h₂ : b ≫ t' = u' ≫ k') (h₃ : a ≫ u' = u ≫ p) (h₄ : d ≫ t' = t ≫ q)
    (h₅ : k ≫ q = p ≫ k') : a ≫ b = c ≫ d := by
  rw [← cancel_mono t', Category.assoc, Category.assoc, h₂, h₄, reassoc_of% h₃, reassoc_of% h₁, h₅]

/-- A functor carries a commuting square to a commuting square. -/
private theorem map_square {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B) {W X Y Z : A}
    {a : W ⟶ X} {b : X ⟶ Z} {c : W ⟶ Y} {d : Y ⟶ Z} (h : a ≫ b = c ≫ d) :
    F.map a ≫ F.map b = F.map c ≫ F.map d := by
  rw [← F.map_comp, h, F.map_comp]

/-- Two composites of maps of complexes agree if they agree in each degree. -/
private theorem hom_ext_comp₂ {A : Type*} [Category* A] [Preadditive A]
    {K L M N : CochainComplex A ℤ} (a : K ⟶ L) (b : L ⟶ N) (c : K ⟶ M) (d : M ⟶ N)
    (h : ∀ i, a.f i ≫ b.f i = c.f i ≫ d.f i) : a ≫ b = c ≫ d :=
  HomologicalComplex.hom_ext _ _ h

/-- Two composites of two and of four maps of complexes agree if they agree in each degree. -/
private theorem hom_ext_comp₄ {A : Type*} [Category* A] [Preadditive A]
    {K L M N O P : CochainComplex A ℤ} (a : K ⟶ L) (b : L ⟶ P) (c : K ⟶ M) (d : M ⟶ N)
    (e : N ⟶ O) (g : O ⟶ P)
    (h : ∀ i, a.f i ≫ b.f i = c.f i ≫ d.f i ≫ e.f i ≫ g.f i) : a ≫ b = c ≫ d ≫ e ≫ g :=
  HomologicalComplex.hom_ext _ _ h

section naturality

variable {C D : Type w} [SmallCategory.{w} C] [SmallCategory.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w}) (g : RingedToposMorphism R S)

/-- One degree of the naturality of the comparison. -/
private theorem pullbackCochainDualComparison_naturality_f [hadd : (modulePullback R S g).Additive]
    {P P' : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ} (φ : P' ⟶ P) (i : ℤ) :
    let F := (modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)
    (modulePullback R S g).map (((sheafCochainDual R).map φ.op).f i) ≫
        (pullbackCochainDualComparison R S g P').f i =
      (pullbackCochainDualComparison R S g P).f i ≫
        ((sheafCochainDual S).map (F.map φ).op).f i := by
  intro F
  let _ : (modulePullback R S g).Monoidal := modulePullbackMonoidal R S g
  exact glue_naturality (t' := (signedDualTerm S (F.obj P') i).hom)
    (pullbackCochainDualComparison_term R S g P i) (pullbackCochainDualComparison_term R S g P' i)
    (map_square _ (sheafCochainDual_map_f R φ i)) (sheafCochainDual_map_f S (F.map φ) i)
    (monoidalInternalDualComparison_naturality (modulePullback R S g) (φ.f (-i)))

/-- The comparison of the pullback of the signed dual of a complex with the signed dual of its
pullback is natural in the complex. -/
theorem pullbackCochainDualComparison_naturality [hadd : (modulePullback R S g).Additive]
    {P P' : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ} (φ : P' ⟶ P) :
    let F := (modulePullback R S g).mapHomologicalComplex (ComplexShape.up ℤ)
    F.map ((sheafCochainDual R).map φ.op) ≫ pullbackCochainDualComparison R S g P' =
      pullbackCochainDualComparison R S g P ≫ (sheafCochainDual S).map (F.map φ).op := by
  intro F
  exact hom_ext_comp₂ _ _ _ _ (fun i => pullbackCochainDualComparison_naturality_f R S g φ i)

end naturality

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The comparison of the image of a signed dual with the signed dual of the image agrees along the
two sides of a square of monoidal functors, when it does so for the duals of objects. Here the signed
duals are given complexes `DP`, `DFP`, `DGP`, `Z₁`, `Z₂` whose terms are identified with duals. -/
private theorem dualComparison_square_abstract {A B B' E : Type*} [Category* A] [Category* B]
    [Category* B'] [Category* E] [Preadditive A] [Preadditive B] [Preadditive B'] [Preadditive E]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory B'] [MonoidalCategory E]
    [MonoidalClosed A] [MonoidalClosed B] [MonoidalClosed B'] [MonoidalClosed E]
    (F : A ⥤ B) (F' : B ⥤ E) (G : A ⥤ B') (G' : B' ⥤ E)
    [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]
    [F.Monoidal] [F'.Monoidal] [G.Monoidal] [G'.Monoidal] (σ : F ⋙ F' ⟶ G ⋙ G')
    (hσ : ∀ X : A, F'.map (monoidalInternalDualComparison F X) ≫
        monoidalInternalDualComparison F' (F.obj X) =
      σ.app ((ihom X).obj (𝟙_ A)) ≫ (G'.map (monoidalInternalDualComparison G X) ≫
        monoidalInternalDualComparison G' (G.obj X)) ≫ (pre (σ.app X)).app (𝟙_ E))
    (P DP : CochainComplex A ℤ) (tA : ∀ i, DP.X i ⟶ (ihom (P.X (-i))).obj (𝟙_ A))
    (DFP : CochainComplex B ℤ) (tB : ∀ i, DFP.X i ⟶
      (ihom (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P).X (-i))).obj (𝟙_ B))
    (DGP : CochainComplex B' ℤ) (tB' : ∀ i, DGP.X i ⟶
      (ihom (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P).X (-i))).obj (𝟙_ B'))
    (Z₁ Z₂ : CochainComplex E ℤ)
    (t₁ : ∀ i, Z₁.X i ⟶ (ihom (((F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)).X (-i))).obj (𝟙_ E))
    [∀ i, Mono (t₁ i)]
    (t₂ : ∀ i, Z₂.X i ⟶ (ihom (((G'.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P)).X (-i))).obj (𝟙_ E))
    (a : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj DP ⟶ DFP)
    (ha : ∀ i, a.f i ≫ tB i = F.map (tA i) ≫ monoidalInternalDualComparison F (P.X (-i)))
    (a' : (F'.mapHomologicalComplex (ComplexShape.up ℤ)).obj DFP ⟶ Z₁)
    (ha' : ∀ i, a'.f i ≫ t₁ i = F'.map (tB i) ≫ monoidalInternalDualComparison F'
      (((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj P).X (-i)))
    (b : (G.mapHomologicalComplex (ComplexShape.up ℤ)).obj DP ⟶ DGP)
    (hb : ∀ i, b.f i ≫ tB' i = G.map (tA i) ≫ monoidalInternalDualComparison G (P.X (-i)))
    (b' : (G'.mapHomologicalComplex (ComplexShape.up ℤ)).obj DGP ⟶ Z₂)
    (hb' : ∀ i, b'.f i ≫ t₂ i = G'.map (tB' i) ≫ monoidalInternalDualComparison G'
      (((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj P).X (-i)))
    (d : Z₂ ⟶ Z₁)
    (hd : ∀ i, d.f i ≫ t₁ i = t₂ i ≫ (pre (((mapCochainSquare σ).app P).f (-i))).app (𝟙_ E)) :
    (F'.mapHomologicalComplex (ComplexShape.up ℤ)).map a ≫ a' =
      (mapCochainSquare σ).app DP ≫ (G'.mapHomologicalComplex (ComplexShape.up ℤ)).map b ≫
        b' ≫ d := by
  refine hom_ext_comp₄ _ _ _ _ _ _ (fun i => ?_)
  have hd' : d.f i ≫ t₁ i = t₂ i ≫ (pre (σ.app (P.X (-i)))).app (𝟙_ E) :=
    (hd i).trans (congrArg (fun u => t₂ i ≫ (pre u).app (𝟙_ E)) (mapCochainSquare_app_f σ P (-i)))
  rw [mapCochainSquare_app_f]
  exact glue_degree (t := t₁ i) (ha' i) (map_square F' (ha i)) (hσ (P.X (-i)))
    (σ.naturality (tA i)) (map_square G' (hb i)) (hb' i) hd'

/-- For a commuting square of ringed topoi, comparing the pullback of the signed dual of a complex
with the signed dual of its pullback along one side of the square agrees with comparing them along
the other side. -/
theorem pullbackCochainDualComparison_square
    (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
    (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
    (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback R R' h).Additive] [(modulePullback S S' g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    let σ := (modulePullbackCompIso h f').symm ≪≫
      (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).symm ≪≫
        modulePullbackCompIso f g
    let Fh := (modulePullback R R' h).mapHomologicalComplex (ComplexShape.up ℤ)
    let Ff' := (modulePullback R' S' f').mapHomologicalComplex (ComplexShape.up ℤ)
    let Ff := (modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)
    let Fg := (modulePullback S S' g).mapHomologicalComplex (ComplexShape.up ℤ)
    Ff'.map (pullbackCochainDualComparison R R' h P) ≫
        pullbackCochainDualComparison R' S' f' (Fh.obj P) =
      (mapCochainSquare σ.hom).app ((sheafCochainDual R).obj (op P)) ≫
        Fg.map (pullbackCochainDualComparison R S f P) ≫
          pullbackCochainDualComparison S S' g (Ff.obj P) ≫
            (sheafCochainDual S').map (Quiver.Hom.op ((mapCochainSquare σ.hom).app P)) := by
  intro σ Fh Ff' Ff Fg
  let _ : (modulePullback R S f).Monoidal := modulePullbackMonoidal R S f
  let _ : (modulePullback R' S' f').Monoidal := modulePullbackMonoidal R' S' f'
  let _ : (modulePullback R R' h).Monoidal := modulePullbackMonoidal R R' h
  let _ : (modulePullback S S' g).Monoidal := modulePullbackMonoidal S S' g
  exact dualComparison_square_abstract (modulePullback R R' h) (modulePullback R' S' f')
    (modulePullback R S f) (modulePullback S S' g) σ.hom
    (modulePullback_dualComparison_square f f' h g e) P ((sheafCochainDual R).obj (op P))
    (fun i => (signedDualTerm R P i).hom)
    ((sheafCochainDual R').obj (op (Fh.obj P))) (fun i => (signedDualTerm R' (Fh.obj P) i).hom)
    ((sheafCochainDual S).obj (op (Ff.obj P))) (fun i => (signedDualTerm S (Ff.obj P) i).hom)
    ((sheafCochainDual S').obj (op (Ff'.obj (Fh.obj P))))
    ((sheafCochainDual S').obj (op (Fg.obj (Ff.obj P))))
    (fun i => (signedDualTerm S' (Ff'.obj (Fh.obj P)) i).hom)
    (fun i => (signedDualTerm S' (Fg.obj (Ff.obj P)) i).hom)
    (pullbackCochainDualComparison R R' h P) (pullbackCochainDualComparison_term R R' h P)
    (pullbackCochainDualComparison R' S' f' (Fh.obj P))
    (pullbackCochainDualComparison_term R' S' f' (Fh.obj P))
    (pullbackCochainDualComparison R S f P) (pullbackCochainDualComparison_term R S f P)
    (pullbackCochainDualComparison S S' g (Ff.obj P))
    (pullbackCochainDualComparison_term S S' g (Ff.obj P))
    ((sheafCochainDual S').map (Quiver.Hom.op ((mapCochainSquare σ.hom).app P)))
    (sheafCochainDual_map_f S' ((mapCochainSquare σ.hom).app P))

end HodgeAtoms.Stack
