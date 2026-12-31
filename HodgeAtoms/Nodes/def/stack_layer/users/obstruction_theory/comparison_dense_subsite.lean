module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.family_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_category_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change.points_lift_of_presheaf_isPullback
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Limits.Yoneda
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite

/-!
# The small étale site of a scheme is a dense subsite of the scheme-object étale site of `h_S`

New-layer restatement (over all schemes of a universe `u`, no base) of the old file
`…scheme_etale_comparison/comparison_dense_subsite.lean` and its nodes `local_full_faithfulness`,
`preserves_covering`, `reflects_covering`, `reflects_covering.covering_family` (stated there for
`ℂ`-schemes at universe 0; nothing in them uses the complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- For every scheme `S`, the comparison functor is locally full and locally faithful for the
scheme-object étale site of `h_S`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.comparison_dense_subsite.local_full_faithfulness"]
theorem schemeEtaleComparison_localFullFaithfulness (S : Scheme.{u}) :
    (schemeEtaleComparisonFunctor S).IsLocallyFull
        (schemeObjectSite (schemeStack S).toSchPseudofunctor) ∧
      (schemeEtaleComparisonFunctor S).IsLocallyFaithful
        (schemeObjectSite (schemeStack S).toSchPseudofunctor) := by
  have := (schemeEtaleComparison_fullyFaithful S).1
  have := (schemeEtaleComparison_fullyFaithful S).2
  exact ⟨inferInstance, inferInstance⟩

/-- For every scheme `S`, the comparison functor sends covering sieves of the small étale site of
`S` to covering sieves of the scheme-object étale site of `h_S`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.comparison_dense_subsite.preserves_covering"]
theorem schemeEtaleComparison_preservesCovering (S : Scheme.{u})
    (U : S.Etale) (R : Sieve U)
    (hR : R ∈ S.smallEtaleTopology U) :
    R.functorPushforward (schemeEtaleComparisonFunctor S) ∈
      schemeObjectSite (schemeStack S).toSchPseudofunctor
        ((schemeEtaleComparisonFunctor S).obj U) := by
  classical
  have hStable : MorphismProperty.IsStableUnderComposition @Etale :=
    ⟨fun {X Y Z} f g hf hg => @AlgebraicGeometry.Etale.etale_comp X Y f Z g hf hg⟩
  change R ∈ S.smallGrothendieckTopology (P := @Etale) U at hR
  rw [@Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology
    @Etale @Etale S hStable inferInstance inferInstance inferInstance inferInstance le_rfl] at hR
  have hpoints := (@Scheme.mem_toGrothendieck_smallPretopology
    @Etale @Etale S hStable inferInstance inferInstance inferInstance inferInstance U R).mp hR
  choose V f y hMem hEtale hEq using hpoints
  have hcover : ⋃ x, Set.range ((f x).left) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨x, y x, hEq x⟩
  have hgen := schemeEtaleComparison_familyCover S U V f hEtale hcover
  refine (schemeObjectSite (schemeStack S).toSchPseudofunctor).superset_covering ?_ hgen
  rw [Sieve.ofArrows, Sieve.generate_le_iff]
  rw [Presieve.ofArrows_le_iff]
  intro x
  exact Sieve.image_mem_functorPushforward (F := schemeEtaleComparisonFunctor S) R (hMem x)

/-- A covering image sieve in the scheme-object étale site of `h_S` contains the images of a
jointly surjective family of morphisms of the small étale category of `S`. -/
@[blueprint "def.stack_layer.users.obstruction_theory.comparison_dense_subsite.covering_family"]
theorem schemeEtaleComparison_coveringSieve_hasSmallEtaleFamily
    (S : Scheme.{u}) (U : S.Etale) (R : Sieve U)
    (hR : R.functorPushforward (schemeEtaleComparisonFunctor S) ∈
      schemeObjectSite (schemeStack S).toSchPseudofunctor
        ((schemeEtaleComparisonFunctor S).obj U)) :
    ∃ (ι : Type u) (V : ι → S.Etale) (f : ∀ i, V i ⟶ U),
      (∀ i, (R.functorPushforward (schemeEtaleComparisonFunctor S))
        ((schemeEtaleComparisonFunctor S).map (f i))) ∧
      ⋃ i, Set.range ((f i).left) = Set.univ := by
  classical
  let Xp := (schemeStack S).toSchPseudofunctor
  let G := inducedFunctor (fun A : SchemeChartEtaleObjectData Xp => A.object)
  let Jp := etalePrecoverage Xp
  let F := schemeEtaleComparisonFunctor S
  have hEq : F.IsEquivalence := schemeEtaleComparison_categoryEquivalence S
  let _ : F.Faithful := hEq.1
  let _ : F.Full := hEq.2
  let _ : F.EssSurj := hEq.3
  -- A covering sieve of the scheme-object site hits every point of the underlying
  -- algebraic space. This holds for a generating covering presieve and is kept by
  -- pullback and transitivity, which are the clauses of `Precoverage.Saturate`.
  have hLift : ∀ {Y : InducedCategory (AlgebraicSpaceEtaleObject Xp)
        (fun A : SchemeChartEtaleObjectData Xp => A.object)}
      {T : Sieve Y}, (Jp.comap G).Saturate Y T →
      ∀ x : Points (G.obj Y).V.obj,
        ∃ (Z : InducedCategory (AlgebraicSpaceEtaleObject Xp)
            (fun A : SchemeChartEtaleObjectData Xp => A.object))
          (g : Z ⟶ Y), T g ∧
            ∃ y : Points (G.obj Z).V.obj, Points.map g.hom.φ.hom y = x := by
    intro Y T hT x
    induction hT with
    | of Y₀ R hR =>
      rw [Precoverage.mem_comap_iff] at hR
      obtain ⟨W, f, hf, y, hy⟩ := hR.2 x
      obtain ⟨Z, hZ, g, hg, heq⟩ := (Presieve.map_iff (F := G) (R := R)).1 hf
      subst hZ
      rw [eqToHom_refl, Category.id_comp] at heq
      refine ⟨Z, g, Sieve.le_generate R Z g hg, y, ?_⟩
      have hhom : g.hom = f := heq
      rw [hhom]
      exact hy
    | top Y₀ =>
      refine ⟨Y₀, 𝟙 Y₀, trivial, x, ?_⟩
      rw [InducedCategory.id_hom]
      rw [show EtaleSiteHom.φ (𝟙 Y₀.object) = 𝟙 Y₀.object.V from rfl]
      rw [ObjectProperty.FullSubcategory.id_hom]
      exact pointsMap_id _ x
    | pullback X₀ T₀ hT₀ Y₀ f ih =>
      obtain ⟨Z, g, hg, y, hy⟩ := ih (Points.map f.hom.φ.hom x)
      obtain ⟨P, p₁, p₂, hcomm, ⟨-, hPB⟩⟩ :=
        underlyingPresheafOverlapPullback Xp Y₀.object Z.object X₀.object f.hom g.hom
      obtain ⟨z, hz⟩ := points_lift_of_presheaf_isPullback hPB x y hy.symm
      let chartIso (A : SchemeChartEtaleObjectData Xp) :
          A.object.V.obj ≅ yoneda.obj A.U :=
        { hom := A.chart.hom.hom
          inv := A.chart.inv.hom
          hom_inv_id := ObjectProperty.isoHom_inv_id_hom A.chart
          inv_hom_id := ObjectProperty.isoInv_hom_id_hom A.chart }
      let eY := chartIso Y₀
      let eZ := chartIso Z
      let eX := chartIso X₀
      let aφ : Y₀.object.V.obj ⟶ X₀.object.V.obj := f.hom.φ.hom
      let bφ : Z.object.V.obj ⟶ X₀.object.V.obj := g.hom.φ.hom
      let fAlg := Y₀.chart.inv ≫ f.hom.φ ≫ X₀.chart.hom
      let gAlg := Z.chart.inv ≫ g.hom.φ ≫ X₀.chart.hom
      let fU : Y₀.U ⟶ X₀.U := AlgSpace.ofScheme.preimage fAlg
      let gU : Z.U ⟶ X₀.U := AlgSpace.ofScheme.preimage gAlg
      have hfU : AlgSpace.ofScheme.map fU = fAlg := AlgSpace.ofScheme.map_preimage _
      have hgU : AlgSpace.ofScheme.map gU = gAlg := AlgSpace.ofScheme.map_preimage _
      have hyonf : yoneda.map fU = eY.inv ≫ aφ ≫ eX.hom := by
        rw [(AlgSpace.ofScheme_map_hom fU).symm, hfU]
        rfl
      have hyong : yoneda.map gU = eZ.inv ≫ bφ ≫ eX.hom := by
        rw [(AlgSpace.ofScheme_map_hom gU).symm, hgU]
        rfl
      have hPB' : IsPullback (p₁.φ.hom ≫ eY.hom) (p₂.φ.hom ≫ eZ.hom)
          (yoneda.map fU) (yoneda.map gU) :=
        hPB.of_iso (Iso.refl _) eY eZ eX
          (by simp) (by simp)
          (by rw [hyonf]; exact (eY.hom_inv_id_assoc (aφ ≫ eX.hom)).symm)
          (by rw [hyong]; exact (eZ.hom_inv_id_assoc (bφ ≫ eX.hom)).symm)
      have hYon : IsPullback (yoneda.map (pullback.fst fU gU))
          (yoneda.map (pullback.snd fU gU)) (yoneda.map fU) (yoneda.map gU) :=
        Functor.map_isPullback yoneda (IsPullback.of_hasPullback fU gU)
      let Q : Scheme.{u} := pullback fU gU
      let ePB : P.V.obj ≅ yoneda.obj Q :=
        IsLimit.conePointUniqueUpToIso hPB'.isLimit hYon.isLimit
      let chartW : P.V ≅ AlgSpace.ofScheme.obj Q :=
        ObjectProperty.isoMk (IsAlgebraicSpace : ObjectProperty SchemePresheaf.{u})
          (ePB.trans (eqToIso (AlgSpace.ofScheme_obj_obj Q).symm))
      let W : InducedCategory (AlgebraicSpaceEtaleObject Xp)
          (fun A : SchemeChartEtaleObjectData Xp => A.object) :=
        show InducedCategory (AlgebraicSpaceEtaleObject Xp)
            (fun A : SchemeChartEtaleObjectData Xp => A.object) from
          ⟨P, Q, chartW⟩
      let k : W ⟶ Y₀ := InducedCategory.homMk p₁
      refine ⟨W, k, ?_, z, ?_⟩
      · change T₀ (k ≫ f)
        have heq : k ≫ f = InducedCategory.homMk p₂ ≫ g := by
          apply InducedCategory.hom_ext
          simp only [InducedCategory.comp_hom, InducedCategory.homMk_hom, k]
          exact hcomm
        rw [heq]
        exact T₀.downward_closed hg (InducedCategory.homMk (X := W) (Y := Z) p₂)
      · simpa [k, InducedCategory.homMk_hom] using hz
    | transitive X₀ S₀ R₀ hS₀ hstep ihS ihStep =>
      obtain ⟨Z, g, hg, y, hy⟩ := ihS x
      obtain ⟨W, k, hk, z, hz⟩ := ihStep hg y
      refine ⟨W, k ≫ g, ?_, z, ?_⟩
      · simpa only [Sieve.pullback_apply] using hk
      · rw [show ((k ≫ g).hom.φ).hom = k.hom.φ.hom ≫ g.hom.φ.hom from rfl]
        rw [pointsMap_comp, hz, hy]
  have hCover : (Jp.comap G).Saturate (F.obj U) (R.functorPushforward F) :=
    (Precoverage.mem_toGrothendieck_iff).mp hR
  have hits_schemePoint {A B : Scheme.{u}} (φ : A ⟶ B)
      (y : Points (yoneda.obj A)) {s : B}
      (h : Points.map (yoneda.map φ) y = schemePoint B s) :
      ∃ a : A, φ a = s := by
    have hspec_nonempty : ∀ {L : Scheme.{u}}, IsSpecOfField L → Nonempty L ∧ Subsingleton L := by
      intro L hL
      obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff L).1 hL
      let : Field K := hK.toField
      have : Nonempty (Spec K) := inferInstanceAs (Nonempty (PrimeSpectrum K))
      have : Subsingleton (Spec K) := inferInstanceAs (Subsingleton (PrimeSpectrum K))
      have hinv : ∀ z : L, e.inv (e.hom z) = z := fun z => by
        change (e.hom ≫ e.inv) z = z
        rw [e.hom_inv_id]
        rfl
      exact ⟨⟨e.inv (Classical.arbitrary _)⟩,
        ⟨fun a b => hinv a ▸ hinv b ▸ congrArg e.inv (Subsingleton.elim _ _)⟩⟩
    let ptVal : FieldPoint (yoneda.obj B) → B := fun a =>
      let fa : a.S ⟶ B := a.x
      fa ((hspec_nonempty a.isSpecOfField).1.some)
    have ptVal_rel : ∀ a b : FieldPoint (yoneda.obj B), Points.Rel a b → ptVal a = ptVal b := by
      rintro a b ⟨L, hL, i, j, hij⟩
      let fa : a.S ⟶ B := a.x
      let fb : b.S ⟶ B := b.x
      have l0 : L := (hspec_nonempty hL).1.some
      have ha : i l0 = (hspec_nonempty a.isSpecOfField).1.some :=
        (hspec_nonempty a.isSpecOfField).2.elim _ _
      have hb : j l0 = (hspec_nonempty b.isSpecOfField).1.some :=
        (hspec_nonempty b.isSpecOfField).2.elim _ _
      have hcomp : i ≫ fa = j ≫ fb := hij
      calc ptVal a = fa (i l0) := congrArg fa ha.symm
        _ = (i ≫ fa) l0 := rfl
        _ = (j ≫ fb) l0 := congrArg (fun m : L ⟶ B => m l0) hcomp
        _ = fb (j l0) := rfl
        _ = ptVal b := congrArg fb hb
    obtain ⟨ay, rfl⟩ := Points.exists_rep y
    rw [Points.map_mk, schemePoint] at h
    have hpt := congrArg (Points.lift ptVal ptVal_rel) h
    rw [Points.lift_mk, Points.lift_mk] at hpt
    have hrs : ptVal ⟨Spec (B.residueField s),
        ⟨B.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        B.fromSpecResidueField s⟩ = s := by
      have hmem : B.fromSpecResidueField s
          ((hspec_nonempty ⟨B.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩).1.some) ∈
          Set.range (B.fromSpecResidueField s) := ⟨_, rfl⟩
      rw [Scheme.range_fromSpecResidueField, Set.mem_singleton_iff] at hmem
      exact hmem
    let fay : ay.S ⟶ A := ay.x
    exact ⟨fay ((hspec_nonempty ay.isSpecOfField).1.some), hpt.trans hrs⟩
  have hpts : ∀ s : U.left, ∃ (V : S.Etale) (f : V ⟶ U),
      (R.functorPushforward F) (F.map f) ∧ ∃ y : V.left, f.left y = s := by
    intro s
    have hVU : (G.obj (F.obj U)).V.obj = yoneda.obj U.left := by
      dsimp [G, F, schemeEtaleComparisonFunctor]
      rfl
    let x : Points (yoneda.obj U.left) := schemePoint U.left s
    obtain ⟨Z, g, hg, y, hy⟩ := hLift hCover x
    let W := F.objPreimage Z
    let e : F.obj W ≅ Z := F.objObjPreimageIso Z
    let q : F.obj W ⟶ F.obj U := e.hom ≫ g
    have hq : (R.functorPushforward F) q :=
      (R.functorPushforward F).downward_closed hg e.hom
    obtain ⟨fv, hfv⟩ := F.map_surjective q
    have hmem : (R.functorPushforward F) (F.map fv) := hfv ▸ hq
    have hφfv : (F.map fv).hom.φ = AlgSpace.ofScheme.map fv.left := by
      dsimp [F, schemeEtaleComparisonFunctor]
      rfl
    have hφq : q.hom.φ = e.hom.hom.φ ≫ g.hom.φ := rfl
    have hmap : AlgSpace.ofScheme.map fv.left = e.hom.hom.φ ≫ g.hom.φ := by
      rw [← hφfv, hfv, hφq]
    have hround : e.inv.hom.φ.hom ≫ e.hom.hom.φ.hom = 𝟙 Z.object.V.obj := by
      have hc : ((e.inv ≫ e.hom).hom.φ).hom = e.inv.hom.φ.hom ≫ e.hom.hom.φ.hom := rfl
      rw [e.inv_hom_id, InducedCategory.id_hom] at hc
      rw [← hc]
      rw [show EtaleSiteHom.φ (𝟙 Z.object) = 𝟙 Z.object.V from rfl]
      rw [ObjectProperty.FullSubcategory.id_hom]
    have hVW : (G.obj (F.obj W)).V.obj = yoneda.obj W.left := by
      dsimp [G, F, schemeEtaleComparisonFunctor]
      rfl
    let yW : Points (yoneda.obj W.left) := Points.map e.inv.hom.φ.hom y
    have hhit : Points.map (yoneda.map fv.left) yW = schemePoint U.left s := by
      have hyon : yoneda.map fv.left = e.hom.hom.φ.hom ≫ g.hom.φ.hom := by
        simpa [AlgSpace.ofScheme_map_hom, ObjectProperty.FullSubcategory.comp_hom] using!
          congrArg (fun ψ => ψ.hom) hmap
      have h1 : Points.map (yoneda.map fv.left) yW =
          Points.map (e.hom.hom.φ.hom ≫ g.hom.φ.hom) yW :=
        congrArg (fun φ => Points.map φ yW) hyon
      have h2 : Points.map (e.hom.hom.φ.hom ≫ g.hom.φ.hom) yW =
          Points.map (e.inv.hom.φ.hom ≫ (e.hom.hom.φ.hom ≫ g.hom.φ.hom)) y := by
        have hyW : yW = Points.map e.inv.hom.φ.hom y := rfl
        exact hyW ▸ (pointsMap_comp e.inv.hom.φ.hom
          (e.hom.hom.φ.hom ≫ g.hom.φ.hom) y).symm
      have h3 : Points.map (e.inv.hom.φ.hom ≫ (e.hom.hom.φ.hom ≫ g.hom.φ.hom)) y =
          Points.map g.hom.φ.hom y := by
        rw [← Category.assoc, hround, Category.id_comp]
      exact h1.trans (h2.trans (h3.trans (hy.trans
        (show x = schemePoint U.left s from rfl))))
    obtain ⟨t, ht⟩ := hits_schemePoint fv.left yW hhit
    exact ⟨W, fv, hmem, t, ht⟩
  choose V f hmem hy using hpts
  refine ⟨U.left, V, f, hmem, ?_⟩
  ext s
  simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
  exact ⟨s, hy s⟩

/-- For every scheme `S`, a sieve of the small étale site of `S` whose image is covering in the
scheme-object étale site of `h_S` is covering. -/
@[blueprint "def.stack_layer.users.obstruction_theory.comparison_dense_subsite.reflects_covering"]
theorem schemeEtaleComparison_reflectsCovering (S : Scheme.{u})
    (U : S.Etale) (R : Sieve U)
    (hR : R.functorPushforward (schemeEtaleComparisonFunctor S) ∈
      schemeObjectSite (schemeStack S).toSchPseudofunctor
        ((schemeEtaleComparisonFunctor S).obj U)) :
    R ∈ S.smallEtaleTopology U := by
  have hFF := schemeEtaleComparison_fullyFaithful S
  obtain ⟨ι, V, f, hmem, hcover⟩ :=
    schemeEtaleComparison_coveringSieve_hasSmallEtaleFamily S U R hR
  have hRfamily : ∀ i, R (f i) := by
    intro i
    exact (@Sieve.mem_functorPushforward_iff_of_full_of_faithful
      _ _ _ _ (schemeEtaleComparisonFunctor S) hFF.2 hFF.1 U (V i) R (f i)).mp (hmem i)
  refine S.smallEtaleTopology.superset_covering ?_
    ((AlgebraicGeometry.Scheme.ofArrows_mem_smallEtaleTopology_iff f).2 hcover)
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact hRfamily


end HodgeAtoms.Stack
