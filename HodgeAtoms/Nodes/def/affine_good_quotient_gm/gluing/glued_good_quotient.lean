module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.Restrict
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.glued_target
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.local_on_target
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.good_quotient_factorization.c.global_invariants
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_good_quotient
import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-!
# Gluing affine good quotients

If a scheme with an action of `G` is covered by invariant opens with affine good quotients onto
affine schemes, and the intersections of two of these opens are saturated in both, then the
quotients glue to an affine good quotient of the whole scheme. Invariant morphisms to a base that
factor through the quotients of the opens factor through the glued quotient.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

universe u

namespace HodgeAtoms

/-- A surjective morphism of schemes that is injective on sections is an epimorphism. -/
theorem epi_of_surjective_of_injective_app {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f]
    (hf : ∀ O : Y.Opens, Function.Injective (f.app O)) : Epi f := by
  constructor
  intro Z g k hgk
  have hbase : g.base = k.base := by
    ext y
    obtain ⟨x, rfl⟩ := f.surjective y
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hgk]
  refine Scheme.Hom.ext hbase fun U => ?_
  have hV : k ⁻¹ᵁ U = g ⁻¹ᵁ U := by
    ext y
    change k y ∈ U ↔ g y ∈ U
    rw [show g y = k y from congrArg (fun h : Y.toTopCat ⟶ Z.toTopCat => h y) hbase]
  have hcongr : ∀ {a b : X ⟶ Z} (_ : a = b) (h1 : f ⁻¹ᵁ k ⁻¹ᵁ U ≤ a ⁻¹ᵁ U)
      (h2 : f ⁻¹ᵁ k ⁻¹ᵁ U ≤ b ⁻¹ᵁ U), a.appLE U _ h1 = b.appLE U _ h2 := by
    intro a b hab h1 h2
    subst hab
    rfl
  ext s
  apply hf (k ⁻¹ᵁ U)
  have h1 : g.app U ≫ Y.presheaf.map (homOfLE hV.le).op = g.appLE U (k ⁻¹ᵁ U) hV.le := rfl
  have h2 : g.appLE U (k ⁻¹ᵁ U) hV.le ≫ f.app (k ⁻¹ᵁ U) = k.app U ≫ f.app (k ⁻¹ᵁ U) := by
    rw [Scheme.Hom.app_eq_appLE f, Scheme.Hom.app_eq_appLE k, Scheme.Hom.appLE_comp_appLE,
      Scheme.Hom.appLE_comp_appLE]
    exact hcongr hgk _ _
  rw [← h1] at h2
  exact ConcreteCategory.congr_hom h2 s

/-- The restriction, over an open of the target, of a surjective morphism of schemes that is
injective on sections is an epimorphism. -/
private theorem epi_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) [Surjective f]
    (hf : ∀ O : Y.Opens, Function.Injective (f.app O)) (V : Y.Opens) : Epi (f ∣_ V) := by
  have hsurjV : Surjective (f ∣_ V) := by
    refine ⟨fun y => ?_⟩
    obtain ⟨x, hx⟩ := f.surjective (V.ι y)
    have hxV : x ∈ f ⁻¹ᵁ V := by
      change f x ∈ V
      rw [hx]
      exact y.2
    let s : (f ⁻¹ᵁ V).toScheme := ⟨x, hxV⟩
    have hs : V.ι ((f ∣_ V) s) = f ((f ⁻¹ᵁ V).ι s) := by
      rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
    exact ⟨s, V.ι.isOpenEmbedding.injective (hs.trans hx)⟩
  refine epi_of_surjective_of_injective_app _ fun O a b hab => hf (V.ι ''ᵁ O) ?_
  rw [morphismRestrict_app] at hab
  exact (ConcreteCategory.bijective_of_isIso (X.presheaf.map
    (eqToHom (image_morphismRestrict_preimage f V O)).op)).injective hab

/-- An invariant morphism to an affine scheme factors through an affine good quotient. -/
theorem exists_factor_of_isAffine {S : Scheme.{u}} (G Y Q Z : Over S) [GrpObj G]
    [IsAffine Z.left] (act : ModObj G Y) (q : Y ⟶ Q) (hq : act.smul ≫ q = snd G Y ≫ q)
    (hgood : affineGoodQuotient G Y Q act q hq) (f : Y ⟶ Z)
    (hf : act.smul ≫ f = snd G Y ≫ f) : ∃ t : Q.left ⟶ Z.left, q.left ≫ t = f.left := by
  obtain ⟨φ, hφ⟩ := (goodQuotientGlobalInvariants G Y Q act q hq hgood).2 Z f hf
  refine ⟨Q.left.toSpecΓ ≫ Spec.map φ ≫ Z.left.isoSpec.inv, ?_⟩
  rw [Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp_assoc, hφ,
    ← Scheme.toSpecΓ_naturality_assoc]
  exact (congrArg (f.left ≫ ·) Z.left.isoSpec.hom_inv_id).trans (Category.comp_id _)

/-- Let `W` be a scheme over `S` with an action of `G`, covered by opens `U i` with compatible
actions and affine good quotients `q i : U i ⟶ N i` onto affine schemes. If each intersection of
`U i` and `U j` is the preimage of an affine open of `N i`, then the `N i` glue to an affine good
quotient of `W`. A morphism `π : W ⟶ B` whose restrictions factor through the `q i` factors through
the glued quotient. -/
theorem exists_affineGoodQuotient_of_openCover {S : Scheme.{u}} (G W : Over S) [GrpObj G]
    [ModObj G W] {I : Type u} (U : I → W.left.Opens) (hU : ∀ z, ∃ i, z ∈ U i)
    (act : ∀ i, ModObj G (Over.mk ((U i).ι ≫ W.hom)))
    (hact : ∀ i, let := act i
      IsModHom G (Over.homMk (U i).ι rfl : Over.mk ((U i).ι ≫ W.hom) ⟶ W))
    (N : I → Over S) [∀ i, IsAffine (N i).left]
    (q : ∀ i, Over.mk ((U i).ι ≫ W.hom) ⟶ N i)
    (hq : ∀ i, (act i).smul ≫ q i = snd G (Over.mk ((U i).ι ≫ W.hom)) ≫ q i)
    (hgood : ∀ i, affineGoodQuotient G (Over.mk ((U i).ι ≫ W.hom)) (N i) (act i) (q i) (hq i))
    (hsat : ∀ i j, ∃ O : (N i).left.Opens, IsAffineOpen O ∧
      (q i).left ⁻¹ᵁ O = (U i).ι ⁻¹ᵁ U j)
    (B : Over S) (π : W ⟶ B) (ρ : ∀ i, N i ⟶ B)
    (hρ : ∀ i, q i ≫ ρ i = (Over.homMk (U i).ι rfl : Over.mk ((U i).ι ≫ W.hom) ⟶ W) ≫ π) :
    ∃ (Y : Over S) (p : W ⟶ Y) (hp : γ[G, W] ≫ p = snd G W ≫ p) (r : Y ⟶ B) (jN : ∀ i, N i ⟶ Y),
      affineGoodQuotient G W Y inferInstance p hp ∧ p ≫ r = π ∧ (∀ i, jN i ≫ r = ρ i) ∧
      (∀ i, IsOpenImmersion (jN i).left) ∧
      (∀ i, IsPullback (q i).left (U i).ι (jN i).left p.left) ∧
      ∀ z : Y.left, ∃ i c, (jN i).left c = z := by
  let κ : ∀ i, Over.mk ((U i).ι ≫ W.hom) ⟶ W := fun i => Over.homMk (U i).ι rfl
  have hκmono : ∀ i, Mono (κ i) := fun i => Over.mono_of_mono_left (κ i)
  have hκ : ∀ i, (act i).smul ≫ κ i = (G ◁ κ i) ≫ γ[G, W] := by
    intro i
    let := act i
    have := hact i
    exact IsModHom.smul_hom (f := κ i)
  have hglue : ∀ i j, ∃ O : (N i).left.Opens, (q i).left ⁻¹ᵁ O = (U i).ι ⁻¹ᵁ U j ∧
      ∃ t : O.toScheme ⟶ (N j).left,
        ∀ w : ((q i).left ⁻¹ᵁ O).toScheme ⟶ (U j).toScheme,
          w ≫ (U j).ι = ((q i).left ⁻¹ᵁ O).ι ≫ (U i).ι → ((q i).left ∣_ O) ≫ t = w ≫ (q j).left := by
    intro i j
    obtain ⟨O, hOa, hO⟩ := hsat i j
    refine ⟨O, hO, ?_⟩
    obtain ⟨act', iY, iQ, q', hq', hiY, hiQ, hmod, hcompat, hq'left, hsmul⟩ :=
      modObjRestrict_openPreimage G _ (N i) (act i) (q i) (hq i) O
    have hgood' := affineGoodQuotient_restrict_preimage G _ (N i) (act i) (q i) (hq i) (hgood i) O
      hOa act' iY hiY iQ hiQ q' hq' hmod hcompat hq'left
    let w₀ : ((q i).left ⁻¹ᵁ O).toScheme ⟶ (U j).toScheme :=
      IsOpenImmersion.lift (U j).ι (((q i).left ⁻¹ᵁ O).ι ≫ (U i).ι) (by
        rintro _ ⟨s, rfl⟩
        rw [Scheme.Opens.range_ι]
        have hs : s.1 ∈ (U i).ι ⁻¹ᵁ U j := hO.le s.2
        exact hs)
    have hw₀ : w₀ ≫ (U j).ι = ((q i).left ⁻¹ᵁ O).ι ≫ (U i).ι := IsOpenImmersion.lift_fac _ _ _
    let w : Over.mk (((q i).left ⁻¹ᵁ O).ι ≫ (Over.mk ((U i).ι ≫ W.hom)).hom) ⟶
        Over.mk ((U j).ι ≫ W.hom) := Over.homMk w₀ (by
      change w₀ ≫ (U j).ι ≫ W.hom = ((q i).left ⁻¹ᵁ O).ι ≫ (U i).ι ≫ W.hom
      rw [← Category.assoc, hw₀, Category.assoc])
    have hw : w ≫ κ j = iY ≫ κ i := by
      apply Over.OverMorphism.ext
      rw [Over.comp_left, Over.comp_left, hiY]
      exact hw₀
    have hwsmul : act'.smul ≫ w = (G ◁ w) ≫ (act j).smul := by
      have := hκmono j
      rw [← cancel_mono (κ j), Category.assoc, Category.assoc, hw, hκ, ← Category.assoc, hsmul,
        Category.assoc, hκ, ← Category.assoc, ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
        ← MonoidalCategory.whiskerLeft_comp, hw]
    obtain ⟨t, ht⟩ := exists_factor_of_isAffine G _ _ (N j) act' q' hq' hgood' (w ≫ q j) (by
      rw [← Category.assoc, hwsmul, Category.assoc, hq, ← Category.assoc, ← Category.assoc,
        whiskerLeft_snd])
    refine ⟨t, fun w₁ hw₁ => ?_⟩
    have h1 : w₁ = w₀ := by
      rw [← cancel_mono (U j).ι, hw₁, hw₀]
    rw [h1, ← hq'left]
    exact ht
  have hepi : ∀ i (V : (N i).left.Opens), Epi ((q i).left ∣_ V) := by
    intro i V
    let := act i
    have := (hgood i).2.1
    exact epi_morphismRestrict (q i).left (fun O => (affineGoodQuotient_sectionwise G _ (N i) (q i)
      (congrArg Over.Hom.left (hq i)) (hgood i) O).1) V
  obtain ⟨Y, y, p, jN, hjN, hpy, hjNy, hpb, hcov⟩ := exists_glued_target π.left U hU
    (fun i => (N i).left) (fun i => (ρ i).left) (fun i => (q i).left)
    (fun i => congrArg Over.Hom.left (hρ i))
    (fun i => (hgood i).2.1) hepi hglue
  let P : W ⟶ Over.mk (y ≫ B.hom) := Over.homMk p (by
    change p ≫ y ≫ B.hom = W.hom
    rw [← Category.assoc, hpy, Over.w])
  let J : ∀ i, N i ⟶ Over.mk (y ≫ B.hom) := fun i => Over.homMk (jN i) (by
    change jN i ≫ y ≫ B.hom = (N i).hom
    rw [← Category.assoc, hjNy, Over.w])
  have hJ : ∀ i, κ i ≫ P = q i ≫ J i := fun i => Over.OverMorphism.ext (hpb i).w.symm
  have hinv : γ[G, W] ≫ P = snd G W ≫ P := by
    let 𝒰 : W.left.OpenCover := Scheme.Cover.mkOfCovers I (fun i => (U i).toScheme)
      (fun i => (U i).ι) (fun z => (hU z).imp fun _ hi => ⟨⟨z, hi⟩, rfl⟩) (fun _ => inferInstance)
    apply Over.OverMorphism.ext
    have hloc : ∀ i : I, pullback.fst (snd G W).left (U i).ι ≫ (γ[G, W] ≫ P).left =
        pullback.fst (snd G W).left (U i).ι ≫ (snd G W ≫ P).left := by
      intro i
      let A : Over S := Over.mk (pullback.fst (snd G W).left (U i).ι ≫ (G ⊗ W).hom)
      let a : A ⟶ G ⊗ W := Over.homMk (pullback.fst (snd G W).left (U i).ι) rfl
      let b : A ⟶ Over.mk ((U i).ι ≫ W.hom) :=
        Over.homMk (pullback.snd (snd G W).left (U i).ι) (by
          change pullback.snd (snd G W).left (U i).ι ≫ (U i).ι ≫ W.hom =
            pullback.fst (snd G W).left (U i).ι ≫ (G ⊗ W).hom
          rw [← Category.assoc, ← pullback.condition, Category.assoc, Over.w])
      have hab : b ≫ κ i = a ≫ snd G W := Over.OverMorphism.ext pullback.condition.symm
      let c : A ⟶ G ⊗ Over.mk ((U i).ι ≫ W.hom) := lift (a ≫ fst G W) b
      have hc : c ≫ (G ◁ κ i) = a := by
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [Category.assoc, whiskerLeft_fst, lift_fst]
        · rw [Category.assoc, whiskerLeft_snd, ← Category.assoc, lift_snd, hab]
      have h : a ≫ γ[G, W] ≫ P = a ≫ snd G W ≫ P := by
        rw [← hc, Category.assoc, Category.assoc, ← Category.assoc (G ◁ κ i), ← hκ,
          Category.assoc, hJ, ← Category.assoc (act i).smul, hq, ← Category.assoc (G ◁ κ i),
          whiskerLeft_snd, Category.assoc, Category.assoc, hJ]
      exact congrArg Over.Hom.left h
    exact Scheme.Cover.hom_ext (𝒰.pullback₁ (snd G W).left) _ _ hloc
  have hJopen : ∀ i, IsOpenImmersion (J i).left := hjN
  exact ⟨Over.mk (y ≫ B.hom), P, hinv, Over.homMk y rfl, J,
    affineGoodQuotient_of_openCover G P hinv _ N act q hq hgood κ hact J hcov hpb,
    Over.OverMorphism.ext hpy, fun i => Over.OverMorphism.ext (hjNy i), hJopen, hpb, hcov⟩

end HodgeAtoms
