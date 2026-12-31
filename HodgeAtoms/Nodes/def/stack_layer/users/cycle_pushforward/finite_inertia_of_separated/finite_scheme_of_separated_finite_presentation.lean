module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation.affine_finite_etale_equiv_rel_integral_orbits
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation.affine_finite_etale_local_target_basis
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation.affine_finite_etale_quotient_of_local_target_basis
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation.scheme_iso_of_shared_kernel_pair_fppf
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Sites.Fpqc

/-!
# Finite scheme representability from a finite étale presentation over an affine base

Over an affine scheme `V`, a separated algebraic space `p : G ⟶ h_V` admitting an étale
presentation finite over `V` is representable by a scheme finite over `V`.
The finite locally free equivalence-relation quotient is Stacks Project, Proposition 39.23.9
(Tag 03BM) and Section 66.14 (Tags 07S5/07S6); see `stacks_excerpt_03BM_07S5.txt`.
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.FiniteInertiaOfSeparated

universe u

/-- Over an affine scheme `V`, a separated algebraic space `p : G ⟶ h_V` that admits an étale
presentation finite over `V` is representable by a scheme `Z` finite over `V`
(Stacks Project, Proposition 39.23.9, Tag 03BM). -/
@[blueprint "finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation"]
theorem finite_scheme_of_separated_finite_presentation {V : Scheme.{u}} [IsAffine V]
    {G : SchemePresheaf.{u}} (hG : IsAlgebraicSpace G) (p : G ⟶ yoneda.obj V)
    (hSep : IsSeparatedHom p) (hFin : HoldsViaSome @IsFinite p) :
    ∃ (Z : Scheme.{u}) (f : Z ⟶ V) (e : yoneda.obj Z ≅ G),
      IsFinite f ∧ e.hom ≫ p = yoneda.map f := by
  obtain ⟨π, hπfin⟩ := hFin
  set U : Scheme.{u} := π.U
  set g : U ⟶ V := yoneda.preimage (π.a ≫ p)
  have : IsFinite g := hπfin
  have hg_map : yoneda.map g = π.a ≫ p := yoneda.map_preimage (π.a ≫ p)
  have : IsAffine U := isAffine_of_isAffineHom g
  let hr := π.isEtaleAtlas.relativelyRepresentable
  set R : Scheme.{u} := hr.pullback π.a
  set t : R ⟶ U := yoneda.preimage (hr.fst π.a)
  set s : R ⟶ U := hr.snd π.a
  have ht_map : yoneda.map t = hr.fst π.a := yoneda.map_preimage (hr.fst π.a)
  have hpb : IsPullback (yoneda.map t) (yoneda.map s) π.a π.a := by
    rw [ht_map]
    exact hr.isPullback π.a
  -- Step 1: `s, t : R ⟶ U` is an étale equivalence relation.
  have hRel : EtaleEquivRel s t := by
    have : Etale s := π.isEtaleAtlas.etale_snd π.a
    have hsw : yoneda.map s ≫ π.a = yoneda.map t ≫ π.a := hpb.w.symm
    let sw : R ⟶ R := hr.lift (yoneda.map s) t hsw
    have hsw_t : sw ≫ t = s := yoneda.map_injective (by
      rw [Functor.map_comp, ht_map, hr.lift_fst])
    have hsw_s : sw ≫ s = t := hr.lift_snd (yoneda.map s) t hsw
    have hsw_sw : sw ≫ sw = 𝟙 R := hr.hom_ext
      (by rw [Functor.map_comp, Category.assoc, ← ht_map, ← Functor.map_comp, hsw_t,
        ← Functor.map_comp, hsw_s]; simp)
      (by rw [Category.assoc, hsw_s, hsw_t, Category.id_comp])
    have : IsIso sw := ⟨⟨sw, hsw_sw, hsw_sw⟩⟩
    have : Etale t := by rw [← hsw_s]; infer_instance
    refine ⟨?_, ‹_›, ‹_›⟩
    rw [TauCeti.CategoryTheory.isEquivalenceRelation_iff]
    refine ⟨⟨fun {T} f₁ f₂ h₁ h₂ => hr.hom_ext ?_ h₂⟩, fun T => ?_⟩
    · rw [← ht_map, ← Functor.map_comp, ← Functor.map_comp, h₁]
    · have hiff : ∀ u₁ u₂ : T ⟶ U,
          TauCeti.CategoryTheory.Rel.ofPairHom t s T u₁ u₂ ↔
            yoneda.map u₁ ≫ π.a = yoneda.map u₂ ≫ π.a := by
        intro u₁ u₂
        rw [TauCeti.CategoryTheory.Rel.ofPairHom_iff]
        constructor
        · rintro ⟨r, rfl, rfl⟩
          rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hpb.w]
        · intro h
          refine ⟨hr.lift (yoneda.map u₁) u₂ h, ?_, hr.lift_snd _ _ h⟩
          exact yoneda.map_injective (by rw [Functor.map_comp, ht_map, hr.lift_fst])
      exact
        { refl := fun u => (hiff u u).2 rfl
          symm := fun h => (hiff _ _).2 ((hiff _ _).1 h).symm
          trans := fun h₁ h₂ => (hiff _ _).2 (((hiff _ _).1 h₁).trans ((hiff _ _).1 h₂)) }
  -- Step 2: `s ≫ g = t ≫ g` and `j : R ⟶ U ×_V U` is a closed immersion.
  have hsg : s ≫ g = t ≫ g := yoneda.map_injective (by
    rw [Functor.map_comp, Functor.map_comp, hg_map, ← Category.assoc, ← Category.assoc, hpb.w])
  let j : R ⟶ pullback g g := pullback.lift t s hsg.symm
  have hj_closed : IsClosedImmersion j := by
    let φ : yoneda.obj (pullback g g) ⟶ pullback p p :=
      pullback.lift (yoneda.map (pullback.fst g g) ≫ π.a) (yoneda.map (pullback.snd g g) ≫ π.a)
        (by rw [Category.assoc, Category.assoc, ← hg_map, ← Functor.map_comp, ← Functor.map_comp,
          pullback.condition])
    have hw : (yoneda.map t ≫ π.a) ≫ pullback.diagonal p = yoneda.map j ≫ φ := by
      apply pullback.hom_ext
      · simp only [Category.assoc, pullback.diagonal_fst, Category.comp_id, φ, pullback.lift_fst,
          ← Functor.map_comp_assoc, j]
      · simp only [Category.assoc, pullback.diagonal_snd, Category.comp_id, φ, pullback.lift_snd,
          ← Functor.map_comp_assoc, j, hpb.w]
    have hpb_diag : IsPullback (yoneda.map t ≫ π.a) (yoneda.map j) (pullback.diagonal p) φ := by
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw ?_ ?_ ?_ ?_)
      · intro c
        have h1 : (c.snd ≫ yoneda.map (pullback.fst g g)) ≫ π.a = c.fst := by
          have := congr_arg (· ≫ pullback.fst p p) c.condition
          simpa [φ] using this.symm
        have h2 : (c.snd ≫ yoneda.map (pullback.snd g g)) ≫ π.a = c.fst := by
          have := congr_arg (· ≫ pullback.snd p p) c.condition
          simpa [φ] using this.symm
        exact hpb.lift (c.snd ≫ yoneda.map (pullback.fst g g))
          (c.snd ≫ yoneda.map (pullback.snd g g)) (h1.trans h2.symm)
      · intro c
        have h1 : (c.snd ≫ yoneda.map (pullback.fst g g)) ≫ π.a = c.fst := by
          have := congr_arg (· ≫ pullback.fst p p) c.condition
          simpa [φ] using this.symm
        rw [← Category.assoc, hpb.lift_fst, h1]
      · intro c
        have hpb_gg : IsPullback (yoneda.map (pullback.fst g g)) (yoneda.map (pullback.snd g g))
            (yoneda.map g) (yoneda.map g) :=
          (IsPullback.of_hasPullback g g).map yoneda
        apply hpb_gg.hom_ext
        · simp only [Category.assoc, ← Functor.map_comp, j, pullback.lift_fst, hpb.lift_fst]
        · simp only [Category.assoc, ← Functor.map_comp, j, pullback.lift_snd, hpb.lift_snd]
      · intro c m hm₁ hm₂
        apply hpb.hom_ext
        · rw [hpb.lift_fst, ← hm₂, Category.assoc, ← Functor.map_comp, pullback.lift_fst]
        · rw [hpb.lift_snd, ← hm₂, Category.assoc, ← Functor.map_comp, pullback.lift_snd]
    exact hSep.property φ (yoneda.map t ≫ π.a) j hpb_diag
  have : IsClosedImmersion j := hj_closed
  have : IsAffine (pullback g g) := inferInstance
  have : IsAffine R := isAffine_of_isAffineHom j
  have : IsFinite j := inferInstance
  have : IsFinite t := by
    have : j ≫ pullback.fst g g = t := pullback.lift_fst t s hsg.symm
    rw [← this]; infer_instance
  have : IsFinite s := by
    have : j ≫ pullback.snd g g = s := pullback.lift_snd t s hsg.symm
    rw [← this]; infer_instance
  -- Step 3: `t#(Γ(U, ⊤))` spans `Γ(R, ⊤)` over `s#(Γ(U, ⊤))`.
  have hGen : letI : Algebra Γ(U, ⊤) Γ(R, ⊤) := (s.appTop).hom.toAlgebra
      Submodule.span Γ(U, ⊤) (Set.range (t.appTop).hom) = ⊤ := by
    let : Algebra Γ(U, ⊤) Γ(R, ⊤) := (s.appTop).hom.toAlgebra
    let : Algebra Γ(V, ⊤) Γ(U, ⊤) := (g.appTop).hom.toAlgebra
    have hj_surj : Function.Surjective j.appTop :=
      (IsClosedImmersion.isAffine_surjective_of_isAffine (f := j)).2
    let gAlg : Γ(V, ⊤) ⟶ Γ(U, ⊤) := CommRingCat.ofHom (algebraMap Γ(V, ⊤) Γ(U, ⊤))
    have hgAlg : gAlg = g.appTop := rfl
    have hnat_g : g ≫ V.isoSpec.hom = U.isoSpec.hom ≫ Spec.map gAlg := by
      rw [hgAlg]; exact (Scheme.isoSpec_hom_naturality g).symm
    have hnat_g_inv : Spec.map gAlg ≫ V.isoSpec.inv = U.isoSpec.inv ≫ g := by
      rw [Iso.comp_inv_eq, Category.assoc, hnat_g, Iso.inv_hom_id_assoc]
    let e_iso : pullback g g ≅ pullback (Spec.map gAlg) (Spec.map gAlg) :=
      { hom := pullback.lift (pullback.fst g g ≫ U.isoSpec.hom) (pullback.snd g g ≫ U.isoSpec.hom)
          (by rw [Category.assoc, Category.assoc, ← hnat_g, ← Category.assoc, ← Category.assoc,
            pullback.condition])
        inv := pullback.lift (pullback.fst _ _ ≫ U.isoSpec.inv) (pullback.snd _ _ ≫ U.isoSpec.inv)
          (by rw [Category.assoc, Category.assoc, ← hnat_g_inv, ← Category.assoc, ← Category.assoc,
            pullback.condition])
        hom_inv_id := by
          apply pullback.hom_ext <;> simp
        inv_hom_id := by
          apply pullback.hom_ext <;> simp }
    let e_spec : pullback (Spec.map gAlg) (Spec.map gAlg) ≅
        Spec (CommRingCat.of (TensorProduct Γ(V, ⊤) Γ(U, ⊤) Γ(U, ⊤))) :=
      pullbackSpecIso Γ(V, ⊤) Γ(U, ⊤) Γ(U, ⊤)
    let iso : pullback g g ≅ Spec (CommRingCat.of (TensorProduct Γ(V, ⊤) Γ(U, ⊤) Γ(U, ⊤))) :=
      e_iso ≪≫ e_spec
    let Ψ : TensorProduct Γ(V, ⊤) Γ(U, ⊤) Γ(U, ⊤) →+* Γ(R, ⊤) :=
      ((Scheme.ΓSpecIso (CommRingCat.of (TensorProduct Γ(V, ⊤) Γ(U, ⊤) Γ(U, ⊤)))).inv ≫
        (j ≫ iso.hom).appTop).hom
    have hΨ_surj : Function.Surjective Ψ := by
      have : IsIso iso.hom.appTop :=
        ⟨iso.inv.appTop,
          by rw [← Scheme.Hom.comp_appTop, iso.inv_hom_id, Scheme.Hom.id_appTop],
          by rw [← Scheme.Hom.comp_appTop, iso.hom_inv_id, Scheme.Hom.id_appTop]⟩
      have h1 : Function.Surjective
          (Scheme.ΓSpecIso (CommRingCat.of (TensorProduct Γ(V, ⊤) Γ(U, ⊤) Γ(U, ⊤)))).inv.hom :=
        (ConcreteCategory.bijective_of_isIso _).2
      have h2 : Function.Surjective iso.hom.appTop.hom :=
        (ConcreteCategory.bijective_of_isIso _).2
      have hcomp : (j ≫ iso.hom).appTop = iso.hom.appTop ≫ j.appTop :=
        Scheme.Hom.comp_appTop j iso.hom
      change Function.Surjective
        (((Scheme.ΓSpecIso _).inv ≫ (j ≫ iso.hom).appTop).hom)
      rw [hcomp]
      exact hj_surj.comp (h2.comp h1)
    have hΨ_left : ∀ x : Γ(U, ⊤), Ψ (x ⊗ₜ[Γ(V, ⊤)] 1) = (t.appTop).hom x := by
      intro x
      have hmap : (j ≫ iso.hom) ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeLeftRingHom (R := Γ(V, ⊤)) (A := Γ(U, ⊤)) (B := Γ(U, ⊤)))) =
          t ≫ U.isoSpec.hom := by
        calc
          (j ≫ iso.hom) ≫ Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeLeftRingHom (R := Γ(V, ⊤)) (A := Γ(U, ⊤)) (B := Γ(U, ⊤))))
              = j ≫ e_iso.hom ≫ (e_spec.hom ≫ Spec.map (CommRingCat.ofHom
                (Algebra.TensorProduct.includeLeftRingHom (R := Γ(V, ⊤)) (A := Γ(U, ⊤)) (B := Γ(U, ⊤))))) := by
            simp [iso]
          _ = j ≫ e_iso.hom ≫ pullback.fst (Spec.map gAlg) (Spec.map gAlg) := by
            rw [pullbackSpecIso_hom_fst]
          _ = j ≫ (pullback.fst g g ≫ U.isoSpec.hom) := by
            simp [e_iso]
          _ = (j ≫ pullback.fst g g) ≫ U.isoSpec.hom := (Category.assoc _ _ _).symm
          _ = t ≫ U.isoSpec.hom := by rw [pullback.lift_fst]
      have happ := congr_arg Scheme.Hom.appTop hmap
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at happ
      have hnat := congr_arg ((Scheme.ΓSpecIso Γ(U, ⊤)).inv ≫ ·) happ
      rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
        ← Category.assoc, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc] at hnat
      have h3 := congr_arg (fun f : Γ(U, ⊤) ⟶ Γ(R, ⊤) => f.hom x) hnat
      exact h3
    have hΨ_right : ∀ y : Γ(U, ⊤), Ψ (1 ⊗ₜ[Γ(V, ⊤)] y) = (s.appTop).hom y := by
      intro y
      have hmap : (j ≫ iso.hom) ≫ Spec.map (CommRingCat.ofHom
          (Algebra.TensorProduct.includeRight (R := Γ(V, ⊤)) (A := Γ(U, ⊤)) (B := Γ(U, ⊤)) :
            Γ(U, ⊤) →+* _)) =
          s ≫ U.isoSpec.hom := by
        calc
          (j ≫ iso.hom) ≫ Spec.map (CommRingCat.ofHom
              (Algebra.TensorProduct.includeRight (R := Γ(V, ⊤)) (A := Γ(U, ⊤)) (B := Γ(U, ⊤)) :
                Γ(U, ⊤) →+* _))
              = j ≫ e_iso.hom ≫ (e_spec.hom ≫ Spec.map (CommRingCat.ofHom
                (Algebra.TensorProduct.includeRight (R := Γ(V, ⊤)) (A := Γ(U, ⊤)) (B := Γ(U, ⊤)) :
                  Γ(U, ⊤) →+* _))) := by
            simp [iso]
          _ = j ≫ e_iso.hom ≫ pullback.snd (Spec.map gAlg) (Spec.map gAlg) := by
            rw [pullbackSpecIso_hom_snd]
          _ = j ≫ (pullback.snd g g ≫ U.isoSpec.hom) := by
            simp [e_iso]
          _ = (j ≫ pullback.snd g g) ≫ U.isoSpec.hom := (Category.assoc _ _ _).symm
          _ = s ≫ U.isoSpec.hom := by rw [pullback.lift_snd]
      have happ := congr_arg Scheme.Hom.appTop hmap
      rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at happ
      have hnat := congr_arg ((Scheme.ΓSpecIso Γ(U, ⊤)).inv ≫ ·) happ
      rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality, Category.assoc,
        ← Category.assoc, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop, Iso.inv_hom_id_assoc] at hnat
      have h3 := congr_arg (fun f : Γ(U, ⊤) ⟶ Γ(R, ⊤) => f.hom y) hnat
      exact h3
    refine top_unique fun b _ => ?_
    obtain ⟨z, rfl⟩ := hΨ_surj b
    refine TensorProduct.inductionOn
      (motive := fun z => Ψ z ∈ Submodule.span Γ(U, ⊤) (Set.range (t.appTop).hom)) z
      (fun x y => ?_) (fun z₁ z₂ hz₁ hz₂ => by
        rw [map_add]; exact Submodule.add_mem _ hz₁ hz₂)
    have hxy : x ⊗ₜ[Γ(V, ⊤)] y = (x ⊗ₜ[Γ(V, ⊤)] 1) * (1 ⊗ₜ[Γ(V, ⊤)] y) := by simp
    rw [hxy, map_mul, hΨ_left, hΨ_right, mul_comm]
    exact Submodule.smul_mem _ y (Submodule.subset_span ⟨x, rfl⟩)
  -- Step 4: Apply the affine finite étale quotient steps (Stacks 39.23.4, 39.23.6, 39.23.9).
  obtain ⟨hInt, _hSurj, hOrb⟩ := affine_finite_etale_equiv_rel_integral_orbits hRel
  have hLoc := affine_finite_etale_local_target_basis hRel hInt hOrb hGen
  obtain ⟨hFlat, hSurj_q, hLfp, hProj, hFF, hkp⟩ :=
    affine_finite_etale_quotient_of_local_target_basis hRel hLoc
  let C := RingHom.eqLocus (s.appTop).hom (t.appTop).hom
  let M : Scheme.{u} := Spec (CommRingCat.of C)
  let q : U ⟶ M := U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom C.subtype)
  have : Flat q := hFlat
  have : Surjective q := hSurj_q
  have : LocallyOfFinitePresentation q := hLfp
  -- Step 5: Identify `h_M ≅ G` via the shared fppf kernel pair `R`.
  obtain ⟨e, hqe⟩ := scheme_iso_of_shared_kernel_pair_fppf hG.isSheaf π.isEtaleAtlas hpb hkp
  -- Step 6: Factor `g : U ⟶ V` through `f : M ⟶ V`, check `e.hom ≫ p = h_f`, and prove `IsFinite f`.
  let φV : Γ(V, ⊤) →+* C := (g.appTop).hom.codRestrict C fun x => by
    change (s.appTop).hom ((g.appTop).hom x) = (t.appTop).hom ((g.appTop).hom x)
    have h1 : (s.appTop).hom ((g.appTop).hom x) = ((s ≫ g).appTop).hom x := by
      rw [Scheme.Hom.comp_appTop]; rfl
    have h2 : (t.appTop).hom ((g.appTop).hom x) = ((t ≫ g).appTop).hom x := by
      rw [Scheme.Hom.comp_appTop]; rfl
    rw [h1, h2, hsg]
  let f : M ⟶ V := Spec.map (CommRingCat.ofHom φV) ≫ V.isoSpec.inv
  have hqf : q ≫ f = g := by
    dsimp [q, f]
    rw [Category.assoc, ← Spec.map_comp_assoc]
    have hcomp : CommRingCat.ofHom φV ≫ CommRingCat.ofHom C.subtype = g.appTop := by
      ext x; rfl
    rw [hcomp]
    simp [Scheme.isoSpec_hom_naturality_assoc]
  have hep : e.hom ≫ p = yoneda.map f := by
    have hq_eq : yoneda.map q ≫ (e.hom ≫ p) = yoneda.map q ≫ yoneda.map f := by
      rw [← Category.assoc, hqe, ← hg_map, ← Functor.map_comp, hqf]
    ext T y
    cases T with | op T =>
    let w₁ : pullback q y ⟶ U := pullback.fst q y
    let w₂ : pullback q y ⟶ T := pullback.snd q y
    have hV_sheaf := (IsAlgebraicSpace.yoneda_obj V).isSheaf
    have hsh : Presieve.IsSheafFor (yoneda.obj V) (Presieve.singleton w₂) := by
      rw [Presieve.isSheafFor_iff_generate]
      exact hV_sheaf.isSheafFor _
        (Precoverage.generate_mem_toGrothendieck w₂.singleton_mem_fppfPrecoverage)
    have hsh' := (Presieve.isSheafFor_singleton).1 hsh
    have h1 : w₂ ≫ (e.hom ≫ p).app (Opposite.op T) y = w₁ ≫ g := by
      have hnat := congrArg (fun f => f y) ((e.hom ≫ p).naturality w₂.op)
      have h3 := congrArg (fun f => f w₁) (NatTrans.congr_app hq_eq (Opposite.op (pullback q y)))
      change (yoneda.obj V).map w₂.op ((e.hom ≫ p).app (Opposite.op T) y) = w₁ ≫ g
      have hnat' : (yoneda.obj V).map w₂.op ((e.hom ≫ p).app (Opposite.op T) y) =
          (e.hom ≫ p).app (Opposite.op (pullback q y)) (w₂ ≫ y) := hnat.symm
      rw [hnat', ← pullback.condition]
      have h4 : (e.hom ≫ p).app (Opposite.op (pullback q y)) (w₁ ≫ q) =
          (yoneda.map q ≫ (e.hom ≫ p)).app (Opposite.op (pullback q y)) w₁ := rfl
      rw [h4, h3]
      change w₁ ≫ q ≫ f = w₁ ≫ g
      rw [hqf]
    have h2 : w₂ ≫ (yoneda.map f).app (Opposite.op T) y = w₁ ≫ g := by
      change w₂ ≫ (y ≫ f) = w₁ ≫ g
      rw [← Category.assoc, ← pullback.condition, Category.assoc, hqf]
    exact (hsh' (w₁ ≫ g) fun {Z} p₁ p₂ hp => by
      change p₁ ≫ (w₁ ≫ g) = p₂ ≫ (w₁ ≫ g)
      rw [← h2, ← Category.assoc, ← Category.assoc, hp]).unique h1 h2
  have hf_fin : IsFinite f := by
    have : IsFinite (Spec.map (CommRingCat.ofHom φV)) := by
      rw [IsFinite.SpecMap_iff]
      change φV.Finite
      let : Algebra C Γ(U, ⊤) := C.subtype.toAlgebra
      let : Algebra Γ(V, ⊤) C := φV.toAlgebra
      let : Algebra Γ(V, ⊤) Γ(U, ⊤) := (g.appTop).hom.toAlgebra
      have : IsScalarTower Γ(V, ⊤) C Γ(U, ⊤) :=
        IsScalarTower.of_algebraMap_eq fun _ => rfl
      have : Module.Projective C Γ(U, ⊤) := hProj
      have : Module.FaithfullyFlat C Γ(U, ⊤) := hFF
      have : Module.Finite Γ(V, ⊤) Γ(U, ⊤) := by
        have hg_fin : (g.appTop).hom.Finite := by
          have h := IsFinite.SpecMap_iff (f := g.appTop)
          have : IsFinite (Spec.map g.appTop) := by
            have hnat : Spec.map g.appTop = U.isoSpec.inv ≫ g ≫ V.isoSpec.hom := by
              rw [← Scheme.isoSpec_hom_naturality g, Iso.inv_hom_id_assoc]
            rw [hnat]; infer_instance
          exact h.1 inferInstance
        exact hg_fin
      -- Trace-ideal proof: since `Γ(U, ⊤)` is projective and faithfully flat over `C`,
      -- `C` is a quotient of a finite power of `Γ(U, ⊤)` as a `Γ(V, ⊤)`-module.
      let I : Ideal C := Ideal.span {c : C | ∃ (ψ : Γ(U, ⊤) →ₗ[C] C) (a : Γ(U, ⊤)), ψ a = c}
      have hI_top : I = ⊤ := by
        by_contra hne
        obtain ⟨m, hm, hIm⟩ := Ideal.exists_le_maximal I hne
        have hmA : m • (⊤ : Submodule C Γ(U, ⊤)) ≠ ⊤ :=
          ((Module.FaithfullyFlat.iff_flat_and_proper_ideal C Γ(U, ⊤)).1 hFF).2 m hm.ne_top
        have ⟨a, ha⟩ : ∃ a : Γ(U, ⊤), a ∉ m • (⊤ : Submodule C Γ(U, ⊤)) := by
          by_contra hall
          push Not at hall
          apply hmA
          exact top_unique fun x _ => hall x
        obtain ⟨i, hpi⟩ := Module.projective_def'.1 hProj
        have ha_eq : a = ∑ k ∈ (i a).support, (i a k) • k := by
          conv_lhs => rw [← LinearMap.id_apply (R := C) a, ← hpi]
          simp [Finsupp.linearCombination_apply, Finsupp.sum]
        have hex : ∃ k ∈ (i a).support, i a k ∉ m := by
          by_contra hall
          push Not at hall
          apply ha
          rw [ha_eq]
          refine Submodule.sum_mem _ fun k hk => ?_
          exact Submodule.smul_mem_smul (hall k hk) trivial
        obtain ⟨k, _, hk⟩ := hex
        have hmem : i a k ∈ I := Ideal.subset_span ⟨(Finsupp.lapply k).comp i, a, rfl⟩
        exact hk (hIm hmem)
      have h1 : (1 : C) ∈ I := by rw [hI_top]; trivial
      rw [Submodule.mem_span_set] at h1
      obtain ⟨c, hc_supp, hc_sum⟩ := h1
      have hpair : ∀ x ∈ c.support, ∃ (ψ : Γ(U, ⊤) →ₗ[C] C) (a : Γ(U, ⊤)), ψ a = x :=
        fun x hx => hc_supp hx
      choose ψ a hψa using hpair
      let Φ : (c.support → Γ(U, ⊤)) →ₗ[Γ(V, ⊤)] C :=
        ∑ x : c.support, (ψ x.1 x.2).restrictScalars Γ(V, ⊤) ∘ₗ
          LinearMap.proj (R := Γ(V, ⊤)) (φ := fun _ : c.support => Γ(U, ⊤)) x
      have hΦ_surj : Function.Surjective Φ := by
        intro r
        refine ⟨fun x => (r * c x.1) • a x.1 x.2, ?_⟩
        simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
          LinearMap.proj_apply, map_smul, smul_eq_mul, hψa]
        calc
          ∑ x : c.support, r * c x.1 * x.1 = r * ∑ x ∈ c.support, c x * x := by
            rw [Finset.mul_sum, Finset.sum_coe_sort c.support (fun x => r * c x * x)]
            refine Finset.sum_congr rfl fun x _ => ?_
            ring
          _ = r * 1 := by
            rw [← hc_sum, Finsupp.sum]
            simp [smul_eq_mul]
          _ = r := mul_one r
      exact Module.Finite.of_surjective Φ hΦ_surj
    dsimp [f]; infer_instance
  exact ⟨M, f, e, hf_fin, hep⟩

end HodgeAtoms.Stack.FiniteInertiaOfSeparated
