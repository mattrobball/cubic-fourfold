module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_functor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.covering_sieve_epimorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.global_coproduct_epimorphism
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import Mathlib.CategoryTheory.Adjunction.PartialAdjoint
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.CategoryTheory.Sites.LocallySurjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation.api

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

namespace SimplicialSpaceEtaleSite

variable (D : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u})


/-- Restricting a sheaf on the total étale site of `D` along `degreeInclusion D n` gives a sheaf
on the small étale site of `D_n`. -/
theorem degreeInclusion_isSheaf (n : SemiSimplexCategoryᵒᵖ)
    (H : Sheaf (topology D) (Type (u + 1))) :
    Presheaf.IsSheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      ((degreeInclusion D n).op ⋙ H.obj) := by
  let K := topology D
  -- Auxiliary lemmas (same as in covering_sieve_epimorphism) for pullback of points and étale maps.
  have isSpecOfField_subsingleton :
      ∀ {S₀ : AlgebraicGeometry.Scheme.{u}}, IsSpecOfField S₀ → Subsingleton S₀ ∧ Nonempty S₀ := by
    intro S₀ hS₀
    obtain ⟨K₀, hK₀, ⟨e⟩⟩ := hS₀
    let _ := hK₀.toField
    let e : S₀ ≅ AlgebraicGeometry.Spec (CommRingCat.of K₀) := e
    refine ⟨⟨fun x y => ?_⟩, ⟨e.inv default⟩⟩
    rw [← AlgebraicGeometry.Scheme.hom_inv_apply e x,
      ← AlgebraicGeometry.Scheme.hom_inv_apply e y,
      Subsingleton.elim (e.hom x) (e.hom y)]
  have pointsRel_trans :
      ∀ {Y : SchemePresheaf.{u}} {a₀ b₀ c₀ : FieldPoint Y},
        (∃ (L : AlgebraicGeometry.Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a₀.S) (j : L ⟶ b₀.S),
          Y.map i.op a₀.x = Y.map j.op b₀.x) →
        (∃ (L : AlgebraicGeometry.Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ b₀.S) (j : L ⟶ c₀.S),
          Y.map i.op b₀.x = Y.map j.op c₀.x) →
        ∃ (L : AlgebraicGeometry.Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a₀.S) (j : L ⟶ c₀.S),
          Y.map i.op a₀.x = Y.map j.op c₀.x := by
    intro Y a₀ b₀ c₀ ⟨L1, hL1, i1, j1, e1⟩ ⟨L2, hL2, i2, j2, e2⟩
    let pt1 : L1 := Classical.choice (isSpecOfField_subsingleton hL1).2
    let pt2 : L2 := Classical.choice (isSpecOfField_subsingleton hL2).2
    have hpt : j1 pt1 = i2 pt2 :=
      @Subsingleton.elim _ (isSpecOfField_subsingleton b₀.isSpecOfField).1 _ _
    obtain ⟨z, -, -⟩ := AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := j1) (g := i2) pt1 pt2 hpt
    let P := Limits.pullback j1 i2
    let t : AlgebraicGeometry.Spec (P.residueField z) ⟶ L1 :=
      P.fromSpecResidueField z ≫ Limits.pullback.fst j1 i2
    let s : AlgebraicGeometry.Spec (P.residueField z) ⟶ L2 :=
      P.fromSpecResidueField z ≫ Limits.pullback.snd j1 i2
    have hcomp : t ≫ j1 = s ≫ i2 := by
      simp [t, s, Category.assoc, Limits.pullback.condition]
    refine ⟨AlgebraicGeometry.Spec (P.residueField z),
      ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, t ≫ i1, s ≫ j2, ?_⟩
    calc Y.map (t ≫ i1).op a₀.x
        = Y.map t.op (Y.map i1.op a₀.x) := by simp [op_comp, Functor.map_comp]
      _ = Y.map t.op (Y.map j1.op b₀.x) := by rw [e1]
      _ = Y.map (t ≫ j1).op b₀.x := by simp [op_comp, Functor.map_comp]
      _ = Y.map (s ≫ i2).op b₀.x := by rw [hcomp]
      _ = Y.map s.op (Y.map i2.op b₀.x) := by simp [op_comp, Functor.map_comp]
      _ = Y.map s.op (Y.map j2.op c₀.x) := by rw [e2]
      _ = Y.map (s ≫ j2).op c₀.x := by simp [op_comp, Functor.map_comp]
  have points_pullback_lift :
      ∀ {P A B C : SchemePresheaf.{u}} {p₁ : P ⟶ A} {p₂ : P ⟶ B} {a₀ : A ⟶ C} {b₀ : B ⟶ C},
        IsPullback p₁ p₂ a₀ b₀ → ∀ (x : Points A) (y : Points B),
        Points.map a₀ x = Points.map b₀ y →
        ∃ z : Points P, Points.map p₁ z = x ∧ Points.map p₂ z = y := by
    intro P A B C p₁ p₂ a₀ b₀ hPB x y hxy
    induction x using Points.ind with
    | _ x =>
      induction y using Points.ind with
      | _ y =>
        have hEq : Equivalence (fun u v : FieldPoint C =>
            ∃ (L : AlgebraicGeometry.Scheme.{u}) (_ : IsSpecOfField L)
              (i : L ⟶ u.S) (j : L ⟶ v.S),
              C.map i.op u.x = C.map j.op v.x) :=
          { refl := fun u => ⟨u.S, u.isSpecOfField, 𝟙 u.S, 𝟙 u.S, rfl⟩
            symm := fun ⟨L, hL, i, j, e⟩ => ⟨L, hL, j, i, e.symm⟩
            trans := fun h1 h2 => pointsRel_trans h1 h2 }
        obtain ⟨L, hL, i, j, he⟩ := hEq.eqvGen_iff.mp (Points.eqvGen_of_mk_eq (by simpa only [Points.map_mk] using hxy))
        have hEqL : a₀.app (Opposite.op L) (A.map i.op x.x) =
            b₀.app (Opposite.op L) (B.map j.op y.x) := by
          rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
          exact he
        obtain ⟨z, hz₁, hz₂⟩ := ((Types.isPullback_iff _ _ _ _).1 (hPB.app (Opposite.op L))).2.2
          (A.map i.op x.x) (B.map j.op y.x) hEqL
        refine ⟨Points.mk ⟨L, hL, z⟩, ?_, ?_⟩
        · rw [Points.map_mk]
          exact Points.sound ⟨L, hL, 𝟙 L, i, by simpa using hz₁⟩
        · rw [Points.map_mk]
          exact Points.sound ⟨L, hL, 𝟙 L, j, by simpa using hz₂⟩
  have pullback_fst_isEtale :
      ∀ {P A B C : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
        {p₁ : P ⟶ A} {p₂ : P ⟶ B} {f₀ : A ⟶ C} {q₀ : B ⟶ C},
        IsPullback p₁.hom p₂.hom f₀.hom q₀.hom → IsEtaleSpaceHom q₀ → IsEtaleSpaceHom p₁ := by
    intro P A B C p₁ p₂ f₀ q₀ hPB hq
    obtain ⟨_, _, hq⟩ := (isEtaleSpaceHom_iff _).1 hq
    rw [isEtaleSpaceHom_iff]
    refine ⟨fun T => isGroupoid _ T, fun T => isGroupoid _ T, ?_⟩
    intro T t
    let k := homOfStrongTrans t
    let tC : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace C) :=
      HodgeAtoms.Stack.ofPresheafHom (k ≫ f₀.hom)
    obtain ⟨R, hR⟩ := hq T tC
    obtain ⟨r, hr⟩ := R.exists_isPullback
    change IsPullback r R.toBase q₀.hom (k ≫ f₀.hom) at hr
    let l := hPB.lift (R.toBase ≫ k) r hr.w.symm
    have hLeft : IsPullback l R.toBase p₁.hom k :=
      IsPullback.of_right (h₁₂ := p₂.hom) (v₁₃ := q₀.hom) (h₂₂ := f₀.hom)
        (by rw [hPB.lift_snd]; exact hr) (hPB.lift_fst _ _ _) hPB.flip
    let m : StackInGroupoids.Hom (ofAlgSpace P) (ofAlgSpace A) :=
      HodgeAtoms.Stack.ofPresheafHom p₁.hom
    obtain ⟨R', e, he⟩ := exists_spaceRep_toBase_eq (m := m) (t := t) R.isAlgebraicSpace hLeft
    refine ⟨R', ?_⟩
    have transfer {P₁ P₂ : SchemePresheaf.{u}} (heq : P₁ = P₂) (q₁ : P₂ ⟶ yoneda.obj T) :
        HoldsViaSome @AlgebraicGeometry.Etale (eqToHom heq ≫ q₁) ↔
          HoldsViaSome @AlgebraicGeometry.Etale q₁ := by
      subst P₂
      simp
    rw [he]
    exact (transfer e _).mpr hR
  let fiberIn : ∀ n : (SemiSimplexCategory)ᵒᵖ,
      AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor ⥤
        SimplicialSpaceEtaleSite D := fun n => degreeInclusion D n
  -- Step 3: Precomposition with (fiberIn n).op sends K-sheaves to J_n-sheaves.
  have hfiberIn_isSheaf : ∀ (n : (SemiSimplexCategory)ᵒᵖ) (H : Sheaf K (Type (u + 1))),
      Presheaf.IsSheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        ((fiberIn n).op ⋙ H.obj) := by
    intro n H
    rw [CategoryTheory.isSheaf_iff_isSheaf_of_type, etaleTopology,
      Precoverage.isSheaf_toGrothendieck_iff]
    intro U W r R hR
    let P := (fiberIn n).op ⋙ H.obj
    let SR : Sieve W := (Sieve.generate R).pullback r
    let Q : Presieve ((fiberIn n).obj W) := fun {Z} m =>
      ∃ (W' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
        (k : W' ⟶ W) (hZ : Z = (fiberIn n).obj W'),
        IsEtaleSpaceHom k.φ ∧ SR k ∧ m = eqToHom hZ ≫ (fiberIn n).map k
    have hQ : Q ∈ (SimplicialSpaceEtaleSite.precoverage D) ((fiberIn n).obj W) := by
      rw [SimplicialSpaceEtaleSite.precoverage_mem_iff]
      refine ⟨?_, ?_⟩
      · rintro Z m ⟨W', k, rfl, hkEt, -, rfl⟩
        simp only [eqToHom_refl, Category.id_comp]
        exact ⟨show IsIso (𝟙 n) from inferInstance, hkEt⟩
      · intro w
        obtain ⟨d, a₀, ha₀, y, hy⟩ := hR.2 (Points.map r.φ.hom w)
        obtain ⟨d', p₁, p₂, hp_eq, ⟨_, hPB⟩⟩ :=
          underlyingPresheafOverlapPullback (ofAlgSpace (D.obj n)).toSchPseudofunctor d W U a₀ r
        have hp₂Et : IsEtaleSpaceHom p₂.φ := pullback_fst_isEtale hPB.flip (hR.1 a₀ ha₀)
        obtain ⟨z, -, hz₂⟩ := points_pullback_lift hPB y w hy
        refine ⟨(fiberIn n).obj d', (fiberIn n).map p₂,
          ⟨d', p₂, rfl, hp₂Et, ⟨d, p₁, a₀, ha₀, hp_eq⟩, (Category.id_comp _).symm⟩, z, hz₂⟩
    have hQcov : Sieve.generate Q ∈ K ((fiberIn n).obj W) := by
      change Sieve.generate Q ∈ (SimplicialSpaceEtaleSite.topology D) ((fiberIn n).obj W)
      rw [SimplicialSpaceEtaleSite.topology_eq]
      exact Precoverage.generate_mem_toGrothendieck hQ
    have hHsheaf := (CategoryTheory.isSheaf_iff_isSheaf_of_type K H.obj).1 H.property
    rw [← Presieve.isSeparatedFor_and_exists_isAmalgamation_iff_isSheafFor]
    refine ⟨?_, ?_⟩
    · intro x s₁ s₂ hs₁ hs₂
      refine (hHsheaf _ hQcov).isSeparatedFor.ext fun Z m hm => ?_
      rcases hm with ⟨Z', g, m₀, ⟨W', k, rfl, -, hkS, rfl⟩, rfl⟩
      simp only [eqToHom_refl, Category.id_comp, op_comp, Functor.map_comp,
        ConcreteCategory.comp_apply]
      have h1 : H.obj.map ((fiberIn n).map k).op s₁ = x k hkS := hs₁ k hkS
      have h2 : H.obj.map ((fiberIn n).map k).op s₂ = x k hkS := hs₂ k hkS
      rw [h1, h2]
    · intro x hx
      have hoverlap : ∀ {W₁ W₂ : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
          (k₁ : W₁ ⟶ W) (hk₁ : SR k₁) (k₂ : W₂ ⟶ W) (hk₂ : SR k₂)
          {T : SimplicialSpaceEtaleSite D}
          (h₁ : T ⟶ (fiberIn n).obj W₁) (h₂ : T ⟶ (fiberIn n).obj W₂),
          h₁ ≫ (fiberIn n).map k₁ = h₂ ≫ (fiberIn n).map k₂ →
          H.obj.map h₁.op (x k₁ hk₁) = H.obj.map h₂.op (x k₂ hk₂) := by
        intro W₁ W₂ k₁ hk₁ k₂ hk₂ T h₁ h₂ heq
        obtain ⟨Pb, p₁, p₂, hp_eq, ⟨_, hPB⟩⟩ :=
          underlyingPresheafOverlapPullback (ofAlgSpace (D.obj n)).toSchPseudofunctor W₁ W₂ W k₁ k₂
        have hright : h₁.hom.right = h₂.hom.right := by
          have h := congrArg (fun m => m.hom.right) heq
          change h₁.hom.right ≫ 𝟙 n = h₂.hom.right ≫ 𝟙 n at h
          exact (Category.comp_id _).symm.trans (h.trans (Category.comp_id _))
        have hleft : h₁.hom.left.hom ≫ k₁.φ.hom = h₂.hom.left.hom ≫ k₂.φ.hom := by
          have h := congrArg (fun m => m.hom.left.hom) heq
          exact h
        let m : T.obj.left ⟶ Pb.V := ObjectProperty.homMk
          (hPB.lift h₁.hom.left.hom h₂.hom.left.hom hleft)
        have hm₁ : m ≫ p₁.φ = h₁.hom.left := by
          apply ObjectProperty.hom_ext
          exact hPB.lift_fst _ _ _
        have hm₂ : m ≫ p₂.φ = h₂.hom.left := by
          apply ObjectProperty.hom_ext
          exact hPB.lift_snd _ _ _
        have hp₁w : p₁.φ ≫ ((fiberIn n).obj W₁).obj.hom = ((fiberIn n).obj Pb).obj.hom := by
          have hw := ((fiberIn n).map p₁).hom.w
          change p₁.φ ≫ ((fiberIn n).obj W₁).obj.hom = ((fiberIn n).obj Pb).obj.hom ≫ D.map (𝟙 n) at hw
          erw [D.map_id, Category.comp_id] at hw
          exact hw
        let q : T ⟶ (fiberIn n).obj Pb := ObjectProperty.homMk
          { left := m
            right := h₁.hom.right
            w := by
              change m ≫ ((fiberIn n).obj Pb).obj.hom = T.obj.hom ≫ D.map h₁.hom.right
              rw [← hp₁w]
              erw [← Category.assoc, hm₁]
              exact h₁.hom.w }
        have hq₁ : q ≫ (fiberIn n).map p₁ = h₁ := by
          apply ObjectProperty.hom_ext
          apply CommaMorphism.ext
          · exact hm₁
          · exact Category.comp_id _
        have hq₂ : q ≫ (fiberIn n).map p₂ = h₂ := by
          apply ObjectProperty.hom_ext
          apply CommaMorphism.ext
          · exact hm₂
          · exact (Category.comp_id _).trans hright
        have hcomp1 : H.obj.map ((fiberIn n).map p₁).op (x k₁ hk₁) =
            x (p₁ ≫ k₁) (SR.downward_closed hk₁ p₁) := by
          have h := hx p₁ (𝟙 Pb) hk₁ (SR.downward_closed hk₁ p₁) (Category.id_comp _).symm
          simpa using h
        have hcomp2 : H.obj.map ((fiberIn n).map p₂).op (x k₂ hk₂) =
            x (p₂ ≫ k₂) (SR.downward_closed hk₂ p₂) := by
          have h := hx p₂ (𝟙 Pb) hk₂ (SR.downward_closed hk₂ p₂) (Category.id_comp _).symm
          simpa using h
        calc H.obj.map h₁.op (x k₁ hk₁)
            = H.obj.map (q ≫ (fiberIn n).map p₁).op (x k₁ hk₁) := by rw [hq₁]
          _ = H.obj.map q.op (H.obj.map ((fiberIn n).map p₁).op (x k₁ hk₁)) := by
              simp [op_comp, Functor.map_comp]
          _ = H.obj.map q.op (x (p₁ ≫ k₁) (SR.downward_closed hk₁ p₁)) := by rw [hcomp1]
          _ = H.obj.map q.op (x (p₂ ≫ k₂) (SR.downward_closed hk₂ p₂)) := by
              have hx_eq : ∀ {f₁ f₂ : Pb ⟶ W} (hf₁ : SR f₁) (hf₂ : SR f₂),
                  f₁ = f₂ → x f₁ hf₁ = x f₂ hf₂ := by
                rintro f₁ _ hf₁ hf₂ rfl
                rfl
              exact congrArg (H.obj.map q.op) (hx_eq _ _ hp_eq)
          _ = H.obj.map q.op (H.obj.map ((fiberIn n).map p₂).op (x k₂ hk₂)) := by rw [← hcomp2]
          _ = H.obj.map (q ≫ (fiberIn n).map p₂).op (x k₂ hk₂) := by
              simp [op_comp, Functor.map_comp]
          _ = H.obj.map h₂.op (x k₂ hk₂) := by rw [hq₂]
      have hfactor : ∀ {Z : SimplicialSpaceEtaleSite D} {m : Z ⟶ (fiberIn n).obj W},
          Sieve.generate Q m →
          ∃ (W' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
            (k : W' ⟶ W) (_ : SR k) (g : Z ⟶ (fiberIn n).obj W'),
            g ≫ (fiberIn n).map k = m := by
        intro Z m hm
        rcases hm with ⟨Z', g, m₀, ⟨W', k, rfl, -, hkS, rfl⟩, rfl⟩
        exact ⟨W', k, hkS, g, by simp⟩
      let y : Presieve.FamilyOfElements H.obj (Sieve.generate Q).arrows := fun {Z} m hm =>
        let h := hfactor hm
        let W' := h.choose
        let k := h.choose_spec.choose
        let hkS := h.choose_spec.choose_spec.choose
        let g := h.choose_spec.choose_spec.choose_spec.choose
        H.obj.map g.op (x k hkS)
      have hy_eval : ∀ {Z : SimplicialSpaceEtaleSite D} {m : Z ⟶ (fiberIn n).obj W}
          (hm : Sieve.generate Q m)
          {W' : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
          (k : W' ⟶ W) (hkS : SR k) (g : Z ⟶ (fiberIn n).obj W'),
          g ≫ (fiberIn n).map k = m → y m hm = H.obj.map g.op (x k hkS) := by
        intro Z m hm W' k hkS g hgm
        dsimp only [y]
        exact hoverlap _ _ k hkS _ g
          ((hfactor hm).choose_spec.choose_spec.choose_spec.choose_spec.trans hgm.symm)
      have hy_comp : y.Compatible := by
        intro Z₁ Z₂ T g₁ g₂ m₁ m₂ hm₁ hm₂ hgm
        obtain ⟨W₁, k₁, hk₁, f₁, hf₁⟩ := hfactor hm₁
        obtain ⟨W₂, k₂, hk₂, f₂, hf₂⟩ := hfactor hm₂
        rw [hy_eval hm₁ k₁ hk₁ f₁ hf₁, hy_eval hm₂ k₂ hk₂ f₂ hf₂]
        have h1 : H.obj.map g₁.op (H.obj.map f₁.op (x k₁ hk₁)) =
            H.obj.map (g₁ ≫ f₁).op (x k₁ hk₁) := by simp [op_comp, Functor.map_comp]
        have h2 : H.obj.map g₂.op (H.obj.map f₂.op (x k₂ hk₂)) =
            H.obj.map (g₂ ≫ f₂).op (x k₂ hk₂) := by simp [op_comp, Functor.map_comp]
        rw [h1, h2]
        refine hoverlap k₁ hk₁ k₂ hk₂ (g₁ ≫ f₁) (g₂ ≫ f₂) ?_
        rw [Category.assoc, hf₁, Category.assoc, hf₂, hgm]
      obtain ⟨s, hs, -⟩ := hHsheaf _ hQcov y hy_comp
      refine ⟨s, fun Z k' hk' => ?_⟩
      refine (hHsheaf _ (K.pullback_stable ((fiberIn n).map k') hQcov)).isSeparatedFor.ext ?_
      intro T m hm
      obtain ⟨W', k, hkS, g, hgm⟩ := hfactor hm
      calc H.obj.map m.op (H.obj.map ((fiberIn n).map k').op s)
          = H.obj.map (m ≫ (fiberIn n).map k').op s := by simp [op_comp, Functor.map_comp]
        _ = y (m ≫ (fiberIn n).map k') hm := hs _ hm
        _ = H.obj.map g.op (x k hkS) := hy_eval hm k hkS g hgm
        _ = H.obj.map m.op (x k' hk') := hoverlap k hkS k' hk' g m hgm
  exact hfiberIn_isSheaf n H

/-- Restriction of sheaves on the total étale site of `D` to the small étale site of `D_n`: the
sheaf pushforward `Functor.sheafPushforwardContinuous` along `degreeInclusion D n`, which is
continuous by `degreeInclusion_isSheaf`. -/
def degreeRestriction (n : SemiSimplexCategoryᵒᵖ) :
    Sheaf (topology D) (Type (u + 1)) ⥤
      Sheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (Type (u + 1)) :=
  haveI : (degreeInclusion D n).IsContinuous
      (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (topology D) :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1 (degreeInclusion_isSheaf D n H)⟩
  (degreeInclusion D n).sheafPushforwardContinuous (Type (u + 1))
    (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (topology D)

/-- Two morphisms of sheaves on the total étale site of `D` that agree after restriction to every
degree are equal. -/
theorem degreeRestriction_jointly_faithful {H₁ H₂ : Sheaf (topology D) (Type (u + 1))}
    (u v : H₁ ⟶ H₂) (h : ∀ n, (degreeRestriction D n).map u = (degreeRestriction D n).map v) :
    u = v := by
  let K := topology D
  let fiberIn : ∀ n : (SemiSimplexCategory)ᵒᵖ,
      AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor ⥤
        SimplicialSpaceEtaleSite D := fun n => degreeInclusion D n
  let res : ∀ n : (SemiSimplexCategory)ᵒᵖ,
      Sheaf K (Type (u + 1)) ⥤
        Sheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (Type (u + 1)) :=
    fun n => degreeRestriction D n
  -- Step 2: Every object U of SimplicialSpaceEtaleSite D is in the image of fiberIn U.obj.right.
  have hfiberIn_obj_eq : ∀ U : SimplicialSpaceEtaleSite D,
      (fiberIn U.obj.right).obj
        ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom,
          (isEtaleSpaceHom_iff _).1 U.property⟩ = U := by
    intro U
    let n := U.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor :=
      ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom, (isEtaleSpaceHom_iff _).1 U.property⟩
    have hφeq : ((fiberIn n).obj U₀).obj.hom = U.obj.hom := by
      apply InducedCategory.hom_ext
      ext T x
      rfl
    rcases U with ⟨⟨left, right, hom⟩, prop⟩
    dsimp only [fiberIn, degreeInclusion, simplicialSpaceEtaleSite_degreeInclusion, n, U₀] at hφeq ⊢
    congr 1
  -- Step 4: Joint faithfulness of {res n}_n.
  have hres_jointly_faithful : ∀ {H₁ H₂ : Sheaf K (Type (u + 1))} (u v : H₁ ⟶ H₂),
      (∀ n, (res n).map u = (res n).map v) → u = v := by
    intro H₁ H₂ u v h
    apply Sheaf.hom_ext
    ext U s
    cases U with | op U =>
    let n := U.obj.right
    let U₀ : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor :=
      ⟨U.obj.left, HodgeAtoms.Stack.ofPresheafHom U.obj.hom.hom, (isEtaleSpaceHom_iff _).1 U.property⟩
    have happ : u.hom.app (op ((fiberIn n).obj U₀)) = v.hom.app (op ((fiberIn n).obj U₀)) :=
      congrArg (fun α => α.hom.app (op U₀)) (h n)
    have happ' : u.hom.app (op U) = v.hom.app (op U) := by
      have heq := hfiberIn_obj_eq U
      dsimp only [n, U₀] at happ ⊢
      rw [← heq]
      exact happ
    exact ConcreteCategory.congr_hom happ' s
  exact hres_jointly_faithful u v h

end SimplicialSpaceEtaleSite

variable {X S : StackInGroupoids.{u}} (hS : IsAlgebraicStack S)
  (f : StackInGroupoids.Hom X S) (hf : IsRepresentableWith (fun _ _ _ => True) f)
  (a : SmoothAtlas S.toSchPseudofunctor)

/-- Componentwise formula for restricting a lift along a morphism of the total site: at a point `x`
of the source chart, the new comparison is `e` at `x` followed by the old comparison at the image
of `x`. -/
theorem relativeCechEtaleLiftRestrict_app :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    ∀ {U₁ U₂ : SimplicialSpaceEtaleSite D} (r_site : U₁ ⟶ U₂)
        {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        (e : relativeCechEtaleObjectAugmentation hS f hf a U₁ ≅
          HodgeAtoms.Stack.ofPresheafHom r_site.hom.left.hom ≫
            relativeCechEtaleObjectAugmentation hS f hf a U₂)
        (q : relativeCechEtaleLift hS f hf a U₂ V)
        (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : U₁.obj.left.obj.obj T.as),
        ((relativeCechEtaleLift.restrict hS f hf a r_site (V := V) e q).comparison.hom.as.app T).toNatTrans.app
          ⟨⟨x⟩⟩ =
          (e.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
            (q.comparison.hom.as.app T).toNatTrans.app ⟨⟨r_site.hom.left.hom.app T.as x⟩⟩ := by
  intro D U₁ U₂ r_site V e q T x
  dsimp only [relativeCechEtaleLift.restrict, relativeCechEtaleLiftRestrict, Iso.trans_hom,
    Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom]
  erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
    Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_inv_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
  rfl

/-- Componentwise description of the augmentation naturality 2-cell along a morphism of the total
site: at a point `x` it is the inverse source-augmentation naturality at the image of `x`, followed
by the source augmentation applied to a connecting morphism. -/
theorem relativeCechEtaleAugmentationNaturality_app :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    ∀ {U₁ U₂ : SimplicialSpaceEtaleSite D} (r_site : U₁ ⟶ U₂)
        (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : U₁.obj.left.obj.obj T.as),
        ∃ k : ULift.up (Discrete.mk ((D.map r_site.hom.right).hom.app T.as (U₁.obj.hom.hom.app T.as x))) ⟶
            ULift.up (Discrete.mk (U₂.obj.hom.hom.app T.as (r_site.hom.left.hom.app T.as x))),
          ((relativeCechEtaleAugmentationNaturality hS f hf a r_site).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
            ((relativeCechSourceAugmentationNaturality hS f hf a r_site.hom.right).inv.as.app T).toNatTrans.app
                ⟨⟨U₁.obj.hom.hom.app T.as x⟩⟩ ≫
              ((relativeCechSourceAugmentation hS f hf a U₂.obj.right).app T).toFunctor.map k := by
  intro D U₁ U₂ r_site T x
  let hw : U₁.obj.hom.hom ≫ (D.map r_site.hom.right).hom = r_site.hom.left.hom ≫ U₂.obj.hom.hom :=
    (congrArg InducedCategory.Hom.hom r_site.hom.w).symm
  let h : HodgeAtoms.Stack.ofPresheafHom U₁.obj.hom.hom ≫
        HodgeAtoms.Stack.ofPresheafHom (D.map r_site.hom.right).hom ≅
      HodgeAtoms.Stack.ofPresheafHom r_site.hom.left.hom ≫
        HodgeAtoms.Stack.ofPresheafHom U₂.obj.hom.hom :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapComp U₁.obj.hom.hom
      (D.map r_site.hom.right).hom).symm ≪≫
      eqToIso (congrArg (fun m => HodgeAtoms.Stack.ofPresheafHom m) hw) ≪≫
      CategoryTheory.Pseudofunctor.ofPresheafMapComp r_site.hom.left.hom U₂.obj.hom.hom
  refine ⟨(h.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩, ?_⟩
  have hgen : ∀ (e : HodgeAtoms.Stack.ofPresheafHom (D.map r_site.hom.right).hom ≫
          relativeCechSourceAugmentation hS f hf a U₂.obj.right ≅
        relativeCechSourceAugmentation hS f hf a U₁.obj.right),
      (((Bicategory.whiskerLeftIso (HodgeAtoms.Stack.ofPresheafHom U₁.obj.hom.hom) e.symm ≪≫
        (Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom U₁.obj.hom.hom)
          (HodgeAtoms.Stack.ofPresheafHom (D.map r_site.hom.right).hom)
          (relativeCechSourceAugmentation hS f hf a U₂.obj.right)).symm ≪≫
        Bicategory.whiskerRightIso h (relativeCechSourceAugmentation hS f hf a U₂.obj.right) ≪≫
        Bicategory.associator (HodgeAtoms.Stack.ofPresheafHom r_site.hom.left.hom)
          (HodgeAtoms.Stack.ofPresheafHom U₂.obj.hom.hom)
          (relativeCechSourceAugmentation hS f hf a U₂.obj.right)).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) =
      (e.inv.as.app T).toNatTrans.app ⟨⟨U₁.obj.hom.hom.app T.as x⟩⟩ ≫
        ((relativeCechSourceAugmentation hS f hf a U₂.obj.right).app T).toFunctor.map
          ((h.hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩) := by
    intro e
    dsimp only [Iso.trans_hom, Bicategory.whiskerLeftIso_hom, Bicategory.whiskerRightIso_hom, Iso.symm_hom]
    erw [Cat.Hom₂.comp_app, Cat.Hom₂.comp_app, Cat.Hom₂.comp_app,
      Cat.whiskerLeft_app, Cat.whiskerRight_app, Cat.associator_inv_app, Cat.associator_hom_app]
    erw [Category.comp_id, Category.id_comp]
    rfl
  rw [relativeCechEtaleAugmentationNaturality_eq hS f hf a r_site]
  exact hgen (relativeCechSourceAugmentationNaturality hS f hf a r_site.hom.right)

/-- Restricting a lift along the degree-`n` inclusion of a morphism `r` of the small étale site of
`D_n` matches restricting the corresponding section pair along `r`, transported to the chosen
standard objects. -/
theorem relativeCechEtalePullbackRepresentable_degreeInclusion_map (hX : IsDeligneMumford X)
    (n : SemiSimplexCategoryᵒᵖ) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let fiberIn : ∀ n : (SemiSimplexCategory)ᵒᵖ,
        AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor ⥤
          SimplicialSpaceEtaleSite D := fun n => SimplicialSpaceEtaleSite.degreeInclusion D n
    let φOf : ∀ (n : (SemiSimplexCategory)ᵒᵖ)
        (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
        U.V ⟶ D.obj n :=
      fun n U => ((fiberIn n).obj U).obj.hom
    let hφOf : ∀ (n : (SemiSimplexCategory)ᵒᵖ)
        (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
        IsEtaleSpaceHom (φOf n U) :=
      fun n U => ((fiberIn n).obj U).property
    let stdObj : ∀ (n : (SemiSimplexCategory)ᵒᵖ),
        AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor →
        AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor :=
      fun n U => ⟨U.V, HodgeAtoms.Stack.ofPresheafHom (φOf n U).hom, (isEtaleSpaceHom_iff _).1 (hφOf n U)⟩
    let g_n := relativeCechSourceAugmentation hS f hf a n
    let hDn := algebraicSpace_isDeligneMumford (D.obj n)
    let flip : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
        relativeCechEtaleLift hS f hf a ((fiberIn n).obj W) V →
          (sectionPairPresheaf g_n V hX hDn).obj (op (stdObj n W)) :=
      fun _ _ p => ⟨p.liftedMap, p.comparison.symm⟩
    ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        {W₁ W₂ : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
        (e₁ : W₁ ≅ stdObj n W₁) (_ : e₁.hom.φ = 𝟙 W₁.V)
        (e₂ : W₂ ≅ stdObj n W₂) (_ : e₂.hom.φ = 𝟙 W₂.V)
        (r : W₁ ⟶ W₂) (p : relativeCechEtaleLift hS f hf a ((fiberIn n).obj W₂) V),
        flip V W₁ ((relativeCechEtalePullbackRepresentable hS f hf a V).map ((fiberIn n).map r).op p) =
          (sectionPairPresheaf g_n V hX hDn).map (e₁.inv ≫ r ≫ e₂.hom).op
            (flip V W₂ p) := by
  intro D fiberIn φOf hφOf stdObj g_n hDn flip
  have hres_app := @relativeCechEtaleLiftRestrict_app X S hS f hf a
  have haug_app := @relativeCechEtaleAugmentationNaturality_app X S hS f hf a
  intro V W₁ W₂ e₁ he₁ e₂ he₂ r p
  have hinv₁ : e₁.inv.φ = 𝟙 W₁.V := by
    have h := congrArg EtaleSiteHom.φ e₁.inv_hom_id
    change e₁.inv.φ ≫ e₁.hom.φ = 𝟙 W₁.V at h
    simpa [he₁] using h
  let r_std : stdObj n W₁ ⟶ stdObj n W₂ := e₁.inv ≫ r ≫ e₂.hom
  have hr_std_φ : r_std.φ = r.φ := by
    change e₁.inv.φ ≫ (r.φ ≫ e₂.hom.φ) = r.φ
    rw [hinv₁, he₂, Category.comp_id, Category.id_comp]
  have hfst : ((fiberIn n).map r).hom.left ≫ p.liftedMap = r_std.φ ≫ p.liftedMap :=
    congrArg (· ≫ p.liftedMap) hr_std_φ.symm
  refine Sigma.ext hfst ?_
  have iso_heq : ∀ {a₁ a₂ : W₁.V ⟶ V.V} (ha : a₁ = a₂)
      (i₁ : HodgeAtoms.Stack.ofPresheafHom a₁.hom ≫ V.v ≅
        relativeCechEtaleObjectAugmentation hS f hf a ((fiberIn n).obj W₁))
      (i₂ : HodgeAtoms.Stack.ofPresheafHom a₂.hom ≫ V.v ≅
        relativeCechEtaleObjectAugmentation hS f hf a ((fiberIn n).obj W₁)),
      (∀ (T : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : W₁.V.obj.obj T.as),
        (i₁.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
          (i₂.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
            (V.v.app T).toFunctor.map (⟨congrArg (fun m => m.hom.app T.as x) ha.symm⟩ :
              ULift.up (Discrete.mk (a₂.hom.app T.as x)) ⟶
                ULift.up (Discrete.mk (a₁.hom.app T.as x)))) →
      HEq i₁ i₂ := by
    rintro a₁ _ rfl i₁ i₂ h
    refine heq_of_eq (Iso.ext_inv ?_)
    apply Pseudofunctor.StrongTrans.homCategory.ext
    intro T
    apply Cat.Hom₂.ext
    ext x
    rcases x with ⟨⟨x⟩⟩
    have hx := h T x
    have hmap : ∀ (k : ULift.up (Discrete.mk (a₁.hom.app T.as x)) ⟶
        ULift.up (Discrete.mk (a₁.hom.app T.as x))),
        (V.v.app T).toFunctor.map k = 𝟙 _ := fun k => by
      rw [show k = 𝟙 _ from Discrete.hom_eq]; exact CategoryTheory.Functor.map_id _ _
    erw [hmap, Category.comp_id] at hx
    exact hx
  refine iso_heq hfst _ _ (fun T x => ?_)
  have hlhs : ((flip V W₁ ((relativeCechEtalePullbackRepresentable hS f hf a V).map
        ((fiberIn n).map r).op p)).2.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩ =
      ((relativeCechEtaleAugmentationNaturality hS f hf a ((fiberIn n).map r)).hom.as.app T).toNatTrans.app ⟨⟨x⟩⟩ ≫
        (p.comparison.hom.as.app T).toNatTrans.app ⟨⟨r.φ.hom.app T.as x⟩⟩ :=
    hres_app ((fiberIn n).map r) (relativeCechEtaleAugmentationNaturality hS f hf a ((fiberIn n).map r)) p T x
  have hrhs : ((((sectionPairPresheaf g_n V hX hDn).map r_std.op (flip V W₂ p)).2.inv.as.app T).toNatTrans.app ⟨⟨x⟩⟩) =
      (g_n.app T).toFunctor.map (r_std.α T.as x).hom ≫
        (p.comparison.hom.as.app T).toNatTrans.app ⟨⟨r_std.φ.hom.app T.as x⟩⟩ := by
    change (g_n.app T).toFunctor.map (r_std.α T.as x).hom ≫
      (p.comparison.hom.as.app T).toNatTrans.app ⟨⟨r_std.φ.hom.app T.as x⟩⟩ = _
    rfl
  rw [hlhs, hrhs]
  -- Use relativeCechEtaleLiftRestrict_functorial at 𝟙 ((fiberIn n).obj W₂) to cancel
  -- relativeCechSourceAugmentationNaturality at 𝟙 n.
  have hid_p := (relativeCechEtaleLiftRestrict_functorial hS f hf a V).1 ((fiberIn n).obj W₂) p
  have hid_comp :
      ((relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 ((fiberIn n).obj W₂))).hom.as.app T).toNatTrans.app
          ⟨⟨r.φ.hom.app T.as x⟩⟩ ≫
        (p.comparison.hom.as.app T).toNatTrans.app ⟨⟨r.φ.hom.app T.as x⟩⟩ =
      (p.comparison.hom.as.app T).toNatTrans.app ⟨⟨r.φ.hom.app T.as x⟩⟩ := by
    have h1 := hres_app (𝟙 ((fiberIn n).obj W₂))
      (relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 ((fiberIn n).obj W₂))) p T (r.φ.hom.app T.as x)
    have h2_gen : ∀ (q₁ q₂ : relativeCechEtaleLift hS f hf a ((fiberIn n).obj W₂) V)
        (hq : q₁ = q₂),
        (q₁.comparison.hom.as.app T).toNatTrans.app ⟨⟨r.φ.hom.app T.as x⟩⟩ =
          (q₂.comparison.hom.as.app T).toNatTrans.app ⟨⟨r.φ.hom.app T.as x⟩⟩ ≫
            (V.v.app T).toFunctor.map
              (⟨congrArg (fun q => q.liftedMap.hom.app T.as (r.φ.hom.app T.as x)) hq.symm⟩ :
                ULift.up (Discrete.mk (q₂.liftedMap.hom.app T.as (r.φ.hom.app T.as x))) ⟶
                  ULift.up (Discrete.mk (q₁.liftedMap.hom.app T.as (r.φ.hom.app T.as x)))) := by
      rintro q₁ _ rfl
      have hmap : ∀ (k : ULift.up (Discrete.mk (q₁.liftedMap.hom.app T.as (r.φ.hom.app T.as x))) ⟶
          ULift.up (Discrete.mk (q₁.liftedMap.hom.app T.as (r.φ.hom.app T.as x)))),
          (V.v.app T).toFunctor.map k = 𝟙 _ := fun k => by
        rw [show k = 𝟙 _ from Discrete.hom_eq]; exact CategoryTheory.Functor.map_id _ _
      erw [hmap, Category.comp_id]
    have h2 := h2_gen _ p hid_p
    have hmap_id : ∀ (k : ULift.up (Discrete.mk (p.liftedMap.hom.app T.as (r.φ.hom.app T.as x))) ⟶
        ULift.up (Discrete.mk (p.liftedMap.hom.app T.as (r.φ.hom.app T.as x)))),
        (V.v.app T).toFunctor.map k = 𝟙 _ := fun k => by
      rw [show k = 𝟙 _ from Discrete.hom_eq]; exact CategoryTheory.Functor.map_id _ _
    change _ = (p.comparison.hom.as.app T).toNatTrans.app ⟨⟨r.φ.hom.app T.as x⟩⟩ ≫
      (V.v.app T).toFunctor.map _ at h2
    erw [hmap_id, Category.comp_id] at h2
    exact h1.symm.trans h2
  have hIsoP : IsIso ((p.comparison.hom.as.app T).toNatTrans.app ⟨⟨r.φ.hom.app T.as x⟩⟩) :=
    ⟨⟨(p.comparison.inv.as.app T).toNatTrans.app ⟨⟨r.φ.hom.app T.as x⟩⟩,
      congrArg (fun m => (m.as.app T).toNatTrans.app ⟨⟨r.φ.hom.app T.as x⟩⟩) p.comparison.hom_inv_id,
      congrArg (fun m => (m.as.app T).toNatTrans.app ⟨⟨r.φ.hom.app T.as x⟩⟩) p.comparison.inv_hom_id⟩⟩
  have hid_eq :
      ((relativeCechEtaleAugmentationNaturality hS f hf a (𝟙 ((fiberIn n).obj W₂))).hom.as.app T).toNatTrans.app
        ⟨⟨r.φ.hom.app T.as x⟩⟩ = 𝟙 _ := by
    have h := hid_comp.trans (Category.id_comp _).symm
    exact (cancel_mono ((p.comparison.hom.as.app T).toNatTrans.app ⟨⟨r.φ.hom.app T.as x⟩⟩)).1 h
  obtain ⟨k_id, hk_id⟩ := haug_app (𝟙 ((fiberIn n).obj W₂)) T (r.φ.hom.app T.as x)
  obtain ⟨k_r, hk_r⟩ := haug_app ((fiberIn n).map r) T x
  rw [hk_id] at hid_eq
  rw [hk_r]
  have hcomm_u : (φOf n W₁).hom.app T.as x = (φOf n W₂).hom.app T.as (r.φ.hom.app T.as x) := by
    have hw := ((fiberIn n).map r).hom.w
    have hw' : r.φ ≫ φOf n W₂ = φOf n W₁ := by
      change r.φ ≫ φOf n W₂ = φOf n W₁ ≫ D.map (𝟙 n) at hw
      erw [D.map_id, Category.comp_id] at hw
      exact hw
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom hw') T.as) x).symm
  have hy_eq : r.φ.hom.app T.as x = r_std.φ.hom.app T.as x :=
    congrArg (fun m => m.hom.app T.as x) hr_std_φ.symm
  have hkey : ∀ (y₁ y₂ : W₂.V.obj.obj T.as) (hy : y₁ = y₂)
      (u₁ : (D.obj n).obj.obj T.as) (hu : u₁ = (φOf n W₂).hom.app T.as y₁)
      (k₁ : ULift.up (Discrete.mk ((D.map (𝟙 n)).hom.app T.as ((φOf n W₂).hom.app T.as y₁))) ⟶
        ULift.up (Discrete.mk ((φOf n W₂).hom.app T.as y₁)))
      (k₂ : ULift.up (Discrete.mk ((D.map (𝟙 n)).hom.app T.as u₁)) ⟶
        ULift.up (Discrete.mk ((φOf n W₂).hom.app T.as y₁)))
      (k₃ : ULift.up (Discrete.mk u₁) ⟶ ULift.up (Discrete.mk ((φOf n W₂).hom.app T.as y₂)))
      (k₄ : ULift.up (Discrete.mk (p.liftedMap.hom.app T.as y₂)) ⟶ ULift.up (Discrete.mk (p.liftedMap.hom.app T.as y₁))),
      ((relativeCechSourceAugmentationNaturality hS f hf a (𝟙 n)).inv.as.app T).toNatTrans.app
            ⟨⟨(φOf n W₂).hom.app T.as y₁⟩⟩ ≫
          (g_n.app T).toFunctor.map k₁ = 𝟙 _ →
      (((relativeCechSourceAugmentationNaturality hS f hf a (𝟙 n)).inv.as.app T).toNatTrans.app ⟨⟨u₁⟩⟩ ≫
          (g_n.app T).toFunctor.map k₂) ≫ (p.comparison.hom.as.app T).toNatTrans.app ⟨⟨y₁⟩⟩ =
        ((g_n.app T).toFunctor.map k₃ ≫ (p.comparison.hom.as.app T).toNatTrans.app ⟨⟨y₂⟩⟩) ≫
          (V.v.app T).toFunctor.map k₄ := by
    rintro y₁ _ rfl u₁ rfl k₁ k₂ k₃ k₄ h1
    have hk21 : k₂ = k₁ := Discrete.hom_eq
    have hk3 : k₃ = 𝟙 _ := Discrete.hom_eq
    have hk4 : k₄ = 𝟙 _ := Discrete.hom_eq
    rw [hk21, hk3, hk4, h1]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
    exact (Category.comp_id _).symm
  exact hkey (r.φ.hom.app T.as x) (r_std.φ.hom.app T.as x) hy_eq
    ((φOf n W₁).hom.app T.as x) hcomm_u k_id k_r (r_std.α T.as x).hom _ hid_eq

/-- Postcomposition of lifts on the degree-`n` inclusion of `W` matches postcomposition of the
corresponding section pairs. -/
theorem relativeCechEtaleLiftPostcompose_degreeInclusion (hX : IsDeligneMumford X)
    (n : SemiSimplexCategoryᵒᵖ) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let fiberIn : ∀ n : (SemiSimplexCategory)ᵒᵖ,
        AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor ⥤
          SimplicialSpaceEtaleSite D := fun n => SimplicialSpaceEtaleSite.degreeInclusion D n
    let φOf : ∀ (n : (SemiSimplexCategory)ᵒᵖ)
        (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
        U.V ⟶ D.obj n :=
      fun n U => ((fiberIn n).obj U).obj.hom
    let hφOf : ∀ (n : (SemiSimplexCategory)ᵒᵖ)
        (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
        IsEtaleSpaceHom (φOf n U) :=
      fun n U => ((fiberIn n).obj U).property
    let stdObj : ∀ (n : (SemiSimplexCategory)ᵒᵖ),
        AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor →
        AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor :=
      fun n U => ⟨U.V, HodgeAtoms.Stack.ofPresheafHom (φOf n U).hom, (isEtaleSpaceHom_iff _).1 (hφOf n U)⟩
    let g_n := relativeCechSourceAugmentation hS f hf a n
    let hDn := algebraicSpace_isDeligneMumford (D.obj n)
    let flip : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
        relativeCechEtaleLift hS f hf a ((fiberIn n).obj W) V →
          (sectionPairPresheaf g_n V hX hDn).obj (op (stdObj n W)) :=
      fun _ _ p => ⟨p.liftedMap, p.comparison.symm⟩
    ∀ {V₁ V₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (m : V₁ ⟶ V₂)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (e : W ≅ stdObj n W)
      (p : relativeCechEtaleLift hS f hf a ((fiberIn n).obj W) V₁),
      (sectionPairPresheaf g_n V₂ hX hDn).map e.hom.op
          (flip V₂ W (relativeCechEtaleLiftPostcompose hS f hf a hX m (U := (fiberIn n).obj W) p)) =
        (sectionPairPostcomposition g_n m hX hDn).hom.app (op W)
          ((sectionPairPresheaf g_n V₁ hX hDn).map e.hom.op (flip V₁ W p)) := by
  intro D fiberIn φOf hφOf stdObj g_n hDn flip V₁ V₂ m W e p
  have hpost : flip V₂ W (relativeCechEtaleLiftPostcompose hS f hf a hX m (U := (fiberIn n).obj W) p) =
      (sectionPairPostcomposition g_n m hX hDn).hom.app (op (stdObj n W)) (flip V₁ W p) := rfl
  rw [hpost]
  exact (NatTrans.naturality_apply (sectionPairPostcomposition g_n m hX hDn).hom e.hom.op
    (flip V₁ W p)).symm

/-- The degree comparison sends a lift to the section pair with the same space map
and the inverse comparison 2-cell; the isomorphism and the section pair are unique
with this property. -/
theorem relativeCechEtalePullbackFunctor_degreeRestriction_iso_normalized (hX : IsDeligneMumford X)
    (n : SemiSimplexCategoryᵒᵖ) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1} (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun k => (relativeCechAlgebraicSpaceModels hS f hf a k).1.1)
      (fun k => (relativeCechAlgebraicSpaceModels hS f hf a k).1.2)
    let F := SimplicialSpaceEtaleSite.degreeInclusion D n
    let G := sectionPairFunctor (relativeCechSourceAugmentation hS f hf a n) hX
      (algebraicSpace_isDeligneMumford (D.obj n))
    let U := relativeCechEtalePullbackFunctor hS f hf a hX ⋙
      (haveI : F.IsContinuous (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
          (SimplicialSpaceEtaleSite.topology D) :=
        ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
          (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n H)⟩
       F.sheafPushforwardContinuous (Type (u + 1))
         (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor)
         (SimplicialSpaceEtaleSite.topology D))
    ∃! (e : U ≅ G), ∃ c : ∀ V, (U.obj V).obj =
        F.op ⋙ relativeCechEtalePullbackRepresentable hS f hf a V,
      ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (p : relativeCechEtaleLift hS f hf a (F.obj W) V),
      ∃! q : (sectionPairPresheaf (relativeCechSourceAugmentation hS f hf a n) V hX
          (algebraicSpace_isDeligneMumford (D.obj n))).obj (op W),
        HEq (((e.hom.app V).hom.app (op W))
          (cast (congrArg (fun T => T.obj (op W)) (c V).symm) p)) q ∧
        HEq q.1 p.liftedMap ∧
        HEq q.2 p.comparison.symm := by
  intro D F G U

  let K := SimplicialSpaceEtaleSite.topology D
  let uFunc := relativeCechEtalePullbackFunctor hS f hf a hX
  let fiberIn : ∀ n : (SemiSimplexCategory)ᵒᵖ,
      AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor ⥤
        SimplicialSpaceEtaleSite D := fun n => SimplicialSpaceEtaleSite.degreeInclusion D n
  let φOf : ∀ (n : (SemiSimplexCategory)ᵒᵖ)
      (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      U.V ⟶ D.obj n :=
    fun n U => ((fiberIn n).obj U).obj.hom
  let hφOf : ∀ (n : (SemiSimplexCategory)ᵒᵖ)
      (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      IsEtaleSpaceHom (φOf n U) :=
    fun n U => ((fiberIn n).obj U).property
  let stdObj : ∀ (n : (SemiSimplexCategory)ᵒᵖ)
      (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor :=
    fun n U => ⟨U.V, HodgeAtoms.Stack.ofPresheafHom (φOf n U).hom, (isEtaleSpaceHom_iff _).1 (hφOf n U)⟩
  have hex_gen : ∀ (D₀ : SemiSimplexCategoryᵒᵖ ⥤ Spaces.AlgSpace.{u}) (m : SemiSimplexCategoryᵒᵖ)
      (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D₀.obj m)).toSchPseudofunctor),
      ∃ e : U ≅ ⟨U.V, HodgeAtoms.Stack.ofPresheafHom
        ((SimplicialSpaceEtaleSite.degreeInclusion D₀ m).obj U).obj.hom.hom,
        (isEtaleSpaceHom_iff _).1 ((SimplicialSpaceEtaleSite.degreeInclusion D₀ m).obj U).property⟩,
        EtaleSiteHom.φ e.hom = 𝟙 U.V := by
    intro D₀ m U
    obtain ⟨φ₀, hφ₀, e, he⟩ := (algebraicSpace_etaleSite_comparison (D₀.obj m)).1 U
    have hφ : ((SimplicialSpaceEtaleSite.degreeInclusion D₀ m).obj U).obj.hom = φ₀ := by
      apply InducedCategory.hom_ext
      ext T x
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (X := T)
        ((e.hom.iso.hom.as.app (LocallyDiscrete.mk T)).toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv T).symm x))
      rw [he] at h
      exact h
    subst hφ
    exact ⟨e, he⟩
  have hex : ∀ (m : (SemiSimplexCategory)ᵒᵖ)
      (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor),
      ∃ e : U ≅ stdObj m U, EtaleSiteHom.φ e.hom = 𝟙 U.V :=
    fun m U => hex_gen D m U
  let eOf : ∀ (n : (SemiSimplexCategory)ᵒᵖ)
      (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      U ≅ stdObj n U :=
    fun n U => (hex n U).choose
  let g_n := relativeCechSourceAugmentation hS f hf a n
  let hDn := algebraicSpace_isDeligneMumford (D.obj n)
  let res : Sheaf K (Type (u + 1)) ⥤
      Sheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (Type (u + 1)) :=
    SimplicialSpaceEtaleSite.degreeRestriction D n
  have hobj_lhs : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      ((uFunc ⋙ res).obj V).obj =
        (fiberIn n).op ⋙ relativeCechEtalePullbackRepresentable hS f hf a V :=
    fun _ => rfl
  have hobj_rhs : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      ((sectionPairFunctor g_n hX hDn).obj V).obj =
        sectionPairPresheaf g_n V hX hDn :=
    fun _ => rfl
  let flip : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      relativeCechEtaleLift hS f hf a ((fiberIn n).obj W) V →
        (sectionPairPresheaf g_n V hX hDn).obj (op (stdObj n W)) :=
    fun _ _ p => ⟨p.liftedMap, p.comparison.symm⟩
  let unflip : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor),
      (sectionPairPresheaf g_n V hX hDn).obj (op (stdObj n W)) →
        relativeCechEtaleLift hS f hf a ((fiberIn n).obj W) V :=
    fun _ _ q => relativeCechEtaleLift.mk q.1 q.2.symm
  have hflip_res : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      {W₁ W₂ : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
      (r : W₁ ⟶ W₂) (p : relativeCechEtaleLift hS f hf a ((fiberIn n).obj W₂) V),
      flip V W₁ ((relativeCechEtalePullbackRepresentable hS f hf a V).map ((fiberIn n).map r).op p) =
        (sectionPairPresheaf g_n V hX hDn).map ((eOf n W₁).inv ≫ r ≫ (eOf n W₂).hom).op
          (flip V W₂ p) :=
    fun V W₁ W₂ r p =>
      relativeCechEtalePullbackRepresentable_degreeInclusion_map hS f hf a hX n V
        (eOf n W₁) (hex n W₁).choose_spec (eOf n W₂) (hex n W₂).choose_spec r p
  have hpost_deg : ∀ {V₁ V₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (m : V₁ ⟶ V₂)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (p : relativeCechEtaleLift hS f hf a ((fiberIn n).obj W) V₁),
      (sectionPairPresheaf g_n V₂ hX hDn).map (eOf n W).hom.op
          (flip V₂ W (relativeCechEtaleLiftPostcompose hS f hf a hX m (U := (fiberIn n).obj W) p)) =
        (sectionPairPostcomposition g_n m hX hDn).hom.app (op W)
          ((sectionPairPresheaf g_n V₁ hX hDn).map (eOf n W).hom.op (flip V₁ W p)) :=
    fun m W p =>
      relativeCechEtaleLiftPostcompose_degreeInclusion hS f hf a hX n m W (eOf n W) p
  have hF_inv_hom : ∀ {C : Type (u + 1)} [Category.{u + 1} C] (F : Cᵒᵖ ⥤ Type (u + 1))
      {A B : C} (e : A ≅ B) (x : F.obj (op B)),
      F.map e.inv.op (F.map e.hom.op x) = x := by
    intro C _ F A B e x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, e.inv_hom_id, op_id,
      CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  have hF_nat : ∀ {C : Type (u + 1)} [Category.{u + 1} C] (F : Cᵒᵖ ⥤ Type (u + 1))
      {A B A' B' : C} (eA : A ≅ A') (eB : B ≅ B') (r : A ⟶ B) (x : F.obj (op B')),
      F.map eA.hom.op (F.map (eA.inv ≫ r ≫ eB.hom).op x) =
        F.map r.op (F.map eB.hom.op x) := by
    intro C _ F A B A' B' eA eB r x
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, ← Category.assoc,
      eA.hom_inv_id, Category.id_comp, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  let toF (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (p : relativeCechEtaleLift hS f hf a ((fiberIn n).obj W) V) :
      (sectionPairPresheaf g_n V hX hDn).obj (op W) :=
    (sectionPairPresheaf g_n V hX hDn).map (eOf n W).hom.op (flip V W p)
  let invF (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (q : (sectionPairPresheaf g_n V hX hDn).obj (op W)) :
      relativeCechEtaleLift hS f hf a ((fiberIn n).obj W) V :=
    unflip V W ((sectionPairPresheaf g_n V hX hDn).map (eOf n W).inv.op q)
  have left_inv (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (W) (p) :
      invF V W (toF V W p) = p := by
    change unflip V W ((sectionPairPresheaf g_n V hX hDn).map (eOf n W).inv.op
      ((sectionPairPresheaf g_n V hX hDn).map (eOf n W).hom.op (flip V W p))) = p
    rw [hF_inv_hom _ (eOf n W)]
    rfl
  have right_inv (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (W) (q) :
      toF V W (invF V W q) = q :=
    hF_inv_hom (sectionPairPresheaf g_n V hX hDn) (eOf n W).symm q
  have hcomp_op_map : ∀ {C₁ C₂ : Type (u + 1)} [Category.{u + 1} C₁] [Category.{u + 1} C₂]
      (F : C₁ ⥤ C₂) (G : C₂ᵒᵖ ⥤ Type (u + 1)) {W₁ W₂ : C₁} (r : W₁ ⟶ W₂)
      (x : G.obj (op (F.obj W₂))),
      (F.op ⋙ G).map r.op x = G.map (F.map r).op x := by
    intro C₁ C₂ _ _ F G W₁ W₂ r x
    rfl
  have nat (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      {W₁ W₂ : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor}
      (r : W₁ ⟶ W₂)
      (p : ((fiberIn n).op ⋙ relativeCechEtalePullbackRepresentable hS f hf a V).obj (op W₂)) :
      toF V W₁ (((fiberIn n).op ⋙ relativeCechEtalePullbackRepresentable hS f hf a V).map r.op p) =
        (sectionPairPresheaf g_n V hX hDn).map r.op (toF V W₂ p) :=
    (congrArg (toF V W₁)
      (hcomp_op_map (fiberIn n) (relativeCechEtalePullbackRepresentable hS f hf a V) r p)).trans
    ((congrArg ((sectionPairPresheaf g_n V hX hDn).map (eOf n W₁).hom.op)
      (hflip_res V r p)).trans
      (hF_nat (sectionPairPresheaf g_n V hX hDn) (eOf n W₁) (eOf n W₂) r (flip V W₂ p)))
  let mkPresheafIso : ∀ {C : Type (u + 1)} [Category.{u + 1} C]
      (F G : Cᵒᵖ ⥤ Type (u + 1))
      (toF : ∀ U : C, F.obj (op U) → G.obj (op U))
      (invF : ∀ U : C, G.obj (op U) → F.obj (op U))
      (left_inv : ∀ U x, invF U (toF U x) = x)
      (right_inv : ∀ U y, toF U (invF U y) = y)
      (nat : ∀ {W₁ W₂ : C} (r : W₁ ⟶ W₂) (x : F.obj (op W₂)),
        toF W₁ (F.map r.op x) = G.map r.op (toF W₂ x)),
      F ≅ G :=
    fun F G toF invF left_inv right_inv nat =>
      NatIso.ofComponents
        (fun U =>
          { hom := TypeCat.ofHom (toF U.unop)
            inv := TypeCat.ofHom (invF U.unop)
            hom_inv_id := by ext x; exact left_inv U.unop x
            inv_hom_id := by ext y; exact right_inv U.unop y })
        (fun {U₁ U₂} r => by
          cases U₁ with | op W₂ =>
          cases U₂ with | op W₁ =>
          obtain ⟨r', rfl⟩ : ∃ r' : W₁ ⟶ W₂, r = r'.op := ⟨r.unop, rfl⟩
          ext x
          exact nat r' x)
  have mkPresheafIso_hom_app : ∀ {C : Type (u + 1)} [Category.{u + 1} C]
      (F G : Cᵒᵖ ⥤ Type (u + 1))
      (toF : ∀ U : C, F.obj (op U) → G.obj (op U))
      (invF : ∀ U : C, G.obj (op U) → F.obj (op U))
      (left_inv : ∀ U x, invF U (toF U x) = x)
      (right_inv : ∀ U y, toF U (invF U y) = y)
      (nat : ∀ {W₁ W₂ : C} (r : W₁ ⟶ W₂) (x : F.obj (op W₂)),
        toF W₁ (F.map r.op x) = G.map r.op (toF W₂ x))
      (W : C) (y : F.obj (op W)),
      (mkPresheafIso F G toF invF left_inv right_inv nat).hom.app (op W) y = toF W y :=
    fun _ _ _ _ _ _ _ _ _ => rfl
  let compIso (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
      (fiberIn n).op ⋙ relativeCechEtalePullbackRepresentable hS f hf a V ≅
        sectionPairPresheaf g_n V hX hDn :=
    mkPresheafIso _ _ (toF V) (invF V) (left_inv V) (right_inv V) (nat V)
  let sheafIsoOfPresheaf : ∀ {A B : Sheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (Type (u + 1))}
      {F G : (AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1)}
      (hA : A.obj = F) (hB : B.obj = G) (e : F ≅ G), A ≅ B :=
    fun hA hB e =>
      let isoPre := eqToIso hA ≪≫ e ≪≫ eqToIso hB.symm
      { hom := ObjectProperty.homMk isoPre.hom
        inv := ObjectProperty.homMk isoPre.inv
        hom_inv_id := by apply Sheaf.hom_ext; exact isoPre.hom_inv_id
        inv_hom_id := by apply Sheaf.hom_ext; exact isoPre.inv_hom_id }
  have sheafIsoOfPresheaf_hom_app : ∀ {A B : Sheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (Type (u + 1))}
      {F G : (AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)ᵒᵖ ⥤ Type (u + 1)}
      (hA : A.obj = F) (hB : B.obj = G) (e : F ≅ G) (U) (x : A.obj.obj U) (y : F.obj U),
      HEq x y → HEq ((sheafIsoOfPresheaf hA hB e).hom.hom.app U x) (e.hom.app U y) := by
    intro A B F G hA hB e U x y hxy
    cases A with | mk FA hFA =>
    cases B with | mk FB hFB =>
    dsimp only at hA hB x
    subst hA; subst hB
    cases eq_of_heq hxy
    simp [sheafIsoOfPresheaf]
  have hcompIso_app (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (y : relativeCechEtaleLift hS f hf a ((fiberIn n).obj W) V) :
      (compIso V).hom.app (op W) y = toF V W y :=
    mkPresheafIso_hom_app ((fiberIn n).op ⋙ relativeCechEtalePullbackRepresentable hS f hf a V)
      (sectionPairPresheaf g_n V hX hDn) (toF V) (invF V) (left_inv V) (right_inv V) (nat V) W y
  let e : uFunc ⋙ res ≅ sectionPairFunctor g_n hX hDn :=
    NatIso.ofComponents
      (fun V => sheafIsoOfPresheaf (hobj_lhs V) (hobj_rhs V) (compIso V))
      (fun {V₁ V₂} m => by
        apply Sheaf.hom_ext
        ext U p
        cases U with | op W =>
        let p' : relativeCechEtaleLift hS f hf a ((fiberIn n).obj W) V₁ :=
          cast (congrArg (fun F => F.obj (op W)) (hobj_lhs V₁)) p
        have hp' : HEq p p' := (cast_heq _ _).symm
        have hmap_lhs : HEq (((uFunc ⋙ res).map m).hom.app (op W) p)
            (relativeCechEtaleLiftPostcompose hS f hf a hX m (U := (fiberIn n).obj W) p') := by
          have hstep : ((uFunc ⋙ res).map m).hom.app (op W) =
              (uFunc.map m).hom.app (op ((fiberIn n).obj W)) := by
            have : (SimplicialSpaceEtaleSite.degreeInclusion D n).IsContinuous
                (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) K :=
              ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
                (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n H)⟩
            exact Functor.sheafPushforwardContinuous_map_hom_app
              (SimplicialSpaceEtaleSite.degreeInclusion D n) (Type (u + 1))
              (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) K (uFunc.map m) (op W)
          have hgen_app : ∀ {α β : Type (u + 1)} {f₁ : α → β} {x₁ x₂ : α},
              HEq x₁ x₂ → HEq (f₁ x₁) (f₁ x₂) := by
            intro α β f₁ x₁ x₂ hx
            cases eq_of_heq hx
            rfl
          rw [hstep]
          exact hgen_app hp'
        have hL : HEq ((sheafIsoOfPresheaf (hobj_lhs V₂) (hobj_rhs V₂) (compIso V₂)).hom.hom.app (op W)
            (((uFunc ⋙ res).map m).hom.app (op W) p))
            (toF V₂ W (relativeCechEtaleLiftPostcompose hS f hf a hX m (U := (fiberIn n).obj W) p')) :=
          (sheafIsoOfPresheaf_hom_app (hobj_lhs V₂) (hobj_rhs V₂) (compIso V₂) (op W) _ _ hmap_lhs).trans
            (heq_of_eq (hcompIso_app V₂ W _))
        have hR1 : HEq ((sheafIsoOfPresheaf (hobj_lhs V₁) (hobj_rhs V₁) (compIso V₁)).hom.hom.app (op W) p)
            (toF V₁ W p') :=
          (sheafIsoOfPresheaf_hom_app (hobj_lhs V₁) (hobj_rhs V₁) (compIso V₁) (op W) p p' hp').trans
            (heq_of_eq (hcompIso_app V₁ W p'))
        have hL_eq : (sheafIsoOfPresheaf (hobj_lhs V₂) (hobj_rhs V₂) (compIso V₂)).hom.hom.app (op W)
            (((uFunc ⋙ res).map m).hom.app (op W) p) =
            toF V₂ W (relativeCechEtaleLiftPostcompose hS f hf a hX m (U := (fiberIn n).obj W) p') :=
          eq_of_heq hL
        have hR1_eq : (sheafIsoOfPresheaf (hobj_lhs V₁) (hobj_rhs V₁) (compIso V₁)).hom.hom.app (op W) p =
            toF V₁ W p' :=
          eq_of_heq hR1
        have hR_eq : ((sectionPairFunctor g_n hX hDn).map m).hom.app (op W)
            ((sheafIsoOfPresheaf (hobj_lhs V₁) (hobj_rhs V₁) (compIso V₁)).hom.hom.app (op W) p) =
            (sectionPairPostcomposition g_n m hX hDn).hom.app (op W) (toF V₁ W p') :=
          congrArg ((sectionPairPostcomposition g_n m hX hDn).hom.app (op W)) hR1_eq
        have hcomp_goal : ∀ {A B C : Sheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (Type (u + 1))}
            (f : A ⟶ B) (g : B ⟶ C) (x : A.obj.obj (op W)),
            (ConcreteCategory.hom ((f ≫ g).hom.app (op W))).toFun x = g.hom.app (op W) (f.hom.app (op W) x) :=
          fun _ _ _ => rfl
        rw [hcomp_goal, hcomp_goal, hL_eq, hR_eq]
        exact hpost_deg m W p'

      )
  have hvW : ∀ U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor,
      U.v = ofPresheafHom (((SimplicialSpaceEtaleSite.degreeInclusion D n).obj U).obj.hom).hom := by
    intro U
    obtain ⟨φ0, hφ0, eU, heU⟩ := (algebraicSpace_etaleSite_comparison (D.obj n)).1 U
    have hφ : φ0 = ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj U).obj.hom := by
      apply InducedCategory.hom_ext
      ext T x
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (X := T)
        ((eU.hom.iso.hom.as.app (LocallyDiscrete.mk T)).toNatTrans.app
          ((Pseudofunctor.ofPresheaf.objEquiv T).symm x))
      rw [heU] at h
      exact h.symm
    subst hφ
    apply strongTrans_ofPresheaf_ext
    intro T x
    have h := Pseudofunctor.ofPresheaf.eq_of_hom (X := T.as)
      ((eU.hom.iso.hom.as.app T).toNatTrans.app x)
    rw [heU] at h
    exact h
  have hheq : ∀ {F G : SchPseudofunctor.{u}} {A A' B₁ B₂ : F ⟶ G},
      A = A' → B₁ = B₂ →
      ∀ (i : @Iso (F ⟶ G) Pseudofunctor.StrongTrans.homCategory A B₁)
        (j : @Iso (F ⟶ G) Pseudofunctor.StrongTrans.homCategory A' B₂),
        (∀ (b : LocallyDiscrete AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : F.obj b),
          HEq ((i.hom.as.app b).toNatTrans.app x) ((j.hom.as.app b).toNatTrans.app x)) →
        HEq i j := by
    intro F G A A' B₁ B₂ hA hB i j h
    subst hA
    subst hB
    exact heq_of_eq (by
      ext b x
      exact eq_of_heq (h b x))
  have hfst0 : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (p : relativeCechEtaleLift hS f hf a ((fiberIn n).obj W) V),
      HEq (toF V W p).1 p.liftedMap := by
    intro V W p
    apply heq_of_eq
    change ((sectionPairPresheaf g_n V hX hDn).map (eOf n W).hom.op (flip V W p)).1 = _
    rw [sectionPairPresheaf_map_fst, (hex n W).choose_spec]
    exact Category.id_comp _
  have himg0 : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (p : relativeCechEtaleLift hS f hf a ((fiberIn n).obj W) V),
      HEq ((e.hom.app V).hom.app (op W)
        (cast (congrArg (fun T => T.obj (op W)) (hobj_lhs V).symm) p)) (toF V W p) :=
    fun V W p =>
      (sheafIsoOfPresheaf_hom_app (hobj_lhs V) (hobj_rhs V) (compIso V)
        (op W) _ p (cast_heq _ _)).trans (heq_of_eq (hcompIso_app V W p))
  have hsnd : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
      (p : relativeCechEtaleLift hS f hf a ((fiberIn n).obj W) V),
      HEq (toF V W p).2 p.comparison.symm := by
    intro V W p
    have hf1 : (toF V W p).1 = p.liftedMap := eq_of_heq (hfst0 V W p)
    have hA : Pseudofunctor.StrongTrans.vcomp (ofPresheafHom (toF V W p).1.hom) V.v =
        ofPresheafHom p.liftedMap.hom ≫ V.v := by
      rw [hf1]
      exact rfl
    have hB : Pseudofunctor.StrongTrans.vcomp W.v g_n =
        relativeCechEtaleObjectAugmentation hS f hf a ((fiberIn n).obj W) := by
      rw [hvW W]
      exact rfl
    refine hheq hA hB (toF V W p).2 p.comparison.symm ?_
    intro b x
    cases x with
    | up y =>
      refine (sectionPairPresheaf_map_snd_hom_app g_n hX hDn V (eOf n W).hom
        (flip V W p) b (ULift.up y)).trans ?_
      have hgen : ∀ (z : W.V.obj.obj b.as)
          (k : ((W.v).app ⟨b.as⟩).toFunctor.obj
              (⟨⟨z⟩⟩ : (ofAlgSpace W.V).toSchPseudofunctor.obj b) ⟶
            ((W.v).app ⟨b.as⟩).toFunctor.obj
              (⟨⟨y.as⟩⟩ : (ofAlgSpace W.V).toSchPseudofunctor.obj b)),
          z = y.as →
          HEq (((flip V W p).2.hom.as.app b).toNatTrans.app
              (⟨⟨z⟩⟩ : (ofAlgSpace W.V).toSchPseudofunctor.obj b) ≫
              (g_n.app b).toFunctor.map k)
            (((flip V W p).2.hom.as.app b).toNatTrans.app
              (⟨⟨y.as⟩⟩ : (ofAlgSpace W.V).toSchPseudofunctor.obj b)) := by
        intro z k hz
        subst hz
        have hk : k = 𝟙 _ := Discrete.hom_eq
        exact heq_of_eq (by
          rw [hk]
          exact (congrArg (fun m => _ ≫ m)
            (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _))
      exact hgen _ _ (by rw [(hex n W).choose_spec]; rfl)
  refine ⟨e, ⟨hobj_lhs, ?_⟩, ?_⟩
  · intro V W p
    refine ⟨toF V W p, ⟨himg0 V W p, hfst0 V W p, hsnd V W p⟩, ?_⟩
    intro q' hq'
    obtain ⟨-, hf1', hf2'⟩ := hq'
    exact Sigma.ext_iff.mpr
      ⟨eq_of_heq (hf1'.trans (hfst0 V W p).symm), hf2'.trans (hsnd V W p).symm⟩
  · intro e' he'
    obtain ⟨c', hc'⟩ := he'
    have hgen_app : ∀ {α β : Type (u + 1)} {f₁ : α → β} {x₁ x₂ : α},
        HEq x₁ x₂ → HEq (f₁ x₁) (f₁ x₂) := by
      intro α β f₁ x₁ x₂ hx
      cases eq_of_heq hx
      rfl
    apply Iso.ext
    apply NatTrans.ext
    funext V
    apply Sheaf.hom_ext
    ext U x
    cases U with
    | op W =>
      obtain ⟨q', hq', -⟩ := hc' V W (cast (congrArg (fun T => T.obj (op W)) (c' V)) x)
      have hqeq : q' = toF V W (cast (congrArg (fun T => T.obj (op W)) (c' V)) x) :=
        Sigma.ext_iff.mpr
          ⟨eq_of_heq (hq'.2.1.trans
              (hfst0 V W (cast (congrArg (fun T => T.obj (op W)) (c' V)) x)).symm),
            hq'.2.2.trans
              (hsnd V W (cast (congrArg (fun T => T.obj (op W)) (c' V)) x)).symm⟩
      have hcast1 : HEq (cast (congrArg (fun T => T.obj (op W)) (hobj_lhs V).symm)
          (cast (congrArg (fun T => T.obj (op W)) (c' V)) x)) x :=
        (cast_heq _ _).trans (cast_heq _ _)
      have hleft : HEq ((e'.hom.app V).hom.app (op W) x)
          (toF V W (cast (congrArg (fun T => T.obj (op W)) (c' V)) x)) :=
        (hgen_app ((cast_heq _ _).trans (cast_heq _ _)).symm).trans
          (hq'.1.trans (heq_of_eq hqeq))
      have hright : HEq ((e.hom.app V).hom.app (op W) x)
          (toF V W (cast (congrArg (fun T => T.obj (op W)) (c' V)) x)) :=
        (hgen_app hcast1).symm.trans
          (himg0 V W (cast (congrArg (fun T => T.obj (op W)) (c' V)) x))
      exact eq_of_heq (hleft.trans hright.symm)

/-- Restricting the Čech pullback functor to degree `n` gives the section-pair functor of the
degree-`n` augmentation. -/
theorem relativeCechEtalePullbackFunctor_degreeRestriction_iso (hX : IsDeligneMumford X)
    (n : SemiSimplexCategoryᵒᵖ) :
    Nonempty (relativeCechEtalePullbackFunctor hS f hf a hX ⋙
        SimplicialSpaceEtaleSite.degreeRestriction
          (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1}
            (C := AlgebraicGeometry.Scheme.{u}) f a.map)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)) n ≅
      sectionPairFunctor (relativeCechSourceAugmentation hS f hf a n) hX
        (algebraicSpace_isDeligneMumford ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1}
            (C := AlgebraicGeometry.Scheme.{u}) f a.map)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).obj n))) := by
  obtain ⟨e, -, -⟩ := relativeCechEtalePullbackFunctor_degreeRestriction_iso_normalized hS f hf a hX n
  exact ⟨e⟩

/-- The sheaf-valued Čech pullback functor sends étale covering sieves on `X` to epimorphic
coproduct comparisons and jointly covers the terminal sheaf on the total site. -/
@[blueprint "relative_cotangent_etale_pullback_covering"]
theorem relativeCechEtalePullbackFunctor_covering (hX : IsDeligneMumford X) :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    let K := SimplicialSpaceEtaleSite.topology D
    letI : HasWeakSheafify K (Type (u + 1)) := (@instHasSheafifyType _ _ K).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) :=
      Sheaf.instHasColimitsOfSize
    let uFunc := relativeCechEtalePullbackFunctor hS f hf a hX
    (∀ (c : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S : Sieve c),
      S ∈ etaleTopology X.toSchPseudofunctor c →
      Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ c // S.arrows k }) => uFunc.map i.2.1)) ∧
    Epi (Sigma.desc fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
      terminal.from (uFunc.obj V)) := by
  intro D K uFunc
  let : HasWeakSheafify K (Type (u + 1)) := (@instHasSheafifyType _ _ K).isRightAdjoint
  let : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  let fiberIn : ∀ n : (SemiSimplexCategory)ᵒᵖ,
      AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor ⥤
        SimplicialSpaceEtaleSite D := fun n => SimplicialSpaceEtaleSite.degreeInclusion D n
  let res : ∀ n : (SemiSimplexCategory)ᵒᵖ,
      Sheaf K (Type (u + 1)) ⥤
        Sheaf (etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor) (Type (u + 1)) :=
    fun n => SimplicialSpaceEtaleSite.degreeRestriction D n
  have hres_jointly_faithful : ∀ {H₁ H₂ : Sheaf K (Type (u + 1))} (u v : H₁ ⟶ H₂),
      (∀ n, (res n).map u = (res n).map v) → u = v :=
    fun u v h => SimplicialSpaceEtaleSite.degreeRestriction_jointly_faithful D u v h
  have hres_uFunc_iso : ∀ n : (SemiSimplexCategory)ᵒᵖ,
      Nonempty (uFunc ⋙ res n ≅
        sectionPairFunctor (relativeCechSourceAugmentation hS f hf a n) hX
          (algebraicSpace_isDeligneMumford (D.obj n))) :=
    fun n => relativeCechEtalePullbackFunctor_degreeRestriction_iso hS f hf a hX n
  -- Step 6: Deduce both epimorphism statements from sectionPair_coveringSieve_epi and
  -- sectionPair_globalCoproductEpi.
  constructor
  · intro c S hSc
    constructor
    intro H u v huv
    apply hres_jointly_faithful
    intro n
    let g_n := relativeCechSourceAugmentation hS f hf a n
    let hDn := algebraicSpace_isDeligneMumford (D.obj n)
    let J_n := etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor
    let : HasWeakSheafify J_n (Type (u + 1)) := (instHasSheafifyType (J := J_n)).isRightAdjoint
    let : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J_n (Type (u + 1))) := Sheaf.instHasColimitsOfSize
    obtain ⟨e⟩ := hres_uFunc_iso n
    let u' : (sectionPairFunctor g_n hX hDn).obj c ⟶ (res n).obj H := e.inv.app c ≫ (res n).map u
    let v' : (sectionPairFunctor g_n hX hDn).obj c ⟶ (res n).obj H := e.inv.app c ≫ (res n).map v
    have hdesc :
        Sigma.desc (fun p :
          {p : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, d ⟶ c // S p.2} =>
            (sectionPairFunctor g_n hX hDn).map p.1.2) ≫ u' =
        Sigma.desc (fun p :
          {p : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, d ⟶ c // S p.2} =>
            (sectionPairFunctor g_n hX hDn).map p.1.2) ≫ v' := by
      apply Sigma.hom_ext
      intro p
      simp only [colimit.ι_desc_assoc, Cofan.mk_pt, Cofan.mk_ι_app]
      have hcomp : uFunc.map p.1.2 ≫ u = uFunc.map p.1.2 ≫ v := by
        have hi := congrArg (Sigma.ι (fun i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            { k : d ⟶ c // S.arrows k } => uFunc.obj i.1) ⟨p.1.1, ⟨p.1.2, p.2⟩⟩ ≫ ·) huv
        simpa [← Category.assoc] using hi
      have hres_comp : (res n).map (uFunc.map p.1.2) ≫ (res n).map u =
          (res n).map (uFunc.map p.1.2) ≫ (res n).map v := by
        rw [← Functor.map_comp, hcomp, Functor.map_comp]
      calc (sectionPairFunctor g_n hX hDn).map p.1.2 ≫ u'
          = ((sectionPairFunctor g_n hX hDn).map p.1.2 ≫ e.inv.app c) ≫ (res n).map u :=
            (Category.assoc _ _ _).symm
        _ = (e.inv.app p.1.1 ≫ (uFunc ⋙ res n).map p.1.2) ≫ (res n).map u :=
            congrArg (· ≫ (res n).map u) (e.inv.naturality p.1.2)
        _ = e.inv.app p.1.1 ≫ ((res n).map (uFunc.map p.1.2) ≫ (res n).map u) :=
            Category.assoc _ _ _
        _ = e.inv.app p.1.1 ≫ ((res n).map (uFunc.map p.1.2) ≫ (res n).map v) :=
            congrArg (e.inv.app p.1.1 ≫ ·) hres_comp
        _ = (e.inv.app p.1.1 ≫ (uFunc ⋙ res n).map p.1.2) ≫ (res n).map v :=
            (Category.assoc _ _ _).symm
        _ = ((sectionPairFunctor g_n hX hDn).map p.1.2 ≫ e.inv.app c) ≫ (res n).map v :=
            congrArg (· ≫ (res n).map v) (e.inv.naturality p.1.2).symm
        _ = (sectionPairFunctor g_n hX hDn).map p.1.2 ≫ v' :=
            Category.assoc _ _ _
    have : Epi (Sigma.desc (fun p :
        {p : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, d ⟶ c // S p.2} =>
          (sectionPairFunctor g_n hX hDn).map p.1.2)) :=
      sectionPair_coveringSieve_epi g_n hX hDn c S hSc
    have huv' : u' = v' := (cancel_epi _).1 hdesc
    exact (cancel_epi (e.inv.app c)).1 huv'
  · constructor
    intro H u v huv
    apply hres_jointly_faithful
    intro n
    let g_n := relativeCechSourceAugmentation hS f hf a n
    let hDn := algebraicSpace_isDeligneMumford (D.obj n)
    let J_n := etaleTopology (ofAlgSpace (D.obj n)).toSchPseudofunctor
    let : HasWeakSheafify J_n (Type (u + 1)) := (instHasSheafifyType (J := J_n)).isRightAdjoint
    let : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J_n (Type (u + 1))) := Sheaf.instHasColimitsOfSize
    obtain ⟨e⟩ := hres_uFunc_iso n
    have hUniq : ∀ W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor,
        Unique (((res n).obj (⊤_ Sheaf K (Type (u + 1)))).obj.obj (op W)) := by
      intro W
      have hT := IsTerminal.isTerminalObj
        (sheafToPresheaf K (Type (u + 1)) ⋙ (evaluation _ _).obj (op ((fiberIn n).obj W)))
        (⊤_ Sheaf K (Type (u + 1))) terminalIsTerminal
      exact Types.isTerminalEquivUnique _ hT
    have hResTerm : IsTerminal ((res n).obj (⊤_ Sheaf K (Type (u + 1)))) :=
      IsTerminal.ofUniqueHom
        (fun F => ObjectProperty.homMk
          { app := fun W => TypeCat.ofHom (fun _ => (hUniq W.unop).default)
            naturality := fun _ _ _ => by ext _; exact (hUniq _).instSubsingleton.elim _ _ })
        (fun F m => by apply Sheaf.hom_ext; ext W x; exact (hUniq W.unop).uniq _)
    let eT : (res n).obj (⊤_ Sheaf K (Type (u + 1))) ≅ ⊤_ Sheaf J_n (Type (u + 1)) :=
      hResTerm.uniqueUpToIso terminalIsTerminal
    let u' : (⊤_ Sheaf J_n (Type (u + 1))) ⟶ (res n).obj H := eT.inv ≫ (res n).map u
    let v' : (⊤_ Sheaf J_n (Type (u + 1))) ⟶ (res n).obj H := eT.inv ≫ (res n).map v
    have hdesc :
        Sigma.desc (fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
          terminal.from ((sectionPairFunctor g_n hX hDn).obj V)) ≫ u' =
        Sigma.desc (fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
          terminal.from ((sectionPairFunctor g_n hX hDn).obj V)) ≫ v' := by
      apply Sigma.hom_ext
      intro V
      simp only [colimit.ι_desc_assoc, Cofan.mk_pt, Cofan.mk_ι_app]
      have hcomp : terminal.from (uFunc.obj V) ≫ u = terminal.from (uFunc.obj V) ≫ v := by
        have hi := congrArg (Sigma.ι (fun W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
            uFunc.obj W) V ≫ ·) huv
        simpa [← Category.assoc] using hi
      have hres_comp : (res n).map (terminal.from (uFunc.obj V)) ≫ (res n).map u =
          (res n).map (terminal.from (uFunc.obj V)) ≫ (res n).map v := by
        rw [← Functor.map_comp, hcomp, Functor.map_comp]
      have hterm : terminal.from ((sectionPairFunctor g_n hX hDn).obj V) =
          e.inv.app V ≫ (res n).map (terminal.from (uFunc.obj V)) ≫ eT.hom :=
        terminal.hom_ext _ _
      rw [hterm]
      dsimp only [u', v']
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
      rw [hres_comp]
    have : Epi (Sigma.desc fun V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor =>
        terminal.from ((sectionPairFunctor g_n hX hDn).obj V)) :=
      sectionPair_globalCoproductEpi g_n hX hDn
    have huv' : u' = v' := (cancel_epi _).1 hdesc
    exact (cancel_epi eT.inv).1 huv'

/-- Transport of epimorphy from the total relative Čech étale site to degree
zero: if the coproduct comparison along the total pullback functor is an
epimorphism, so is the coproduct comparison along the degree-zero
section-pair functor. The cocontinuity of the degree-zero inclusion is taken
as an instance parameter. -/
@[blueprint "relative_cech_pullback_epi_transport_degree0"]
theorem relativeCechPullbackEpiTransportDegree0 (hX : IsDeligneMumford X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S' : Sieve V)
    [(SimplicialSpaceEtaleSite.degreeInclusion
      (strictifyRepresentedDiagram
        (relativeCechDiagram.{u + 1, u, u, u + 1}
          (C := AlgebraicGeometry.Scheme.{u}) f a.map)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
        (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2))
      (Opposite.op (SemiSimplexCategory.mk 0))).IsCocontinuous
      (etaleTopology (ofAlgSpace
        ((strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1}
            (C := AlgebraicGeometry.Scheme.{u}) f a.map)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)).obj
          (Opposite.op (SemiSimplexCategory.mk 0)))).toSchPseudofunctor)
      (SimplicialSpaceEtaleSite.topology
        (strictifyRepresentedDiagram
          (relativeCechDiagram.{u + 1, u, u, u + 1}
            (C := AlgebraicGeometry.Scheme.{u}) f a.map)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
          (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)))] :
    let D := strictifyRepresentedDiagram
      (relativeCechDiagram.{u + 1, u, u, u + 1}
        (C := AlgebraicGeometry.Scheme.{u}) f a.map)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.1)
      (fun n => (relativeCechAlgebraicSpaceModels hS f hf a n).1.2)
    letI : HasWeakSheafify (etaleTopology (ofAlgSpace (D.obj (Opposite.op (SemiSimplexCategory.mk 0)))).toSchPseudofunctor)
      (Type (u + 1)) := (instHasSheafifyType _).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1}
      (Sheaf (etaleTopology (ofAlgSpace (D.obj (Opposite.op (SemiSimplexCategory.mk 0)))).toSchPseudofunctor) (Type (u + 1))) :=
      Sheaf.instHasColimitsOfSize
    letI : HasWeakSheafify (SimplicialSpaceEtaleSite.topology D)
      (Type (u + 1)) := (instHasSheafifyType _).isRightAdjoint
    letI : HasColimitsOfSize.{u + 1, u + 1}
      (Sheaf (SimplicialSpaceEtaleSite.topology D) (Type (u + 1))) :=
      Sheaf.instHasColimitsOfSize
    Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ V // S'.arrows k }) =>
      (relativeCechEtalePullbackFunctor hS f hf a hX).map i.2.1) →
    Epi (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ V // S'.arrows k }) =>
      (sectionPairFunctor
        (relativeCechSourceAugmentation hS f hf a (Opposite.op (SemiSimplexCategory.mk 0))) hX
        (algebraicSpace_isDeligneMumford _)).map i.2.1) := by
  intro D hEpiTot
  classical
  let n0 : SemiSimplexCategoryᵒᵖ := Opposite.op (SemiSimplexCategory.mk 0)
  let J0 := etaleTopology (ofAlgSpace (D.obj n0)).toSchPseudofunctor
  let K := SimplicialSpaceEtaleSite.topology D
  letI : HasWeakSheafify K (Type (u + 1)) := (@instHasSheafifyType _ _ K).isRightAdjoint
  letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf K (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  letI : HasWeakSheafify J0 (Type (u + 1)) := (@instHasSheafifyType _ _ J0).isRightAdjoint
  letI : HasColimitsOfSize.{u + 1, u + 1} (Sheaf J0 (Type (u + 1))) :=
    Sheaf.instHasColimitsOfSize
  let uFunc := relativeCechEtalePullbackFunctor hS f hf a hX
  let SP := sectionPairFunctor (relativeCechSourceAugmentation hS f hf a n0) hX
    (algebraicSpace_isDeligneMumford _)
  letI : (SimplicialSpaceEtaleSite.degreeInclusion D n0).IsContinuous J0 K :=
    ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
      (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n0 H)⟩
  obtain ⟨isoDR⟩ :=
    relativeCechEtalePullbackFunctor_degreeRestriction_iso hS f hf a hX n0
  haveI : Sheaf.IsLocallySurjective
      (Sigma.desc fun (i : Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ V // S'.arrows k }) => uFunc.map i.2.1) :=
    (Sheaf.isLocallySurjective_iff_epi _).mpr hEpiTot
  constructor
  intro H u v huv
  apply Sheaf.hom_ext
  ext W s
  rcases W with ⟨W⟩
  let U0 := (SimplicialSpaceEtaleSite.degreeInclusion D n0).obj W
  let sDR : ((uFunc ⋙ SimplicialSpaceEtaleSite.degreeRestriction D n0).obj V).obj.obj
        (op W) :=
    (isoDR.inv.app V).hom.app (op W) s
  let sTot : (uFunc.obj V).obj.obj (op U0) := sDR
  let descTot : (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ V // S'.arrows k }) => uFunc.obj i.1) ⟶ uFunc.obj V :=
    Sigma.desc fun i => uFunc.map i.2.1
  have hT : Presheaf.imageSieve descTot.hom sTot ∈ K U0 :=
    Presheaf.imageSieve_mem K descTot.hom sTot
  have hPull : (Presheaf.imageSieve descTot.hom sTot).functorPullback
        (SimplicialSpaceEtaleSite.degreeInclusion D n0) ∈ J0 W :=
    Functor.IsCocontinuous.cover_lift hT
  have hsep := (isSheaf_iff_isSheaf_of_type J0 H.obj).1 H.property
    ((Presheaf.imageSieve descTot.hom sTot).functorPullback
      (SimplicialSpaceEtaleSite.degreeInclusion D n0)) hPull
  refine hsep.isSeparatedFor.ext fun W' a ha => ?_
  have ha' : (Presheaf.imageSieve descTot.hom sTot).arrows
      ((SimplicialSpaceEtaleSite.degreeInclusion D n0).map a) := by
    exact ha
  obtain ⟨tC, htC⟩ := ha'
  set isoCop : (presheafToSheaf K (Type (u + 1))).obj
        (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj) ≅
      ∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => uFunc.obj i.1 :=
    IsColimit.coconePointsIsoOfNatIso
      (isColimitOfPreserves (presheafToSheaf K (Type (u + 1)))
        (colimit.isColimit _))
      (colimit.isColimit _)
      ((eqToIso (by
        apply Discrete.functor_ext
        intro i
        rfl :
        (Discrete.functor (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)) ⋙
          presheafToSheaf K (Type (u + 1)) =
        (Discrete.functor (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            { k : d ⟶ V // S'.arrows k }) => uFunc.obj i.1)) ⋙
          sheafToPresheaf K (Type (u + 1)) ⋙ presheafToSheaf K (Type (u + 1)))).trans
        ((Functor.isoWhiskerLeft (Discrete.functor
          (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            { k : d ⟶ V // S'.arrows k }) => uFunc.obj i.1))
          (NatIso.ofComponents (fun G =>
            asIso ((sheafificationAdjunction K (Type (u + 1))).counit.app G))
            (fun f => (sheafificationAdjunction K (Type (u + 1))).counit.naturality f))).trans
          (eqToIso (Functor.comp_id _)))) with hisoCopEq
  let tC' : ((presheafToSheaf K (Type (u + 1))).obj
        (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)).obj.obj
        (op ((SimplicialSpaceEtaleSite.degreeInclusion D n0).obj W')) :=
    isoCop.inv.hom.app _ tC
  haveI : Presheaf.IsLocallySurjective K
      ((sheafificationAdjunction K (Type (u + 1))).unit.app (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)) :=
    Presheaf.isLocallySurjective_toSheafify' K
      (P := ∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)
  have hT2 : Presheaf.imageSieve
        ((sheafificationAdjunction K (Type (u + 1))).unit.app (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)) tC' ∈
      K ((SimplicialSpaceEtaleSite.degreeInclusion D n0).obj W') :=
    Presheaf.imageSieve_mem K
      ((sheafificationAdjunction K (Type (u + 1))).unit.app
        (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)) tC'
  have hPull2 : (Presheaf.imageSieve
        ((sheafificationAdjunction K (Type (u + 1))).unit.app (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)) tC').functorPullback
        (SimplicialSpaceEtaleSite.degreeInclusion D n0) ∈ J0 W' :=
    Functor.IsCocontinuous.cover_lift hT2
  have hsep2 := (isSheaf_iff_isSheaf_of_type J0 H.obj).1 H.property
    ((Presheaf.imageSieve
      ((sheafificationAdjunction K (Type (u + 1))).unit.app (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)) tC').functorPullback
      (SimplicialSpaceEtaleSite.degreeInclusion D n0)) hPull2
  refine hsep2.isSeparatedFor.ext fun W'' b hb => ?_
  obtain ⟨tC2, htC2⟩ := hb
  let U2 := (SimplicialSpaceEtaleSite.degreeInclusion D n0).obj W''
  let Fd := Discrete.functor (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)
  let eEval := colimitObjIsoColimitCompEvaluation Fd (op U2)
  let cSig := CofanTypes.sigma (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      { k : d ⟶ V // S'.arrows k }) => ((uFunc.obj i.1).obj).obj (op U2))
  let fam2 : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ V // S'.arrows k }) → Type (u + 1) :=
    fun i => ((uFunc.obj i.1).obj).obj (op U2)
  let hcSigIs : IsColimit ((Discrete.functor fam2).coconeTypesEquiv cSig) :=
    Classical.choice ((Functor.CoconeTypes.isColimit_iff cSig).mp
      (CofanTypes.isColimit_sigma fam2))
  set eTy : colimit (Fd ⋙ (evaluation _ _).obj (op U2)) ≅ cSig.pt :=
    (colimit.isColimit _).coconePointsIsoOfNatIso hcSigIs
      (eqToIso (by apply Discrete.functor_ext; intro i; rfl)) with heTyEq
  let z2 : (Σ i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ V // S'.arrows k }), ((uFunc.obj i.1).obj).obj (op U2)) :=
    (ConcreteCategory.hom eTy.hom) ((ConcreteCategory.hom eEval.hom) tC2)
  obtain ⟨iC, tiC, hz2⟩ : ∃ (i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ V // S'.arrows k })) (ti : ((uFunc.obj i.1).obj).obj (op U2)),
      (⟨i, ti⟩ : (Σ i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        { k : d ⟶ V // S'.arrows k }), ((uFunc.obj i.1).obj).obj (op U2))) =
        (ConcreteCategory.hom eTy.hom) ((ConcreteCategory.hom eEval.hom) tC2) :=
    ⟨z2.1, z2.2, rfl⟩
  have hz2eq : (ConcreteCategory.hom eTy.hom) ((ConcreteCategory.hom eEval.hom) tC2) =
      ⟨iC, tiC⟩ := hz2.symm
  have hιeq : (ConcreteCategory.hom eTy.hom)
        ((ConcreteCategory.hom eEval.hom)
          ((Sigma.ι (fun i => (uFunc.obj i.1).obj) iC).app (op U2) tiC)) =
      ⟨iC, tiC⟩ := by
    have h1 := ConcreteCategory.congr_hom
      (colimitObjIsoColimitCompEvaluation_ι_app_hom Fd ⟨iC⟩ (op U2)) tiC
    simp only [types_comp_apply] at h1
    have h2 := ConcreteCategory.congr_hom
      ((colimit.isColimit (Fd ⋙ (evaluation _ _).obj (op U2))).comp_coconePointsIsoOfNatIso_hom
        hcSigIs (eqToIso (by apply Discrete.functor_ext; intro i; rfl)) ⟨iC⟩) tiC
    simp only [types_comp_apply] at h2
    have h3 : cSig.ι ⟨iC⟩ tiC = (⟨iC, tiC⟩ : cSig.pt) := rfl
    rw [h1]
    simpa [heTyEq, h3] using h2
  have htC2eq : (Sigma.ι (fun i => (uFunc.obj i.1).obj) iC).app (op U2) tiC = tC2 := by
    have hbij : Function.Bijective (fun x => (ConcreteCategory.hom eTy.hom)
        ((ConcreteCategory.hom eEval.hom) x)) :=
      (ConcreteCategory.bijective_of_isIso eTy.hom).comp
        (ConcreteCategory.bijective_of_isIso eEval.hom)
    exact hbij.injective (hιeq.trans hz2eq.symm)
  let a1 := ((sheafificationAdjunction K (Type (u + 1))).unit.app
    ((uFunc.obj iC.1).obj)).app (op U2) tiC
  have htri : (ConcreteCategory.hom
        (((sheafToPresheaf K (Type (u + 1))).map
          ((sheafificationAdjunction K (Type (u + 1))).counit.app
            (uFunc.obj iC.1))).app (op U2))) a1 = tiC := by
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        ((sheafificationAdjunction K (Type (u + 1))).right_triangle_components
          (uFunc.obj iC.1)) (op U2)) tiC
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h
    exact h
  have hisoι : (presheafToSheaf K (Type (u + 1))).map
        (Sigma.ι (fun i => (uFunc.obj i.1).obj) iC) ≫ isoCop.hom =
      (sheafificationAdjunction K (Type (u + 1))).counit.app (uFunc.obj iC.1) ≫
        Sigma.ι (fun i => uFunc.obj i.1) iC := by
    have h := (isColimitOfPreserves (presheafToSheaf K (Type (u + 1)))
      (colimit.isColimit (Discrete.functor
        (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)))).comp_coconePointsIsoOfNatIso_hom
      (colimit.isColimit (Discrete.functor
        (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
          { k : d ⟶ V // S'.arrows k }) => uFunc.obj i.1)))
      (((eqToIso (by
        apply Discrete.functor_ext
        intro i
        rfl :
        (Discrete.functor
            (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
              { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)) ⋙
          presheafToSheaf K (Type (u + 1)) =
        (Discrete.functor
            (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
              { k : d ⟶ V // S'.arrows k }) => uFunc.obj i.1)) ⋙
          sheafToPresheaf K (Type (u + 1)) ⋙ presheafToSheaf K (Type (u + 1)))).trans
        ((Functor.isoWhiskerLeft (Discrete.functor
          (fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
            { k : d ⟶ V // S'.arrows k }) => uFunc.obj i.1))
          (NatIso.ofComponents (fun G =>
            asIso ((sheafificationAdjunction K (Type (u + 1))).counit.app G))
            (fun f => (sheafificationAdjunction K (Type (u + 1))).counit.naturality f))).trans
          (eqToIso (Functor.comp_id _))))) ⟨iC⟩
    simpa [hisoCopEq] using h
  have hClaim1 : (ConcreteCategory.hom (isoCop.hom.hom.app (op U2)))
        ((ConcreteCategory.hom
          (((sheafificationAdjunction K (Type (u + 1))).unit.app
            (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)).app (op U2))) tC2) =
      (ConcreteCategory.hom
        ((Sigma.ι (fun i => uFunc.obj i.1) iC).hom.app (op U2))) tiC := by
    have hunit : (ConcreteCategory.hom
            (((sheafificationAdjunction K (Type (u + 1))).unit.app
              (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)).app (op U2))) tC2 =
        (ConcreteCategory.hom
          (((presheafToSheaf K (Type (u + 1))).map
            (Sigma.ι (fun i => (uFunc.obj i.1).obj) iC)).hom.app (op U2))) a1 := by
      rw [← htC2eq]
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app
          ((sheafificationAdjunction K (Type (u + 1))).unit.naturality
            (Sigma.ι (fun i => (uFunc.obj i.1).obj) iC)) (op U2)) tiC
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h
    rw [hunit]
    have h2 := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (congrArg (sheafToPresheaf K (Type (u + 1))).map hisoι) (op U2)) a1
    simp only [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply] at h2
    rw [htri] at h2
    exact h2
  have hClaim2 : (ConcreteCategory.hom (isoCop.hom.hom.app (op U2)))
        ((ConcreteCategory.hom
          (((sheafificationAdjunction K (Type (u + 1))).unit.app
            (∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, { k : d ⟶ V // S'.arrows k }) => (uFunc.obj i.1).obj)).app (op U2))) tC2) =
      (ConcreteCategory.hom
        (((∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, { k : d ⟶ V // S'.arrows k }) => uFunc.obj i.1).obj).map
          ((SimplicialSpaceEtaleSite.degreeInclusion D n0).map b).op)) tC := by
    rw [htC2]
    have hnat := ConcreteCategory.congr_hom
      (isoCop.hom.hom.naturality ((SimplicialSpaceEtaleSite.degreeInclusion D n0).map b).op) tC'
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat
    have hhomtC' : (ConcreteCategory.hom
          (isoCop.hom.hom.app (op ((SimplicialSpaceEtaleSite.degreeInclusion D n0).obj W')))) tC' =
        tC := by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (congrArg (sheafToPresheaf K (Type (u + 1))).map isoCop.inv_hom_id)
          (op ((SimplicialSpaceEtaleSite.degreeInclusion D n0).obj W'))) tC
      simp only [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ConcreteCategory.id_apply] at h
      exact h
    simpa [hhomtC'] using hnat
  have hKEY2 : (ConcreteCategory.hom ((uFunc.map iC.2.1).hom.app (op U2))) tiC =
      (ConcreteCategory.hom
        ((uFunc.obj V).obj.map
          (((SimplicialSpaceEtaleSite.degreeInclusion D n0).map b ≫
            (SimplicialSpaceEtaleSite.degreeInclusion D n0).map a).op))) sTot := by
    have hdesc : (ConcreteCategory.hom (descTot.hom.app (op U2)))
          ((ConcreteCategory.hom
            ((Sigma.ι (fun i => uFunc.obj i.1) iC).hom.app (op U2))) tiC) =
        (ConcreteCategory.hom ((uFunc.map iC.2.1).hom.app (op U2))) tiC := by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (congrArg (sheafToPresheaf K (Type (u + 1))).map
            (Sigma.ι_comp_desc (fun i => uFunc.map i.2.1) iC)) (op U2)) tiC
      simp only [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply] at h
      exact h
    have hrestrict : (ConcreteCategory.hom (descTot.hom.app (op U2)))
          ((ConcreteCategory.hom
            ((Sigma.ι (fun i => uFunc.obj i.1) iC).hom.app (op U2))) tiC) =
        (ConcreteCategory.hom
          ((uFunc.obj V).obj.map
            (((SimplicialSpaceEtaleSite.degreeInclusion D n0).map b ≫
              (SimplicialSpaceEtaleSite.degreeInclusion D n0).map a).op))) sTot := by
      have hιtC : (ConcreteCategory.hom
              ((Sigma.ι (fun i => uFunc.obj i.1) iC).hom.app (op U2))) tiC =
          (ConcreteCategory.hom
            (((∐ fun i : (Σ d : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, { k : d ⟶ V // S'.arrows k }) => uFunc.obj i.1).obj).map
              ((SimplicialSpaceEtaleSite.degreeInclusion D n0).map b).op)) tC :=
        hClaim1.symm.trans hClaim2
      rw [hιtC]
      have hnat := ConcreteCategory.congr_hom
        (descTot.hom.naturality ((SimplicialSpaceEtaleSite.degreeInclusion D n0).map b).op) tC
      simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat
      rw [hnat, htC]
      simp only [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact hdesc.symm.trans hrestrict
  let siC : (SP.obj iC.1).obj.obj (op W'') :=
    (ConcreteCategory.hom ((isoDR.hom.app iC.1).hom.app (op W''))) tiC
  have hA : (ConcreteCategory.hom ((SP.map iC.2.1).hom.app (op W''))) siC =
      (ConcreteCategory.hom ((SP.obj V).obj.map (b ≫ a).op)) s := by
    have hnat1 := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (congrArg (sheafToPresheaf J0 (Type (u + 1))).map (isoDR.hom.naturality iC.2.1))
        (op W'')) tiC
    simp only [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat1
    have hnat2 := ConcreteCategory.congr_hom ((isoDR.hom.app V).hom.naturality (b ≫ a).op) sDR
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat2
    have hinv : (ConcreteCategory.hom ((isoDR.hom.app V).hom.app (op W)))
          ((ConcreteCategory.hom ((isoDR.inv.app V).hom.app (op W))) s) = s := by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app
          (congrArg (sheafToPresheaf J0 (Type (u + 1))).map
            (NatTrans.congr_app isoDR.inv_hom_id V)) (op W)) s
      simp only [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ConcreteCategory.id_apply] at h
      exact h
    have hinv' : (ConcreteCategory.hom ((isoDR.hom.app V).hom.app (op W))) sDR = s := hinv
    rw [hinv'] at hnat2
    have hsDR : (ConcreteCategory.hom
          ((uFunc.obj V).obj.map
            (((SimplicialSpaceEtaleSite.degreeInclusion D n0).map b ≫
              (SimplicialSpaceEtaleSite.degreeInclusion D n0).map a).op))) sTot =
        (ConcreteCategory.hom
          (((uFunc ⋙ SimplicialSpaceEtaleSite.degreeRestriction D n0).obj V).obj.map
            (b ≫ a).op)) sDR := by
      rw [← Functor.map_comp (SimplicialSpaceEtaleSite.degreeInclusion D n0) b a]
      rfl
    calc (ConcreteCategory.hom ((SP.map iC.2.1).hom.app (op W''))) siC
        = (ConcreteCategory.hom ((isoDR.hom.app V).hom.app (op W'')))
            ((ConcreteCategory.hom ((uFunc.map iC.2.1).hom.app (op U2))) tiC) := hnat1.symm
      _ = (ConcreteCategory.hom ((isoDR.hom.app V).hom.app (op W'')))
            ((ConcreteCategory.hom
              ((uFunc.obj V).obj.map
                (((SimplicialSpaceEtaleSite.degreeInclusion D n0).map b ≫
                  (SimplicialSpaceEtaleSite.degreeInclusion D n0).map a).op))) sTot) := by
          rw [hKEY2]
      _ = (ConcreteCategory.hom ((SP.obj V).obj.map (b ≫ a).op)) s := by
          rw [hsDR]; exact hnat2
  have huvapp : (ConcreteCategory.hom (u.hom.app (op W'')))
        ((ConcreteCategory.hom ((SP.map iC.2.1).hom.app (op W''))) siC) =
      (ConcreteCategory.hom (v.hom.app (op W'')))
        ((ConcreteCategory.hom ((SP.map iC.2.1).hom.app (op W''))) siC) := by
    have hcomp : SP.map iC.2.1 ≫ u = SP.map iC.2.1 ≫ v := by
      have h := congrArg (Sigma.ι (fun i => SP.obj i.1) iC ≫ ·) huv
      simp only [← Category.assoc, Sigma.ι_comp_desc] at h
      exact h
    have h := ConcreteCategory.congr_hom
      (NatTrans.congr_app
        (congrArg (sheafToPresheaf J0 (Type (u + 1))).map hcomp) (op W'')) siC
    simp only [Functor.map_comp, NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    exact h
  have hgoal1 : (ConcreteCategory.hom (H.obj.map (b ≫ a).op))
        ((ConcreteCategory.hom (u.hom.app (op W))) s) =
      (ConcreteCategory.hom (u.hom.app (op W'')))
        ((ConcreteCategory.hom ((SP.map iC.2.1).hom.app (op W''))) siC) := by
    rw [hA]
    have hnat := ConcreteCategory.congr_hom (u.hom.naturality (b ≫ a).op) s
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat
    exact hnat.symm
  have hgoal2 : (ConcreteCategory.hom (H.obj.map (b ≫ a).op))
        ((ConcreteCategory.hom (v.hom.app (op W))) s) =
      (ConcreteCategory.hom (v.hom.app (op W'')))
        ((ConcreteCategory.hom ((SP.map iC.2.1).hom.app (op W''))) siC) := by
    rw [hA]
    have hnat := ConcreteCategory.congr_hom (v.hom.naturality (b ≫ a).op) s
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at hnat
    exact hnat.symm
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]
  exact hgoal1.trans (huvapp.trans hgoal2.symm)

end HodgeAtoms.Stack
