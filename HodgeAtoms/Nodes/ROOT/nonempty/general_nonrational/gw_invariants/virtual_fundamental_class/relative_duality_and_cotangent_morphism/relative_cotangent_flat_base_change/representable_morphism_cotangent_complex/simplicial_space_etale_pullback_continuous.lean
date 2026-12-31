module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_flat
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.precoverage.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.topology.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

universe u

/-- Levelwise base change is continuous for the respective total small étale topologies. -/
@[blueprint "simplicial_space_etale_pullback_continuous"]
theorem pullbackFunctor_isContinuous {X Y : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (a : X ⟶ Y) :
    (pullbackFunctor a).IsContinuous (topology Y) (topology X) := by
  have := pullbackFunctor_representablyFlat a
  rw [Functor.isContinuous_iff_coverPreserving]
  let F := pullbackFunctor a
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
      ∀ {P A B C : AlgSpace.{u}} {p₁ : P ⟶ A} {p₂ : P.obj ⟶ B.obj} {f₀ : A.obj ⟶ C.obj}
        {q₀ : B ⟶ C},
        IsPullback p₁.hom p₂ f₀ q₀.hom → IsEtaleSpaceHom q₀ → IsEtaleSpaceHom p₁ := by
    intro P A B C p₁ p₂ f₀ q₀ hPB hq
    obtain ⟨_, _, hq⟩ := (isEtaleSpaceHom_iff _).1 hq
    rw [isEtaleSpaceHom_iff]
    refine ⟨fun T => isGroupoid _ T, fun T => isGroupoid _ T, ?_⟩
    intro T t
    let k := homOfStrongTrans t
    let tC : StackInGroupoids.Hom (schemeStack T) (ofAlgSpace C) :=
      HodgeAtoms.Stack.ofPresheafHom (k ≫ f₀)
    obtain ⟨R, hR⟩ := hq T tC
    obtain ⟨r, hr⟩ := R.exists_isPullback
    change IsPullback r R.toBase q₀.hom (k ≫ f₀) at hr
    let l := hPB.lift (R.toBase ≫ k) r hr.w.symm
    have hLeft : IsPullback l R.toBase p₁.hom k :=
      IsPullback.of_right (h₁₂ := p₂) (v₁₃ := q₀.hom) (h₂₂ := f₀)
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
  -- The base change of a chart map with invertible indexing component is a pullback square.
  have sq : ∀ {V U : SimplicialSpaceEtaleSite Y} (u : V ⟶ U), IsIso u.hom.right →
      IsPullback (source.map (F.map u)).hom
        (pullback.snd (a.app V.obj.right).hom V.obj.hom.hom)
        (pullback.snd (a.app U.obj.right).hom U.obj.hom.hom) (source.map u).hom := by
    intro V U u hu
    have hXi : IsIso (X.map u.hom.right).hom :=
      (inferInstance : IsIso ((ObjectProperty.ι _).map (X.map u.hom.right)))
    have hYi : IsIso (Y.map u.hom.right).hom :=
      (inferInstance : IsIso ((ObjectProperty.ι _).map (Y.map u.hom.right)))
    have hnat : (a.app V.obj.right).hom ≫ (Y.map u.hom.right).hom =
        (X.map u.hom.right).hom ≫ (a.app U.obj.right).hom :=
      (congrArg (fun f => InducedCategory.Hom.hom f) (a.naturality u.hom.right)).symm
    have low : IsPullback (a.app V.obj.right).hom (X.map u.hom.right).hom
        (Y.map u.hom.right).hom (a.app U.obj.right).hom :=
      IsPullback.of_vert_isIso ⟨hnat⟩
    have outer := (IsPullback.of_hasPullback (a.app V.obj.right).hom V.obj.hom.hom).flip.paste_vert
      low
    have hfst : (source.map (F.map u)).hom ≫ pullback.fst (a.app U.obj.right).hom U.obj.hom.hom =
        pullback.fst (a.app V.obj.right).hom V.obj.hom.hom ≫ (X.map u.hom.right).hom :=
      pullback.lift_fst _ _ _
    have hsnd : (source.map (F.map u)).hom ≫ pullback.snd (a.app U.obj.right).hom U.obj.hom.hom =
        pullback.snd (a.app V.obj.right).hom V.obj.hom.hom ≫ (source.map u).hom :=
      pullback.lift_snd _ _ _
    have hw : (source.map u).hom ≫ U.obj.hom.hom = V.obj.hom.hom ≫ (Y.map u.hom.right).hom :=
      congrArg (fun f => InducedCategory.Hom.hom f) u.hom.w
    rw [← hfst, ← hw] at outer
    exact (IsPullback.of_bot outer hsnd.symm
      (IsPullback.of_hasPullback (a.app U.obj.right).hom U.obj.hom.hom).flip).flip
  -- (b) coverings go to coverings
  have hcov : ∀ {U : SimplicialSpaceEtaleSite Y} {R : Presieve U},
      R ∈ (precoverage Y) U → R.map F ∈ (precoverage X) (F.obj U) := by
    intro U R hR
    rw [SimplicialSpaceEtaleSite.precoverage_mem_iff] at hR
    obtain ⟨h1, h2⟩ := hR
    rw [SimplicialSpaceEtaleSite.precoverage_mem_iff]
    refine ⟨?_, ?_⟩
    · rintro _ _ ⟨hu⟩
      obtain ⟨hiso, het⟩ := h1 _ hu
      exact ⟨hiso, pullback_fst_isEtale (sq _ hiso) het⟩
    · intro z
      obtain ⟨V, u, hu, y, hy⟩ :=
        h2 (Points.map (pullback.snd (a.app U.obj.right).hom U.obj.hom.hom) z)
      obtain ⟨w, hw1, -⟩ := points_pullback_lift (sq u (h1 u hu).1) z y hy.symm
      exact ⟨F.obj V, F.map u, Presieve.map.of hu, w, hw1⟩
  refine ⟨fun {U S} hS => ?_⟩
  rw [SimplicialSpaceEtaleSite.topology_eq] at hS
  induction hS with
  | of U R hR =>
    rw [← Sieve.generate_map_eq_functorPushforward, SimplicialSpaceEtaleSite.topology_eq]
    exact Precoverage.generate_mem_toGrothendieck (hcov hR)
  | top U =>
    rw [Sieve.functorPushforward_top]
    exact (topology X).top_mem _
  | pullback U S _ V f ih =>
    apply (topology X).superset_covering _ ((topology X).pullback_stable (F.map f) ih)
    rintro Z g ⟨W, s, h, hs, e⟩
    obtain ⟨m, i, i', hii'⟩ := IsCofiltered.cospan
      (StructuredArrow.homMk f rfl : StructuredArrow.mk g ⟶ StructuredArrow.mk (g ≫ F.map f))
      (StructuredArrow.homMk s e.symm : StructuredArrow.mk h ⟶ StructuredArrow.mk (g ≫ F.map f))
    refine ⟨m.right, i.right, m.hom, ?_, ?_⟩
    · have := congrArg CommaMorphism.right hii'
      simp only [StructuredArrow.comp_right, StructuredArrow.homMk_right] at this
      change S.arrows (i.right ≫ f)
      rw [this]
      exact S.downward_closed hs _
    · exact (StructuredArrow.w i).symm
  | transitive U S R _ _ ihS ihR =>
    apply (topology X).transitive ihS
    rintro Z g ⟨W, s, h, hs, rfl⟩
    apply (topology X).superset_covering _ ((topology X).pullback_stable h (ihR hs))
    rintro Z' k ⟨W', t, h', ht, e⟩
    exact ⟨W', t ≫ s, h', ht, by simp only [Functor.map_comp]; rw [reassoc_of% e]⟩

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
