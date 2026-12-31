module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_etale_augmentation
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.etale_chart_point
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.lisse_affine_chart_site
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
import Mathlib.AlgebraicGeometry.Sites.EtalePoint

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every geometric point of an algebraic stack is the image, up to isomorphism, of a geometric
point of each level of the Čech nerve of a smooth atlas. -/
theorem exists_cechPoint_over {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X)
    (s : SmoothAtlas X.toSchPseudofunctor) (n : SemiSimplexCategoryᵒᵖ)
    {K : Type u} [Field K] [IsAlgClosed K]
    (x : X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩) :
    ∃ ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ (representedSmoothCech X hX s).obj n,
      Nonempty (((relativeCechSourceAugmentation hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) s n).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (ξ.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _)))) ≅ x) := by
  let S : Scheme.{u} := Spec (CommRingCat.of K)
  obtain ⟨ℓ, ⟨hℓ⟩⟩ := SmoothAtlas.lift_geometricPoint s K x
  let y0 : (schemeStack s.U).toSchPseudofunctor.obj ⟨op S⟩ :=
    show ULift.{u + 1} (Discrete (S ⟶ s.U)) from ⟨⟨ℓ⟩⟩
  let I : Type := Fin (n.unop.len + 1)
  let z : ((relativeCechDiagram.{u + 1, u, u, u + 1} (C := Scheme.{u})
      (𝟙 X.toSchPseudofunctor) s.map).obj ⟨n⟩).obj ⟨op S⟩ :=
    { fst := x
      snd := fun _ : I => y0
      iso :=
        { hom := fun _ : I => hℓ.inv
          inv := fun _ : I => hℓ.hom
          hom_inv_id := funext fun _ => hℓ.inv_hom_id
          inv_hom_id := funext fun _ => hℓ.hom_inv_id } }
  let A : AlgSpace.{u} := (representedSmoothCech X hX s).obj n
  let models := relativeCechAlgebraicSpaceModels hX (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) s
  let e := (models n).1.2
  let elem : A.obj.obj (op S) := pt (AlgSpace.toPresheaf.obj A) ((e.hom.app ⟨op S⟩).toFunctor.obj z)
  let aug := relativeCechSourceAugmentation hX (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) s n
  have h1 : (e.hom.app ⟨op S⟩).toFunctor.obj z = ULift.up (Discrete.mk elem) :=
    ((Pseudofunctor.ofPresheaf.objEquiv (op S)).symm_apply_apply _).symm
  let ξ := (AlgSpace.homFromSchemeEquiv S A).symm elem
  have h2 : ξ.hom.app (op S) (𝟙 S) = elem :=
    (AlgSpace.homFromSchemeEquiv_apply S A ξ).symm.trans
      ((AlgSpace.homFromSchemeEquiv S A).apply_symm_apply elem)
  refine ⟨ξ, ⟨?_⟩⟩
  exact (aug.app ⟨op S⟩).toFunctor.mapIso
      (eqToIso ((congrArg (fun r => ULift.up (Discrete.mk r)) h2).trans h1.symm)) ≪≫
    (TauCeti.Stack.twoFiberProduct.fst _ _ |>.app ⟨op S⟩).toFunctor.mapIso
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e.unit ⟨op S⟩)).app z).symm

/-- Let a site point `q` lie over the geometric point `ξ` of a Čech level, and let the image of `ξ`
in `X` lift to the étale chart `a : W ⟶ X`. Then `q` has an element over an object of the Čech
site that lifts to `W`. -/
theorem exists_relativeCechEtaleLift_of_point
    {X : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (s : SmoothAtlas X.toSchPseudofunctor)
    (n : SemiSimplexCategoryᵒᵖ) {K : Type u} [Field K] [IsAlgClosed K]
    {W : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack W) X)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ (representedSmoothCech X hX s).obj n)
    (w : Spec (CommRingCat.of K) ⟶ W)
    (h : Nonempty ((a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ W)) from ⟨⟨w⟩⟩) ≅
      ((relativeCechSourceAugmentation hX (𝟙 X.toSchPseudofunctor)
          (stackIdentity_isRepresentable X) s n).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
        (ULift.up (Discrete.mk (ξ.hom.app (op (Spec (CommRingCat.of K))) (𝟙 _))))))
    (q : (SimplicialSpaceEtaleSite.topology (representedSmoothCech X hX s)).Point)
    (hq : IsTotalSitePointOver q n ξ) :
    ∃ U : SimplicialSpaceEtaleSite (representedSmoothCech X hX s),
      Nonempty (q.fiber.obj U) ∧
      Nonempty (relativeCechEtaleLift hX (𝟙 X.toSchPseudofunctor)
        (stackIdentity_isRepresentable X) s U
        { V := AlgSpace.ofScheme.obj W, v := a, isEtale := ha }) := by
  let S : Scheme.{u} := Spec (CommRingCat.of K)
  let A : AlgSpace.{u} := (representedSmoothCech X hX s).obj n
  let aug := relativeCechSourceAugmentation hX (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) s n
  obtain ⟨T, atlas, hatlas⟩ := A.property.exists_etaleAtlas
  let φ : AlgSpace.ofScheme.obj T ⟶ A := ObjectProperty.homMk atlas
  have hφ : IsEtaleSpaceHom φ := isEtaleSpaceHom_of_etaleAtlas φ hatlas
  let ζ : yoneda.obj S ⟶ A.obj := ξ.hom
  have hr := hatlas.relativelyRepresentable
  have : Etale (hr.snd ζ) := hatlas.etale_snd ζ
  obtain ⟨z, hz⟩ := (hatlas.surjective_snd ζ).surj (default : S)
  obtain ⟨m, hm, -⟩ := AlgebraicGeometry.Scheme.exists_fac_of_etale_of_isSepClosed
    (hr.snd ζ) (𝟙 S) z hz
  let σ : S ⟶ T := m ≫ hr.fst' ζ
  have hσ : yoneda.map σ ≫ atlas = ξ.hom := by
    have h₁ : yoneda.map m ≫ yoneda.map (hr.snd ζ) = 𝟙 _ :=
      (yoneda.map_comp m (hr.snd ζ)).symm.trans ((congrArg yoneda.map hm).trans
        (yoneda.map_id S))
    have h₂ : yoneda.map (hr.fst' ζ) ≫ atlas = yoneda.map (hr.snd ζ) ≫ ζ := (hr.isPullback' ζ).w
    change yoneda.map (m ≫ hr.fst' ζ) ≫ atlas = ζ
    rw [yoneda.map_comp, Category.assoc, h₂, ← Category.assoc, h₁, Category.id_comp]
  have hσ' : atlas.app (op S) σ = ξ.hom.app (op S) (𝟙 S) := by
    rw [← hσ]
    change atlas.app (op S) σ = atlas.app (op S) (𝟙 S ≫ σ)
    rw [Category.id_comp]
  let t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor :=
    ofPresheafHom atlas ≫ aug
  obtain ⟨h⟩ := h
  have ht : (t.app ⟨op S⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨σ⟩⟩) =
      (aug.app ⟨op S⟩).toFunctor.obj
        (ULift.up (Discrete.mk (ξ.hom.app (op S) (𝟙 S)))) :=
    congrArg (fun r => (aug.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk r))) hσ'
  obtain ⟨O, p, v, l, hp, hl, ⟨i⟩⟩ := exists_etale_chart_through_point a ha t w σ
    ⟨h ≪≫ eqToIso ht.symm⟩
  let g : AlgSpace.ofScheme.obj O ⟶ A := AlgSpace.ofScheme.map p ≫ φ
  have hg : IsEtaleSpaceHom g := isEtaleSpaceHom_comp (AlgSpace.ofScheme.map p) φ
    (isEtaleSpaceHom_ofSchemeMap p) hφ
  have hlξ : AlgSpace.ofScheme.map l ≫ g = ξ := by
    apply ObjectProperty.hom_ext
    change yoneda.map l ≫ yoneda.map p ≫ atlas = ξ.hom
    rw [← Category.assoc, ← Functor.map_comp, hl, hσ]
  let U : SimplicialSpaceEtaleSite (representedSmoothCech X hX s) :=
    ⟨{ left := AlgSpace.ofScheme.obj O, right := n, hom := g }, hg⟩
  refine ⟨U, hq.nonempty_fiber _ g hg (AlgSpace.ofScheme.map l) hlξ, ?_⟩
  let lhs := relativeCechEtaleObjectAugmentation hX (𝟙 X.toSchPseudofunctor)
    (stackIdentity_isRepresentable X) s U
  let rhs := ofPresheafHom (AlgSpace.ofScheme.map v).hom ≫ a
  have hL : (lhs.app ⟨op O⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 O))) =
      (t.app ⟨op O⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (O ⟶ T)) from ⟨⟨p⟩⟩) := by
    change (aug.app ⟨op O⟩).toFunctor.obj (ULift.up (Discrete.mk (atlas.app (op O) (𝟙 O ≫ p)))) =
      (aug.app ⟨op O⟩).toFunctor.obj (ULift.up (Discrete.mk (atlas.app (op O) p)))
    rw [Category.id_comp]
  have hR : (rhs.app ⟨op O⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 O))) =
      (a.app ⟨op O⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (O ⟶ W)) from ⟨⟨v⟩⟩) := by
    change (a.app ⟨op O⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 O ≫ v))) = _
    rw [Category.id_comp]
  have j : (lhs.app ⟨op O⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 O))) ≅
      (rhs.app ⟨op O⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 O))) :=
    eqToIso hL ≪≫ i ≪≫ eqToIso hR.symm
  have ff : (Pseudofunctor.yonedaEvaluation.{u + 1} X.toSchPseudofunctor O).FullyFaithful :=
    Pseudofunctor.yonedaEquiv_functor.{u + 1} X.toSchPseudofunctor O ▸
      (Pseudofunctor.yonedaEquiv.{u + 1} X.toSchPseudofunctor O).fullyFaithfulFunctor
  exact ⟨{ liftedMap := AlgSpace.ofScheme.map v
           comparison := ff.preimageIso (X := lhs) (Y := rhs) j }⟩

end HodgeAtoms.Stack
