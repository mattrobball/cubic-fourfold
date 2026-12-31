module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
public import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.isom_pointwise_space_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.affine_etale_atlas_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `G` be an algebraic stack over an affine scheme `S`, and `f : h_N ⟶ G`, `t : h_T ⟶ G`
maps over `S` from affine schemes locally of finite type. If the Isom spaces of `G` over `S` are
quasi-compact and locally of finite type, then `h_N ×_G h_T` is represented by an algebraic space
with an affine étale atlas that is locally of finite type over `T`. -/
@[blueprint "isom_space_affine_atlas"]
theorem exists_spaceRep_affine_etale_atlas_of_isomSpace {S N T : Scheme.{u}} [IsAffine S]
    [IsAffine N] [IsAffine T] (GO : StackOver S) (hG : IsAlgebraicStack GO.X)
    (πN : N ⟶ S) (πT : T ⟶ S) [LocallyOfFiniteType πN]
    (f : (schemeStack N).toSchPseudofunctor ⟶ GO.X.toSchPseudofunctor)
    (t : (schemeStack T).toSchPseudofunctor ⟶ GO.X.toSchPseudofunctor)
    (hf : ∀ (Q : Scheme.{u}) (n : Q ⟶ N),
      GO.str ((f.app ⟨op Q⟩).toFunctor.obj (StacksBridge.mapObj n)) = n ≫ πN)
    (ht : ∀ (Q : Scheme.{u}) (q : Q ⟶ T),
      GO.str ((t.app ⟨op Q⟩).toFunctor.obj (StacksBridge.mapObj q)) = q ≫ πT)
    (hIsom : ∀ (P : Scheme.{u}) (a b : StackInGroupoids.Hom (schemeStack P) GO.X),
      GO.str ((a.app (.mk (op P))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩)) =
        GO.str ((b.app (.mk (op P))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩)) →
      ∀ R : SpaceRep a b, IsQuasiCompactHom R.isomToBase ∧
        HoldsViaSome @LocallyOfFiniteType R.isomToBase) :
    ∃ (R : SpaceRep f t) (U₀ : Scheme.{u}) (a₀ : yoneda.obj U₀ ⟶ R.space),
      IsAffine U₀ ∧ MorphismProperty.presheaf @Etale a₀ ∧
        MorphismProperty.presheaf @Surjective a₀ ∧
        LocallyOfFiniteType (yoneda.preimage (a₀ ≫ R.toBase)) := by
  classical
  let P : Scheme.{u} := pullback πN πT
  let gN : P ⟶ N := pullback.fst πN πT
  let gT : P ⟶ T := pullback.snd πN πT
  have : IsAffine P := inferInstanceAs (IsAffine (pullback πN πT))
  have : LocallyOfFiniteType gT := inferInstanceAs (LocallyOfFiniteType (pullback.snd πN πT))
  set a' : StackInGroupoids.Hom (schemeStack P) GO.X := ofPresheafHom (yoneda.map gN) ≫ f
    with ha'
  set b' : StackInGroupoids.Hom (schemeStack P) GO.X := ofPresheafHom (yoneda.map gT) ≫ t
    with hb'
  have hC : GO.str ((a'.app (.mk (op P))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩)) =
      GO.str ((b'.app (.mk (op P))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (P ⟶ P)) from ⟨⟨𝟙 P⟩⟩)) := by
    have h₁ := hf P (𝟙 P ≫ gN)
    have h₂ := ht P (𝟙 P ≫ gT)
    rw [StacksBridge.mapObj_eq] at h₁ h₂
    have h₃ : (𝟙 P ≫ gN) ≫ πN = (𝟙 P ≫ gT) ≫ πT := by
      simp only [Category.id_comp]
      exact pullback.condition
    exact h₁.trans (h₃.trans h₂.symm)
  obtain ⟨R', -⟩ := (hG.diagonal P a').2.2 P b'
  obtain ⟨isoR', hisoR', -⟩ := StacksBridge.isomSpace_iso_isomPointwise R'
  obtain ⟨hqc', hlft'⟩ := hIsom P a' b' hC R'
  have hlift : ∀ {Q : Scheme.{u}} (n : Q ⟶ N) (q : Q ⟶ T),
      Nonempty ((f.app ⟨op Q⟩).toFunctor.obj (StacksBridge.mapObj n) ≅
        (t.app ⟨op Q⟩).toFunctor.obj (StacksBridge.mapObj q)) →
      ∃ r : Q ⟶ P, r ≫ gN = n ∧ r ≫ gT = q := by
    rintro Q n q ⟨i⟩
    have h : n ≫ πN = q ≫ πT := by
      rw [← hf Q n, ← ht Q q]
      exact hom_eq (yoneda.obj S) ((GO.toBase.app ⟨op Q⟩).toFunctor.map i.hom)
    exact ⟨pullback.lift n q h, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨R, e, he⟩ := spaceRep_of_isomPointwise gN gT f t
    (fun r r' h₁ h₂ => pullback.hom_ext h₁ h₂) hlift
    (IsAlgebraicSpace.of_iso isoR' (relativeDiagonalTest_isomSpace_algebraic R'))
  set φ : R.space ⟶ yoneda.obj P := e.hom ≫ StacksBridge.isomPointwiseToBase a' b' with hφ
  let e' : R.space ≅ R'.isomSpace := e ≪≫ isoR'.symm
  have he' : e'.hom ≫ R'.isomToBase = φ := by
    have h : isoR'.hom ≫ StacksBridge.isomPointwiseToBase a' b' = R'.isomToBase := by
      ext V r
      obtain ⟨i, hi⟩ := hisoR' V r
      change (StacksBridge.isomPointwiseToBase a' b').app V (isoR'.hom.app V r) =
        R'.isomToBase.app V r
      rw [hi, StacksBridge.isomPointwiseToBase_app]
    rw [hφ, ← h]
    simp [e']
  have he'inv : e'.inv ≫ φ = R'.isomToBase := by rw [← he']; simp
  have hqc : IsQuasiCompactHom φ := by
    unfold IsQuasiCompactHom at hqc' ⊢
    intro V hV s
    let pbIso : pullback R'.isomToBase (yoneda.map s) ≅ pullback φ (yoneda.map s) := asIso
      (pullback.map R'.isomToBase (yoneda.map s) φ (yoneda.map s) e'.inv (𝟙 _) (𝟙 _)
        (by simpa using he'inv.symm) (by simp))
    exact @Homeomorph.compactSpace _ _ _ _ (hqc' V hV s)
      (pointsMap_isHomeomorph pbIso.hom).homeomorph
  have hlft : HoldsViaSome @LocallyOfFiniteType φ := by
    obtain ⟨π, hπ⟩ := hlft'
    refine ⟨⟨π.U, π.a ≫ e'.inv, π.isEtaleAtlas.comp_iso e'.symm⟩, ?_⟩
    simpa [Category.assoc, he'inv] using hπ
  let M : Over (AlgSpace.ofScheme.obj P) :=
    Over.mk (⟨φ⟩ : (⟨R.space, R.isAlgebraicSpace⟩ : AlgSpace.{u}) ⟶ AlgSpace.ofScheme.obj P)
  obtain ⟨U₀, a₀, het, hsurj, haff, hlft₀⟩ := exists_affine_etale_atlas_presheaf M
    ((algebraic_space_agreement_finite_type M inferInstance inferInstance).mpr ⟨hqc, hlft⟩)
  refine ⟨R, U₀, a₀, haff, het, hsurj, ?_⟩
  have hlft₁ : LocallyOfFiniteType (yoneda.preimage (a₀ ≫ φ)) := hlft₀
  have heq : yoneda.preimage (a₀ ≫ R.toBase) = yoneda.preimage (a₀ ≫ φ) ≫ gT := by
    apply yoneda.map_injective
    rw [Functor.map_comp, yoneda.map_preimage, yoneda.map_preimage, he, hφ]
    simp only [Category.assoc]
    rfl
  rw [heq]
  infer_instance

end HodgeAtoms.Stack
