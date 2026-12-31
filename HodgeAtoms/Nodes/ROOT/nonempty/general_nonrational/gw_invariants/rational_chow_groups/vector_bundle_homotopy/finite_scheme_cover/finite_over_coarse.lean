module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.finite_surjective_scheme_cover_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.yoneda_equiv_inverse_obj
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.coarse_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.isom_finite_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.isom_pointwise_space_rep

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.StacksBridge
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The base change of `f : h_N ⟶ X` to any scheme `T` over the stack is a scheme, finite and
surjective over `T`, when `N` is finite and surjective over the coarse space. -/
private theorem exists_spaceRep_finite_surjective {B : Scheme.{u}} (X : StackOver B)
    (hDM : IsDeligneMumford X.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (M : Over (AlgSpace.ofScheme.obj B)) (π : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hπ : IsGeometricPointBijection X.X M.left π.left)
    (N : Scheme.{u}) (s : yoneda.obj N ⟶ M.left.obj)
    (hfin : MorphismProperty.presheaf @IsFinite s)
    (hsurj : MorphismProperty.presheaf @Surjective s)
    (f : (schemeStack N).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
    (hf : ∀ {Q : Scheme.{u}} (n : Q ⟶ N), pt M.left.obj ((π.left.app ⟨op Q⟩).toFunctor.obj
      ((f.app ⟨op Q⟩).toFunctor.obj (mapObj n))) = M.left.obj.map n.op (yonedaEquiv s))
    (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) :
    ∃ (R : SpaceRep f t) (Z : Scheme.{u}) (g : Z ⟶ T) (e : yoneda.obj Z ≅ R.space),
      IsFinite g ∧ Surjective g ∧ e.hom ≫ R.toBase = yoneda.map g := by
  obtain ⟨sT, hsT⟩ : ∃ sT : yoneda.obj T ⟶ M.left.obj, yonedaEquiv sT =
      pt M.left.obj ((π.left.app ⟨op T⟩).toFunctor.obj ((t.app ⟨op T⟩).toFunctor.obj
        (mapObj (𝟙 T)))) := ⟨yonedaEquiv.symm _, Equiv.apply_symm_apply _ _⟩
  have ht : ∀ {Q : Scheme.{u}} (q : Q ⟶ T), pt M.left.obj ((π.left.app ⟨op Q⟩).toFunctor.obj
      ((t.app ⟨op Q⟩).toFunctor.obj (mapObj q))) = M.left.obj.map q.op (yonedaEquiv sT) :=
    fun q => (coarsePt_app π.left q t).trans (congrArg _ hsT.symm)
  have hrel := hfin.rep
  have hgT : IsFinite (hrel.snd sT) := hfin.property_snd sT
  have hgT' : Surjective (hrel.snd sT) := hsurj.property _ _ _ (hrel.isPullback sT)
  have hw : yoneda.map (hrel.fst' sT) ≫ s = yoneda.map (hrel.snd sT) ≫ sT :=
    (hrel.isPullback' sT).w
  have hval : ∀ {A P Q : Scheme.{u}} (g : P ⟶ A) (r : Q ⟶ P),
      ((ofPresheafHom (yoneda.map g)).app ⟨op Q⟩).toFunctor.obj (mapObj r) = mapObj (r ≫ g) := by
    intro A P Q g r
    rw [mapObj_eq, mapObj_eq]; rfl
  have hab : pt M.left.obj ((π.left.app ⟨op (hrel.pullback sT)⟩).toFunctor.obj
        (((ofPresheafHom (yoneda.map (hrel.fst' sT)) ≫ f).app
          ⟨op (hrel.pullback sT)⟩).toFunctor.obj (mapObj (𝟙 _)))) =
      pt M.left.obj ((π.left.app ⟨op (hrel.pullback sT)⟩).toFunctor.obj
        (((ofPresheafHom (yoneda.map (hrel.snd sT)) ≫ t).app
          ⟨op (hrel.pullback sT)⟩).toFunctor.obj (mapObj (𝟙 _)))) := by
    refine (congrArg (fun z => pt M.left.obj ((π.left.app ⟨op (hrel.pullback sT)⟩).toFunctor.obj
      ((f.app ⟨op (hrel.pullback sT)⟩).toFunctor.obj z))) (hval (hrel.fst' sT) (𝟙 _))).trans ?_
    refine Eq.trans ?_ (congrArg (fun z => pt M.left.obj
      ((π.left.app ⟨op (hrel.pullback sT)⟩).toFunctor.obj
        ((t.app ⟨op (hrel.pullback sT)⟩).toFunctor.obj z))) (hval (hrel.snd sT) (𝟙 _))).symm
    refine (hf _).trans (Eq.trans ?_ (ht _).symm)
    rw [Category.id_comp, Category.id_comp, yonedaEquiv_naturality, yonedaEquiv_naturality, hw]
  obtain ⟨Z, g, iso, hg, hg', hb⟩ := isomPointwise_finite_surjective X hDM hSep M π hπ
    (hrel.pullback sT) (ofPresheafHom (yoneda.map (hrel.fst' sT)) ≫ f)
    (ofPresheafHom (yoneda.map (hrel.snd sT)) ≫ t) hab
  obtain ⟨R, e, he⟩ := spaceRep_of_isomPointwise (hrel.fst' sT) (hrel.snd sT) f t
    (fun r r' h₁ h₂ => hrel.hom_ext' h₁ h₂)
    (fun n q ⟨i⟩ => by
      have h := hom_eq M.left.obj ((π.left.app _).toFunctor.map i.hom)
      have h' : yoneda.map n ≫ s = yoneda.map q ≫ sT := by
        apply yonedaEquiv.injective
        rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality]
        exact (hf n).symm.trans (h.trans (ht q))
      exact ⟨hrel.lift' n q h', hrel.lift'_fst n q h', hrel.lift'_snd n q h'⟩)
    (IsAlgebraicSpace.of_iso iso (IsAlgebraicSpace.yoneda_obj Z))
  refine ⟨R, Z, g ≫ hrel.snd sT, iso ≪≫ e.symm, inferInstance, inferInstance, ?_⟩
  rw [he, yoneda.map_comp, ← hb]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

/-- A scheme finite and surjective over the coarse space, with an object of the stack over it,
is a finite surjective cover of the stack. -/
theorem finiteSurjectiveCover_of_finite_over_coarse {B : Scheme.{u}} (X : StackOver B)
    (hDM : IsDeligneMumford X.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (M : Over (AlgSpace.ofScheme.obj B)) (π : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hπ : IsGeometricPointBijection X.X M.left π.left)
    (N : Scheme.{u}) (s : yoneda.obj N ⟶ M.left.obj)
    (hfin : MorphismProperty.presheaf @IsFinite s)
    (hsurj : MorphismProperty.presheaf @Surjective s)
    (hNsep : IsSeparated (yoneda.preimage (s ≫ M.hom.hom)))
    (hNlft : LocallyOfFiniteType (yoneda.preimage (s ≫ M.hom.hom)))
    (hNqc : QuasiCompact (yoneda.preimage (s ≫ M.hom.hom)))
    (y : X.X.toSchPseudofunctor.obj (.mk (op N)))
    (hy : pt M.left.obj ((π.left.app ⟨op N⟩).toFunctor.obj y) = yonedaEquiv s) :
    ∃ (Z : Over B) (p : StackOver.Hom
      (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map Z.hom))) X),
      IsFiniteSurjectiveSchemeCoverDMStack X Z p := by
  obtain ⟨f, hfv⟩ : ∃ f : (schemeStack N).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor,
      ∀ {Q : Scheme.{u}} (n : Q ⟶ N), (f.app ⟨op Q⟩).toFunctor.obj (mapObj n) =
        (X.X.toSchPseudofunctor.map n.op.toLoc).toFunctor.obj y :=
    ⟨(StackInGroupoids.yonedaEquiv N X.X).inverse.obj y, fun {Q} n => by
      rw [mapObj_eq]; exact yonedaEquiv_inverse_obj N Q X.X y n⟩
  have hf : ∀ {Q : Scheme.{u}} (n : Q ⟶ N), pt M.left.obj ((π.left.app ⟨op Q⟩).toFunctor.obj
      ((f.app ⟨op Q⟩).toFunctor.obj (mapObj n))) = M.left.obj.map n.op (yonedaEquiv s) := by
    intro Q n
    exact (congrArg (fun z => pt M.left.obj ((π.left.app ⟨op Q⟩).toFunctor.obj z)) (hfv n)).trans
      ((coarsePt_map π.left n y).trans (congrArg (M.left.obj.map n.op) hy))
  have hstr : ∀ (Q : Scheme.{u}) (n : (schemeStack N).toSchPseudofunctor.obj ⟨op Q⟩),
      X.str ((f.app ⟨op Q⟩).toFunctor.obj n) =
        (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map
          (yoneda.preimage (s ≫ M.hom.hom))))).str n := by
    intro Q n
    obtain ⟨n, rfl⟩ : ∃ n' : Q ⟶ N, mapObj n' = n := ⟨n.down.as, by rw [mapObj_eq]; rfl⟩
    refine (str_eq_coarsePt π _).trans ((congrArg (M.hom.hom.app (op Q)) ((hf n).trans
      (map_yonedaEquiv s n))).trans (Eq.trans ?_ (StackOver.ofAlgSpace_str _ _).symm))
    rw [mapObj_eq]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      (yoneda.map_preimage (s ≫ M.hom.hom)).symm (op Q)) n
  have hrep := exists_spaceRep_finite_surjective X hDM hSep M π hπ N s hfin hsurj f hf
  refine ⟨Over.mk (yoneda.preimage (s ≫ M.hom.hom)), StackOver.Hom.mk' f hstr, hDM, hSep, hFT,
    hNsep, hNlft, hNqc, ⟨(schemeStack N).isGroupoid, X.X.isGroupoid, fun T t => ?_⟩,
    ⟨(schemeStack N).isGroupoid, X.X.isGroupoid, fun T t => ?_⟩⟩
  · obtain ⟨R, Z, g, e, hg, -, he⟩ := hrep T t
    refine ⟨R, Functor.IsRepresentable.mk' e, Z, e, ?_⟩
    exact (congrArg (fun k => IsFinite (yoneda.preimage k)) he).mpr
      ((congrArg (fun k => IsFinite k) (yoneda.preimage_map g)).mpr hg)
  · obtain ⟨R, Z, g, e, -, hg, he⟩ := hrep T t
    refine ⟨R, ⟨Z, e.hom, EtaleAtlas.of_isIso e.hom⟩, ?_⟩
    exact (congrArg (fun k => Surjective (yoneda.preimage k)) he).mpr
      ((congrArg (fun k => Surjective k) (yoneda.preimage_map g)).mpr hg)

end HodgeAtoms.Stack
