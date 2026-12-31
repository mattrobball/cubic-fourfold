module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_isom_space_of_separated_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.finite_scheme_cover.isom_pointwise_space_rep
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.StacksBridge
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

/-- A: structure map of a value. -/
private theorem stackOver_str_app_mapObj {B : Scheme.{u}} (X : StackOver B) {N Q : Scheme.{u}}
    (f : StackInGroupoids.Hom (schemeStack N) X.X) (n : Q ⟶ N) :
    X.str ((f.app ⟨op Q⟩).toFunctor.obj (mapObj n)) =
      n ≫ X.str ((f.app ⟨op N⟩).toFunctor.obj (mapObj (𝟙 N))) := by
  have h1 : X.str ((X.X.toSchPseudofunctor.map n.op.toLoc).toFunctor.obj
      ((f.app ⟨op N⟩).toFunctor.obj (mapObj (𝟙 N)))) =
      n ≫ X.str ((f.app ⟨op N⟩).toFunctor.obj (mapObj (𝟙 N))) :=
    hom_eq (yoneda.obj B) ((Cat.Hom.toNatIso (X.toBase.naturality n.op.toLoc)).hom.app
      ((f.app ⟨op N⟩).toFunctor.obj (mapObj (𝟙 N))))
  have h2 := hom_eq (yoneda.obj B)
    ((X.toBase.app ⟨op Q⟩).toFunctor.map (appCompIso f n (𝟙 N)).hom)
  rw [Category.comp_id] at h2
  exact h2.trans h1

/-- B: h_N ×_X h_T is a scheme, quasi-compact over T. -/
theorem spaceRep_scheme_quasiCompact_of_separated_dm {B : Scheme.{u}} (X : StackOver B)
    (hDM : IsDeligneMumford X.X) (hSep : dmFiniteTypeProperStacks.IsSeparatedStack X)
    {N T : Scheme.{u}} (f : StackInGroupoids.Hom (schemeStack N) X.X)
    (t : StackInGroupoids.Hom (schemeStack T) X.X)
    (hf : QuasiCompact (X.str ((f.app (.mk (op N))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (N ⟶ N)) from ⟨⟨𝟙 N⟩⟩))))
    (R : SpaceRep f t) :
    ∃ (Z : Scheme.{u}) (g : Z ⟶ T) (e : yoneda.obj Z ≅ R.space),
      QuasiCompact g ∧ e.hom ≫ R.toBase = yoneda.map g := by
  let sN : N ⟶ B := X.str ((f.app ⟨op N⟩).toFunctor.obj (mapObj (𝟙 N)))
  let sT : T ⟶ B := X.str ((t.app ⟨op T⟩).toFunctor.obj (mapObj (𝟙 T)))
  let P : Scheme.{u} := Limits.pullback sN sT
  let pN : P ⟶ N := Limits.pullback.fst sN sT
  let pT : P ⟶ T := Limits.pullback.snd sN sT
  have hpT : QuasiCompact pT := by
    have : QuasiCompact sN := by
      dsimp only [sN]
      rw [mapObj_eq]
      exact hf
    infer_instance
  have hval : ∀ {A Q : Scheme.{u}} (g : P ⟶ A) (r : Q ⟶ P),
      ((ofPresheafHom (yoneda.map g)).app ⟨op Q⟩).toFunctor.obj (mapObj r) = mapObj (r ≫ g) := by
    intro A Q g r
    rw [mapObj_eq, mapObj_eq]; rfl
  let a : StackInGroupoids.Hom (schemeStack P) X.X := ofPresheafHom (yoneda.map pN) ≫ f
  let b : StackInGroupoids.Hom (schemeStack P) X.X := ofPresheafHom (yoneda.map pT) ≫ t
  have hstr : X.str ((a.app ⟨op P⟩).toFunctor.obj (mapObj (𝟙 P))) =
      X.str ((b.app ⟨op P⟩).toFunctor.obj (mapObj (𝟙 P))) := by
    refine (congrArg (fun z => X.str ((f.app ⟨op P⟩).toFunctor.obj z)) (hval pN (𝟙 P))).trans ?_
    refine Eq.trans ?_
      (congrArg (fun z => X.str ((t.app ⟨op P⟩).toFunctor.obj z)) (hval pT (𝟙 P))).symm
    rw [stackOver_str_app_mapObj X f, stackOver_str_app_mapObj X t, Category.id_comp, Category.id_comp]
    exact Limits.pullback.condition
  rw [mapObj_eq] at hstr
  obtain ⟨R', -⟩ := (hDM.isAlgebraicStack.diagonal P a).2.2 P b
  obtain ⟨Z, g, i₁, hg, h₁⟩ := finite_isomSpace_of_separated_dm X hDM hSep P a b hstr R'
  obtain ⟨i₂, h₂, -⟩ := isomSpace_iso_isomPointwise R'
  have hb : (i₁ ≪≫ i₂).hom ≫ isomPointwiseToBase a b = yoneda.map g := by
    rw [← h₁]
    ext Q k
    obtain ⟨j, hj⟩ := h₂ Q (i₁.hom.app Q k)
    change (isomPointwiseToBase a b).app Q (i₂.hom.app Q (i₁.hom.app Q k)) =
      R'.isomToBase.app Q (i₁.hom.app Q k)
    rw [hj, isomPointwiseToBase_app]
  obtain ⟨R₀, e, he⟩ := spaceRep_of_isomPointwise pN pT f t
    (fun r r' h₁ h₂ => Limits.pullback.hom_ext h₁ h₂)
    (fun n q ⟨i⟩ => by
      have h : X.str ((f.app _).toFunctor.obj (mapObj n)) =
          X.str ((t.app _).toFunctor.obj (mapObj q)) :=
        hom_eq (yoneda.obj B) ((X.toBase.app _).toFunctor.map i.hom)
      rw [stackOver_str_app_mapObj X f, stackOver_str_app_mapObj X t] at h
      exact ⟨Limits.pullback.lift n q h, Limits.pullback.lift_fst _ _ _,
        Limits.pullback.lift_snd _ _ _⟩)
    (IsAlgebraicSpace.of_iso (i₁ ≪≫ i₂) (IsAlgebraicSpace.yoneda_obj Z))
  obtain ⟨φ, hφ⟩ := spaceRep_space_iso R₀ R
  refine ⟨Z, g ≫ pT, (i₁ ≪≫ i₂) ≪≫ e.symm ≪≫ φ, ?_, ?_⟩
  · have : IsFinite g := hg
    infer_instance
  · rw [yoneda.map_comp, ← hb]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, hφ]
    rw [he, Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack
