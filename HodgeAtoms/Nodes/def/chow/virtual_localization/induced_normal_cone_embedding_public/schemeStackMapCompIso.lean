module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

/-!
# The 2-cell of a commutative triangle of schemes

For scheme morphisms `f : C ⟶ D`, `g : D ⟶ T` and `k : C ⟶ T` with `h : f ≫ g = k`, the
comparison 2-isomorphism `(schemeStackMap f).vcomp (schemeStackMap g) ≅ schemeStackMap k`.
Between scheme-stack maps of the same source and target such a 2-cell is unique, because the
fibres of a scheme stack are discrete, so any two choices agree.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Morphisms between strong transformations into a scheme stack are unique: the fibres of a
scheme stack are discrete, so the components of a modification are unique. -/
theorem subsingleton_strongTrans_hom_schemeStack {C T : Scheme.{u}}
    (η θ : (schemeStack C).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor) :
    Subsingleton (η ⟶ θ) := by
  refine ⟨fun m n => ?_⟩
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro b
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext x
  obtain ⟨b⟩ := b
  exact (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
    (T := b.unop) (F := yoneda.obj T)
    (M := (η.app (.mk b)).toFunctor.obj x)
    (N := (θ.app (.mk b)).toFunctor.obj x)).elim _ _

/-- The 2-isomorphism of strong transformations from `schemeStackMap f` composed with
`schemeStackMap g` to `schemeStackMap k`, for morphisms of schemes `f : C ⟶ D`, `g : D ⟶ T`
and `k : C ⟶ T` with `f ≫ g = k`. -/
noncomputable def schemeStackMapCompIso {C D T : Scheme.{u}} (f : C ⟶ D) (g : D ⟶ T) (k : C ⟶ T)
    (h : f ≫ g = k) :
    @CategoryTheory.Iso ((schemeStack C).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory)
      ((schemeStackMap f).vcomp (schemeStackMap g)) (schemeStackMap k) :=
  eqToIso (schemeStackMap_comp_eq f g) ≪≫ eqToIso (congrArg schemeStackMap h)

/-- Any 2-isomorphism from `schemeStackMap f` composed with `schemeStackMap g` to
`schemeStackMap k` equals `schemeStackMapCompIso f g k h`. -/
theorem schemeStackMapCompIso_eq {C D T : Scheme.{u}} (f : C ⟶ D) (g : D ⟶ T)
    (k : C ⟶ T) (h : f ≫ g = k)
    (e : @CategoryTheory.Iso ((schemeStack C).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory)
      ((schemeStackMap f).vcomp (schemeStackMap g)) (schemeStackMap k)) :
    e = schemeStackMapCompIso f g k h := by
  exact Iso.ext ((subsingleton_strongTrans_hom_schemeStack
    ((schemeStackMap f).vcomp (schemeStackMap g)) (schemeStackMap k)).elim _ _)

/-- `schemeStackMapCompIso` is the only 2-isomorphism from `schemeStackMap f` composed with
`schemeStackMap g` to `schemeStackMap k`. -/
theorem schemeStackMapCompIso_unique {C D T : Scheme.{u}} (f : C ⟶ D) (g : D ⟶ T)
    (k : C ⟶ T) (h : f ≫ g = k)
    (e : @CategoryTheory.Iso ((schemeStack C).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
      (Pseudofunctor.StrongTrans.homCategory)
      ((schemeStackMap f).vcomp (schemeStackMap g)) (schemeStackMap k)) :
    e.hom = (schemeStackMapCompIso f g k h).hom := by
  rw [schemeStackMapCompIso_eq f g k h e]

end HodgeAtoms.Stack
