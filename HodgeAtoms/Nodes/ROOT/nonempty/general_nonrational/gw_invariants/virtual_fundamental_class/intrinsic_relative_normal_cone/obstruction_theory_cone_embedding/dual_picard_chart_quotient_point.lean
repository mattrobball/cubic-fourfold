module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.vector_bundle_translation_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.add_action_groupoid_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.total_space_helpers
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_id_iso
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk

public section

open CategoryTheory AlgebraicGeometry MonoidalCategory TauCeti.AlgebraicGeometry Opposite CartesianMonoidalCategory
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- The trivial torsor of the translation quotient over `V(F₁)`, with `V(F₀)` acting by
translation on the first factor. -/
noncomputable def vectorBundleTranslationQuotientTrivialObj {U : Scheme.{u}}
    {F₀ F₁ : FiniteLocallyFreeSheaf U} (d : F₀ ⟶ F₁) :
    QuotientStackObj (vectorBundleTranslationAction d).1.X (vectorBundleTranslationAction d).2.X
      (vectorBundleTranslationAction d).2.X :=
  let G := (vectorBundleTranslationAction d).1.X
  let P := (vectorBundleTranslationAction d).2.X
  letI : GrpObj G := (vectorBundleTranslationAction d).1.grp
  letI : ModObj G P := (vectorBundleTranslationAction d).2.mod
  letI : Smooth G.hom := HodgeAtoms.Stack.SmoothAmbientConeQuotient.smooth_totalSpaceScheme F₀
  ⟨G ⊗ P, snd G P, TauCeti.freeModObj G P,
    (trivialTorsor_isFppfGTorsor G P).1, γ[G, P], (trivialTorsor_isFppfGTorsor G P).2.1⟩

/-- The tautological point of the translation quotient: the trivial torsor over `V(F₁)`,
viewed as an object of the fibre over `V(F₁).left`. -/
noncomputable def vectorBundleTranslationQuotientTrivialPoint {U : Scheme.{u}}
    {F₀ F₁ : FiniteLocallyFreeSheaf U} (d : F₀ ⟶ F₁) :
    (vectorBundleTranslationQuotient d).X.toSchPseudofunctor.obj
      (.mk (op (((vectorBundleTranslationAction d).2.X).left))) :=
  SliceExtension.mk ((vectorBundleTranslationAction d).2.X).hom
    (vectorBundleTranslationQuotientTrivialObj d)

/-- The value of the translation-quotient pseudofunctor at a scheme point, computed as a slice
pullback of the tautological trivial-torsor point. -/
theorem vectorBundleTranslationQuotient_fibreObject_eq {U : Scheme.{u}}
    {F₀ F₁ : FiniteLocallyFreeSheaf U} (d : F₀ ⟶ F₁) {T : Scheme.{u}}
    (x : T ⟶ ((vectorBundleTranslationAction d).2.X).left) :
    ((vectorBundleTranslationQuotient d).X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj
      (vectorBundleTranslationQuotientTrivialPoint d) =
    SliceExtension.mk (x ≫ ((vectorBundleTranslationAction d).2.X).hom)
      (Functor.obj
        (((quotientSlice ((vectorBundleTranslationAction d).1.X)
          ((vectorBundleTranslationAction d).2.X)).map
            (Over.homMk x rfl :
              Over.mk (x ≫ ((vectorBundleTranslationAction d).2.X).hom) ⟶
                Over.mk ((vectorBundleTranslationAction d).2.X).hom).op.toLoc).toFunctor)
        (vectorBundleTranslationQuotientTrivialObj d)) := by
  let G := (vectorBundleTranslationAction d).1.X
  let P := (vectorBundleTranslationAction d).2.X
  letI : GrpObj G := (vectorBundleTranslationAction d).1.grp
  letI : ModObj G P := (vectorBundleTranslationAction d).2.mod
  let f₁ : Over.mk (x ≫ P.hom) ⟶ Over.mk P.hom := Over.homMk x rfl
  have e1 : ((vectorBundleTranslationQuotient d).X.toSchPseudofunctor.map x.op.toLoc).toFunctor.obj
      (vectorBundleTranslationQuotientTrivialPoint d) =
      (SliceExtension.pull x).obj
        (vectorBundleTranslationQuotientTrivialPoint d) := rfl
  rw [e1]
  have hMk : vectorBundleTranslationQuotientTrivialPoint d =
      SliceExtension.mk (F := quotientSlice G P) P.hom
        (vectorBundleTranslationQuotientTrivialObj d) := rfl
  rw [hMk]
  exact (HodgeAtoms.Stack.pullObj_mk (F := quotientSlice G P) (w₁ := P.hom) f₁
    (vectorBundleTranslationQuotientTrivialObj d)).symm

end HodgeAtoms.Stack
