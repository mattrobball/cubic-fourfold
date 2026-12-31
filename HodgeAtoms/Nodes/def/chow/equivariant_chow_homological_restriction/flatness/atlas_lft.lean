module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.stack_base_change_locally_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Every étale atlas of a base change of a map of separated finite-type Deligne–Mumford stacks to
a scheme is locally of finite type over that scheme. -/
theorem atlas_locallyOfFiniteType {K : Type u} [Field K]
    {A B : StackOver (Spec (CommRingCat.of K))} (hA : IsSeparatedDMFiniteType A)
    (hB : IsSeparatedDMFiniteType B) (m : StackOver.Hom A B) (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans B.X.toSchPseudofunctor) (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} m.left t))
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m.left t)))) := by
  have hA_lft : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack A := by
    rcases hA.2.2 with ⟨hAlg, A₀, _, hlft⟩
    exact ⟨hAlg, A₀, hlft⟩
  let W : StackOver T :=
    ⟨twoFibreProductStack m.left t, TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m.left t⟩
  have hW : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack W :=
    stackBaseChange_locallyOfFiniteType m hA_lft hB.1.isAlgebraicStack t
  let AU : SmoothAtlas (TauCeti.Stack.twoFiberProduct.{u + 1, u} m.left t) :=
    { U := U
      map := p
      isSmooth := ⟨hpE.1, hpE.2.1, fun S s₀ => by
        obtain ⟨R, π, hπ⟩ := hpE.2.2 S s₀
        have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
        exact ⟨R, π, inferInstance⟩⟩
      isSurjective := hpS }
  have h := ((finite_type_atlas_criterion W hW.1).1.mpr hW) AU
  let φ : yoneda.obj U ⟶ yoneda.obj T := homOfStrongTrans (X := yoneda.obj U)
    (Y := yoneda.obj T) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} m.left t))
  have hφ := congrArg (fun ψ : yoneda.obj U ⟶ yoneda.obj T => ψ.app (op U) (𝟙 U))
    (yoneda.map_preimage φ)
  have e : W.str ((p.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) = yoneda.preimage φ := by
    change φ.app (op U) (𝟙 U) = yoneda.preimage φ
    rw [← hφ]
    exact Category.id_comp (yoneda.preimage φ)
  rwa [← e]

/-- A scheme covering a stack which has a point over a nonempty scheme is nonempty. -/
theorem nonempty_of_surjective_atlas {F : SchPseudofunctor.{u}} {U T : Scheme.{u}}
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans F)
    (hp : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (x : (schemeStack T).toSchPseudofunctor.StrongTrans F) [Nonempty T] : Nonempty U := by
  obtain ⟨R, π, hπ⟩ := hp.2.2 T x
  obtain ⟨t⟩ := ‹Nonempty T›
  have hs : Surjective (yoneda.preimage (π.a ≫ R.toBase)) := hπ
  obtain ⟨y, -⟩ := (yoneda.preimage (π.a ≫ R.toBase)).surjective t
  let z := (R.equiv (op π.U)).obj ⟨⟨π.a.app (op π.U) (𝟙 π.U)⟩⟩
  let f : π.U ⟶ U := (show ULift.{u + 1} (Discrete (π.U ⟶ U)) from z.fst).down.as
  exact ⟨f y⟩

end HodgeAtoms.Stack
