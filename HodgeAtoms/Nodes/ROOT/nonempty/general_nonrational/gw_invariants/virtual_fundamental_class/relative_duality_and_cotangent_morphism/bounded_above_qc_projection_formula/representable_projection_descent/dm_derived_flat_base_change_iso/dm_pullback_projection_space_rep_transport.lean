module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representation of `F ×_G h_V` along `g ∘ v` transports across fibre equivalences
`E` to the test fibres of `(F ×_G H) ×_H h_V` along the second projection and `v`, when
`E` commutes with restriction up to natural isomorphism (`hNat`) and preserves the
`h_V`-object coordinate (`hSnd`); the transported representation has the same
`(space, toBase)` pair. -/
@[blueprint "dm_pullback_projection_space_rep_transport"]
theorem dmPullbackProjectionSpaceRepTransport
    {F G H : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : H ⟶ G)
    {V : Scheme.{u}}
    (v : (schemeStack V).toSchPseudofunctor ⟶ H)
    (E : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (f.app ⟨b⟩).toFunctor ((v.vcomp g).app ⟨b⟩).toFunctor ≌
        CategoricalPullback ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g).app ⟨b⟩).toFunctor
          (v.app ⟨b⟩).toFunctor)
    (hNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      Nonempty (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f (v.vcomp g) u ⋙ (E b').functor ≅
        (E b).functor ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v u))
    (hSnd : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : CategoricalPullback (f.app ⟨b⟩).toFunctor ((v.vcomp g).app ⟨b⟩).toFunctor),
      ((E b).functor.obj x).snd = x.snd)
    (R : SpaceRep f (v.vcomp g)) :
    ∃ R' : SpaceRep (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v,
      (⟨R'.space, R'.toBase⟩ : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj V) =
        ⟨R.space, R.toBase⟩ := by
  classical
  have hNatIso {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') := Classical.choice (hNat u)
  let R' : SpaceRep (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ (E b).functor
      isEquivalence := by
        intro b
        have hψ : ((E b).functor).IsEquivalence :=
          Functor.IsEquivalence.mk' (E b).inverse (E b).unitIso (E b).counitIso
        exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ (R.isEquivalence b) hψ
      naturality := by
        intro b b' u
        have h1 := Functor.isoWhiskerRight (R.naturality u) (E b').functor
        have h2 := Functor.associator (R.equiv b)
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f (v.vcomp g) u) (E b').functor
        have h3 := Functor.isoWhiskerLeft (R.equiv b) (hNatIso u)
        have h4 := (Functor.associator (R.equiv b) (E b).functor
          (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v u)).symm
        exact h1 ≪≫ h2 ≪≫ h3 ≪≫ h4 }
  refine ⟨R', ?_⟩
  change (⟨R.space, R'.toBase⟩ : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj V) =
    ⟨R.space, R.toBase⟩
  congr 1
  ext b x
  exact congrArg (pt (yoneda.obj V)) (hSnd b ((R.equiv b).obj ⟨⟨x⟩⟩))

/-- The mate of a natural isomorphism `F ⋙ E'.functor ≅ E.functor ⋙ G` along equivalences
`E` and `E'`: a natural isomorphism `G ⋙ E'.inverse ≅ E.inverse ⋙ F`. -/
private def equivalence_mate_iso {C₁ C₁' C₂ C₂' : Type*} [Category C₁] [Category C₁']
    [Category C₂] [Category C₂'] (E : C₁ ≌ C₂) (E' : C₁' ≌ C₂') (F : C₁ ⥤ C₁') (G : C₂ ⥤ C₂')
    (φ : F ⋙ E'.functor ≅ E.functor ⋙ G) :
    G ⋙ E'.inverse ≅ E.inverse ⋙ F :=
  ((Functor.isoWhiskerLeft E.inverse
      ((Functor.rightUnitor F).symm ≪≫ Functor.isoWhiskerLeft F E'.unitIso)) ≪≫
    (Functor.isoWhiskerLeft E.inverse (Functor.isoWhiskerRight φ E'.inverse)) ≪≫
    (Functor.isoWhiskerRight E.counitIso (G ⋙ E'.inverse))).symm

/-- A representation of the second projection `F ×_G H ⟶ H` over `v : h_V ⟶ H` transports,
along the cancellation equivalence of `dmPullbackProjectionFiberEquiv`, to a representation of
`f` over `v` composed with `g`, with the same representing space and projection. This is the
reverse direction of `dmPullbackProjectionSpaceRepTransport`. -/
theorem dmPullbackProjectionSpaceRepTransportSymm
    {F G H : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : H ⟶ G)
    {V : Scheme.{u}}
    (v : (schemeStack V).toSchPseudofunctor ⟶ H)
    (E : ∀ b : Scheme.{u}ᵒᵖ,
      CategoricalPullback (f.app ⟨b⟩).toFunctor ((v.vcomp g).app ⟨b⟩).toFunctor ≌
        CategoricalPullback ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g).app ⟨b⟩).toFunctor
          (v.app ⟨b⟩).toFunctor)
    (hNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      Nonempty (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f (v.vcomp g) u ⋙ (E b').functor ≅
        (E b).functor ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v u))
    (hSnd : ∀ (b : Scheme.{u}ᵒᵖ)
      (x : CategoricalPullback (f.app ⟨b⟩).toFunctor ((v.vcomp g).app ⟨b⟩).toFunctor),
      ((E b).functor.obj x).snd = x.snd)
    (R : SpaceRep (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v) :
    ∃ R' : SpaceRep f (v.vcomp g),
      (⟨R'.space, R'.toBase⟩ : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj V) =
        ⟨R.space, R.toBase⟩ := by
  classical
  have hNatIso {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') := Classical.choice (hNat u)
  have mate {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) v u ⋙
          (E b').inverse ≅
        (E b).inverse ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f (v.vcomp g) u :=
    equivalence_mate_iso (E b) (E b') _ _ (hNatIso u)
  let R' : SpaceRep f (v.vcomp g) :=
    { space := R.space
      isAlgebraicSpace := R.isAlgebraicSpace
      equiv := fun b => R.equiv b ⋙ (E b).inverse
      isEquivalence := by
        intro b
        haveI := R.isEquivalence b
        haveI : ((E b).inverse).IsEquivalence :=
          Functor.IsEquivalence.mk' (E b).functor (E b).counitIso.symm (E b).unitIso.symm
        exact inferInstance
      naturality := by
        intro b b' u
        exact (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (R.naturality u) (E b').inverse ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (R.equiv b) (mate u) ≪≫
          (Functor.associator _ _ _).symm }
  refine ⟨R', ?_⟩
  change (⟨R.space, R'.toBase⟩ : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj V) =
    ⟨R.space, R.toBase⟩
  congr 1
  ext b x
  have h1 := (hSnd b ((E b).inverse.obj
    ((R.equiv b).obj (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)))).symm
  have h2 := hom_eq (yoneda.obj V)
    ((E b).counitIso.app ((R.equiv b).obj
      (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩))).hom.snd
  exact (congrArg (pt (yoneda.obj V)) h1).trans h2

end HodgeAtoms.Stack
