module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback
import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_initiality_pullback_open
import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_initiality_of_equiv
import HodgeAtoms.Nodes.«def».stack_layer.two_fibre_product_pasting_equiv
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- If a morphism is an equivalence over the inverse image of a scheme open in
the target coarse space, its coarse map becomes an isomorphism over that open. -/
@[blueprint "coarse_pullback_iso_of_projection_equivalence"]
theorem coarsePullback_iso_of_projection_equivalence {K : Type u} [Field K]
    {S Y : StackOver (Spec (CommRingCat.of K))}
    (hS : IsDeligneMumford S.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack S ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack S)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom S Y)
    {M N : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)))}
    (π : StackOver.Hom S (StackOver.ofAlgSpace M))
    (q : StackOver.Hom Y (StackOver.ofAlgSpace N))
    (hπ : coarseModuliSpaceDMStack S hS.1 hS.2.1 hS.2.2 M.left π.left)
    (hq : coarseModuliSpaceDMStack Y hY.1 hY.2.1 hY.2.2 N.left q.left)
    (g : M ⟶ N)
    (hcomm : Nonempty (((show S.X.toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left) ≫
          HodgeAtoms.Stack.ofPresheafHom g.left.hom) ≅
        (show S.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left) ≫ q.left))
    {U : Scheme.{u}} (j : yoneda.obj U ⟶ N.left.obj)
    (hj : (@IsOpenImmersion).presheaf j)
    (hp : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
          (HodgeAtoms.Stack.ofPresheafHom j))).app ⟨b⟩).toFunctor.IsEquivalence) :
    IsIso (Limits.pullback.snd g.left.hom j) := by
  obtain ⟨θcomm⟩ := hcomm
  let Ualg : AlgSpace.{u} := AlgSpace.ofScheme.obj U
  let jalg : Ualg ⟶ N.left := ⟨j⟩
  let P : AlgSpace.{u} := ⟨Limits.pullback g.left.hom j,
    isAlgebraicSpace_pullback _ _ M.left.property
      (IsAlgebraicSpace.yoneda_obj U) N.left.property⟩
  let fstP : P ⟶ M.left := ⟨Limits.pullback.fst _ _⟩
  let sndP : P ⟶ Ualg := ⟨Limits.pullback.snd _ _⟩
  have hPcart : IsPullback fstP.hom sndP.hom g.left.hom jalg.hom :=
    IsPullback.of_hasPullback g.left.hom j
  have hfstopen : (@IsOpenImmersion).presheaf fstP.hom := by
    exact (MorphismProperty.relative_isStableUnderBaseChange
      (F := yoneda) (P := @IsOpenImmersion.{u})).of_isPullback
      (IsPullback.of_hasPullback g.left.hom j).flip hj
  have initT := coarseInitiality_pullback_open hY.1 hY.2.1 hY.2.2 q.left hq jalg hj
  have initSP := coarseInitiality_pullback_open hS.1 hS.2.1 hS.2.2 π.left hπ fstP hfstopen
  obtain ⟨e, heequiv, -, he2⟩ := twoFibreProduct_pasting_equiv p.left π.left
    q.left g.left jalg fstP sndP hPcart θcomm
  let Tst : StackInGroupoids.{u} := twoFibreProductStack q.left
    (show StackInGroupoids.Hom (ofAlgSpace Ualg) (ofAlgSpace N.left) from
      HodgeAtoms.Stack.ofPresheafHom j)
  let fstT : StackInGroupoids.Hom Tst Y.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
      (HodgeAtoms.Stack.ofPresheafHom j)
  let Est : StackInGroupoids.{u} := twoFibreProductStack p.left fstT
  let SPst : StackInGroupoids.{u} := twoFibreProductStack π.left
    (show StackInGroupoids.Hom (ofAlgSpace P) (ofAlgSpace M.left) from
      HodgeAtoms.Stack.ofPresheafHom fstP.hom)
  have initEP := coarseInitiality_of_equiv (A := P) (X := SPst) (E := Est)
    e heequiv
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left
      (HodgeAtoms.Stack.ofPresheafHom fstP.hom)) initSP
  have initEU := coarseInitiality_of_equiv (A := Ualg) (X := Tst) (E := Est)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
        (HodgeAtoms.Stack.ofPresheafHom j))) hp
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
      (HodgeAtoms.Stack.ofPresheafHom j)) initT
  obtain ⟨φ, hφmod, hφuniq⟩ := initEU P
    (e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left
      (HodgeAtoms.Stack.ofPresheafHom fstP.hom)))
  obtain ⟨θ, hθmod, hθuniq⟩ := initEP Ualg
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
          (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
        (HodgeAtoms.Stack.ofPresheafHom j)))
  have hθsnd : θ = sndP := by
    apply (hθuniq sndP ?_).symm
    obtain ⟨ι⟩ := he2
    have heq : (e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left
          (HodgeAtoms.Stack.ofPresheafHom fstP.hom))).vcomp
        (HodgeAtoms.Stack.ofPresheafHom sndP.hom) =
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
            (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
          (HodgeAtoms.Stack.ofPresheafHom j)) := by
      apply strongTrans_eq_of_pt
      intro T x
      exact hom_eq Ualg.obj ((ι.hom.as.app ⟨op T⟩).toNatTrans.app x)
    show Nonempty (Pseudofunctor.StrongTrans.Modification
      ((e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left
            (HodgeAtoms.Stack.ofPresheafHom fstP.hom))).vcomp
          (HodgeAtoms.Stack.ofPresheafHom sndP.hom))
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
              (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
            (HodgeAtoms.Stack.ofPresheafHom j))))
    rw [heq]; exact ⟨{ app := fun _ => 𝟙 _ }⟩
  obtain ⟨mφ⟩ := hφmod
  obtain ⟨mθ⟩ := hθmod
  have hφθ : φ ≫ θ = 𝟙 Ualg := by
    obtain ⟨_, _, huniqU⟩ := initEU Ualg
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
            (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
          (HodgeAtoms.Stack.ofPresheafHom j)))
    have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
              (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
            (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (φ ≫ θ).hom))
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
              (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
            (HodgeAtoms.Stack.ofPresheafHom j)))) := by
      have heq : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
                (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
              (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (φ ≫ θ).hom) =
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
                (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
              (HodgeAtoms.Stack.ofPresheafHom j)) := by
        apply strongTrans_eq_of_pt
        intro T x
        exact (congrArg (θ.hom.app (op T))
          (hom_eq P.obj ((mφ.app ⟨op T⟩).toNatTrans.app x))).trans
          (hom_eq Ualg.obj ((mθ.app ⟨op T⟩).toNatTrans.app x))
      rw [heq]; exact ⟨{ app := fun _ => 𝟙 _ }⟩
    have hmodid : Nonempty (Pseudofunctor.StrongTrans.Modification
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
              (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
            (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (𝟙 Ualg.obj)))
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
              (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
            (HodgeAtoms.Stack.ofPresheafHom j)))) := by
      have heq : ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
                (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
              (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (𝟙 Ualg.obj)) =
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left
              (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left
                (HodgeAtoms.Stack.ofPresheafHom j))).vcomp
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left
              (HodgeAtoms.Stack.ofPresheafHom j)) := by
        apply strongTrans_eq_of_pt
        intro T x
        rfl
      rw [heq]; exact ⟨{ app := fun _ => 𝟙 _ }⟩
    exact (huniqU _ hmod).trans (huniqU _ hmodid).symm
  have hθφ : θ ≫ φ = 𝟙 P := by
    obtain ⟨_, _, huniqP⟩ := initEP P
      (e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left
        (HodgeAtoms.Stack.ofPresheafHom fstP.hom)))
    have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left
            (HodgeAtoms.Stack.ofPresheafHom fstP.hom))).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (θ ≫ φ).hom))
        (e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left
          (HodgeAtoms.Stack.ofPresheafHom fstP.hom)))) := by
      have heq : (e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left
            (HodgeAtoms.Stack.ofPresheafHom fstP.hom))).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (θ ≫ φ).hom) =
        e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left
          (HodgeAtoms.Stack.ofPresheafHom fstP.hom)) := by
        apply strongTrans_eq_of_pt
        intro T x
        exact (congrArg (φ.hom.app (op T))
          (hom_eq Ualg.obj ((mθ.app ⟨op T⟩).toNatTrans.app x))).trans
          (hom_eq P.obj ((mφ.app ⟨op T⟩).toNatTrans.app x))
      rw [heq]; exact ⟨{ app := fun _ => 𝟙 _ }⟩
    have hmodid : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left
            (HodgeAtoms.Stack.ofPresheafHom fstP.hom))).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (𝟙 P.obj)))
        (e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left
          (HodgeAtoms.Stack.ofPresheafHom fstP.hom)))) := by
      have heq : (e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left
            (HodgeAtoms.Stack.ofPresheafHom fstP.hom))).vcomp
          (HodgeAtoms.Stack.ofPresheafHom (𝟙 P.obj)) =
        e.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π.left
          (HodgeAtoms.Stack.ofPresheafHom fstP.hom)) := by
        apply strongTrans_eq_of_pt
        intro T x
        rfl
      rw [heq]; exact ⟨{ app := fun _ => 𝟙 _ }⟩
    exact (huniqP _ hmod).trans (huniqP _ hmodid).symm
  have hiso : IsIso θ.hom := by
    refine ⟨φ.hom, ?_, ?_⟩
    · exact congrArg (fun f : P ⟶ P => f.hom) hθφ
    · exact congrArg (fun f : Ualg ⟶ Ualg => f.hom) hφθ
  rw [hθsnd] at hiso
  exact hiso

end HodgeAtoms.Stack
