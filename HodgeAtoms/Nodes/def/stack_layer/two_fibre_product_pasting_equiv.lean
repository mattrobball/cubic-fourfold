module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pasting for 2-fibre products over a cartesian square whose corners are
algebraic spaces, with `P` the fibre product of `M` and `A` over `N` (projections
`fstP` and `sndP`): the 2-fibre product `X ×_Y (Y ×_N A)` is
fibrewise equivalent to `X ×_M P`, compatibly with the projection to `X` and
with the projection to `A` through `P`. -/
@[blueprint "two_fibre_product_pasting_equiv"]
theorem twoFibreProduct_pasting_equiv {X Y : StackInGroupoids.{u}}
    {M N A P : AlgSpace.{u}}
    (p : StackInGroupoids.Hom X Y)
    (π : StackInGroupoids.Hom X (ofAlgSpace M))
    (q : StackInGroupoids.Hom Y (ofAlgSpace N))
    (g : M ⟶ N) (k : A ⟶ N)
    (fstP : P ⟶ M) (sndP : P ⟶ A)
    (hP : IsPullback fstP.hom sndP.hom g.hom k.hom)
    (θ : (show X.toSchPseudofunctor ⟶ (ofAlgSpace M).toSchPseudofunctor from π) ≫
        HodgeAtoms.Stack.ofPresheafHom g.hom ≅
      (show X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from p) ≫
        (show Y.toSchPseudofunctor ⟶ (ofAlgSpace N).toSchPseudofunctor from q)) :
    ∃ e : (TauCeti.Stack.twoFiberProduct p
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q
          (HodgeAtoms.Stack.ofPresheafHom k.hom))) ⟶
      (TauCeti.Stack.twoFiberProduct π
        (HodgeAtoms.Stack.ofPresheafHom fstP.hom)),
      (∀ b : Scheme.{u}ᵒᵖ, ((e.app ⟨b⟩).toFunctor).IsEquivalence) ∧
      Nonempty ((e ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} π
          (HodgeAtoms.Stack.ofPresheafHom fstP.hom)) ≅
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q
            (HodgeAtoms.Stack.ofPresheafHom k.hom)))) ∧
      Nonempty ((e ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
            (HodgeAtoms.Stack.ofPresheafHom fstP.hom) ≫
          HodgeAtoms.Stack.ofPresheafHom sndP.hom)) ≅
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q
              (HodgeAtoms.Stack.ofPresheafHom k.hom))) ≫
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q
            (HodgeAtoms.Stack.ofPresheafHom k.hom)))) := by
  classical
  have hdiscrete : ∀ {C : Type (u + 1)} [Category.{u} C] [IsDiscrete C] {x y : C}
      (f g : x ⟶ y), f = g := fun f g => Subsingleton.elim f g
  have : ∀ (Q : AlgSpace.{u}) (b : Scheme.{u}ᵒᵖ), IsDiscrete
      (↑(((HodgeAtoms.Stack.ofAlgSpace Q).toSchPseudofunctor).toOplax.obj ⟨b⟩)) :=
    fun Q b => inferInstanceAs (IsDiscrete
      (↑((Pseudofunctor.ofPresheaf.{u + 1} Q.obj).obj ⟨b⟩)))
  have : ∀ (Q : AlgSpace.{u}) (b : Scheme.{u}ᵒᵖ), IsDiscrete
      (↑((Pseudofunctor.ofPresheaf.{u + 1} Q.obj).toOplax.obj ⟨b⟩)) :=
    fun Q b => inferInstanceAs (IsDiscrete
      (↑((Pseudofunctor.ofPresheaf.{u + 1} Q.obj).obj ⟨b⟩)))
  -- Pointwise pullback facts for `P`.
  have hPapp : ∀ b : Scheme.{u}ᵒᵖ, IsPullback (fstP.hom.app b) (sndP.hom.app b)
      (g.hom.app b) (k.hom.app b) := fun b => hP.app b
  have hPw : ∀ (b : Scheme.{u}ᵒᵖ) (pt : P.obj.obj b),
      g.hom.app b (fstP.hom.app b pt) = k.hom.app b (sndP.hom.app b pt) := by
    intro b pt
    exact congrFun (congrArg (fun f => f.app b) hP.w) pt
  have hPext : ∀ (b : Scheme.{u}ᵒᵖ) {pt₁ pt₂ : P.obj.obj b},
      fstP.hom.app b pt₁ = fstP.hom.app b pt₂ →
      sndP.hom.app b pt₁ = sndP.hom.app b pt₂ → pt₁ = pt₂ :=
    fun b => Limits.Types.ext_of_isPullback (hPapp b)
  -- The compatibility over `N` of the `M`-, `A`-points attached to an object of
  -- `X ×_N A`.
  have hcompat : ∀ (b : Scheme.{u}ᵒᵖ)
      (s : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ q)
        (HodgeAtoms.Stack.ofPresheafHom k.hom)).obj ⟨b⟩),
      g.hom.app b (Pseudofunctor.ofPresheaf.objEquiv b
          ((π.app ⟨b⟩).toFunctor.obj s.fst)) =
        k.hom.app b (Pseudofunctor.ofPresheaf.objEquiv b s.snd) := by
    intro b s
    have hθ := Pseudofunctor.ofPresheaf.eq_of_hom
      ((θ.hom.as.app ⟨b⟩).toNatTrans.app s.fst)
    have hsiso := Pseudofunctor.ofPresheaf.eq_of_hom s.iso.hom
    exact hθ.trans hsiso
  have hex : ∀ (b : Scheme.{u}ᵒᵖ)
      (s : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ q)
        (HodgeAtoms.Stack.ofPresheafHom k.hom)).obj ⟨b⟩),
      ∃ pt : P.obj.obj b,
        fstP.hom.app b pt =
          Pseudofunctor.ofPresheaf.objEquiv b ((π.app ⟨b⟩).toFunctor.obj s.fst) ∧
        sndP.hom.app b pt = Pseudofunctor.ofPresheaf.objEquiv b s.snd :=
    fun b s => Limits.Types.exists_of_isPullback (hPapp b) _ _ (hcompat b s)
  choose ptOf hpt_fst hpt_snd using hex
  -- The map from `X ×_N A` to the stack of `P`.
  let bP : TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ q)
        (HodgeAtoms.Stack.ofPresheafHom k.hom) ⟶
      Pseudofunctor.ofPresheaf.{u + 1} P.obj :=
    { app := fun ⟨b⟩ => Cat.Hom.ofFunctor
        { obj := fun s => ⟨⟨ptOf b s⟩⟩
          map := fun {s s'} φ => Pseudofunctor.ofPresheaf.homMk (X := b) (by
            show ptOf b s = ptOf b s'
            apply hPext
            · simp only [hpt_fst]
              exact Pseudofunctor.ofPresheaf.eq_of_hom ((π.app ⟨b⟩).toFunctor.map φ.fst)
            · simp only [hpt_snd]
              exact Pseudofunctor.ofPresheaf.eq_of_hom φ.snd)
          map_id := fun s => rfl
          map_comp := fun φ ψ => hdiscrete _ _ }
      naturality := fun f => Cat.Hom.isoMk (NatIso.ofComponents
        (fun s => Pseudofunctor.ofPresheaf.isoMk (by
          show ptOf _ (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ q)
              (HodgeAtoms.Stack.ofPresheafHom k.hom)).map f).toFunctor.obj s) =
            P.obj.map f.as (ptOf _ s)
          apply hPext
          · calc fstP.hom.app _ (ptOf _ (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ q)
                  (HodgeAtoms.Stack.ofPresheafHom k.hom)).map f).toFunctor.obj s))
                = Pseudofunctor.ofPresheaf.objEquiv _ ((π.app _).toFunctor.obj
                    (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ q)
                      (HodgeAtoms.Stack.ofPresheafHom k.hom)).map f).toFunctor.obj s).fst) :=
                  hpt_fst _ _
              _ = M.obj.map f.as (Pseudofunctor.ofPresheaf.objEquiv _
                    ((π.app _).toFunctor.obj s.fst)) :=
                  Pseudofunctor.ofPresheaf.eq_of_hom
                    ((π.naturality f).hom.toNatTrans.app s.fst)
              _ = M.obj.map f.as (fstP.hom.app _ (ptOf _ s)) := by rw [hpt_fst]
              _ = fstP.hom.app _ (P.obj.map f.as (ptOf _ s)) :=
                  (fstP.hom.naturality_apply f.as _).symm
          · calc sndP.hom.app _ (ptOf _ (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ q)
                  (HodgeAtoms.Stack.ofPresheafHom k.hom)).map f).toFunctor.obj s))
                = Pseudofunctor.ofPresheaf.objEquiv _
                    (((TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ q)
                      (HodgeAtoms.Stack.ofPresheafHom k.hom)).map f).toFunctor.obj s).snd :=
                  hpt_snd _ _
              _ = A.obj.map f.as (Pseudofunctor.ofPresheaf.objEquiv _ s.snd) := rfl
              _ = A.obj.map f.as (sndP.hom.app _ (ptOf _ s)) := by rw [hpt_snd]
              _ = sndP.hom.app _ (P.obj.map f.as (ptOf _ s)) :=
                  (sndP.hom.naturality_apply f.as _).symm))
        (fun φ => Subsingleton.elim _ _))
      naturality_naturality _ := by ext; exact Subsingleton.elim _ _
      naturality_id _ := by ext; exact Subsingleton.elim _ _
      naturality_comp _ _ := by ext; exact Subsingleton.elim _ _ }
  have hbP_obj : ∀ (b : Scheme.{u}ᵒᵖ)
      (s : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ q)
        (HodgeAtoms.Stack.ofPresheafHom k.hom)).obj ⟨b⟩),
      Pseudofunctor.ofPresheaf.objEquiv b ((bP.app ⟨b⟩).toFunctor.obj s) = ptOf b s :=
    fun b s => rfl
  -- The comparison for the lift into `X ×_M P`.
  let aT : TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ q)
        (HodgeAtoms.Stack.ofPresheafHom k.hom) ⟶ X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (p ≫ q)
      (HodgeAtoms.Stack.ofPresheafHom k.hom)
  have e_t : aT ≫ π ≅ bP ≫ HodgeAtoms.Stack.ofPresheafHom fstP.hom :=
    Pseudofunctor.StrongTrans.isoMk
      (fun ⟨b⟩ => Cat.Hom.isoMk (NatIso.ofComponents
        (fun s => Pseudofunctor.ofPresheaf.isoMk (by exact (hpt_fst _ s).symm))
        (fun φ => hdiscrete _ _)))
      (fun f => by ext; exact Subsingleton.elim _ _)
  let t : TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ q)
        (HodgeAtoms.Stack.ofPresheafHom k.hom) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} π
        (HodgeAtoms.Stack.ofPresheafHom fstP.hom) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} π
      (HodgeAtoms.Stack.ofPresheafHom fstP.hom) aT bP e_t
  let s : TauCeti.Stack.twoFiberProduct.{u + 1, u} p
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q
          (HodgeAtoms.Stack.ofPresheafHom k.hom)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ q)
        (HodgeAtoms.Stack.ofPresheafHom k.hom) :=
    TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} q
      (HodgeAtoms.Stack.ofPresheafHom k.hom) p
  have ht_fst := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} π
    (HodgeAtoms.Stack.ofPresheafHom fstP.hom) aT bP e_t
  have ht_snd := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} π
    (HodgeAtoms.Stack.ofPresheafHom fstP.hom) aT bP e_t
  have hs_fst := TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} (p ≫ q)
    (HodgeAtoms.Stack.ofPresheafHom k.hom)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q
        (HodgeAtoms.Stack.ofPresheafHom k.hom)))
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q
          (HodgeAtoms.Stack.ofPresheafHom k.hom)) ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q
        (HodgeAtoms.Stack.ofPresheafHom k.hom))
    (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso q
      (HodgeAtoms.Stack.ofPresheafHom k.hom) p)
  have hs_snd := TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} (p ≫ q)
    (HodgeAtoms.Stack.ofPresheafHom k.hom)
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q
        (HodgeAtoms.Stack.ofPresheafHom k.hom)))
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q
          (HodgeAtoms.Stack.ofPresheafHom k.hom)) ≫
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q
        (HodgeAtoms.Stack.ofPresheafHom k.hom))
    (TauCeti.Stack.twoFiberProduct.pullbackRightPullbackFstSquareIso q
      (HodgeAtoms.Stack.ofPresheafHom k.hom) p)
  have hbP_snd : bP ≫ HodgeAtoms.Stack.ofPresheafHom sndP.hom ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p ≫ q)
        (HodgeAtoms.Stack.ofPresheafHom k.hom) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun ⟨b⟩ => Cat.Hom.isoMk (NatIso.ofComponents
        (fun s => Pseudofunctor.ofPresheaf.isoMk (by exact hpt_snd _ s))
        (fun φ => hdiscrete _ _)))
      (fun f => by ext; exact Subsingleton.elim _ _)
  have ht_equiv : ∀ b : Scheme.{u}ᵒᵖ, ((t.app ⟨b⟩).toFunctor).IsEquivalence := by
    intro b
    have hfaith : ((t.app ⟨b⟩).toFunctor).Faithful :=
      ⟨fun {s₁ s₂} φ₁ φ₂ h => by
        apply Limits.CategoricalPullback.hom_ext
        · exact congrArg (fun ψ => ψ.fst) h
        · exact hdiscrete _ _⟩
    have hfull : ((t.app ⟨b⟩).toFunctor).Full :=
      ⟨fun {s₁ s₂} ψ => by
        refine ⟨⟨ψ.fst, Pseudofunctor.ofPresheaf.homMk (X := b) ?_, hdiscrete _ _⟩, ?_⟩
        · have hpt : ptOf b s₁ = ptOf b s₂ :=
            Pseudofunctor.ofPresheaf.eq_of_hom ψ.snd
          rw [← hpt_snd b s₁, ← hpt_snd b s₂, hpt]
        · apply Limits.CategoricalPullback.hom_ext
          · rfl
          · exact hdiscrete _ _⟩
    have hess : ((t.app ⟨b⟩).toFunctor).EssSurj :=
      ⟨fun y => by
        refine ⟨⟨y.fst, ((HodgeAtoms.Stack.ofPresheafHom sndP.hom).app ⟨b⟩).toFunctor.obj
            y.snd, Pseudofunctor.ofPresheaf.isoMk ?_⟩, ⟨?_⟩⟩
        · have hθ := Pseudofunctor.ofPresheaf.eq_of_hom
            ((θ.hom.as.app ⟨b⟩).toNatTrans.app y.fst)
          have hy := Pseudofunctor.ofPresheaf.eq_of_hom y.iso.hom
          refine hθ.symm.trans ?_
          calc g.hom.app b (Pseudofunctor.ofPresheaf.objEquiv b
                ((π.app ⟨b⟩).toFunctor.obj y.fst))
              = g.hom.app b (fstP.hom.app b
                  (Pseudofunctor.ofPresheaf.objEquiv b y.snd)) := by
                congr 1
            _ = k.hom.app b (sndP.hom.app b
                  (Pseudofunctor.ofPresheaf.objEquiv b y.snd)) := hPw b _
            _ = _ := rfl
        · refine Limits.CategoricalPullback.mkIso (Iso.refl _)
            (Pseudofunctor.ofPresheaf.isoMk ?_) (hdiscrete _ _)
          show ptOf b _ = Pseudofunctor.ofPresheaf.objEquiv b y.snd
          apply hPext
          · refine (hpt_fst b _).trans ?_
            exact Pseudofunctor.ofPresheaf.eq_of_hom y.iso.hom
          · refine (hpt_snd b _).trans ?_
            rfl⟩
    exact {}
  refine ⟨s ≫ t, ?_, ?_, ?_⟩
  · intro b
    have hs_eq : ((s.app ⟨b⟩).toFunctor).IsEquivalence :=
      TauCeti.Stack.twoFiberProduct.isEquivalence_pullbackRightPullbackFst_app q
        (HodgeAtoms.Stack.ofPresheafHom k.hom) p ⟨b⟩
    have ht_eq := ht_equiv b
    show (((s.app ⟨b⟩).toFunctor) ⋙ ((t.app ⟨b⟩).toFunctor)).IsEquivalence
    infer_instance
  · exact ⟨(α_ s t _) ≪≫ Bicategory.whiskerLeftIso s ht_fst ≪≫ hs_fst⟩
  · have ht_snd2 : t ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (HodgeAtoms.Stack.ofPresheafHom fstP.hom) ≫
        HodgeAtoms.Stack.ofPresheafHom sndP.hom) ≅
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (p ≫ q)
          (HodgeAtoms.Stack.ofPresheafHom k.hom) :=
      (α_ t _ _).symm ≪≫ Bicategory.whiskerRightIso ht_snd _ ≪≫ hbP_snd
    exact ⟨(α_ s t _) ≪≫ Bicategory.whiskerLeftIso s ht_snd2 ≪≫ hs_snd⟩

end HodgeAtoms.Stack
